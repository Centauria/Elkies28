import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block43008
theorem hp521363 : Nat.Prime 521363 := by norm_num
theorem hc1521363 : (K28Cubic.c1 : ZMod 521363) ≠ 0 := by decide
theorem hpExp521363 : ¬ 521363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521369 : Nat.Prime 521369 := by norm_num
theorem hc1521369 : (K28Cubic.c1 : ZMod 521369) ≠ 0 := by decide
theorem hpExp521369 : ¬ 521369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521377 : Nat.Prime 521377 := by norm_num
theorem hc1521377 : (K28Cubic.c1 : ZMod 521377) ≠ 0 := by decide
theorem hpExp521377 : ¬ 521377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521399 : Nat.Prime 521399 := by norm_num
theorem hc1521399 : (K28Cubic.c1 : ZMod 521399) ≠ 0 := by decide
theorem hpExp521399 : ¬ 521399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521447 : Nat.Prime 521447 := by norm_num
theorem hc1521447 : (K28Cubic.c1 : ZMod 521447) ≠ 0 := by decide
theorem hpExp521447 : ¬ 521447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521471 : Nat.Prime 521471 := by norm_num
theorem hc1521471 : (K28Cubic.c1 : ZMod 521471) ≠ 0 := by decide
theorem hpExp521471 : ¬ 521471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521491 : Nat.Prime 521491 := by norm_num
theorem hc1521491 : (K28Cubic.c1 : ZMod 521491) ≠ 0 := by decide
theorem hpExp521491 : ¬ 521491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521497 : Nat.Prime 521497 := by norm_num
theorem hc1521497 : (K28Cubic.c1 : ZMod 521497) ≠ 0 := by decide
theorem hpExp521497 : ¬ 521497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521503 : Nat.Prime 521503 := by norm_num
theorem hc1521503 : (K28Cubic.c1 : ZMod 521503) ≠ 0 := by decide
theorem hpExp521503 : ¬ 521503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521527 : Nat.Prime 521527 := by norm_num
theorem hc1521527 : (K28Cubic.c1 : ZMod 521527) ≠ 0 := by decide
theorem hpExp521527 : ¬ 521527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521551 : Nat.Prime 521551 := by norm_num
theorem hc1521551 : (K28Cubic.c1 : ZMod 521551) ≠ 0 := by decide
theorem hpExp521551 : ¬ 521551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521557 : Nat.Prime 521557 := by norm_num
theorem hc1521557 : (K28Cubic.c1 : ZMod 521557) ≠ 0 := by decide
theorem hpExp521557 : ¬ 521557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521567 : Nat.Prime 521567 := by norm_num
theorem hc1521567 : (K28Cubic.c1 : ZMod 521567) ≠ 0 := by decide
theorem hpExp521567 : ¬ 521567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521581 : Nat.Prime 521581 := by norm_num
theorem hc1521581 : (K28Cubic.c1 : ZMod 521581) ≠ 0 := by decide
theorem hpExp521581 : ¬ 521581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521603 : Nat.Prime 521603 := by norm_num
theorem hc1521603 : (K28Cubic.c1 : ZMod 521603) ≠ 0 := by decide
theorem hpExp521603 : ¬ 521603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521641 : Nat.Prime 521641 := by norm_num
theorem hc1521641 : (K28Cubic.c1 : ZMod 521641) ≠ 0 := by decide
theorem hpExp521641 : ¬ 521641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521657 : Nat.Prime 521657 := by norm_num
theorem hc1521657 : (K28Cubic.c1 : ZMod 521657) ≠ 0 := by decide
theorem hpExp521657 : ¬ 521657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521659 : Nat.Prime 521659 := by norm_num
theorem hc1521659 : (K28Cubic.c1 : ZMod 521659) ≠ 0 := by decide
theorem hpExp521659 : ¬ 521659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521671 : Nat.Prime 521671 := by norm_num
theorem hc1521671 : (K28Cubic.c1 : ZMod 521671) ≠ 0 := by decide
theorem hpExp521671 : ¬ 521671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521693 : Nat.Prime 521693 := by norm_num
theorem hc1521693 : (K28Cubic.c1 : ZMod 521693) ≠ 0 := by decide
theorem hpExp521693 : ¬ 521693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521707 : Nat.Prime 521707 := by norm_num
theorem hc1521707 : (K28Cubic.c1 : ZMod 521707) ≠ 0 := by decide
theorem hpExp521707 : ¬ 521707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521723 : Nat.Prime 521723 := by norm_num
theorem hc1521723 : (K28Cubic.c1 : ZMod 521723) ≠ 0 := by decide
theorem hpExp521723 : ¬ 521723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521743 : Nat.Prime 521743 := by norm_num
theorem hc1521743 : (K28Cubic.c1 : ZMod 521743) ≠ 0 := by decide
theorem hpExp521743 : ¬ 521743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521749 : Nat.Prime 521749 := by norm_num
theorem hc1521749 : (K28Cubic.c1 : ZMod 521749) ≠ 0 := by decide
theorem hpExp521749 : ¬ 521749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521753 : Nat.Prime 521753 := by norm_num
theorem hc1521753 : (K28Cubic.c1 : ZMod 521753) ≠ 0 := by decide
theorem hpExp521753 : ¬ 521753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521789 : Nat.Prime 521789 := by norm_num
theorem hc1521789 : (K28Cubic.c1 : ZMod 521789) ≠ 0 := by decide
theorem hpExp521789 : ¬ 521789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521791 : Nat.Prime 521791 := by norm_num
theorem hc1521791 : (K28Cubic.c1 : ZMod 521791) ≠ 0 := by decide
theorem hpExp521791 : ¬ 521791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521809 : Nat.Prime 521809 := by norm_num
theorem hc1521809 : (K28Cubic.c1 : ZMod 521809) ≠ 0 := by decide
theorem hpExp521809 : ¬ 521809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521819 : Nat.Prime 521819 := by norm_num
theorem hc1521819 : (K28Cubic.c1 : ZMod 521819) ≠ 0 := by decide
theorem hpExp521819 : ¬ 521819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521831 : Nat.Prime 521831 := by norm_num
theorem hc1521831 : (K28Cubic.c1 : ZMod 521831) ≠ 0 := by decide
theorem hpExp521831 : ¬ 521831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521869 : Nat.Prime 521869 := by norm_num
theorem hc1521869 : (K28Cubic.c1 : ZMod 521869) ≠ 0 := by decide
theorem hpExp521869 : ¬ 521869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521881 : Nat.Prime 521881 := by norm_num
theorem hc1521881 : (K28Cubic.c1 : ZMod 521881) ≠ 0 := by decide
theorem hpExp521881 : ¬ 521881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521897 : Nat.Prime 521897 := by norm_num
theorem hc1521897 : (K28Cubic.c1 : ZMod 521897) ≠ 0 := by decide
theorem hpExp521897 : ¬ 521897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521923 : Nat.Prime 521923 := by norm_num
theorem hc1521923 : (K28Cubic.c1 : ZMod 521923) ≠ 0 := by decide
theorem hpExp521923 : ¬ 521923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521981 : Nat.Prime 521981 := by norm_num
theorem hc1521981 : (K28Cubic.c1 : ZMod 521981) ≠ 0 := by decide
theorem hpExp521981 : ¬ 521981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521993 : Nat.Prime 521993 := by norm_num
theorem hc1521993 : (K28Cubic.c1 : ZMod 521993) ≠ 0 := by decide
theorem hpExp521993 : ¬ 521993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522017 : Nat.Prime 522017 := by norm_num
theorem hc1522017 : (K28Cubic.c1 : ZMod 522017) ≠ 0 := by decide
theorem hpExp522017 : ¬ 522017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522037 : Nat.Prime 522037 := by norm_num
theorem hc1522037 : (K28Cubic.c1 : ZMod 522037) ≠ 0 := by decide
theorem hpExp522037 : ¬ 522037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522047 : Nat.Prime 522047 := by norm_num
theorem hc1522047 : (K28Cubic.c1 : ZMod 522047) ≠ 0 := by decide
theorem hpExp522047 : ¬ 522047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522061 : Nat.Prime 522061 := by norm_num
theorem hc1522061 : (K28Cubic.c1 : ZMod 522061) ≠ 0 := by decide
theorem hpExp522061 : ¬ 522061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522073 : Nat.Prime 522073 := by norm_num
theorem hc1522073 : (K28Cubic.c1 : ZMod 522073) ≠ 0 := by decide
theorem hpExp522073 : ¬ 522073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522079 : Nat.Prime 522079 := by norm_num
theorem hc1522079 : (K28Cubic.c1 : ZMod 522079) ≠ 0 := by decide
theorem hpExp522079 : ¬ 522079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522113 : Nat.Prime 522113 := by norm_num
theorem hc1522113 : (K28Cubic.c1 : ZMod 522113) ≠ 0 := by decide
theorem hpExp522113 : ¬ 522113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522157 : Nat.Prime 522157 := by norm_num
theorem hc1522157 : (K28Cubic.c1 : ZMod 522157) ≠ 0 := by decide
theorem hpExp522157 : ¬ 522157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522167 : Nat.Prime 522167 := by norm_num
theorem hc1522167 : (K28Cubic.c1 : ZMod 522167) ≠ 0 := by decide
theorem hpExp522167 : ¬ 522167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522191 : Nat.Prime 522191 := by norm_num
theorem hc1522191 : (K28Cubic.c1 : ZMod 522191) ≠ 0 := by decide
theorem hpExp522191 : ¬ 522191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522199 : Nat.Prime 522199 := by norm_num
theorem hc1522199 : (K28Cubic.c1 : ZMod 522199) ≠ 0 := by decide
theorem hpExp522199 : ¬ 522199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522211 : Nat.Prime 522211 := by norm_num
theorem hc1522211 : (K28Cubic.c1 : ZMod 522211) ≠ 0 := by decide
theorem hpExp522211 : ¬ 522211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522229 : Nat.Prime 522229 := by norm_num
theorem hc1522229 : (K28Cubic.c1 : ZMod 522229) ≠ 0 := by decide
theorem hpExp522229 : ¬ 522229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522233 : Nat.Prime 522233 := by norm_num
theorem hc1522233 : (K28Cubic.c1 : ZMod 522233) ≠ 0 := by decide
theorem hpExp522233 : ¬ 522233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522239 : Nat.Prime 522239 := by norm_num
theorem hc1522239 : (K28Cubic.c1 : ZMod 522239) ≠ 0 := by decide
theorem hpExp522239 : ¬ 522239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522251 : Nat.Prime 522251 := by norm_num
theorem hc1522251 : (K28Cubic.c1 : ZMod 522251) ≠ 0 := by decide
theorem hpExp522251 : ¬ 522251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522281 : Nat.Prime 522281 := by norm_num
theorem hc1522281 : (K28Cubic.c1 : ZMod 522281) ≠ 0 := by decide
theorem hpExp522281 : ¬ 522281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522289 : Nat.Prime 522289 := by norm_num
theorem hc1522289 : (K28Cubic.c1 : ZMod 522289) ≠ 0 := by decide
theorem hpExp522289 : ¬ 522289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522317 : Nat.Prime 522317 := by norm_num
theorem hc1522317 : (K28Cubic.c1 : ZMod 522317) ≠ 0 := by decide
theorem hpExp522317 : ¬ 522317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522337 : Nat.Prime 522337 := by norm_num
theorem hc1522337 : (K28Cubic.c1 : ZMod 522337) ≠ 0 := by decide
theorem hpExp522337 : ¬ 522337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522371 : Nat.Prime 522371 := by norm_num
theorem hc1522371 : (K28Cubic.c1 : ZMod 522371) ≠ 0 := by decide
theorem hpExp522371 : ¬ 522371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522373 : Nat.Prime 522373 := by norm_num
theorem hc1522373 : (K28Cubic.c1 : ZMod 522373) ≠ 0 := by decide
theorem hpExp522373 : ¬ 522373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522383 : Nat.Prime 522383 := by norm_num
theorem hc1522383 : (K28Cubic.c1 : ZMod 522383) ≠ 0 := by decide
theorem hpExp522383 : ¬ 522383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522409 : Nat.Prime 522409 := by norm_num
theorem hc1522409 : (K28Cubic.c1 : ZMod 522409) ≠ 0 := by decide
theorem hpExp522409 : ¬ 522409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522413 : Nat.Prime 522413 := by norm_num
theorem hc1522413 : (K28Cubic.c1 : ZMod 522413) ≠ 0 := by decide
theorem hpExp522413 : ¬ 522413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522439 : Nat.Prime 522439 := by norm_num
theorem hc1522439 : (K28Cubic.c1 : ZMod 522439) ≠ 0 := by decide
theorem hpExp522439 : ¬ 522439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522541 : Nat.Prime 522541 := by norm_num
theorem hc1522541 : (K28Cubic.c1 : ZMod 522541) ≠ 0 := by decide
theorem hpExp522541 : ¬ 522541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522553 : Nat.Prime 522553 := by norm_num
theorem hc1522553 : (K28Cubic.c1 : ZMod 522553) ≠ 0 := by decide
theorem hpExp522553 : ¬ 522553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522623 : Nat.Prime 522623 := by norm_num
theorem hc1522623 : (K28Cubic.c1 : ZMod 522623) ≠ 0 := by decide
theorem hpExp522623 : ¬ 522623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522637 : Nat.Prime 522637 := by norm_num
theorem hc1522637 : (K28Cubic.c1 : ZMod 522637) ≠ 0 := by decide
theorem hpExp522637 : ¬ 522637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522659 : Nat.Prime 522659 := by norm_num
theorem hc1522659 : (K28Cubic.c1 : ZMod 522659) ≠ 0 := by decide
theorem hpExp522659 : ¬ 522659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522661 : Nat.Prime 522661 := by norm_num
theorem hc1522661 : (K28Cubic.c1 : ZMod 522661) ≠ 0 := by decide
theorem hpExp522661 : ¬ 522661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522703 : Nat.Prime 522703 := by norm_num
theorem hc1522703 : (K28Cubic.c1 : ZMod 522703) ≠ 0 := by decide
theorem hpExp522703 : ¬ 522703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522707 : Nat.Prime 522707 := by norm_num
theorem hc1522707 : (K28Cubic.c1 : ZMod 522707) ≠ 0 := by decide
theorem hpExp522707 : ¬ 522707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522737 : Nat.Prime 522737 := by norm_num
theorem hc1522737 : (K28Cubic.c1 : ZMod 522737) ≠ 0 := by decide
theorem hpExp522737 : ¬ 522737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522749 : Nat.Prime 522749 := by norm_num
theorem hc1522749 : (K28Cubic.c1 : ZMod 522749) ≠ 0 := by decide
theorem hpExp522749 : ¬ 522749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522757 : Nat.Prime 522757 := by norm_num
theorem hc1522757 : (K28Cubic.c1 : ZMod 522757) ≠ 0 := by decide
theorem hpExp522757 : ¬ 522757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522761 : Nat.Prime 522761 := by norm_num
theorem hc1522761 : (K28Cubic.c1 : ZMod 522761) ≠ 0 := by decide
theorem hpExp522761 : ¬ 522761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522787 : Nat.Prime 522787 := by norm_num
theorem hc1522787 : (K28Cubic.c1 : ZMod 522787) ≠ 0 := by decide
theorem hpExp522787 : ¬ 522787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522827 : Nat.Prime 522827 := by norm_num
theorem hc1522827 : (K28Cubic.c1 : ZMod 522827) ≠ 0 := by decide
theorem hpExp522827 : ¬ 522827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522839 : Nat.Prime 522839 := by norm_num
theorem hc1522839 : (K28Cubic.c1 : ZMod 522839) ≠ 0 := by decide
theorem hpExp522839 : ¬ 522839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522853 : Nat.Prime 522853 := by norm_num
theorem hc1522853 : (K28Cubic.c1 : ZMod 522853) ≠ 0 := by decide
theorem hpExp522853 : ¬ 522853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522857 : Nat.Prime 522857 := by norm_num
theorem hc1522857 : (K28Cubic.c1 : ZMod 522857) ≠ 0 := by decide
theorem hpExp522857 : ¬ 522857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522871 : Nat.Prime 522871 := by norm_num
theorem hc1522871 : (K28Cubic.c1 : ZMod 522871) ≠ 0 := by decide
theorem hpExp522871 : ¬ 522871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522881 : Nat.Prime 522881 := by norm_num
theorem hc1522881 : (K28Cubic.c1 : ZMod 522881) ≠ 0 := by decide
theorem hpExp522881 : ¬ 522881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522887 : Nat.Prime 522887 := by norm_num
theorem hc1522887 : (K28Cubic.c1 : ZMod 522887) ≠ 0 := by decide
theorem hpExp522887 : ¬ 522887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522919 : Nat.Prime 522919 := by norm_num
theorem hc1522919 : (K28Cubic.c1 : ZMod 522919) ≠ 0 := by decide
theorem hpExp522919 : ¬ 522919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522947 : Nat.Prime 522947 := by norm_num
theorem hc1522947 : (K28Cubic.c1 : ZMod 522947) ≠ 0 := by decide
theorem hpExp522947 : ¬ 522947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522961 : Nat.Prime 522961 := by norm_num
theorem hc1522961 : (K28Cubic.c1 : ZMod 522961) ≠ 0 := by decide
theorem hpExp522961 : ¬ 522961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp522989 : Nat.Prime 522989 := by norm_num
theorem hc1522989 : (K28Cubic.c1 : ZMod 522989) ≠ 0 := by decide
theorem hpExp522989 : ¬ 522989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 522989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523007 : Nat.Prime 523007 := by norm_num
theorem hc1523007 : (K28Cubic.c1 : ZMod 523007) ≠ 0 := by decide
theorem hpExp523007 : ¬ 523007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523021 : Nat.Prime 523021 := by norm_num
theorem hc1523021 : (K28Cubic.c1 : ZMod 523021) ≠ 0 := by decide
theorem hpExp523021 : ¬ 523021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523031 : Nat.Prime 523031 := by norm_num
theorem hc1523031 : (K28Cubic.c1 : ZMod 523031) ≠ 0 := by decide
theorem hpExp523031 : ¬ 523031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523097 : Nat.Prime 523097 := by norm_num
theorem hc1523097 : (K28Cubic.c1 : ZMod 523097) ≠ 0 := by decide
theorem hpExp523097 : ¬ 523097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523109 : Nat.Prime 523109 := by norm_num
theorem hc1523109 : (K28Cubic.c1 : ZMod 523109) ≠ 0 := by decide
theorem hpExp523109 : ¬ 523109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523129 : Nat.Prime 523129 := by norm_num
theorem hc1523129 : (K28Cubic.c1 : ZMod 523129) ≠ 0 := by decide
theorem hpExp523129 : ¬ 523129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523177 : Nat.Prime 523177 := by norm_num
theorem hc1523177 : (K28Cubic.c1 : ZMod 523177) ≠ 0 := by decide
theorem hpExp523177 : ¬ 523177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523207 : Nat.Prime 523207 := by norm_num
theorem hc1523207 : (K28Cubic.c1 : ZMod 523207) ≠ 0 := by decide
theorem hpExp523207 : ¬ 523207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523213 : Nat.Prime 523213 := by norm_num
theorem hc1523213 : (K28Cubic.c1 : ZMod 523213) ≠ 0 := by decide
theorem hpExp523213 : ¬ 523213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523261 : Nat.Prime 523261 := by norm_num
theorem hc1523261 : (K28Cubic.c1 : ZMod 523261) ≠ 0 := by decide
theorem hpExp523261 : ¬ 523261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523297 : Nat.Prime 523297 := by norm_num
theorem hc1523297 : (K28Cubic.c1 : ZMod 523297) ≠ 0 := by decide
theorem hpExp523297 : ¬ 523297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523349 : Nat.Prime 523349 := by norm_num
theorem hc1523349 : (K28Cubic.c1 : ZMod 523349) ≠ 0 := by decide
theorem hpExp523349 : ¬ 523349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523351 : Nat.Prime 523351 := by norm_num
theorem hc1523351 : (K28Cubic.c1 : ZMod 523351) ≠ 0 := by decide
theorem hpExp523351 : ¬ 523351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523357 : Nat.Prime 523357 := by norm_num
theorem hc1523357 : (K28Cubic.c1 : ZMod 523357) ≠ 0 := by decide
theorem hpExp523357 : ¬ 523357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523387 : Nat.Prime 523387 := by norm_num
theorem hc1523387 : (K28Cubic.c1 : ZMod 523387) ≠ 0 := by decide
theorem hpExp523387 : ¬ 523387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523403 : Nat.Prime 523403 := by norm_num
theorem hc1523403 : (K28Cubic.c1 : ZMod 523403) ≠ 0 := by decide
theorem hpExp523403 : ¬ 523403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523417 : Nat.Prime 523417 := by norm_num
theorem hc1523417 : (K28Cubic.c1 : ZMod 523417) ≠ 0 := by decide
theorem hpExp523417 : ¬ 523417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523433 : Nat.Prime 523433 := by norm_num
theorem hc1523433 : (K28Cubic.c1 : ZMod 523433) ≠ 0 := by decide
theorem hpExp523433 : ¬ 523433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523463 : Nat.Prime 523463 := by norm_num
theorem hc1523463 : (K28Cubic.c1 : ZMod 523463) ≠ 0 := by decide
theorem hpExp523463 : ¬ 523463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523487 : Nat.Prime 523487 := by norm_num
theorem hc1523487 : (K28Cubic.c1 : ZMod 523487) ≠ 0 := by decide
theorem hpExp523487 : ¬ 523487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523489 : Nat.Prime 523489 := by norm_num
theorem hc1523489 : (K28Cubic.c1 : ZMod 523489) ≠ 0 := by decide
theorem hpExp523489 : ¬ 523489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523511 : Nat.Prime 523511 := by norm_num
theorem hc1523511 : (K28Cubic.c1 : ZMod 523511) ≠ 0 := by decide
theorem hpExp523511 : ¬ 523511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523519 : Nat.Prime 523519 := by norm_num
theorem hc1523519 : (K28Cubic.c1 : ZMod 523519) ≠ 0 := by decide
theorem hpExp523519 : ¬ 523519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523543 : Nat.Prime 523543 := by norm_num
theorem hc1523543 : (K28Cubic.c1 : ZMod 523543) ≠ 0 := by decide
theorem hpExp523543 : ¬ 523543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523553 : Nat.Prime 523553 := by norm_num
theorem hc1523553 : (K28Cubic.c1 : ZMod 523553) ≠ 0 := by decide
theorem hpExp523553 : ¬ 523553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523571 : Nat.Prime 523571 := by norm_num
theorem hc1523571 : (K28Cubic.c1 : ZMod 523571) ≠ 0 := by decide
theorem hpExp523571 : ¬ 523571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523573 : Nat.Prime 523573 := by norm_num
theorem hc1523573 : (K28Cubic.c1 : ZMod 523573) ≠ 0 := by decide
theorem hpExp523573 : ¬ 523573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523597 : Nat.Prime 523597 := by norm_num
theorem hc1523597 : (K28Cubic.c1 : ZMod 523597) ≠ 0 := by decide
theorem hpExp523597 : ¬ 523597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523603 : Nat.Prime 523603 := by norm_num
theorem hc1523603 : (K28Cubic.c1 : ZMod 523603) ≠ 0 := by decide
theorem hpExp523603 : ¬ 523603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523631 : Nat.Prime 523631 := by norm_num
theorem hc1523631 : (K28Cubic.c1 : ZMod 523631) ≠ 0 := by decide
theorem hpExp523631 : ¬ 523631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523637 : Nat.Prime 523637 := by norm_num
theorem hc1523637 : (K28Cubic.c1 : ZMod 523637) ≠ 0 := by decide
theorem hpExp523637 : ¬ 523637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523657 : Nat.Prime 523657 := by norm_num
theorem hc1523657 : (K28Cubic.c1 : ZMod 523657) ≠ 0 := by decide
theorem hpExp523657 : ¬ 523657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523667 : Nat.Prime 523667 := by norm_num
theorem hc1523667 : (K28Cubic.c1 : ZMod 523667) ≠ 0 := by decide
theorem hpExp523667 : ¬ 523667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523669 : Nat.Prime 523669 := by norm_num
theorem hc1523669 : (K28Cubic.c1 : ZMod 523669) ≠ 0 := by decide
theorem hpExp523669 : ¬ 523669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523673 : Nat.Prime 523673 := by norm_num
theorem hc1523673 : (K28Cubic.c1 : ZMod 523673) ≠ 0 := by decide
theorem hpExp523673 : ¬ 523673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523681 : Nat.Prime 523681 := by norm_num
theorem hc1523681 : (K28Cubic.c1 : ZMod 523681) ≠ 0 := by decide
theorem hpExp523681 : ¬ 523681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523717 : Nat.Prime 523717 := by norm_num
theorem hc1523717 : (K28Cubic.c1 : ZMod 523717) ≠ 0 := by decide
theorem hpExp523717 : ¬ 523717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523729 : Nat.Prime 523729 := by norm_num
theorem hc1523729 : (K28Cubic.c1 : ZMod 523729) ≠ 0 := by decide
theorem hpExp523729 : ¬ 523729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523759 : Nat.Prime 523759 := by norm_num
theorem hc1523759 : (K28Cubic.c1 : ZMod 523759) ≠ 0 := by decide
theorem hpExp523759 : ¬ 523759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523771 : Nat.Prime 523771 := by norm_num
theorem hc1523771 : (K28Cubic.c1 : ZMod 523771) ≠ 0 := by decide
theorem hpExp523771 : ¬ 523771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523777 : Nat.Prime 523777 := by norm_num
theorem hc1523777 : (K28Cubic.c1 : ZMod 523777) ≠ 0 := by decide
theorem hpExp523777 : ¬ 523777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523793 : Nat.Prime 523793 := by norm_num
theorem hc1523793 : (K28Cubic.c1 : ZMod 523793) ≠ 0 := by decide
theorem hpExp523793 : ¬ 523793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523847 : Nat.Prime 523847 := by norm_num
theorem hc1523847 : (K28Cubic.c1 : ZMod 523847) ≠ 0 := by decide
theorem hpExp523847 : ¬ 523847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523867 : Nat.Prime 523867 := by norm_num
theorem hc1523867 : (K28Cubic.c1 : ZMod 523867) ≠ 0 := by decide
theorem hpExp523867 : ¬ 523867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523877 : Nat.Prime 523877 := by norm_num
theorem hc1523877 : (K28Cubic.c1 : ZMod 523877) ≠ 0 := by decide
theorem hpExp523877 : ¬ 523877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523903 : Nat.Prime 523903 := by norm_num
theorem hc1523903 : (K28Cubic.c1 : ZMod 523903) ≠ 0 := by decide
theorem hpExp523903 : ¬ 523903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523907 : Nat.Prime 523907 := by norm_num
theorem hc1523907 : (K28Cubic.c1 : ZMod 523907) ≠ 0 := by decide
theorem hpExp523907 : ¬ 523907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523949 : Nat.Prime 523949 := by norm_num
theorem hc1523949 : (K28Cubic.c1 : ZMod 523949) ≠ 0 := by decide
theorem hpExp523949 : ¬ 523949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523969 : Nat.Prime 523969 := by norm_num
theorem hc1523969 : (K28Cubic.c1 : ZMod 523969) ≠ 0 := by decide
theorem hpExp523969 : ¬ 523969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523987 : Nat.Prime 523987 := by norm_num
theorem hc1523987 : (K28Cubic.c1 : ZMod 523987) ≠ 0 := by decide
theorem hpExp523987 : ¬ 523987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp523997 : Nat.Prime 523997 := by norm_num
theorem hc1523997 : (K28Cubic.c1 : ZMod 523997) ≠ 0 := by decide
theorem hpExp523997 : ¬ 523997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 523997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524047 : Nat.Prime 524047 := by norm_num
theorem hc1524047 : (K28Cubic.c1 : ZMod 524047) ≠ 0 := by decide
theorem hpExp524047 : ¬ 524047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524053 : Nat.Prime 524053 := by norm_num
theorem hc1524053 : (K28Cubic.c1 : ZMod 524053) ≠ 0 := by decide
theorem hpExp524053 : ¬ 524053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524057 : Nat.Prime 524057 := by norm_num
theorem hc1524057 : (K28Cubic.c1 : ZMod 524057) ≠ 0 := by decide
theorem hpExp524057 : ¬ 524057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524063 : Nat.Prime 524063 := by norm_num
theorem hc1524063 : (K28Cubic.c1 : ZMod 524063) ≠ 0 := by decide
theorem hpExp524063 : ¬ 524063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524071 : Nat.Prime 524071 := by norm_num
theorem hc1524071 : (K28Cubic.c1 : ZMod 524071) ≠ 0 := by decide
theorem hpExp524071 : ¬ 524071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524087 : Nat.Prime 524087 := by norm_num
theorem hc1524087 : (K28Cubic.c1 : ZMod 524087) ≠ 0 := by decide
theorem hpExp524087 : ¬ 524087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524099 : Nat.Prime 524099 := by norm_num
theorem hc1524099 : (K28Cubic.c1 : ZMod 524099) ≠ 0 := by decide
theorem hpExp524099 : ¬ 524099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524123 : Nat.Prime 524123 := by norm_num
theorem hc1524123 : (K28Cubic.c1 : ZMod 524123) ≠ 0 := by decide
theorem hpExp524123 : ¬ 524123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524149 : Nat.Prime 524149 := by norm_num
theorem hc1524149 : (K28Cubic.c1 : ZMod 524149) ≠ 0 := by decide
theorem hpExp524149 : ¬ 524149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524171 : Nat.Prime 524171 := by norm_num
theorem hc1524171 : (K28Cubic.c1 : ZMod 524171) ≠ 0 := by decide
theorem hpExp524171 : ¬ 524171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524189 : Nat.Prime 524189 := by norm_num
theorem hc1524189 : (K28Cubic.c1 : ZMod 524189) ≠ 0 := by decide
theorem hpExp524189 : ¬ 524189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524197 : Nat.Prime 524197 := by norm_num
theorem hc1524197 : (K28Cubic.c1 : ZMod 524197) ≠ 0 := by decide
theorem hpExp524197 : ¬ 524197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524201 : Nat.Prime 524201 := by norm_num
theorem hc1524201 : (K28Cubic.c1 : ZMod 524201) ≠ 0 := by decide
theorem hpExp524201 : ¬ 524201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524221 : Nat.Prime 524221 := by norm_num
theorem hc1524221 : (K28Cubic.c1 : ZMod 524221) ≠ 0 := by decide
theorem hpExp524221 : ¬ 524221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524231 : Nat.Prime 524231 := by norm_num
theorem hc1524231 : (K28Cubic.c1 : ZMod 524231) ≠ 0 := by decide
theorem hpExp524231 : ¬ 524231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524243 : Nat.Prime 524243 := by norm_num
theorem hc1524243 : (K28Cubic.c1 : ZMod 524243) ≠ 0 := by decide
theorem hpExp524243 : ¬ 524243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524257 : Nat.Prime 524257 := by norm_num
theorem hc1524257 : (K28Cubic.c1 : ZMod 524257) ≠ 0 := by decide
theorem hpExp524257 : ¬ 524257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524269 : Nat.Prime 524269 := by norm_num
theorem hc1524269 : (K28Cubic.c1 : ZMod 524269) ≠ 0 := by decide
theorem hpExp524269 : ¬ 524269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524309 : Nat.Prime 524309 := by norm_num
theorem hc1524309 : (K28Cubic.c1 : ZMod 524309) ≠ 0 := by decide
theorem hpExp524309 : ¬ 524309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524341 : Nat.Prime 524341 := by norm_num
theorem hc1524341 : (K28Cubic.c1 : ZMod 524341) ≠ 0 := by decide
theorem hpExp524341 : ¬ 524341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524347 : Nat.Prime 524347 := by norm_num
theorem hc1524347 : (K28Cubic.c1 : ZMod 524347) ≠ 0 := by decide
theorem hpExp524347 : ¬ 524347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524351 : Nat.Prime 524351 := by norm_num
theorem hc1524351 : (K28Cubic.c1 : ZMod 524351) ≠ 0 := by decide
theorem hpExp524351 : ¬ 524351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524369 : Nat.Prime 524369 := by norm_num
theorem hc1524369 : (K28Cubic.c1 : ZMod 524369) ≠ 0 := by decide
theorem hpExp524369 : ¬ 524369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524387 : Nat.Prime 524387 := by norm_num
theorem hc1524387 : (K28Cubic.c1 : ZMod 524387) ≠ 0 := by decide
theorem hpExp524387 : ¬ 524387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524411 : Nat.Prime 524411 := by norm_num
theorem hc1524411 : (K28Cubic.c1 : ZMod 524411) ≠ 0 := by decide
theorem hpExp524411 : ¬ 524411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524453 : Nat.Prime 524453 := by norm_num
theorem hc1524453 : (K28Cubic.c1 : ZMod 524453) ≠ 0 := by decide
theorem hpExp524453 : ¬ 524453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524497 : Nat.Prime 524497 := by norm_num
theorem hc1524497 : (K28Cubic.c1 : ZMod 524497) ≠ 0 := by decide
theorem hpExp524497 : ¬ 524497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524509 : Nat.Prime 524509 := by norm_num
theorem hc1524509 : (K28Cubic.c1 : ZMod 524509) ≠ 0 := by decide
theorem hpExp524509 : ¬ 524509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524519 : Nat.Prime 524519 := by norm_num
theorem hc1524519 : (K28Cubic.c1 : ZMod 524519) ≠ 0 := by decide
theorem hpExp524519 : ¬ 524519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block43008

/-- Raw-root certificates 43008 through 43263; original columns are stored explicitly. -/
def cert43008 : Fin 256 → RootCert := ![
  { original := ⟨43025, by norm_num⟩, p := 521363, hp := Block43008.hp521363, r := 347585, t := 76690, hrt := by decide, hc1 := Block43008.hc1521363, hpExp := Block43008.hpExp521363, ht := by decide },
  { original := ⟨43026, by norm_num⟩, p := 521369, hp := Block43008.hp521369, r := 180865, t := 63083, hrt := by decide, hc1 := Block43008.hc1521369, hpExp := Block43008.hpExp521369, ht := by decide },
  { original := ⟨43027, by norm_num⟩, p := 521377, hp := Block43008.hp521377, r := 264390, t := 44875, hrt := by decide, hc1 := Block43008.hc1521377, hpExp := Block43008.hpExp521377, ht := by decide },
  { original := ⟨43028, by norm_num⟩, p := 521399, hp := Block43008.hp521399, r := 366167, t := 499398, hrt := by decide, hc1 := Block43008.hc1521399, hpExp := Block43008.hpExp521399, ht := by decide },
  { original := ⟨43029, by norm_num⟩, p := 521399, hp := Block43008.hp521399, r := 447640, t := 294964, hrt := by decide, hc1 := Block43008.hc1521399, hpExp := Block43008.hpExp521399, ht := by decide },
  { original := ⟨43030, by norm_num⟩, p := 521399, hp := Block43008.hp521399, r := 458358, t := 248436, hrt := by decide, hc1 := Block43008.hc1521399, hpExp := Block43008.hpExp521399, ht := by decide },
  { original := ⟨43031, by norm_num⟩, p := 521447, hp := Block43008.hp521447, r := 509500, t := 128557, hrt := by decide, hc1 := Block43008.hc1521447, hpExp := Block43008.hpExp521447, ht := by decide },
  { original := ⟨43032, by norm_num⟩, p := 521471, hp := Block43008.hp521471, r := 76323, t := 74755, hrt := by decide, hc1 := Block43008.hc1521471, hpExp := Block43008.hpExp521471, ht := by decide },
  { original := ⟨43033, by norm_num⟩, p := 521471, hp := Block43008.hp521471, r := 294059, t := 163584, hrt := by decide, hc1 := Block43008.hc1521471, hpExp := Block43008.hpExp521471, ht := by decide },
  { original := ⟨43034, by norm_num⟩, p := 521471, hp := Block43008.hp521471, r := 449952, t := 283132, hrt := by decide, hc1 := Block43008.hc1521471, hpExp := Block43008.hpExp521471, ht := by decide },
  { original := ⟨43035, by norm_num⟩, p := 521491, hp := Block43008.hp521491, r := 103963, t := 346904, hrt := by decide, hc1 := Block43008.hc1521491, hpExp := Block43008.hpExp521491, ht := by decide },
  { original := ⟨43036, by norm_num⟩, p := 521491, hp := Block43008.hp521491, r := 414474, t := 228095, hrt := by decide, hc1 := Block43008.hc1521491, hpExp := Block43008.hpExp521491, ht := by decide },
  { original := ⟨43037, by norm_num⟩, p := 521491, hp := Block43008.hp521491, r := 479395, t := 467983, hrt := by decide, hc1 := Block43008.hc1521491, hpExp := Block43008.hpExp521491, ht := by decide },
  { original := ⟨43038, by norm_num⟩, p := 521497, hp := Block43008.hp521497, r := 413616, t := 344616, hrt := by decide, hc1 := Block43008.hc1521497, hpExp := Block43008.hpExp521497, ht := by decide },
  { original := ⟨43039, by norm_num⟩, p := 521503, hp := Block43008.hp521503, r := 510951, t := 258310, hrt := by decide, hc1 := Block43008.hc1521503, hpExp := Block43008.hpExp521503, ht := by decide },
  { original := ⟨43040, by norm_num⟩, p := 521527, hp := Block43008.hp521527, r := 86268, t := 276519, hrt := by decide, hc1 := Block43008.hc1521527, hpExp := Block43008.hpExp521527, ht := by decide },
  { original := ⟨43041, by norm_num⟩, p := 521551, hp := Block43008.hp521551, r := 476987, t := 384712, hrt := by decide, hc1 := Block43008.hc1521551, hpExp := Block43008.hpExp521551, ht := by decide },
  { original := ⟨43042, by norm_num⟩, p := 521557, hp := Block43008.hp521557, r := 55924, t := 134732, hrt := by decide, hc1 := Block43008.hc1521557, hpExp := Block43008.hpExp521557, ht := by decide },
  { original := ⟨43043, by norm_num⟩, p := 521557, hp := Block43008.hp521557, r := 470120, t := 249017, hrt := by decide, hc1 := Block43008.hc1521557, hpExp := Block43008.hpExp521557, ht := by decide },
  { original := ⟨43044, by norm_num⟩, p := 521557, hp := Block43008.hp521557, r := 481575, t := 137808, hrt := by decide, hc1 := Block43008.hc1521557, hpExp := Block43008.hpExp521557, ht := by decide },
  { original := ⟨43045, by norm_num⟩, p := 521567, hp := Block43008.hp521567, r := 263753, t := 422631, hrt := by decide, hc1 := Block43008.hc1521567, hpExp := Block43008.hpExp521567, ht := by decide },
  { original := ⟨43046, by norm_num⟩, p := 521567, hp := Block43008.hp521567, r := 269798, t := 423640, hrt := by decide, hc1 := Block43008.hc1521567, hpExp := Block43008.hpExp521567, ht := by decide },
  { original := ⟨43047, by norm_num⟩, p := 521567, hp := Block43008.hp521567, r := 304761, t := 196863, hrt := by decide, hc1 := Block43008.hc1521567, hpExp := Block43008.hpExp521567, ht := by decide },
  { original := ⟨43048, by norm_num⟩, p := 521581, hp := Block43008.hp521581, r := 263900, t := 378721, hrt := by decide, hc1 := Block43008.hc1521581, hpExp := Block43008.hpExp521581, ht := by decide },
  { original := ⟨43049, by norm_num⟩, p := 521603, hp := Block43008.hp521603, r := 74749, t := 27085, hrt := by decide, hc1 := Block43008.hc1521603, hpExp := Block43008.hpExp521603, ht := by decide },
  { original := ⟨43050, by norm_num⟩, p := 521641, hp := Block43008.hp521641, r := 249920, t := 319266, hrt := by decide, hc1 := Block43008.hc1521641, hpExp := Block43008.hpExp521641, ht := by decide },
  { original := ⟨43051, by norm_num⟩, p := 521657, hp := Block43008.hp521657, r := 45386, t := 132534, hrt := by decide, hc1 := Block43008.hc1521657, hpExp := Block43008.hpExp521657, ht := by decide },
  { original := ⟨43052, by norm_num⟩, p := 521659, hp := Block43008.hp521659, r := 90710, t := 252606, hrt := by decide, hc1 := Block43008.hc1521659, hpExp := Block43008.hpExp521659, ht := by decide },
  { original := ⟨43053, by norm_num⟩, p := 521671, hp := Block43008.hp521671, r := 92262, t := 425254, hrt := by decide, hc1 := Block43008.hc1521671, hpExp := Block43008.hpExp521671, ht := by decide },
  { original := ⟨43054, by norm_num⟩, p := 521671, hp := Block43008.hp521671, r := 364244, t := 457153, hrt := by decide, hc1 := Block43008.hc1521671, hpExp := Block43008.hpExp521671, ht := by decide },
  { original := ⟨43055, by norm_num⟩, p := 521671, hp := Block43008.hp521671, r := 374608, t := 160935, hrt := by decide, hc1 := Block43008.hc1521671, hpExp := Block43008.hpExp521671, ht := by decide },
  { original := ⟨43056, by norm_num⟩, p := 521693, hp := Block43008.hp521693, r := 191818, t := 20164, hrt := by decide, hc1 := Block43008.hc1521693, hpExp := Block43008.hpExp521693, ht := by decide },
  { original := ⟨43057, by norm_num⟩, p := 521707, hp := Block43008.hp521707, r := 71837, t := 328203, hrt := by decide, hc1 := Block43008.hc1521707, hpExp := Block43008.hpExp521707, ht := by decide },
  { original := ⟨43058, by norm_num⟩, p := 521707, hp := Block43008.hp521707, r := 399417, t := 282829, hrt := by decide, hc1 := Block43008.hc1521707, hpExp := Block43008.hpExp521707, ht := by decide },
  { original := ⟨43059, by norm_num⟩, p := 521707, hp := Block43008.hp521707, r := 519543, t := 432382, hrt := by decide, hc1 := Block43008.hc1521707, hpExp := Block43008.hpExp521707, ht := by decide },
  { original := ⟨43060, by norm_num⟩, p := 521723, hp := Block43008.hp521723, r := 413602, t := 236920, hrt := by decide, hc1 := Block43008.hc1521723, hpExp := Block43008.hpExp521723, ht := by decide },
  { original := ⟨43061, by norm_num⟩, p := 521743, hp := Block43008.hp521743, r := 21180, t := 241987, hrt := by decide, hc1 := Block43008.hc1521743, hpExp := Block43008.hpExp521743, ht := by decide },
  { original := ⟨43062, by norm_num⟩, p := 521749, hp := Block43008.hp521749, r := 247903, t := 334503, hrt := by decide, hc1 := Block43008.hc1521749, hpExp := Block43008.hpExp521749, ht := by decide },
  { original := ⟨43063, by norm_num⟩, p := 521753, hp := Block43008.hp521753, r := 33651, t := 89770, hrt := by decide, hc1 := Block43008.hc1521753, hpExp := Block43008.hpExp521753, ht := by decide },
  { original := ⟨43064, by norm_num⟩, p := 521789, hp := Block43008.hp521789, r := 4625, t := 304161, hrt := by decide, hc1 := Block43008.hc1521789, hpExp := Block43008.hpExp521789, ht := by decide },
  { original := ⟨43065, by norm_num⟩, p := 521789, hp := Block43008.hp521789, r := 89502, t := 299149, hrt := by decide, hc1 := Block43008.hc1521789, hpExp := Block43008.hpExp521789, ht := by decide },
  { original := ⟨43066, by norm_num⟩, p := 521789, hp := Block43008.hp521789, r := 311442, t := 440268, hrt := by decide, hc1 := Block43008.hc1521789, hpExp := Block43008.hpExp521789, ht := by decide },
  { original := ⟨43067, by norm_num⟩, p := 521791, hp := Block43008.hp521791, r := 30084, t := 516727, hrt := by decide, hc1 := Block43008.hc1521791, hpExp := Block43008.hpExp521791, ht := by decide },
  { original := ⟨43068, by norm_num⟩, p := 521809, hp := Block43008.hp521809, r := 169530, t := 141127, hrt := by decide, hc1 := Block43008.hc1521809, hpExp := Block43008.hpExp521809, ht := by decide },
  { original := ⟨43069, by norm_num⟩, p := 521809, hp := Block43008.hp521809, r := 177974, t := 15049, hrt := by decide, hc1 := Block43008.hc1521809, hpExp := Block43008.hpExp521809, ht := by decide },
  { original := ⟨43070, by norm_num⟩, p := 521809, hp := Block43008.hp521809, r := 517382, t := 365633, hrt := by decide, hc1 := Block43008.hc1521809, hpExp := Block43008.hpExp521809, ht := by decide },
  { original := ⟨43071, by norm_num⟩, p := 521819, hp := Block43008.hp521819, r := 76547, t := 34398, hrt := by decide, hc1 := Block43008.hc1521819, hpExp := Block43008.hpExp521819, ht := by decide },
  { original := ⟨43072, by norm_num⟩, p := 521831, hp := Block43008.hp521831, r := 103470, t := 126555, hrt := by decide, hc1 := Block43008.hc1521831, hpExp := Block43008.hpExp521831, ht := by decide },
  { original := ⟨43073, by norm_num⟩, p := 521869, hp := Block43008.hp521869, r := 431649, t := 152132, hrt := by decide, hc1 := Block43008.hc1521869, hpExp := Block43008.hpExp521869, ht := by decide },
  { original := ⟨43074, by norm_num⟩, p := 521881, hp := Block43008.hp521881, r := 277986, t := 101985, hrt := by decide, hc1 := Block43008.hc1521881, hpExp := Block43008.hpExp521881, ht := by decide },
  { original := ⟨43075, by norm_num⟩, p := 521897, hp := Block43008.hp521897, r := 22222, t := 118933, hrt := by decide, hc1 := Block43008.hc1521897, hpExp := Block43008.hpExp521897, ht := by decide },
  { original := ⟨43076, by norm_num⟩, p := 521923, hp := Block43008.hp521923, r := 425617, t := 508822, hrt := by decide, hc1 := Block43008.hc1521923, hpExp := Block43008.hpExp521923, ht := by decide },
  { original := ⟨43077, by norm_num⟩, p := 521981, hp := Block43008.hp521981, r := 320148, t := 255204, hrt := by decide, hc1 := Block43008.hc1521981, hpExp := Block43008.hpExp521981, ht := by decide },
  { original := ⟨43078, by norm_num⟩, p := 521993, hp := Block43008.hp521993, r := 385927, t := 104340, hrt := by decide, hc1 := Block43008.hc1521993, hpExp := Block43008.hpExp521993, ht := by decide },
  { original := ⟨43079, by norm_num⟩, p := 522017, hp := Block43008.hp522017, r := 57165, t := 168169, hrt := by decide, hc1 := Block43008.hc1522017, hpExp := Block43008.hpExp522017, ht := by decide },
  { original := ⟨43080, by norm_num⟩, p := 522037, hp := Block43008.hp522037, r := 517855, t := 27130, hrt := by decide, hc1 := Block43008.hc1522037, hpExp := Block43008.hpExp522037, ht := by decide },
  { original := ⟨43081, by norm_num⟩, p := 522047, hp := Block43008.hp522047, r := 150715, t := 155900, hrt := by decide, hc1 := Block43008.hc1522047, hpExp := Block43008.hpExp522047, ht := by decide },
  { original := ⟨43082, by norm_num⟩, p := 522047, hp := Block43008.hp522047, r := 490916, t := 16192, hrt := by decide, hc1 := Block43008.hc1522047, hpExp := Block43008.hpExp522047, ht := by decide },
  { original := ⟨43083, by norm_num⟩, p := 522047, hp := Block43008.hp522047, r := 503989, t := 349955, hrt := by decide, hc1 := Block43008.hc1522047, hpExp := Block43008.hpExp522047, ht := by decide },
  { original := ⟨43084, by norm_num⟩, p := 522061, hp := Block43008.hp522061, r := 100797, t := 264680, hrt := by decide, hc1 := Block43008.hc1522061, hpExp := Block43008.hpExp522061, ht := by decide },
  { original := ⟨43085, by norm_num⟩, p := 522061, hp := Block43008.hp522061, r := 153106, t := 502316, hrt := by decide, hc1 := Block43008.hc1522061, hpExp := Block43008.hpExp522061, ht := by decide },
  { original := ⟨43086, by norm_num⟩, p := 522061, hp := Block43008.hp522061, r := 352080, t := 277126, hrt := by decide, hc1 := Block43008.hc1522061, hpExp := Block43008.hpExp522061, ht := by decide },
  { original := ⟨43087, by norm_num⟩, p := 522073, hp := Block43008.hp522073, r := 382763, t := 419655, hrt := by decide, hc1 := Block43008.hc1522073, hpExp := Block43008.hpExp522073, ht := by decide },
  { original := ⟨43088, by norm_num⟩, p := 522079, hp := Block43008.hp522079, r := 120899, t := 352460, hrt := by decide, hc1 := Block43008.hc1522079, hpExp := Block43008.hpExp522079, ht := by decide },
  { original := ⟨43089, by norm_num⟩, p := 522113, hp := Block43008.hp522113, r := 382210, t := 337425, hrt := by decide, hc1 := Block43008.hc1522113, hpExp := Block43008.hpExp522113, ht := by decide },
  { original := ⟨43090, by norm_num⟩, p := 522157, hp := Block43008.hp522157, r := 53631, t := 490314, hrt := by decide, hc1 := Block43008.hc1522157, hpExp := Block43008.hpExp522157, ht := by decide },
  { original := ⟨43091, by norm_num⟩, p := 522167, hp := Block43008.hp522167, r := 141995, t := 282515, hrt := by decide, hc1 := Block43008.hc1522167, hpExp := Block43008.hpExp522167, ht := by decide },
  { original := ⟨43092, by norm_num⟩, p := 522167, hp := Block43008.hp522167, r := 180312, t := 273121, hrt := by decide, hc1 := Block43008.hc1522167, hpExp := Block43008.hpExp522167, ht := by decide },
  { original := ⟨43093, by norm_num⟩, p := 522167, hp := Block43008.hp522167, r := 289359, t := 488698, hrt := by decide, hc1 := Block43008.hc1522167, hpExp := Block43008.hpExp522167, ht := by decide },
  { original := ⟨43094, by norm_num⟩, p := 522191, hp := Block43008.hp522191, r := 121387, t := 200073, hrt := by decide, hc1 := Block43008.hc1522191, hpExp := Block43008.hpExp522191, ht := by decide },
  { original := ⟨43095, by norm_num⟩, p := 522199, hp := Block43008.hp522199, r := 94943, t := 132817, hrt := by decide, hc1 := Block43008.hc1522199, hpExp := Block43008.hpExp522199, ht := by decide },
  { original := ⟨43096, by norm_num⟩, p := 522199, hp := Block43008.hp522199, r := 318886, t := 495389, hrt := by decide, hc1 := Block43008.hc1522199, hpExp := Block43008.hpExp522199, ht := by decide },
  { original := ⟨43097, by norm_num⟩, p := 522199, hp := Block43008.hp522199, r := 332617, t := 416192, hrt := by decide, hc1 := Block43008.hc1522199, hpExp := Block43008.hpExp522199, ht := by decide },
  { original := ⟨43098, by norm_num⟩, p := 522211, hp := Block43008.hp522211, r := 243341, t := 128444, hrt := by decide, hc1 := Block43008.hc1522211, hpExp := Block43008.hpExp522211, ht := by decide },
  { original := ⟨43099, by norm_num⟩, p := 522229, hp := Block43008.hp522229, r := 374062, t := 43383, hrt := by decide, hc1 := Block43008.hc1522229, hpExp := Block43008.hpExp522229, ht := by decide },
  { original := ⟨43100, by norm_num⟩, p := 522233, hp := Block43008.hp522233, r := 102999, t := 212279, hrt := by decide, hc1 := Block43008.hc1522233, hpExp := Block43008.hpExp522233, ht := by decide },
  { original := ⟨43101, by norm_num⟩, p := 522233, hp := Block43008.hp522233, r := 250331, t := 406269, hrt := by decide, hc1 := Block43008.hc1522233, hpExp := Block43008.hpExp522233, ht := by decide },
  { original := ⟨43102, by norm_num⟩, p := 522233, hp := Block43008.hp522233, r := 303869, t := 425918, hrt := by decide, hc1 := Block43008.hc1522233, hpExp := Block43008.hpExp522233, ht := by decide },
  { original := ⟨43103, by norm_num⟩, p := 522239, hp := Block43008.hp522239, r := 330686, t := 246684, hrt := by decide, hc1 := Block43008.hc1522239, hpExp := Block43008.hpExp522239, ht := by decide },
  { original := ⟨43104, by norm_num⟩, p := 522251, hp := Block43008.hp522251, r := 410332, t := 91970, hrt := by decide, hc1 := Block43008.hc1522251, hpExp := Block43008.hpExp522251, ht := by decide },
  { original := ⟨43105, by norm_num⟩, p := 522281, hp := Block43008.hp522281, r := 351437, t := 477991, hrt := by decide, hc1 := Block43008.hc1522281, hpExp := Block43008.hpExp522281, ht := by decide },
  { original := ⟨43106, by norm_num⟩, p := 522289, hp := Block43008.hp522289, r := 27174, t := 137882, hrt := by decide, hc1 := Block43008.hc1522289, hpExp := Block43008.hpExp522289, ht := by decide },
  { original := ⟨43107, by norm_num⟩, p := 522289, hp := Block43008.hp522289, r := 232893, t := 482080, hrt := by decide, hc1 := Block43008.hc1522289, hpExp := Block43008.hpExp522289, ht := by decide },
  { original := ⟨43108, by norm_num⟩, p := 522289, hp := Block43008.hp522289, r := 449309, t := 424616, hrt := by decide, hc1 := Block43008.hc1522289, hpExp := Block43008.hpExp522289, ht := by decide },
  { original := ⟨43109, by norm_num⟩, p := 522317, hp := Block43008.hp522317, r := 482680, t := 272637, hrt := by decide, hc1 := Block43008.hc1522317, hpExp := Block43008.hpExp522317, ht := by decide },
  { original := ⟨43110, by norm_num⟩, p := 522337, hp := Block43008.hp522337, r := 149138, t := 456521, hrt := by decide, hc1 := Block43008.hc1522337, hpExp := Block43008.hpExp522337, ht := by decide },
  { original := ⟨43111, by norm_num⟩, p := 522371, hp := Block43008.hp522371, r := 115396, t := 410841, hrt := by decide, hc1 := Block43008.hc1522371, hpExp := Block43008.hpExp522371, ht := by decide },
  { original := ⟨43112, by norm_num⟩, p := 522371, hp := Block43008.hp522371, r := 171902, t := 34964, hrt := by decide, hc1 := Block43008.hc1522371, hpExp := Block43008.hpExp522371, ht := by decide },
  { original := ⟨43113, by norm_num⟩, p := 522371, hp := Block43008.hp522371, r := 330389, t := 76566, hrt := by decide, hc1 := Block43008.hc1522371, hpExp := Block43008.hpExp522371, ht := by decide },
  { original := ⟨43114, by norm_num⟩, p := 522373, hp := Block43008.hp522373, r := 112866, t := 74211, hrt := by decide, hc1 := Block43008.hc1522373, hpExp := Block43008.hpExp522373, ht := by decide },
  { original := ⟨43115, by norm_num⟩, p := 522383, hp := Block43008.hp522383, r := 264554, t := 132102, hrt := by decide, hc1 := Block43008.hc1522383, hpExp := Block43008.hpExp522383, ht := by decide },
  { original := ⟨43116, by norm_num⟩, p := 522409, hp := Block43008.hp522409, r := 195933, t := 221299, hrt := by decide, hc1 := Block43008.hc1522409, hpExp := Block43008.hpExp522409, ht := by decide },
  { original := ⟨43117, by norm_num⟩, p := 522409, hp := Block43008.hp522409, r := 270797, t := 94789, hrt := by decide, hc1 := Block43008.hc1522409, hpExp := Block43008.hpExp522409, ht := by decide },
  { original := ⟨43118, by norm_num⟩, p := 522409, hp := Block43008.hp522409, r := 319643, t := 206321, hrt := by decide, hc1 := Block43008.hc1522409, hpExp := Block43008.hpExp522409, ht := by decide },
  { original := ⟨43119, by norm_num⟩, p := 522413, hp := Block43008.hp522413, r := 185460, t := 32461, hrt := by decide, hc1 := Block43008.hc1522413, hpExp := Block43008.hpExp522413, ht := by decide },
  { original := ⟨43120, by norm_num⟩, p := 522413, hp := Block43008.hp522413, r := 202922, t := 163592, hrt := by decide, hc1 := Block43008.hc1522413, hpExp := Block43008.hpExp522413, ht := by decide },
  { original := ⟨43121, by norm_num⟩, p := 522413, hp := Block43008.hp522413, r := 385188, t := 326360, hrt := by decide, hc1 := Block43008.hc1522413, hpExp := Block43008.hpExp522413, ht := by decide },
  { original := ⟨43122, by norm_num⟩, p := 522439, hp := Block43008.hp522439, r := 316251, t := 143938, hrt := by decide, hc1 := Block43008.hc1522439, hpExp := Block43008.hpExp522439, ht := by decide },
  { original := ⟨43123, by norm_num⟩, p := 522541, hp := Block43008.hp522541, r := 114727, t := 190688, hrt := by decide, hc1 := Block43008.hc1522541, hpExp := Block43008.hpExp522541, ht := by decide },
  { original := ⟨43124, by norm_num⟩, p := 522541, hp := Block43008.hp522541, r := 312438, t := 300251, hrt := by decide, hc1 := Block43008.hc1522541, hpExp := Block43008.hpExp522541, ht := by decide },
  { original := ⟨43125, by norm_num⟩, p := 522541, hp := Block43008.hp522541, r := 404208, t := 31602, hrt := by decide, hc1 := Block43008.hc1522541, hpExp := Block43008.hpExp522541, ht := by decide },
  { original := ⟨43126, by norm_num⟩, p := 522553, hp := Block43008.hp522553, r := 123384, t := 253506, hrt := by decide, hc1 := Block43008.hc1522553, hpExp := Block43008.hpExp522553, ht := by decide },
  { original := ⟨43127, by norm_num⟩, p := 522623, hp := Block43008.hp522623, r := 126738, t := 129135, hrt := by decide, hc1 := Block43008.hc1522623, hpExp := Block43008.hpExp522623, ht := by decide },
  { original := ⟨43128, by norm_num⟩, p := 522623, hp := Block43008.hp522623, r := 207534, t := 80287, hrt := by decide, hc1 := Block43008.hc1522623, hpExp := Block43008.hpExp522623, ht := by decide },
  { original := ⟨43129, by norm_num⟩, p := 522623, hp := Block43008.hp522623, r := 457806, t := 313201, hrt := by decide, hc1 := Block43008.hc1522623, hpExp := Block43008.hpExp522623, ht := by decide },
  { original := ⟨43130, by norm_num⟩, p := 522637, hp := Block43008.hp522637, r := 51219, t := 108802, hrt := by decide, hc1 := Block43008.hc1522637, hpExp := Block43008.hpExp522637, ht := by decide },
  { original := ⟨43131, by norm_num⟩, p := 522659, hp := Block43008.hp522659, r := 302938, t := 490887, hrt := by decide, hc1 := Block43008.hc1522659, hpExp := Block43008.hpExp522659, ht := by decide },
  { original := ⟨43132, by norm_num⟩, p := 522659, hp := Block43008.hp522659, r := 344393, t := 61940, hrt := by decide, hc1 := Block43008.hc1522659, hpExp := Block43008.hpExp522659, ht := by decide },
  { original := ⟨43133, by norm_num⟩, p := 522659, hp := Block43008.hp522659, r := 412137, t := 492491, hrt := by decide, hc1 := Block43008.hc1522659, hpExp := Block43008.hpExp522659, ht := by decide },
  { original := ⟨43134, by norm_num⟩, p := 522661, hp := Block43008.hp522661, r := 363339, t := 101948, hrt := by decide, hc1 := Block43008.hc1522661, hpExp := Block43008.hpExp522661, ht := by decide },
  { original := ⟨43135, by norm_num⟩, p := 522703, hp := Block43008.hp522703, r := 60703, t := 89334, hrt := by decide, hc1 := Block43008.hc1522703, hpExp := Block43008.hpExp522703, ht := by decide },
  { original := ⟨43136, by norm_num⟩, p := 522707, hp := Block43008.hp522707, r := 34985, t := 300734, hrt := by decide, hc1 := Block43008.hc1522707, hpExp := Block43008.hpExp522707, ht := by decide },
  { original := ⟨43137, by norm_num⟩, p := 522707, hp := Block43008.hp522707, r := 290513, t := 124338, hrt := by decide, hc1 := Block43008.hc1522707, hpExp := Block43008.hpExp522707, ht := by decide },
  { original := ⟨43138, by norm_num⟩, p := 522707, hp := Block43008.hp522707, r := 307990, t := 97635, hrt := by decide, hc1 := Block43008.hc1522707, hpExp := Block43008.hpExp522707, ht := by decide },
  { original := ⟨43139, by norm_num⟩, p := 522737, hp := Block43008.hp522737, r := 428430, t := 386291, hrt := by decide, hc1 := Block43008.hc1522737, hpExp := Block43008.hpExp522737, ht := by decide },
  { original := ⟨43140, by norm_num⟩, p := 522749, hp := Block43008.hp522749, r := 402578, t := 516842, hrt := by decide, hc1 := Block43008.hc1522749, hpExp := Block43008.hpExp522749, ht := by decide },
  { original := ⟨43141, by norm_num⟩, p := 522757, hp := Block43008.hp522757, r := 499981, t := 122117, hrt := by decide, hc1 := Block43008.hc1522757, hpExp := Block43008.hpExp522757, ht := by decide },
  { original := ⟨43142, by norm_num⟩, p := 522761, hp := Block43008.hp522761, r := 377016, t := 46908, hrt := by decide, hc1 := Block43008.hc1522761, hpExp := Block43008.hpExp522761, ht := by decide },
  { original := ⟨43143, by norm_num⟩, p := 522787, hp := Block43008.hp522787, r := 14265, t := 246747, hrt := by decide, hc1 := Block43008.hc1522787, hpExp := Block43008.hpExp522787, ht := by decide },
  { original := ⟨43144, by norm_num⟩, p := 522787, hp := Block43008.hp522787, r := 430167, t := 398228, hrt := by decide, hc1 := Block43008.hc1522787, hpExp := Block43008.hpExp522787, ht := by decide },
  { original := ⟨43145, by norm_num⟩, p := 522787, hp := Block43008.hp522787, r := 477159, t := 400599, hrt := by decide, hc1 := Block43008.hc1522787, hpExp := Block43008.hpExp522787, ht := by decide },
  { original := ⟨43146, by norm_num⟩, p := 522827, hp := Block43008.hp522827, r := 36580, t := 107188, hrt := by decide, hc1 := Block43008.hc1522827, hpExp := Block43008.hpExp522827, ht := by decide },
  { original := ⟨43147, by norm_num⟩, p := 522827, hp := Block43008.hp522827, r := 65985, t := 417169, hrt := by decide, hc1 := Block43008.hc1522827, hpExp := Block43008.hpExp522827, ht := by decide },
  { original := ⟨43148, by norm_num⟩, p := 522827, hp := Block43008.hp522827, r := 88445, t := 521297, hrt := by decide, hc1 := Block43008.hc1522827, hpExp := Block43008.hpExp522827, ht := by decide },
  { original := ⟨43149, by norm_num⟩, p := 522839, hp := Block43008.hp522839, r := 359524, t := 333841, hrt := by decide, hc1 := Block43008.hc1522839, hpExp := Block43008.hpExp522839, ht := by decide },
  { original := ⟨43150, by norm_num⟩, p := 522853, hp := Block43008.hp522853, r := 363229, t := 345472, hrt := by decide, hc1 := Block43008.hc1522853, hpExp := Block43008.hpExp522853, ht := by decide },
  { original := ⟨43151, by norm_num⟩, p := 522857, hp := Block43008.hp522857, r := 121208, t := 310262, hrt := by decide, hc1 := Block43008.hc1522857, hpExp := Block43008.hpExp522857, ht := by decide },
  { original := ⟨43152, by norm_num⟩, p := 522857, hp := Block43008.hp522857, r := 263704, t := 24426, hrt := by decide, hc1 := Block43008.hc1522857, hpExp := Block43008.hpExp522857, ht := by decide },
  { original := ⟨43153, by norm_num⟩, p := 522857, hp := Block43008.hp522857, r := 330724, t := 188169, hrt := by decide, hc1 := Block43008.hc1522857, hpExp := Block43008.hpExp522857, ht := by decide },
  { original := ⟨43154, by norm_num⟩, p := 522871, hp := Block43008.hp522871, r := 272817, t := 243144, hrt := by decide, hc1 := Block43008.hc1522871, hpExp := Block43008.hpExp522871, ht := by decide },
  { original := ⟨43155, by norm_num⟩, p := 522871, hp := Block43008.hp522871, r := 313219, t := 329553, hrt := by decide, hc1 := Block43008.hc1522871, hpExp := Block43008.hpExp522871, ht := by decide },
  { original := ⟨43156, by norm_num⟩, p := 522871, hp := Block43008.hp522871, r := 412376, t := 473045, hrt := by decide, hc1 := Block43008.hc1522871, hpExp := Block43008.hpExp522871, ht := by decide },
  { original := ⟨43157, by norm_num⟩, p := 522881, hp := Block43008.hp522881, r := 212443, t := 461418, hrt := by decide, hc1 := Block43008.hc1522881, hpExp := Block43008.hpExp522881, ht := by decide },
  { original := ⟨43158, by norm_num⟩, p := 522887, hp := Block43008.hp522887, r := 139002, t := 185935, hrt := by decide, hc1 := Block43008.hc1522887, hpExp := Block43008.hpExp522887, ht := by decide },
  { original := ⟨43159, by norm_num⟩, p := 522919, hp := Block43008.hp522919, r := 37028, t := 271108, hrt := by decide, hc1 := Block43008.hc1522919, hpExp := Block43008.hpExp522919, ht := by decide },
  { original := ⟨43160, by norm_num⟩, p := 522919, hp := Block43008.hp522919, r := 300015, t := 297139, hrt := by decide, hc1 := Block43008.hc1522919, hpExp := Block43008.hpExp522919, ht := by decide },
  { original := ⟨43161, by norm_num⟩, p := 522919, hp := Block43008.hp522919, r := 499635, t := 477591, hrt := by decide, hc1 := Block43008.hc1522919, hpExp := Block43008.hpExp522919, ht := by decide },
  { original := ⟨43162, by norm_num⟩, p := 522947, hp := Block43008.hp522947, r := 55005, t := 272618, hrt := by decide, hc1 := Block43008.hc1522947, hpExp := Block43008.hpExp522947, ht := by decide },
  { original := ⟨43163, by norm_num⟩, p := 522961, hp := Block43008.hp522961, r := 198901, t := 328269, hrt := by decide, hc1 := Block43008.hc1522961, hpExp := Block43008.hpExp522961, ht := by decide },
  { original := ⟨43164, by norm_num⟩, p := 522989, hp := Block43008.hp522989, r := 42740, t := 148918, hrt := by decide, hc1 := Block43008.hc1522989, hpExp := Block43008.hpExp522989, ht := by decide },
  { original := ⟨43165, by norm_num⟩, p := 523007, hp := Block43008.hp523007, r := 133084, t := 72429, hrt := by decide, hc1 := Block43008.hc1523007, hpExp := Block43008.hpExp523007, ht := by decide },
  { original := ⟨43166, by norm_num⟩, p := 523007, hp := Block43008.hp523007, r := 277988, t := 103309, hrt := by decide, hc1 := Block43008.hc1523007, hpExp := Block43008.hpExp523007, ht := by decide },
  { original := ⟨43167, by norm_num⟩, p := 523007, hp := Block43008.hp523007, r := 311716, t := 347269, hrt := by decide, hc1 := Block43008.hc1523007, hpExp := Block43008.hpExp523007, ht := by decide },
  { original := ⟨43168, by norm_num⟩, p := 523021, hp := Block43008.hp523021, r := 491889, t := 53398, hrt := by decide, hc1 := Block43008.hc1523021, hpExp := Block43008.hpExp523021, ht := by decide },
  { original := ⟨43169, by norm_num⟩, p := 523031, hp := Block43008.hp523031, r := 245516, t := 55700, hrt := by decide, hc1 := Block43008.hc1523031, hpExp := Block43008.hpExp523031, ht := by decide },
  { original := ⟨43170, by norm_num⟩, p := 523097, hp := Block43008.hp523097, r := 36923, t := 425678, hrt := by decide, hc1 := Block43008.hc1523097, hpExp := Block43008.hpExp523097, ht := by decide },
  { original := ⟨43171, by norm_num⟩, p := 523097, hp := Block43008.hp523097, r := 57293, t := 451349, hrt := by decide, hc1 := Block43008.hc1523097, hpExp := Block43008.hpExp523097, ht := by decide },
  { original := ⟨43172, by norm_num⟩, p := 523097, hp := Block43008.hp523097, r := 380808, t := 169167, hrt := by decide, hc1 := Block43008.hc1523097, hpExp := Block43008.hpExp523097, ht := by decide },
  { original := ⟨43173, by norm_num⟩, p := 523109, hp := Block43008.hp523109, r := 236667, t := 375219, hrt := by decide, hc1 := Block43008.hc1523109, hpExp := Block43008.hpExp523109, ht := by decide },
  { original := ⟨43174, by norm_num⟩, p := 523129, hp := Block43008.hp523129, r := 268672, t := 498677, hrt := by decide, hc1 := Block43008.hc1523129, hpExp := Block43008.hpExp523129, ht := by decide },
  { original := ⟨43175, by norm_num⟩, p := 523177, hp := Block43008.hp523177, r := 126632, t := 234214, hrt := by decide, hc1 := Block43008.hc1523177, hpExp := Block43008.hpExp523177, ht := by decide },
  { original := ⟨43176, by norm_num⟩, p := 523207, hp := Block43008.hp523207, r := 380837, t := 145557, hrt := by decide, hc1 := Block43008.hc1523207, hpExp := Block43008.hpExp523207, ht := by decide },
  { original := ⟨43177, by norm_num⟩, p := 523213, hp := Block43008.hp523213, r := 430315, t := 268096, hrt := by decide, hc1 := Block43008.hc1523213, hpExp := Block43008.hpExp523213, ht := by decide },
  { original := ⟨43178, by norm_num⟩, p := 523261, hp := Block43008.hp523261, r := 441462, t := 140139, hrt := by decide, hc1 := Block43008.hc1523261, hpExp := Block43008.hpExp523261, ht := by decide },
  { original := ⟨43179, by norm_num⟩, p := 523297, hp := Block43008.hp523297, r := 169674, t := 238819, hrt := by decide, hc1 := Block43008.hc1523297, hpExp := Block43008.hpExp523297, ht := by decide },
  { original := ⟨43180, by norm_num⟩, p := 523297, hp := Block43008.hp523297, r := 219487, t := 80583, hrt := by decide, hc1 := Block43008.hc1523297, hpExp := Block43008.hpExp523297, ht := by decide },
  { original := ⟨43181, by norm_num⟩, p := 523297, hp := Block43008.hp523297, r := 475804, t := 203895, hrt := by decide, hc1 := Block43008.hc1523297, hpExp := Block43008.hpExp523297, ht := by decide },
  { original := ⟨43182, by norm_num⟩, p := 523349, hp := Block43008.hp523349, r := 25404, t := 13361, hrt := by decide, hc1 := Block43008.hc1523349, hpExp := Block43008.hpExp523349, ht := by decide },
  { original := ⟨43183, by norm_num⟩, p := 523349, hp := Block43008.hp523349, r := 173991, t := 460569, hrt := by decide, hc1 := Block43008.hc1523349, hpExp := Block43008.hpExp523349, ht := by decide },
  { original := ⟨43184, by norm_num⟩, p := 523349, hp := Block43008.hp523349, r := 276054, t := 49419, hrt := by decide, hc1 := Block43008.hc1523349, hpExp := Block43008.hpExp523349, ht := by decide },
  { original := ⟨43185, by norm_num⟩, p := 523351, hp := Block43008.hp523351, r := 236204, t := 467529, hrt := by decide, hc1 := Block43008.hc1523351, hpExp := Block43008.hpExp523351, ht := by decide },
  { original := ⟨43186, by norm_num⟩, p := 523357, hp := Block43008.hp523357, r := 237153, t := 371357, hrt := by decide, hc1 := Block43008.hc1523357, hpExp := Block43008.hpExp523357, ht := by decide },
  { original := ⟨43187, by norm_num⟩, p := 523387, hp := Block43008.hp523387, r := 169040, t := 219317, hrt := by decide, hc1 := Block43008.hc1523387, hpExp := Block43008.hpExp523387, ht := by decide },
  { original := ⟨43188, by norm_num⟩, p := 523403, hp := Block43008.hp523403, r := 306790, t := 31275, hrt := by decide, hc1 := Block43008.hc1523403, hpExp := Block43008.hpExp523403, ht := by decide },
  { original := ⟨43189, by norm_num⟩, p := 523417, hp := Block43008.hp523417, r := 303825, t := 168065, hrt := by decide, hc1 := Block43008.hc1523417, hpExp := Block43008.hpExp523417, ht := by decide },
  { original := ⟨43190, by norm_num⟩, p := 523433, hp := Block43008.hp523433, r := 414908, t := 186288, hrt := by decide, hc1 := Block43008.hc1523433, hpExp := Block43008.hpExp523433, ht := by decide },
  { original := ⟨43191, by norm_num⟩, p := 523463, hp := Block43008.hp523463, r := 72563, t := 20237, hrt := by decide, hc1 := Block43008.hc1523463, hpExp := Block43008.hpExp523463, ht := by decide },
  { original := ⟨43192, by norm_num⟩, p := 523487, hp := Block43008.hp523487, r := 120648, t := 39809, hrt := by decide, hc1 := Block43008.hc1523487, hpExp := Block43008.hpExp523487, ht := by decide },
  { original := ⟨43193, by norm_num⟩, p := 523489, hp := Block43008.hp523489, r := 100777, t := 251195, hrt := by decide, hc1 := Block43008.hc1523489, hpExp := Block43008.hpExp523489, ht := by decide },
  { original := ⟨43194, by norm_num⟩, p := 523511, hp := Block43008.hp523511, r := 446878, t := 506707, hrt := by decide, hc1 := Block43008.hc1523511, hpExp := Block43008.hpExp523511, ht := by decide },
  { original := ⟨43195, by norm_num⟩, p := 523519, hp := Block43008.hp523519, r := 150381, t := 128304, hrt := by decide, hc1 := Block43008.hc1523519, hpExp := Block43008.hpExp523519, ht := by decide },
  { original := ⟨43196, by norm_num⟩, p := 523543, hp := Block43008.hp523543, r := 132349, t := 54675, hrt := by decide, hc1 := Block43008.hc1523543, hpExp := Block43008.hpExp523543, ht := by decide },
  { original := ⟨43197, by norm_num⟩, p := 523543, hp := Block43008.hp523543, r := 370720, t := 271263, hrt := by decide, hc1 := Block43008.hc1523543, hpExp := Block43008.hpExp523543, ht := by decide },
  { original := ⟨43198, by norm_num⟩, p := 523543, hp := Block43008.hp523543, r := 377791, t := 197605, hrt := by decide, hc1 := Block43008.hc1523543, hpExp := Block43008.hpExp523543, ht := by decide },
  { original := ⟨43199, by norm_num⟩, p := 523553, hp := Block43008.hp523553, r := 347217, t := 229475, hrt := by decide, hc1 := Block43008.hc1523553, hpExp := Block43008.hpExp523553, ht := by decide },
  { original := ⟨43200, by norm_num⟩, p := 523571, hp := Block43008.hp523571, r := 55738, t := 349783, hrt := by decide, hc1 := Block43008.hc1523571, hpExp := Block43008.hpExp523571, ht := by decide },
  { original := ⟨43201, by norm_num⟩, p := 523573, hp := Block43008.hp523573, r := 243047, t := 61810, hrt := by decide, hc1 := Block43008.hc1523573, hpExp := Block43008.hpExp523573, ht := by decide },
  { original := ⟨43202, by norm_num⟩, p := 523597, hp := Block43008.hp523597, r := 110072, t := 211167, hrt := by decide, hc1 := Block43008.hc1523597, hpExp := Block43008.hpExp523597, ht := by decide },
  { original := ⟨43203, by norm_num⟩, p := 523603, hp := Block43008.hp523603, r := 96067, t := 64277, hrt := by decide, hc1 := Block43008.hc1523603, hpExp := Block43008.hpExp523603, ht := by decide },
  { original := ⟨43204, by norm_num⟩, p := 523603, hp := Block43008.hp523603, r := 384540, t := 14054, hrt := by decide, hc1 := Block43008.hc1523603, hpExp := Block43008.hpExp523603, ht := by decide },
  { original := ⟨43205, by norm_num⟩, p := 523603, hp := Block43008.hp523603, r := 409003, t := 445272, hrt := by decide, hc1 := Block43008.hc1523603, hpExp := Block43008.hpExp523603, ht := by decide },
  { original := ⟨43206, by norm_num⟩, p := 523631, hp := Block43008.hp523631, r := 84042, t := 262977, hrt := by decide, hc1 := Block43008.hc1523631, hpExp := Block43008.hpExp523631, ht := by decide },
  { original := ⟨43207, by norm_num⟩, p := 523631, hp := Block43008.hp523631, r := 341736, t := 324133, hrt := by decide, hc1 := Block43008.hc1523631, hpExp := Block43008.hpExp523631, ht := by decide },
  { original := ⟨43208, by norm_num⟩, p := 523631, hp := Block43008.hp523631, r := 376883, t := 460152, hrt := by decide, hc1 := Block43008.hc1523631, hpExp := Block43008.hpExp523631, ht := by decide },
  { original := ⟨43209, by norm_num⟩, p := 523637, hp := Block43008.hp523637, r := 68096, t := 474467, hrt := by decide, hc1 := Block43008.hc1523637, hpExp := Block43008.hpExp523637, ht := by decide },
  { original := ⟨43210, by norm_num⟩, p := 523657, hp := Block43008.hp523657, r := 101600, t := 325237, hrt := by decide, hc1 := Block43008.hc1523657, hpExp := Block43008.hpExp523657, ht := by decide },
  { original := ⟨43211, by norm_num⟩, p := 523667, hp := Block43008.hp523667, r := 255605, t := 107537, hrt := by decide, hc1 := Block43008.hc1523667, hpExp := Block43008.hpExp523667, ht := by decide },
  { original := ⟨43212, by norm_num⟩, p := 523667, hp := Block43008.hp523667, r := 279097, t := 515693, hrt := by decide, hc1 := Block43008.hc1523667, hpExp := Block43008.hpExp523667, ht := by decide },
  { original := ⟨43213, by norm_num⟩, p := 523667, hp := Block43008.hp523667, r := 409583, t := 424104, hrt := by decide, hc1 := Block43008.hc1523667, hpExp := Block43008.hpExp523667, ht := by decide },
  { original := ⟨43214, by norm_num⟩, p := 523669, hp := Block43008.hp523669, r := 442386, t := 27364, hrt := by decide, hc1 := Block43008.hc1523669, hpExp := Block43008.hpExp523669, ht := by decide },
  { original := ⟨43215, by norm_num⟩, p := 523673, hp := Block43008.hp523673, r := 54492, t := 360846, hrt := by decide, hc1 := Block43008.hc1523673, hpExp := Block43008.hpExp523673, ht := by decide },
  { original := ⟨43216, by norm_num⟩, p := 523673, hp := Block43008.hp523673, r := 141368, t := 36095, hrt := by decide, hc1 := Block43008.hc1523673, hpExp := Block43008.hpExp523673, ht := by decide },
  { original := ⟨43217, by norm_num⟩, p := 523673, hp := Block43008.hp523673, r := 520278, t := 126732, hrt := by decide, hc1 := Block43008.hc1523673, hpExp := Block43008.hpExp523673, ht := by decide },
  { original := ⟨43218, by norm_num⟩, p := 523681, hp := Block43008.hp523681, r := 382502, t := 285089, hrt := by decide, hc1 := Block43008.hc1523681, hpExp := Block43008.hpExp523681, ht := by decide },
  { original := ⟨43219, by norm_num⟩, p := 523717, hp := Block43008.hp523717, r := 122978, t := 370339, hrt := by decide, hc1 := Block43008.hc1523717, hpExp := Block43008.hpExp523717, ht := by decide },
  { original := ⟨43220, by norm_num⟩, p := 523729, hp := Block43008.hp523729, r := 220347, t := 386755, hrt := by decide, hc1 := Block43008.hc1523729, hpExp := Block43008.hpExp523729, ht := by decide },
  { original := ⟨43221, by norm_num⟩, p := 523759, hp := Block43008.hp523759, r := 272173, t := 375251, hrt := by decide, hc1 := Block43008.hc1523759, hpExp := Block43008.hpExp523759, ht := by decide },
  { original := ⟨43222, by norm_num⟩, p := 523771, hp := Block43008.hp523771, r := 25375, t := 492008, hrt := by decide, hc1 := Block43008.hc1523771, hpExp := Block43008.hpExp523771, ht := by decide },
  { original := ⟨43223, by norm_num⟩, p := 523777, hp := Block43008.hp523777, r := 224125, t := 504472, hrt := by decide, hc1 := Block43008.hc1523777, hpExp := Block43008.hpExp523777, ht := by decide },
  { original := ⟨43224, by norm_num⟩, p := 523793, hp := Block43008.hp523793, r := 47259, t := 31855, hrt := by decide, hc1 := Block43008.hc1523793, hpExp := Block43008.hpExp523793, ht := by decide },
  { original := ⟨43225, by norm_num⟩, p := 523793, hp := Block43008.hp523793, r := 144576, t := 219827, hrt := by decide, hc1 := Block43008.hc1523793, hpExp := Block43008.hpExp523793, ht := by decide },
  { original := ⟨43226, by norm_num⟩, p := 523793, hp := Block43008.hp523793, r := 517065, t := 272111, hrt := by decide, hc1 := Block43008.hc1523793, hpExp := Block43008.hpExp523793, ht := by decide },
  { original := ⟨43227, by norm_num⟩, p := 523847, hp := Block43008.hp523847, r := 471602, t := 49258, hrt := by decide, hc1 := Block43008.hc1523847, hpExp := Block43008.hpExp523847, ht := by decide },
  { original := ⟨43228, by norm_num⟩, p := 523867, hp := Block43008.hp523867, r := 161819, t := 363791, hrt := by decide, hc1 := Block43008.hc1523867, hpExp := Block43008.hpExp523867, ht := by decide },
  { original := ⟨43229, by norm_num⟩, p := 523877, hp := Block43008.hp523877, r := 180534, t := 15786, hrt := by decide, hc1 := Block43008.hc1523877, hpExp := Block43008.hpExp523877, ht := by decide },
  { original := ⟨43230, by norm_num⟩, p := 523903, hp := Block43008.hp523903, r := 72395, t := 306059, hrt := by decide, hc1 := Block43008.hc1523903, hpExp := Block43008.hpExp523903, ht := by decide },
  { original := ⟨43231, by norm_num⟩, p := 523907, hp := Block43008.hp523907, r := 487356, t := 170238, hrt := by decide, hc1 := Block43008.hc1523907, hpExp := Block43008.hpExp523907, ht := by decide },
  { original := ⟨43232, by norm_num⟩, p := 523949, hp := Block43008.hp523949, r := 286954, t := 199396, hrt := by decide, hc1 := Block43008.hc1523949, hpExp := Block43008.hpExp523949, ht := by decide },
  { original := ⟨43233, by norm_num⟩, p := 523969, hp := Block43008.hp523969, r := 62728, t := 85652, hrt := by decide, hc1 := Block43008.hc1523969, hpExp := Block43008.hpExp523969, ht := by decide },
  { original := ⟨43234, by norm_num⟩, p := 523987, hp := Block43008.hp523987, r := 380671, t := 167330, hrt := by decide, hc1 := Block43008.hc1523987, hpExp := Block43008.hpExp523987, ht := by decide },
  { original := ⟨43235, by norm_num⟩, p := 523997, hp := Block43008.hp523997, r := 277707, t := 456259, hrt := by decide, hc1 := Block43008.hc1523997, hpExp := Block43008.hpExp523997, ht := by decide },
  { original := ⟨43236, by norm_num⟩, p := 523997, hp := Block43008.hp523997, r := 323210, t := 475895, hrt := by decide, hc1 := Block43008.hc1523997, hpExp := Block43008.hpExp523997, ht := by decide },
  { original := ⟨43237, by norm_num⟩, p := 523997, hp := Block43008.hp523997, r := 403225, t := 115840, hrt := by decide, hc1 := Block43008.hc1523997, hpExp := Block43008.hpExp523997, ht := by decide },
  { original := ⟨43238, by norm_num⟩, p := 524047, hp := Block43008.hp524047, r := 434593, t := 520651, hrt := by decide, hc1 := Block43008.hc1524047, hpExp := Block43008.hpExp524047, ht := by decide },
  { original := ⟨43239, by norm_num⟩, p := 524053, hp := Block43008.hp524053, r := 202627, t := 32238, hrt := by decide, hc1 := Block43008.hc1524053, hpExp := Block43008.hpExp524053, ht := by decide },
  { original := ⟨43240, by norm_num⟩, p := 524057, hp := Block43008.hp524057, r := 301197, t := 280158, hrt := by decide, hc1 := Block43008.hc1524057, hpExp := Block43008.hpExp524057, ht := by decide },
  { original := ⟨43241, by norm_num⟩, p := 524063, hp := Block43008.hp524063, r := 384112, t := 513290, hrt := by decide, hc1 := Block43008.hc1524063, hpExp := Block43008.hpExp524063, ht := by decide },
  { original := ⟨43242, by norm_num⟩, p := 524071, hp := Block43008.hp524071, r := 96309, t := 407442, hrt := by decide, hc1 := Block43008.hc1524071, hpExp := Block43008.hpExp524071, ht := by decide },
  { original := ⟨43243, by norm_num⟩, p := 524087, hp := Block43008.hp524087, r := 269496, t := 424015, hrt := by decide, hc1 := Block43008.hc1524087, hpExp := Block43008.hpExp524087, ht := by decide },
  { original := ⟨43244, by norm_num⟩, p := 524099, hp := Block43008.hp524099, r := 368503, t := 6108, hrt := by decide, hc1 := Block43008.hc1524099, hpExp := Block43008.hpExp524099, ht := by decide },
  { original := ⟨43245, by norm_num⟩, p := 524123, hp := Block43008.hp524123, r := 460146, t := 307062, hrt := by decide, hc1 := Block43008.hc1524123, hpExp := Block43008.hpExp524123, ht := by decide },
  { original := ⟨43246, by norm_num⟩, p := 524149, hp := Block43008.hp524149, r := 87685, t := 446461, hrt := by decide, hc1 := Block43008.hc1524149, hpExp := Block43008.hpExp524149, ht := by decide },
  { original := ⟨43247, by norm_num⟩, p := 524171, hp := Block43008.hp524171, r := 233092, t := 143354, hrt := by decide, hc1 := Block43008.hc1524171, hpExp := Block43008.hpExp524171, ht := by decide },
  { original := ⟨43248, by norm_num⟩, p := 524189, hp := Block43008.hp524189, r := 481113, t := 14648, hrt := by decide, hc1 := Block43008.hc1524189, hpExp := Block43008.hpExp524189, ht := by decide },
  { original := ⟨43249, by norm_num⟩, p := 524197, hp := Block43008.hp524197, r := 58403, t := 248238, hrt := by decide, hc1 := Block43008.hc1524197, hpExp := Block43008.hpExp524197, ht := by decide },
  { original := ⟨43250, by norm_num⟩, p := 524197, hp := Block43008.hp524197, r := 127999, t := 153604, hrt := by decide, hc1 := Block43008.hc1524197, hpExp := Block43008.hpExp524197, ht := by decide },
  { original := ⟨43251, by norm_num⟩, p := 524197, hp := Block43008.hp524197, r := 427176, t := 122355, hrt := by decide, hc1 := Block43008.hc1524197, hpExp := Block43008.hpExp524197, ht := by decide },
  { original := ⟨43252, by norm_num⟩, p := 524201, hp := Block43008.hp524201, r := 396235, t := 178430, hrt := by decide, hc1 := Block43008.hc1524201, hpExp := Block43008.hpExp524201, ht := by decide },
  { original := ⟨43253, by norm_num⟩, p := 524221, hp := Block43008.hp524221, r := 133624, t := 445168, hrt := by decide, hc1 := Block43008.hc1524221, hpExp := Block43008.hpExp524221, ht := by decide },
  { original := ⟨43254, by norm_num⟩, p := 524231, hp := Block43008.hp524231, r := 125942, t := 2294, hrt := by decide, hc1 := Block43008.hc1524231, hpExp := Block43008.hpExp524231, ht := by decide },
  { original := ⟨43255, by norm_num⟩, p := 524231, hp := Block43008.hp524231, r := 402842, t := 407871, hrt := by decide, hc1 := Block43008.hc1524231, hpExp := Block43008.hpExp524231, ht := by decide },
  { original := ⟨43256, by norm_num⟩, p := 524231, hp := Block43008.hp524231, r := 403171, t := 114066, hrt := by decide, hc1 := Block43008.hc1524231, hpExp := Block43008.hpExp524231, ht := by decide },
  { original := ⟨43257, by norm_num⟩, p := 524243, hp := Block43008.hp524243, r := 368343, t := 280421, hrt := by decide, hc1 := Block43008.hc1524243, hpExp := Block43008.hpExp524243, ht := by decide },
  { original := ⟨43258, by norm_num⟩, p := 524257, hp := Block43008.hp524257, r := 20789, t := 233102, hrt := by decide, hc1 := Block43008.hc1524257, hpExp := Block43008.hpExp524257, ht := by decide },
  { original := ⟨43259, by norm_num⟩, p := 524257, hp := Block43008.hp524257, r := 399308, t := 289020, hrt := by decide, hc1 := Block43008.hc1524257, hpExp := Block43008.hpExp524257, ht := by decide },
  { original := ⟨43260, by norm_num⟩, p := 524257, hp := Block43008.hp524257, r := 438151, t := 2135, hrt := by decide, hc1 := Block43008.hc1524257, hpExp := Block43008.hpExp524257, ht := by decide },
  { original := ⟨43261, by norm_num⟩, p := 524269, hp := Block43008.hp524269, r := 459605, t := 431314, hrt := by decide, hc1 := Block43008.hc1524269, hpExp := Block43008.hpExp524269, ht := by decide },
  { original := ⟨43262, by norm_num⟩, p := 524309, hp := Block43008.hp524309, r := 198145, t := 304014, hrt := by decide, hc1 := Block43008.hc1524309, hpExp := Block43008.hpExp524309, ht := by decide },
  { original := ⟨43263, by norm_num⟩, p := 524309, hp := Block43008.hp524309, r := 264891, t := 484098, hrt := by decide, hc1 := Block43008.hc1524309, hpExp := Block43008.hpExp524309, ht := by decide },
  { original := ⟨43264, by norm_num⟩, p := 524309, hp := Block43008.hp524309, r := 519016, t := 260506, hrt := by decide, hc1 := Block43008.hc1524309, hpExp := Block43008.hpExp524309, ht := by decide },
  { original := ⟨43265, by norm_num⟩, p := 524341, hp := Block43008.hp524341, r := 318255, t := 273924, hrt := by decide, hc1 := Block43008.hc1524341, hpExp := Block43008.hpExp524341, ht := by decide },
  { original := ⟨43266, by norm_num⟩, p := 524347, hp := Block43008.hp524347, r := 299161, t := 510922, hrt := by decide, hc1 := Block43008.hc1524347, hpExp := Block43008.hpExp524347, ht := by decide },
  { original := ⟨43267, by norm_num⟩, p := 524347, hp := Block43008.hp524347, r := 351962, t := 133915, hrt := by decide, hc1 := Block43008.hc1524347, hpExp := Block43008.hpExp524347, ht := by decide },
  { original := ⟨43268, by norm_num⟩, p := 524347, hp := Block43008.hp524347, r := 450101, t := 403857, hrt := by decide, hc1 := Block43008.hc1524347, hpExp := Block43008.hpExp524347, ht := by decide },
  { original := ⟨43269, by norm_num⟩, p := 524351, hp := Block43008.hp524351, r := 515744, t := 392003, hrt := by decide, hc1 := Block43008.hc1524351, hpExp := Block43008.hpExp524351, ht := by decide },
  { original := ⟨43270, by norm_num⟩, p := 524369, hp := Block43008.hp524369, r := 111337, t := 347473, hrt := by decide, hc1 := Block43008.hc1524369, hpExp := Block43008.hpExp524369, ht := by decide },
  { original := ⟨43271, by norm_num⟩, p := 524387, hp := Block43008.hp524387, r := 420330, t := 193769, hrt := by decide, hc1 := Block43008.hc1524387, hpExp := Block43008.hpExp524387, ht := by decide },
  { original := ⟨43272, by norm_num⟩, p := 524411, hp := Block43008.hp524411, r := 110380, t := 382699, hrt := by decide, hc1 := Block43008.hc1524411, hpExp := Block43008.hpExp524411, ht := by decide },
  { original := ⟨43273, by norm_num⟩, p := 524411, hp := Block43008.hp524411, r := 166281, t := 270078, hrt := by decide, hc1 := Block43008.hc1524411, hpExp := Block43008.hpExp524411, ht := by decide },
  { original := ⟨43274, by norm_num⟩, p := 524411, hp := Block43008.hp524411, r := 193089, t := 396045, hrt := by decide, hc1 := Block43008.hc1524411, hpExp := Block43008.hpExp524411, ht := by decide },
  { original := ⟨43275, by norm_num⟩, p := 524453, hp := Block43008.hp524453, r := 18784, t := 276718, hrt := by decide, hc1 := Block43008.hc1524453, hpExp := Block43008.hpExp524453, ht := by decide },
  { original := ⟨43276, by norm_num⟩, p := 524497, hp := Block43008.hp524497, r := 261952, t := 263106, hrt := by decide, hc1 := Block43008.hc1524497, hpExp := Block43008.hpExp524497, ht := by decide },
  { original := ⟨43277, by norm_num⟩, p := 524497, hp := Block43008.hp524497, r := 300091, t := 56388, hrt := by decide, hc1 := Block43008.hc1524497, hpExp := Block43008.hpExp524497, ht := by decide },
  { original := ⟨43278, by norm_num⟩, p := 524497, hp := Block43008.hp524497, r := 472108, t := 205003, hrt := by decide, hc1 := Block43008.hc1524497, hpExp := Block43008.hpExp524497, ht := by decide },
  { original := ⟨43279, by norm_num⟩, p := 524509, hp := Block43008.hp524509, r := 216465, t := 54280, hrt := by decide, hc1 := Block43008.hc1524509, hpExp := Block43008.hpExp524509, ht := by decide },
  { original := ⟨43280, by norm_num⟩, p := 524519, hp := Block43008.hp524519, r := 521905, t := 246059, hrt := by decide, hc1 := Block43008.hc1524519, hpExp := Block43008.hpExp524519, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime43008 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert43008 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert43008_original : CertSeq 43008 cert43008 := by intro i; fin_cases i <;> rfl

theorem cert43008_rawRoot (i : Fin 256) : rawEval (cert43008 i).p (cert43008 i).r = 0 := by
  exact cert_rawRoot (cert43008 i)

@[simp] theorem prime43008_absNorm (i : Fin 256) :
    (prime43008 i).asIdeal.absNorm = (cert43008 i).p := by
  simp [prime43008]

@[simp] theorem prime43008_inertiaDeg (i : Fin 256) :
    (prime43008 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime43008]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert43008_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert43008_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43008_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43008_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
