import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block66560
theorem hp838139 : Nat.Prime 838139 := by norm_num
theorem hc1838139 : (K28Cubic.c1 : ZMod 838139) ≠ 0 := by decide
theorem hpExp838139 : ¬ 838139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838153 : Nat.Prime 838153 := by norm_num
theorem hc1838153 : (K28Cubic.c1 : ZMod 838153) ≠ 0 := by decide
theorem hpExp838153 : ¬ 838153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838157 : Nat.Prime 838157 := by norm_num
theorem hc1838157 : (K28Cubic.c1 : ZMod 838157) ≠ 0 := by decide
theorem hpExp838157 : ¬ 838157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838169 : Nat.Prime 838169 := by norm_num
theorem hc1838169 : (K28Cubic.c1 : ZMod 838169) ≠ 0 := by decide
theorem hpExp838169 : ¬ 838169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838193 : Nat.Prime 838193 := by norm_num
theorem hc1838193 : (K28Cubic.c1 : ZMod 838193) ≠ 0 := by decide
theorem hpExp838193 : ¬ 838193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838207 : Nat.Prime 838207 := by norm_num
theorem hc1838207 : (K28Cubic.c1 : ZMod 838207) ≠ 0 := by decide
theorem hpExp838207 : ¬ 838207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838247 : Nat.Prime 838247 := by norm_num
theorem hc1838247 : (K28Cubic.c1 : ZMod 838247) ≠ 0 := by decide
theorem hpExp838247 : ¬ 838247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838249 : Nat.Prime 838249 := by norm_num
theorem hc1838249 : (K28Cubic.c1 : ZMod 838249) ≠ 0 := by decide
theorem hpExp838249 : ¬ 838249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838349 : Nat.Prime 838349 := by norm_num
theorem hc1838349 : (K28Cubic.c1 : ZMod 838349) ≠ 0 := by decide
theorem hpExp838349 : ¬ 838349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838351 : Nat.Prime 838351 := by norm_num
theorem hc1838351 : (K28Cubic.c1 : ZMod 838351) ≠ 0 := by decide
theorem hpExp838351 : ¬ 838351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838363 : Nat.Prime 838363 := by norm_num
theorem hc1838363 : (K28Cubic.c1 : ZMod 838363) ≠ 0 := by decide
theorem hpExp838363 : ¬ 838363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838379 : Nat.Prime 838379 := by norm_num
theorem hc1838379 : (K28Cubic.c1 : ZMod 838379) ≠ 0 := by decide
theorem hpExp838379 : ¬ 838379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838391 : Nat.Prime 838391 := by norm_num
theorem hc1838391 : (K28Cubic.c1 : ZMod 838391) ≠ 0 := by decide
theorem hpExp838391 : ¬ 838391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838403 : Nat.Prime 838403 := by norm_num
theorem hc1838403 : (K28Cubic.c1 : ZMod 838403) ≠ 0 := by decide
theorem hpExp838403 : ¬ 838403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838421 : Nat.Prime 838421 := by norm_num
theorem hc1838421 : (K28Cubic.c1 : ZMod 838421) ≠ 0 := by decide
theorem hpExp838421 : ¬ 838421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838429 : Nat.Prime 838429 := by norm_num
theorem hc1838429 : (K28Cubic.c1 : ZMod 838429) ≠ 0 := by decide
theorem hpExp838429 : ¬ 838429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838441 : Nat.Prime 838441 := by norm_num
theorem hc1838441 : (K28Cubic.c1 : ZMod 838441) ≠ 0 := by decide
theorem hpExp838441 : ¬ 838441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838447 : Nat.Prime 838447 := by norm_num
theorem hc1838447 : (K28Cubic.c1 : ZMod 838447) ≠ 0 := by decide
theorem hpExp838447 : ¬ 838447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838471 : Nat.Prime 838471 := by norm_num
theorem hc1838471 : (K28Cubic.c1 : ZMod 838471) ≠ 0 := by decide
theorem hpExp838471 : ¬ 838471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838483 : Nat.Prime 838483 := by norm_num
theorem hc1838483 : (K28Cubic.c1 : ZMod 838483) ≠ 0 := by decide
theorem hpExp838483 : ¬ 838483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838553 : Nat.Prime 838553 := by norm_num
theorem hc1838553 : (K28Cubic.c1 : ZMod 838553) ≠ 0 := by decide
theorem hpExp838553 : ¬ 838553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838561 : Nat.Prime 838561 := by norm_num
theorem hc1838561 : (K28Cubic.c1 : ZMod 838561) ≠ 0 := by decide
theorem hpExp838561 : ¬ 838561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838589 : Nat.Prime 838589 := by norm_num
theorem hc1838589 : (K28Cubic.c1 : ZMod 838589) ≠ 0 := by decide
theorem hpExp838589 : ¬ 838589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838597 : Nat.Prime 838597 := by norm_num
theorem hc1838597 : (K28Cubic.c1 : ZMod 838597) ≠ 0 := by decide
theorem hpExp838597 : ¬ 838597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838631 : Nat.Prime 838631 := by norm_num
theorem hc1838631 : (K28Cubic.c1 : ZMod 838631) ≠ 0 := by decide
theorem hpExp838631 : ¬ 838631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838633 : Nat.Prime 838633 := by norm_num
theorem hc1838633 : (K28Cubic.c1 : ZMod 838633) ≠ 0 := by decide
theorem hpExp838633 : ¬ 838633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838657 : Nat.Prime 838657 := by norm_num
theorem hc1838657 : (K28Cubic.c1 : ZMod 838657) ≠ 0 := by decide
theorem hpExp838657 : ¬ 838657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838667 : Nat.Prime 838667 := by norm_num
theorem hc1838667 : (K28Cubic.c1 : ZMod 838667) ≠ 0 := by decide
theorem hpExp838667 : ¬ 838667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838751 : Nat.Prime 838751 := by norm_num
theorem hc1838751 : (K28Cubic.c1 : ZMod 838751) ≠ 0 := by decide
theorem hpExp838751 : ¬ 838751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838769 : Nat.Prime 838769 := by norm_num
theorem hc1838769 : (K28Cubic.c1 : ZMod 838769) ≠ 0 := by decide
theorem hpExp838769 : ¬ 838769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838777 : Nat.Prime 838777 := by norm_num
theorem hc1838777 : (K28Cubic.c1 : ZMod 838777) ≠ 0 := by decide
theorem hpExp838777 : ¬ 838777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838781 : Nat.Prime 838781 := by norm_num
theorem hc1838781 : (K28Cubic.c1 : ZMod 838781) ≠ 0 := by decide
theorem hpExp838781 : ¬ 838781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838807 : Nat.Prime 838807 := by norm_num
theorem hc1838807 : (K28Cubic.c1 : ZMod 838807) ≠ 0 := by decide
theorem hpExp838807 : ¬ 838807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838813 : Nat.Prime 838813 := by norm_num
theorem hc1838813 : (K28Cubic.c1 : ZMod 838813) ≠ 0 := by decide
theorem hpExp838813 : ¬ 838813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838837 : Nat.Prime 838837 := by norm_num
theorem hc1838837 : (K28Cubic.c1 : ZMod 838837) ≠ 0 := by decide
theorem hpExp838837 : ¬ 838837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838889 : Nat.Prime 838889 := by norm_num
theorem hc1838889 : (K28Cubic.c1 : ZMod 838889) ≠ 0 := by decide
theorem hpExp838889 : ¬ 838889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838909 : Nat.Prime 838909 := by norm_num
theorem hc1838909 : (K28Cubic.c1 : ZMod 838909) ≠ 0 := by decide
theorem hpExp838909 : ¬ 838909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838913 : Nat.Prime 838913 := by norm_num
theorem hc1838913 : (K28Cubic.c1 : ZMod 838913) ≠ 0 := by decide
theorem hpExp838913 : ¬ 838913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838919 : Nat.Prime 838919 := by norm_num
theorem hc1838919 : (K28Cubic.c1 : ZMod 838919) ≠ 0 := by decide
theorem hpExp838919 : ¬ 838919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838927 : Nat.Prime 838927 := by norm_num
theorem hc1838927 : (K28Cubic.c1 : ZMod 838927) ≠ 0 := by decide
theorem hpExp838927 : ¬ 838927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838931 : Nat.Prime 838931 := by norm_num
theorem hc1838931 : (K28Cubic.c1 : ZMod 838931) ≠ 0 := by decide
theorem hpExp838931 : ¬ 838931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838939 : Nat.Prime 838939 := by norm_num
theorem hc1838939 : (K28Cubic.c1 : ZMod 838939) ≠ 0 := by decide
theorem hpExp838939 : ¬ 838939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838949 : Nat.Prime 838949 := by norm_num
theorem hc1838949 : (K28Cubic.c1 : ZMod 838949) ≠ 0 := by decide
theorem hpExp838949 : ¬ 838949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838951 : Nat.Prime 838951 := by norm_num
theorem hc1838951 : (K28Cubic.c1 : ZMod 838951) ≠ 0 := by decide
theorem hpExp838951 : ¬ 838951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838963 : Nat.Prime 838963 := by norm_num
theorem hc1838963 : (K28Cubic.c1 : ZMod 838963) ≠ 0 := by decide
theorem hpExp838963 : ¬ 838963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838969 : Nat.Prime 838969 := by norm_num
theorem hc1838969 : (K28Cubic.c1 : ZMod 838969) ≠ 0 := by decide
theorem hpExp838969 : ¬ 838969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838991 : Nat.Prime 838991 := by norm_num
theorem hc1838991 : (K28Cubic.c1 : ZMod 838991) ≠ 0 := by decide
theorem hpExp838991 : ¬ 838991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839071 : Nat.Prime 839071 := by norm_num
theorem hc1839071 : (K28Cubic.c1 : ZMod 839071) ≠ 0 := by decide
theorem hpExp839071 : ¬ 839071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839087 : Nat.Prime 839087 := by norm_num
theorem hc1839087 : (K28Cubic.c1 : ZMod 839087) ≠ 0 := by decide
theorem hpExp839087 : ¬ 839087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839131 : Nat.Prime 839131 := by norm_num
theorem hc1839131 : (K28Cubic.c1 : ZMod 839131) ≠ 0 := by decide
theorem hpExp839131 : ¬ 839131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839161 : Nat.Prime 839161 := by norm_num
theorem hc1839161 : (K28Cubic.c1 : ZMod 839161) ≠ 0 := by decide
theorem hpExp839161 : ¬ 839161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839227 : Nat.Prime 839227 := by norm_num
theorem hc1839227 : (K28Cubic.c1 : ZMod 839227) ≠ 0 := by decide
theorem hpExp839227 : ¬ 839227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839261 : Nat.Prime 839261 := by norm_num
theorem hc1839261 : (K28Cubic.c1 : ZMod 839261) ≠ 0 := by decide
theorem hpExp839261 : ¬ 839261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839269 : Nat.Prime 839269 := by norm_num
theorem hc1839269 : (K28Cubic.c1 : ZMod 839269) ≠ 0 := by decide
theorem hpExp839269 : ¬ 839269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839323 : Nat.Prime 839323 := by norm_num
theorem hc1839323 : (K28Cubic.c1 : ZMod 839323) ≠ 0 := by decide
theorem hpExp839323 : ¬ 839323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839351 : Nat.Prime 839351 := by norm_num
theorem hc1839351 : (K28Cubic.c1 : ZMod 839351) ≠ 0 := by decide
theorem hpExp839351 : ¬ 839351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839369 : Nat.Prime 839369 := by norm_num
theorem hc1839369 : (K28Cubic.c1 : ZMod 839369) ≠ 0 := by decide
theorem hpExp839369 : ¬ 839369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839381 : Nat.Prime 839381 := by norm_num
theorem hc1839381 : (K28Cubic.c1 : ZMod 839381) ≠ 0 := by decide
theorem hpExp839381 : ¬ 839381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839413 : Nat.Prime 839413 := by norm_num
theorem hc1839413 : (K28Cubic.c1 : ZMod 839413) ≠ 0 := by decide
theorem hpExp839413 : ¬ 839413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839429 : Nat.Prime 839429 := by norm_num
theorem hc1839429 : (K28Cubic.c1 : ZMod 839429) ≠ 0 := by decide
theorem hpExp839429 : ¬ 839429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839441 : Nat.Prime 839441 := by norm_num
theorem hc1839441 : (K28Cubic.c1 : ZMod 839441) ≠ 0 := by decide
theorem hpExp839441 : ¬ 839441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839453 : Nat.Prime 839453 := by norm_num
theorem hc1839453 : (K28Cubic.c1 : ZMod 839453) ≠ 0 := by decide
theorem hpExp839453 : ¬ 839453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839473 : Nat.Prime 839473 := by norm_num
theorem hc1839473 : (K28Cubic.c1 : ZMod 839473) ≠ 0 := by decide
theorem hpExp839473 : ¬ 839473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839483 : Nat.Prime 839483 := by norm_num
theorem hc1839483 : (K28Cubic.c1 : ZMod 839483) ≠ 0 := by decide
theorem hpExp839483 : ¬ 839483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839491 : Nat.Prime 839491 := by norm_num
theorem hc1839491 : (K28Cubic.c1 : ZMod 839491) ≠ 0 := by decide
theorem hpExp839491 : ¬ 839491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839497 : Nat.Prime 839497 := by norm_num
theorem hc1839497 : (K28Cubic.c1 : ZMod 839497) ≠ 0 := by decide
theorem hpExp839497 : ¬ 839497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839539 : Nat.Prime 839539 := by norm_num
theorem hc1839539 : (K28Cubic.c1 : ZMod 839539) ≠ 0 := by decide
theorem hpExp839539 : ¬ 839539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839551 : Nat.Prime 839551 := by norm_num
theorem hc1839551 : (K28Cubic.c1 : ZMod 839551) ≠ 0 := by decide
theorem hpExp839551 : ¬ 839551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839563 : Nat.Prime 839563 := by norm_num
theorem hc1839563 : (K28Cubic.c1 : ZMod 839563) ≠ 0 := by decide
theorem hpExp839563 : ¬ 839563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839599 : Nat.Prime 839599 := by norm_num
theorem hc1839599 : (K28Cubic.c1 : ZMod 839599) ≠ 0 := by decide
theorem hpExp839599 : ¬ 839599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839603 : Nat.Prime 839603 := by norm_num
theorem hc1839603 : (K28Cubic.c1 : ZMod 839603) ≠ 0 := by decide
theorem hpExp839603 : ¬ 839603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839609 : Nat.Prime 839609 := by norm_num
theorem hc1839609 : (K28Cubic.c1 : ZMod 839609) ≠ 0 := by decide
theorem hpExp839609 : ¬ 839609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839617 : Nat.Prime 839617 := by norm_num
theorem hc1839617 : (K28Cubic.c1 : ZMod 839617) ≠ 0 := by decide
theorem hpExp839617 : ¬ 839617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839621 : Nat.Prime 839621 := by norm_num
theorem hc1839621 : (K28Cubic.c1 : ZMod 839621) ≠ 0 := by decide
theorem hpExp839621 : ¬ 839621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839633 : Nat.Prime 839633 := by norm_num
theorem hc1839633 : (K28Cubic.c1 : ZMod 839633) ≠ 0 := by decide
theorem hpExp839633 : ¬ 839633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839651 : Nat.Prime 839651 := by norm_num
theorem hc1839651 : (K28Cubic.c1 : ZMod 839651) ≠ 0 := by decide
theorem hpExp839651 : ¬ 839651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839653 : Nat.Prime 839653 := by norm_num
theorem hc1839653 : (K28Cubic.c1 : ZMod 839653) ≠ 0 := by decide
theorem hpExp839653 : ¬ 839653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839669 : Nat.Prime 839669 := by norm_num
theorem hc1839669 : (K28Cubic.c1 : ZMod 839669) ≠ 0 := by decide
theorem hpExp839669 : ¬ 839669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839731 : Nat.Prime 839731 := by norm_num
theorem hc1839731 : (K28Cubic.c1 : ZMod 839731) ≠ 0 := by decide
theorem hpExp839731 : ¬ 839731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839767 : Nat.Prime 839767 := by norm_num
theorem hc1839767 : (K28Cubic.c1 : ZMod 839767) ≠ 0 := by decide
theorem hpExp839767 : ¬ 839767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839771 : Nat.Prime 839771 := by norm_num
theorem hc1839771 : (K28Cubic.c1 : ZMod 839771) ≠ 0 := by decide
theorem hpExp839771 : ¬ 839771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839791 : Nat.Prime 839791 := by norm_num
theorem hc1839791 : (K28Cubic.c1 : ZMod 839791) ≠ 0 := by decide
theorem hpExp839791 : ¬ 839791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839837 : Nat.Prime 839837 := by norm_num
theorem hc1839837 : (K28Cubic.c1 : ZMod 839837) ≠ 0 := by decide
theorem hpExp839837 : ¬ 839837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839873 : Nat.Prime 839873 := by norm_num
theorem hc1839873 : (K28Cubic.c1 : ZMod 839873) ≠ 0 := by decide
theorem hpExp839873 : ¬ 839873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839879 : Nat.Prime 839879 := by norm_num
theorem hc1839879 : (K28Cubic.c1 : ZMod 839879) ≠ 0 := by decide
theorem hpExp839879 : ¬ 839879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839887 : Nat.Prime 839887 := by norm_num
theorem hc1839887 : (K28Cubic.c1 : ZMod 839887) ≠ 0 := by decide
theorem hpExp839887 : ¬ 839887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839899 : Nat.Prime 839899 := by norm_num
theorem hc1839899 : (K28Cubic.c1 : ZMod 839899) ≠ 0 := by decide
theorem hpExp839899 : ¬ 839899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839903 : Nat.Prime 839903 := by norm_num
theorem hc1839903 : (K28Cubic.c1 : ZMod 839903) ≠ 0 := by decide
theorem hpExp839903 : ¬ 839903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839921 : Nat.Prime 839921 := by norm_num
theorem hc1839921 : (K28Cubic.c1 : ZMod 839921) ≠ 0 := by decide
theorem hpExp839921 : ¬ 839921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839959 : Nat.Prime 839959 := by norm_num
theorem hc1839959 : (K28Cubic.c1 : ZMod 839959) ≠ 0 := by decide
theorem hpExp839959 : ¬ 839959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp839981 : Nat.Prime 839981 := by norm_num
theorem hc1839981 : (K28Cubic.c1 : ZMod 839981) ≠ 0 := by decide
theorem hpExp839981 : ¬ 839981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840023 : Nat.Prime 840023 := by norm_num
theorem hc1840023 : (K28Cubic.c1 : ZMod 840023) ≠ 0 := by decide
theorem hpExp840023 : ¬ 840023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840053 : Nat.Prime 840053 := by norm_num
theorem hc1840053 : (K28Cubic.c1 : ZMod 840053) ≠ 0 := by decide
theorem hpExp840053 : ¬ 840053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840067 : Nat.Prime 840067 := by norm_num
theorem hc1840067 : (K28Cubic.c1 : ZMod 840067) ≠ 0 := by decide
theorem hpExp840067 : ¬ 840067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840083 : Nat.Prime 840083 := by norm_num
theorem hc1840083 : (K28Cubic.c1 : ZMod 840083) ≠ 0 := by decide
theorem hpExp840083 : ¬ 840083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840109 : Nat.Prime 840109 := by norm_num
theorem hc1840109 : (K28Cubic.c1 : ZMod 840109) ≠ 0 := by decide
theorem hpExp840109 : ¬ 840109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840137 : Nat.Prime 840137 := by norm_num
theorem hc1840137 : (K28Cubic.c1 : ZMod 840137) ≠ 0 := by decide
theorem hpExp840137 : ¬ 840137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840163 : Nat.Prime 840163 := by norm_num
theorem hc1840163 : (K28Cubic.c1 : ZMod 840163) ≠ 0 := by decide
theorem hpExp840163 : ¬ 840163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840197 : Nat.Prime 840197 := by norm_num
theorem hc1840197 : (K28Cubic.c1 : ZMod 840197) ≠ 0 := by decide
theorem hpExp840197 : ¬ 840197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840223 : Nat.Prime 840223 := by norm_num
theorem hc1840223 : (K28Cubic.c1 : ZMod 840223) ≠ 0 := by decide
theorem hpExp840223 : ¬ 840223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840239 : Nat.Prime 840239 := by norm_num
theorem hc1840239 : (K28Cubic.c1 : ZMod 840239) ≠ 0 := by decide
theorem hpExp840239 : ¬ 840239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840253 : Nat.Prime 840253 := by norm_num
theorem hc1840253 : (K28Cubic.c1 : ZMod 840253) ≠ 0 := by decide
theorem hpExp840253 : ¬ 840253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840269 : Nat.Prime 840269 := by norm_num
theorem hc1840269 : (K28Cubic.c1 : ZMod 840269) ≠ 0 := by decide
theorem hpExp840269 : ¬ 840269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840277 : Nat.Prime 840277 := by norm_num
theorem hc1840277 : (K28Cubic.c1 : ZMod 840277) ≠ 0 := by decide
theorem hpExp840277 : ¬ 840277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840289 : Nat.Prime 840289 := by norm_num
theorem hc1840289 : (K28Cubic.c1 : ZMod 840289) ≠ 0 := by decide
theorem hpExp840289 : ¬ 840289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840299 : Nat.Prime 840299 := by norm_num
theorem hc1840299 : (K28Cubic.c1 : ZMod 840299) ≠ 0 := by decide
theorem hpExp840299 : ¬ 840299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840319 : Nat.Prime 840319 := by norm_num
theorem hc1840319 : (K28Cubic.c1 : ZMod 840319) ≠ 0 := by decide
theorem hpExp840319 : ¬ 840319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840331 : Nat.Prime 840331 := by norm_num
theorem hc1840331 : (K28Cubic.c1 : ZMod 840331) ≠ 0 := by decide
theorem hpExp840331 : ¬ 840331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840353 : Nat.Prime 840353 := by norm_num
theorem hc1840353 : (K28Cubic.c1 : ZMod 840353) ≠ 0 := by decide
theorem hpExp840353 : ¬ 840353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840439 : Nat.Prime 840439 := by norm_num
theorem hc1840439 : (K28Cubic.c1 : ZMod 840439) ≠ 0 := by decide
theorem hpExp840439 : ¬ 840439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840451 : Nat.Prime 840451 := by norm_num
theorem hc1840451 : (K28Cubic.c1 : ZMod 840451) ≠ 0 := by decide
theorem hpExp840451 : ¬ 840451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840457 : Nat.Prime 840457 := by norm_num
theorem hc1840457 : (K28Cubic.c1 : ZMod 840457) ≠ 0 := by decide
theorem hpExp840457 : ¬ 840457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840467 : Nat.Prime 840467 := by norm_num
theorem hc1840467 : (K28Cubic.c1 : ZMod 840467) ≠ 0 := by decide
theorem hpExp840467 : ¬ 840467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840473 : Nat.Prime 840473 := by norm_num
theorem hc1840473 : (K28Cubic.c1 : ZMod 840473) ≠ 0 := by decide
theorem hpExp840473 : ¬ 840473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840491 : Nat.Prime 840491 := by norm_num
theorem hc1840491 : (K28Cubic.c1 : ZMod 840491) ≠ 0 := by decide
theorem hpExp840491 : ¬ 840491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840523 : Nat.Prime 840523 := by norm_num
theorem hc1840523 : (K28Cubic.c1 : ZMod 840523) ≠ 0 := by decide
theorem hpExp840523 : ¬ 840523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840547 : Nat.Prime 840547 := by norm_num
theorem hc1840547 : (K28Cubic.c1 : ZMod 840547) ≠ 0 := by decide
theorem hpExp840547 : ¬ 840547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840571 : Nat.Prime 840571 := by norm_num
theorem hc1840571 : (K28Cubic.c1 : ZMod 840571) ≠ 0 := by decide
theorem hpExp840571 : ¬ 840571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840589 : Nat.Prime 840589 := by norm_num
theorem hc1840589 : (K28Cubic.c1 : ZMod 840589) ≠ 0 := by decide
theorem hpExp840589 : ¬ 840589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840643 : Nat.Prime 840643 := by norm_num
theorem hc1840643 : (K28Cubic.c1 : ZMod 840643) ≠ 0 := by decide
theorem hpExp840643 : ¬ 840643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840661 : Nat.Prime 840661 := by norm_num
theorem hc1840661 : (K28Cubic.c1 : ZMod 840661) ≠ 0 := by decide
theorem hpExp840661 : ¬ 840661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840703 : Nat.Prime 840703 := by norm_num
theorem hc1840703 : (K28Cubic.c1 : ZMod 840703) ≠ 0 := by decide
theorem hpExp840703 : ¬ 840703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840709 : Nat.Prime 840709 := by norm_num
theorem hc1840709 : (K28Cubic.c1 : ZMod 840709) ≠ 0 := by decide
theorem hpExp840709 : ¬ 840709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840713 : Nat.Prime 840713 := by norm_num
theorem hc1840713 : (K28Cubic.c1 : ZMod 840713) ≠ 0 := by decide
theorem hpExp840713 : ¬ 840713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840757 : Nat.Prime 840757 := by norm_num
theorem hc1840757 : (K28Cubic.c1 : ZMod 840757) ≠ 0 := by decide
theorem hpExp840757 : ¬ 840757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840761 : Nat.Prime 840761 := by norm_num
theorem hc1840761 : (K28Cubic.c1 : ZMod 840761) ≠ 0 := by decide
theorem hpExp840761 : ¬ 840761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840767 : Nat.Prime 840767 := by norm_num
theorem hc1840767 : (K28Cubic.c1 : ZMod 840767) ≠ 0 := by decide
theorem hpExp840767 : ¬ 840767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840817 : Nat.Prime 840817 := by norm_num
theorem hc1840817 : (K28Cubic.c1 : ZMod 840817) ≠ 0 := by decide
theorem hpExp840817 : ¬ 840817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840821 : Nat.Prime 840821 := by norm_num
theorem hc1840821 : (K28Cubic.c1 : ZMod 840821) ≠ 0 := by decide
theorem hpExp840821 : ¬ 840821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840839 : Nat.Prime 840839 := by norm_num
theorem hc1840839 : (K28Cubic.c1 : ZMod 840839) ≠ 0 := by decide
theorem hpExp840839 : ¬ 840839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840863 : Nat.Prime 840863 := by norm_num
theorem hc1840863 : (K28Cubic.c1 : ZMod 840863) ≠ 0 := by decide
theorem hpExp840863 : ¬ 840863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840907 : Nat.Prime 840907 := by norm_num
theorem hc1840907 : (K28Cubic.c1 : ZMod 840907) ≠ 0 := by decide
theorem hpExp840907 : ¬ 840907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840911 : Nat.Prime 840911 := by norm_num
theorem hc1840911 : (K28Cubic.c1 : ZMod 840911) ≠ 0 := by decide
theorem hpExp840911 : ¬ 840911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840923 : Nat.Prime 840923 := by norm_num
theorem hc1840923 : (K28Cubic.c1 : ZMod 840923) ≠ 0 := by decide
theorem hpExp840923 : ¬ 840923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840941 : Nat.Prime 840941 := by norm_num
theorem hc1840941 : (K28Cubic.c1 : ZMod 840941) ≠ 0 := by decide
theorem hpExp840941 : ¬ 840941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840943 : Nat.Prime 840943 := by norm_num
theorem hc1840943 : (K28Cubic.c1 : ZMod 840943) ≠ 0 := by decide
theorem hpExp840943 : ¬ 840943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840979 : Nat.Prime 840979 := by norm_num
theorem hc1840979 : (K28Cubic.c1 : ZMod 840979) ≠ 0 := by decide
theorem hpExp840979 : ¬ 840979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp840989 : Nat.Prime 840989 := by norm_num
theorem hc1840989 : (K28Cubic.c1 : ZMod 840989) ≠ 0 := by decide
theorem hpExp840989 : ¬ 840989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 840989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841003 : Nat.Prime 841003 := by norm_num
theorem hc1841003 : (K28Cubic.c1 : ZMod 841003) ≠ 0 := by decide
theorem hpExp841003 : ¬ 841003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841013 : Nat.Prime 841013 := by norm_num
theorem hc1841013 : (K28Cubic.c1 : ZMod 841013) ≠ 0 := by decide
theorem hpExp841013 : ¬ 841013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841021 : Nat.Prime 841021 := by norm_num
theorem hc1841021 : (K28Cubic.c1 : ZMod 841021) ≠ 0 := by decide
theorem hpExp841021 : ¬ 841021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841063 : Nat.Prime 841063 := by norm_num
theorem hc1841063 : (K28Cubic.c1 : ZMod 841063) ≠ 0 := by decide
theorem hpExp841063 : ¬ 841063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841069 : Nat.Prime 841069 := by norm_num
theorem hc1841069 : (K28Cubic.c1 : ZMod 841069) ≠ 0 := by decide
theorem hpExp841069 : ¬ 841069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841079 : Nat.Prime 841079 := by norm_num
theorem hc1841079 : (K28Cubic.c1 : ZMod 841079) ≠ 0 := by decide
theorem hpExp841079 : ¬ 841079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841081 : Nat.Prime 841081 := by norm_num
theorem hc1841081 : (K28Cubic.c1 : ZMod 841081) ≠ 0 := by decide
theorem hpExp841081 : ¬ 841081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841091 : Nat.Prime 841091 := by norm_num
theorem hc1841091 : (K28Cubic.c1 : ZMod 841091) ≠ 0 := by decide
theorem hpExp841091 : ¬ 841091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841097 : Nat.Prime 841097 := by norm_num
theorem hc1841097 : (K28Cubic.c1 : ZMod 841097) ≠ 0 := by decide
theorem hpExp841097 : ¬ 841097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841103 : Nat.Prime 841103 := by norm_num
theorem hc1841103 : (K28Cubic.c1 : ZMod 841103) ≠ 0 := by decide
theorem hpExp841103 : ¬ 841103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841147 : Nat.Prime 841147 := by norm_num
theorem hc1841147 : (K28Cubic.c1 : ZMod 841147) ≠ 0 := by decide
theorem hpExp841147 : ¬ 841147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841157 : Nat.Prime 841157 := by norm_num
theorem hc1841157 : (K28Cubic.c1 : ZMod 841157) ≠ 0 := by decide
theorem hpExp841157 : ¬ 841157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841207 : Nat.Prime 841207 := by norm_num
theorem hc1841207 : (K28Cubic.c1 : ZMod 841207) ≠ 0 := by decide
theorem hpExp841207 : ¬ 841207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841223 : Nat.Prime 841223 := by norm_num
theorem hc1841223 : (K28Cubic.c1 : ZMod 841223) ≠ 0 := by decide
theorem hpExp841223 : ¬ 841223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841231 : Nat.Prime 841231 := by norm_num
theorem hc1841231 : (K28Cubic.c1 : ZMod 841231) ≠ 0 := by decide
theorem hpExp841231 : ¬ 841231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841241 : Nat.Prime 841241 := by norm_num
theorem hc1841241 : (K28Cubic.c1 : ZMod 841241) ≠ 0 := by decide
theorem hpExp841241 : ¬ 841241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841259 : Nat.Prime 841259 := by norm_num
theorem hc1841259 : (K28Cubic.c1 : ZMod 841259) ≠ 0 := by decide
theorem hpExp841259 : ¬ 841259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841273 : Nat.Prime 841273 := by norm_num
theorem hc1841273 : (K28Cubic.c1 : ZMod 841273) ≠ 0 := by decide
theorem hpExp841273 : ¬ 841273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841283 : Nat.Prime 841283 := by norm_num
theorem hc1841283 : (K28Cubic.c1 : ZMod 841283) ≠ 0 := by decide
theorem hpExp841283 : ¬ 841283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841307 : Nat.Prime 841307 := by norm_num
theorem hc1841307 : (K28Cubic.c1 : ZMod 841307) ≠ 0 := by decide
theorem hpExp841307 : ¬ 841307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841327 : Nat.Prime 841327 := by norm_num
theorem hc1841327 : (K28Cubic.c1 : ZMod 841327) ≠ 0 := by decide
theorem hpExp841327 : ¬ 841327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841369 : Nat.Prime 841369 := by norm_num
theorem hc1841369 : (K28Cubic.c1 : ZMod 841369) ≠ 0 := by decide
theorem hpExp841369 : ¬ 841369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841397 : Nat.Prime 841397 := by norm_num
theorem hc1841397 : (K28Cubic.c1 : ZMod 841397) ≠ 0 := by decide
theorem hpExp841397 : ¬ 841397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp841411 : Nat.Prime 841411 := by norm_num
theorem hc1841411 : (K28Cubic.c1 : ZMod 841411) ≠ 0 := by decide
theorem hpExp841411 : ¬ 841411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 841411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block66560

/-- Raw-root certificates 66560 through 66815; original columns are stored explicitly. -/
def cert66560 : Fin 256 → RootCert := ![
  { original := ⟨66577, by norm_num⟩, p := 838139, hp := Block66560.hp838139, r := 187929, t := 590333, hrt := by decide, hc1 := Block66560.hc1838139, hpExp := Block66560.hpExp838139, ht := by decide },
  { original := ⟨66578, by norm_num⟩, p := 838153, hp := Block66560.hp838153, r := 223883, t := 69507, hrt := by decide, hc1 := Block66560.hc1838153, hpExp := Block66560.hpExp838153, ht := by decide },
  { original := ⟨66579, by norm_num⟩, p := 838157, hp := Block66560.hp838157, r := 245568, t := 313658, hrt := by decide, hc1 := Block66560.hc1838157, hpExp := Block66560.hpExp838157, ht := by decide },
  { original := ⟨66580, by norm_num⟩, p := 838157, hp := Block66560.hp838157, r := 737148, t := 140759, hrt := by decide, hc1 := Block66560.hc1838157, hpExp := Block66560.hpExp838157, ht := by decide },
  { original := ⟨66581, by norm_num⟩, p := 838157, hp := Block66560.hp838157, r := 801968, t := 383740, hrt := by decide, hc1 := Block66560.hc1838157, hpExp := Block66560.hpExp838157, ht := by decide },
  { original := ⟨66582, by norm_num⟩, p := 838169, hp := Block66560.hp838169, r := 69807, t := 781449, hrt := by decide, hc1 := Block66560.hc1838169, hpExp := Block66560.hpExp838169, ht := by decide },
  { original := ⟨66583, by norm_num⟩, p := 838169, hp := Block66560.hp838169, r := 672682, t := 300642, hrt := by decide, hc1 := Block66560.hc1838169, hpExp := Block66560.hpExp838169, ht := by decide },
  { original := ⟨66584, by norm_num⟩, p := 838169, hp := Block66560.hp838169, r := 699392, t := 594247, hrt := by decide, hc1 := Block66560.hc1838169, hpExp := Block66560.hpExp838169, ht := by decide },
  { original := ⟨66585, by norm_num⟩, p := 838193, hp := Block66560.hp838193, r := 202665, t := 451004, hrt := by decide, hc1 := Block66560.hc1838193, hpExp := Block66560.hpExp838193, ht := by decide },
  { original := ⟨66586, by norm_num⟩, p := 838193, hp := Block66560.hp838193, r := 618921, t := 614669, hrt := by decide, hc1 := Block66560.hc1838193, hpExp := Block66560.hpExp838193, ht := by decide },
  { original := ⟨66587, by norm_num⟩, p := 838193, hp := Block66560.hp838193, r := 619215, t := 610713, hrt := by decide, hc1 := Block66560.hc1838193, hpExp := Block66560.hpExp838193, ht := by decide },
  { original := ⟨66588, by norm_num⟩, p := 838207, hp := Block66560.hp838207, r := 588731, t := 831326, hrt := by decide, hc1 := Block66560.hc1838207, hpExp := Block66560.hpExp838207, ht := by decide },
  { original := ⟨66589, by norm_num⟩, p := 838247, hp := Block66560.hp838247, r := 478661, t := 450653, hrt := by decide, hc1 := Block66560.hc1838247, hpExp := Block66560.hpExp838247, ht := by decide },
  { original := ⟨66590, by norm_num⟩, p := 838249, hp := Block66560.hp838249, r := 45785, t := 520972, hrt := by decide, hc1 := Block66560.hc1838249, hpExp := Block66560.hpExp838249, ht := by decide },
  { original := ⟨66591, by norm_num⟩, p := 838249, hp := Block66560.hp838249, r := 193568, t := 365879, hrt := by decide, hc1 := Block66560.hc1838249, hpExp := Block66560.hpExp838249, ht := by decide },
  { original := ⟨66592, by norm_num⟩, p := 838249, hp := Block66560.hp838249, r := 204339, t := 789647, hrt := by decide, hc1 := Block66560.hc1838249, hpExp := Block66560.hpExp838249, ht := by decide },
  { original := ⟨66593, by norm_num⟩, p := 838349, hp := Block66560.hp838349, r := 471930, t := 687522, hrt := by decide, hc1 := Block66560.hc1838349, hpExp := Block66560.hpExp838349, ht := by decide },
  { original := ⟨66594, by norm_num⟩, p := 838351, hp := Block66560.hp838351, r := 17384, t := 510046, hrt := by decide, hc1 := Block66560.hc1838351, hpExp := Block66560.hpExp838351, ht := by decide },
  { original := ⟨66595, by norm_num⟩, p := 838363, hp := Block66560.hp838363, r := 73655, t := 520928, hrt := by decide, hc1 := Block66560.hc1838363, hpExp := Block66560.hpExp838363, ht := by decide },
  { original := ⟨66596, by norm_num⟩, p := 838379, hp := Block66560.hp838379, r := 475865, t := 440641, hrt := by decide, hc1 := Block66560.hc1838379, hpExp := Block66560.hpExp838379, ht := by decide },
  { original := ⟨66597, by norm_num⟩, p := 838379, hp := Block66560.hp838379, r := 487605, t := 720087, hrt := by decide, hc1 := Block66560.hc1838379, hpExp := Block66560.hpExp838379, ht := by decide },
  { original := ⟨66598, by norm_num⟩, p := 838379, hp := Block66560.hp838379, r := 556334, t := 516030, hrt := by decide, hc1 := Block66560.hc1838379, hpExp := Block66560.hpExp838379, ht := by decide },
  { original := ⟨66599, by norm_num⟩, p := 838391, hp := Block66560.hp838391, r := 233628, t := 607574, hrt := by decide, hc1 := Block66560.hc1838391, hpExp := Block66560.hpExp838391, ht := by decide },
  { original := ⟨66600, by norm_num⟩, p := 838391, hp := Block66560.hp838391, r := 383809, t := 257135, hrt := by decide, hc1 := Block66560.hc1838391, hpExp := Block66560.hpExp838391, ht := by decide },
  { original := ⟨66601, by norm_num⟩, p := 838391, hp := Block66560.hp838391, r := 743418, t := 812073, hrt := by decide, hc1 := Block66560.hc1838391, hpExp := Block66560.hpExp838391, ht := by decide },
  { original := ⟨66602, by norm_num⟩, p := 838403, hp := Block66560.hp838403, r := 144965, t := 118739, hrt := by decide, hc1 := Block66560.hc1838403, hpExp := Block66560.hpExp838403, ht := by decide },
  { original := ⟨66603, by norm_num⟩, p := 838421, hp := Block66560.hp838421, r := 473525, t := 1294, hrt := by decide, hc1 := Block66560.hc1838421, hpExp := Block66560.hpExp838421, ht := by decide },
  { original := ⟨66604, by norm_num⟩, p := 838429, hp := Block66560.hp838429, r := 1533, t := 632851, hrt := by decide, hc1 := Block66560.hc1838429, hpExp := Block66560.hpExp838429, ht := by decide },
  { original := ⟨66605, by norm_num⟩, p := 838441, hp := Block66560.hp838441, r := 621071, t := 455825, hrt := by decide, hc1 := Block66560.hc1838441, hpExp := Block66560.hpExp838441, ht := by decide },
  { original := ⟨66606, by norm_num⟩, p := 838447, hp := Block66560.hp838447, r := 509474, t := 570712, hrt := by decide, hc1 := Block66560.hc1838447, hpExp := Block66560.hpExp838447, ht := by decide },
  { original := ⟨66607, by norm_num⟩, p := 838471, hp := Block66560.hp838471, r := 62913, t := 822616, hrt := by decide, hc1 := Block66560.hc1838471, hpExp := Block66560.hpExp838471, ht := by decide },
  { original := ⟨66608, by norm_num⟩, p := 838483, hp := Block66560.hp838483, r := 122260, t := 661465, hrt := by decide, hc1 := Block66560.hc1838483, hpExp := Block66560.hpExp838483, ht := by decide },
  { original := ⟨66609, by norm_num⟩, p := 838483, hp := Block66560.hp838483, r := 171723, t := 438531, hrt := by decide, hc1 := Block66560.hc1838483, hpExp := Block66560.hpExp838483, ht := by decide },
  { original := ⟨66610, by norm_num⟩, p := 838483, hp := Block66560.hp838483, r := 249888, t := 576970, hrt := by decide, hc1 := Block66560.hc1838483, hpExp := Block66560.hpExp838483, ht := by decide },
  { original := ⟨66611, by norm_num⟩, p := 838553, hp := Block66560.hp838553, r := 65006, t := 543771, hrt := by decide, hc1 := Block66560.hc1838553, hpExp := Block66560.hpExp838553, ht := by decide },
  { original := ⟨66612, by norm_num⟩, p := 838553, hp := Block66560.hp838553, r := 122669, t := 198722, hrt := by decide, hc1 := Block66560.hc1838553, hpExp := Block66560.hpExp838553, ht := by decide },
  { original := ⟨66613, by norm_num⟩, p := 838553, hp := Block66560.hp838553, r := 572433, t := 96060, hrt := by decide, hc1 := Block66560.hc1838553, hpExp := Block66560.hpExp838553, ht := by decide },
  { original := ⟨66614, by norm_num⟩, p := 838561, hp := Block66560.hp838561, r := 551644, t := 675019, hrt := by decide, hc1 := Block66560.hc1838561, hpExp := Block66560.hpExp838561, ht := by decide },
  { original := ⟨66615, by norm_num⟩, p := 838589, hp := Block66560.hp838589, r := 67070, t := 340122, hrt := by decide, hc1 := Block66560.hc1838589, hpExp := Block66560.hpExp838589, ht := by decide },
  { original := ⟨66616, by norm_num⟩, p := 838597, hp := Block66560.hp838597, r := 52482, t := 732085, hrt := by decide, hc1 := Block66560.hc1838597, hpExp := Block66560.hpExp838597, ht := by decide },
  { original := ⟨66617, by norm_num⟩, p := 838631, hp := Block66560.hp838631, r := 194660, t := 536496, hrt := by decide, hc1 := Block66560.hc1838631, hpExp := Block66560.hpExp838631, ht := by decide },
  { original := ⟨66618, by norm_num⟩, p := 838633, hp := Block66560.hp838633, r := 345077, t := 739641, hrt := by decide, hc1 := Block66560.hc1838633, hpExp := Block66560.hpExp838633, ht := by decide },
  { original := ⟨66619, by norm_num⟩, p := 838657, hp := Block66560.hp838657, r := 153545, t := 18132, hrt := by decide, hc1 := Block66560.hc1838657, hpExp := Block66560.hpExp838657, ht := by decide },
  { original := ⟨66620, by norm_num⟩, p := 838657, hp := Block66560.hp838657, r := 450979, t := 506292, hrt := by decide, hc1 := Block66560.hc1838657, hpExp := Block66560.hpExp838657, ht := by decide },
  { original := ⟨66621, by norm_num⟩, p := 838657, hp := Block66560.hp838657, r := 529394, t := 314233, hrt := by decide, hc1 := Block66560.hc1838657, hpExp := Block66560.hpExp838657, ht := by decide },
  { original := ⟨66622, by norm_num⟩, p := 838667, hp := Block66560.hp838667, r := 570263, t := 243479, hrt := by decide, hc1 := Block66560.hc1838667, hpExp := Block66560.hpExp838667, ht := by decide },
  { original := ⟨66623, by norm_num⟩, p := 838751, hp := Block66560.hp838751, r := 147188, t := 826667, hrt := by decide, hc1 := Block66560.hc1838751, hpExp := Block66560.hpExp838751, ht := by decide },
  { original := ⟨66624, by norm_num⟩, p := 838769, hp := Block66560.hp838769, r := 150609, t := 205367, hrt := by decide, hc1 := Block66560.hc1838769, hpExp := Block66560.hpExp838769, ht := by decide },
  { original := ⟨66625, by norm_num⟩, p := 838769, hp := Block66560.hp838769, r := 690011, t := 398009, hrt := by decide, hc1 := Block66560.hc1838769, hpExp := Block66560.hpExp838769, ht := by decide },
  { original := ⟨66626, by norm_num⟩, p := 838769, hp := Block66560.hp838769, r := 768234, t := 235393, hrt := by decide, hc1 := Block66560.hc1838769, hpExp := Block66560.hpExp838769, ht := by decide },
  { original := ⟨66627, by norm_num⟩, p := 838777, hp := Block66560.hp838777, r := 433753, t := 697859, hrt := by decide, hc1 := Block66560.hc1838777, hpExp := Block66560.hpExp838777, ht := by decide },
  { original := ⟨66628, by norm_num⟩, p := 838781, hp := Block66560.hp838781, r := 5179, t := 664174, hrt := by decide, hc1 := Block66560.hc1838781, hpExp := Block66560.hpExp838781, ht := by decide },
  { original := ⟨66629, by norm_num⟩, p := 838807, hp := Block66560.hp838807, r := 98412, t := 460518, hrt := by decide, hc1 := Block66560.hc1838807, hpExp := Block66560.hpExp838807, ht := by decide },
  { original := ⟨66630, by norm_num⟩, p := 838807, hp := Block66560.hp838807, r := 461726, t := 145876, hrt := by decide, hc1 := Block66560.hc1838807, hpExp := Block66560.hpExp838807, ht := by decide },
  { original := ⟨66631, by norm_num⟩, p := 838807, hp := Block66560.hp838807, r := 557427, t := 232413, hrt := by decide, hc1 := Block66560.hc1838807, hpExp := Block66560.hpExp838807, ht := by decide },
  { original := ⟨66632, by norm_num⟩, p := 838813, hp := Block66560.hp838813, r := 223783, t := 557095, hrt := by decide, hc1 := Block66560.hc1838813, hpExp := Block66560.hpExp838813, ht := by decide },
  { original := ⟨66633, by norm_num⟩, p := 838837, hp := Block66560.hp838837, r := 372929, t := 231274, hrt := by decide, hc1 := Block66560.hc1838837, hpExp := Block66560.hpExp838837, ht := by decide },
  { original := ⟨66634, by norm_num⟩, p := 838837, hp := Block66560.hp838837, r := 451988, t := 25320, hrt := by decide, hc1 := Block66560.hc1838837, hpExp := Block66560.hpExp838837, ht := by decide },
  { original := ⟨66635, by norm_num⟩, p := 838837, hp := Block66560.hp838837, r := 521586, t := 582243, hrt := by decide, hc1 := Block66560.hc1838837, hpExp := Block66560.hpExp838837, ht := by decide },
  { original := ⟨66636, by norm_num⟩, p := 838889, hp := Block66560.hp838889, r := 613792, t := 544360, hrt := by decide, hc1 := Block66560.hc1838889, hpExp := Block66560.hpExp838889, ht := by decide },
  { original := ⟨66637, by norm_num⟩, p := 838909, hp := Block66560.hp838909, r := 131486, t := 794372, hrt := by decide, hc1 := Block66560.hc1838909, hpExp := Block66560.hpExp838909, ht := by decide },
  { original := ⟨66638, by norm_num⟩, p := 838913, hp := Block66560.hp838913, r := 463408, t := 244886, hrt := by decide, hc1 := Block66560.hc1838913, hpExp := Block66560.hpExp838913, ht := by decide },
  { original := ⟨66639, by norm_num⟩, p := 838919, hp := Block66560.hp838919, r := 225371, t := 414098, hrt := by decide, hc1 := Block66560.hc1838919, hpExp := Block66560.hpExp838919, ht := by decide },
  { original := ⟨66640, by norm_num⟩, p := 838919, hp := Block66560.hp838919, r := 522832, t := 717637, hrt := by decide, hc1 := Block66560.hc1838919, hpExp := Block66560.hpExp838919, ht := by decide },
  { original := ⟨66641, by norm_num⟩, p := 838919, hp := Block66560.hp838919, r := 670872, t := 546103, hrt := by decide, hc1 := Block66560.hc1838919, hpExp := Block66560.hpExp838919, ht := by decide },
  { original := ⟨66642, by norm_num⟩, p := 838927, hp := Block66560.hp838927, r := 551816, t := 230518, hrt := by decide, hc1 := Block66560.hc1838927, hpExp := Block66560.hpExp838927, ht := by decide },
  { original := ⟨66643, by norm_num⟩, p := 838931, hp := Block66560.hp838931, r := 29306, t := 95858, hrt := by decide, hc1 := Block66560.hc1838931, hpExp := Block66560.hpExp838931, ht := by decide },
  { original := ⟨66644, by norm_num⟩, p := 838931, hp := Block66560.hp838931, r := 79737, t := 203085, hrt := by decide, hc1 := Block66560.hc1838931, hpExp := Block66560.hpExp838931, ht := by decide },
  { original := ⟨66645, by norm_num⟩, p := 838931, hp := Block66560.hp838931, r := 622592, t := 539988, hrt := by decide, hc1 := Block66560.hc1838931, hpExp := Block66560.hpExp838931, ht := by decide },
  { original := ⟨66646, by norm_num⟩, p := 838939, hp := Block66560.hp838939, r := 4339, t := 730914, hrt := by decide, hc1 := Block66560.hc1838939, hpExp := Block66560.hpExp838939, ht := by decide },
  { original := ⟨66647, by norm_num⟩, p := 838949, hp := Block66560.hp838949, r := 187530, t := 517457, hrt := by decide, hc1 := Block66560.hc1838949, hpExp := Block66560.hpExp838949, ht := by decide },
  { original := ⟨66648, by norm_num⟩, p := 838951, hp := Block66560.hp838951, r := 216513, t := 537057, hrt := by decide, hc1 := Block66560.hc1838951, hpExp := Block66560.hpExp838951, ht := by decide },
  { original := ⟨66649, by norm_num⟩, p := 838963, hp := Block66560.hp838963, r := 642293, t := 802033, hrt := by decide, hc1 := Block66560.hc1838963, hpExp := Block66560.hpExp838963, ht := by decide },
  { original := ⟨66650, by norm_num⟩, p := 838969, hp := Block66560.hp838969, r := 288537, t := 20492, hrt := by decide, hc1 := Block66560.hc1838969, hpExp := Block66560.hpExp838969, ht := by decide },
  { original := ⟨66651, by norm_num⟩, p := 838969, hp := Block66560.hp838969, r := 526685, t := 703218, hrt := by decide, hc1 := Block66560.hc1838969, hpExp := Block66560.hpExp838969, ht := by decide },
  { original := ⟨66652, by norm_num⟩, p := 838969, hp := Block66560.hp838969, r := 678312, t := 115259, hrt := by decide, hc1 := Block66560.hc1838969, hpExp := Block66560.hpExp838969, ht := by decide },
  { original := ⟨66653, by norm_num⟩, p := 838991, hp := Block66560.hp838991, r := 382628, t := 543790, hrt := by decide, hc1 := Block66560.hc1838991, hpExp := Block66560.hpExp838991, ht := by decide },
  { original := ⟨66654, by norm_num⟩, p := 839071, hp := Block66560.hp839071, r := 105723, t := 757723, hrt := by decide, hc1 := Block66560.hc1839071, hpExp := Block66560.hpExp839071, ht := by decide },
  { original := ⟨66655, by norm_num⟩, p := 839087, hp := Block66560.hp839087, r := 128367, t := 71287, hrt := by decide, hc1 := Block66560.hc1839087, hpExp := Block66560.hpExp839087, ht := by decide },
  { original := ⟨66656, by norm_num⟩, p := 839087, hp := Block66560.hp839087, r := 299077, t := 420190, hrt := by decide, hc1 := Block66560.hc1839087, hpExp := Block66560.hpExp839087, ht := by decide },
  { original := ⟨66657, by norm_num⟩, p := 839087, hp := Block66560.hp839087, r := 422952, t := 347610, hrt := by decide, hc1 := Block66560.hc1839087, hpExp := Block66560.hpExp839087, ht := by decide },
  { original := ⟨66658, by norm_num⟩, p := 839131, hp := Block66560.hp839131, r := 150367, t := 89641, hrt := by decide, hc1 := Block66560.hc1839131, hpExp := Block66560.hpExp839131, ht := by decide },
  { original := ⟨66659, by norm_num⟩, p := 839131, hp := Block66560.hp839131, r := 386344, t := 758207, hrt := by decide, hc1 := Block66560.hc1839131, hpExp := Block66560.hpExp839131, ht := by decide },
  { original := ⟨66660, by norm_num⟩, p := 839131, hp := Block66560.hp839131, r := 509279, t := 830414, hrt := by decide, hc1 := Block66560.hc1839131, hpExp := Block66560.hpExp839131, ht := by decide },
  { original := ⟨66661, by norm_num⟩, p := 839161, hp := Block66560.hp839161, r := 714122, t := 559781, hrt := by decide, hc1 := Block66560.hc1839161, hpExp := Block66560.hpExp839161, ht := by decide },
  { original := ⟨66662, by norm_num⟩, p := 839227, hp := Block66560.hp839227, r := 49210, t := 722180, hrt := by decide, hc1 := Block66560.hc1839227, hpExp := Block66560.hpExp839227, ht := by decide },
  { original := ⟨66663, by norm_num⟩, p := 839227, hp := Block66560.hp839227, r := 390732, t := 764684, hrt := by decide, hc1 := Block66560.hc1839227, hpExp := Block66560.hpExp839227, ht := by decide },
  { original := ⟨66664, by norm_num⟩, p := 839227, hp := Block66560.hp839227, r := 602718, t := 191590, hrt := by decide, hc1 := Block66560.hc1839227, hpExp := Block66560.hpExp839227, ht := by decide },
  { original := ⟨66665, by norm_num⟩, p := 839261, hp := Block66560.hp839261, r := 587466, t := 249611, hrt := by decide, hc1 := Block66560.hc1839261, hpExp := Block66560.hpExp839261, ht := by decide },
  { original := ⟨66666, by norm_num⟩, p := 839269, hp := Block66560.hp839269, r := 96584, t := 254019, hrt := by decide, hc1 := Block66560.hc1839269, hpExp := Block66560.hpExp839269, ht := by decide },
  { original := ⟨66667, by norm_num⟩, p := 839269, hp := Block66560.hp839269, r := 258287, t := 403807, hrt := by decide, hc1 := Block66560.hc1839269, hpExp := Block66560.hpExp839269, ht := by decide },
  { original := ⟨66668, by norm_num⟩, p := 839269, hp := Block66560.hp839269, r := 469168, t := 181443, hrt := by decide, hc1 := Block66560.hc1839269, hpExp := Block66560.hpExp839269, ht := by decide },
  { original := ⟨66669, by norm_num⟩, p := 839323, hp := Block66560.hp839323, r := 789805, t := 364689, hrt := by decide, hc1 := Block66560.hc1839323, hpExp := Block66560.hpExp839323, ht := by decide },
  { original := ⟨66670, by norm_num⟩, p := 839351, hp := Block66560.hp839351, r := 548635, t := 649797, hrt := by decide, hc1 := Block66560.hc1839351, hpExp := Block66560.hpExp839351, ht := by decide },
  { original := ⟨66671, by norm_num⟩, p := 839369, hp := Block66560.hp839369, r := 680924, t := 47473, hrt := by decide, hc1 := Block66560.hc1839369, hpExp := Block66560.hpExp839369, ht := by decide },
  { original := ⟨66672, by norm_num⟩, p := 839381, hp := Block66560.hp839381, r := 176244, t := 417554, hrt := by decide, hc1 := Block66560.hc1839381, hpExp := Block66560.hpExp839381, ht := by decide },
  { original := ⟨66673, by norm_num⟩, p := 839381, hp := Block66560.hp839381, r := 283579, t := 262187, hrt := by decide, hc1 := Block66560.hc1839381, hpExp := Block66560.hpExp839381, ht := by decide },
  { original := ⟨66674, by norm_num⟩, p := 839381, hp := Block66560.hp839381, r := 765278, t := 159640, hrt := by decide, hc1 := Block66560.hc1839381, hpExp := Block66560.hpExp839381, ht := by decide },
  { original := ⟨66675, by norm_num⟩, p := 839413, hp := Block66560.hp839413, r := 128732, t := 602451, hrt := by decide, hc1 := Block66560.hc1839413, hpExp := Block66560.hpExp839413, ht := by decide },
  { original := ⟨66676, by norm_num⟩, p := 839413, hp := Block66560.hp839413, r := 489282, t := 73254, hrt := by decide, hc1 := Block66560.hc1839413, hpExp := Block66560.hpExp839413, ht := by decide },
  { original := ⟨66677, by norm_num⟩, p := 839413, hp := Block66560.hp839413, r := 594878, t := 163708, hrt := by decide, hc1 := Block66560.hc1839413, hpExp := Block66560.hpExp839413, ht := by decide },
  { original := ⟨66678, by norm_num⟩, p := 839429, hp := Block66560.hp839429, r := 533730, t := 804192, hrt := by decide, hc1 := Block66560.hc1839429, hpExp := Block66560.hpExp839429, ht := by decide },
  { original := ⟨66679, by norm_num⟩, p := 839441, hp := Block66560.hp839441, r := 766507, t := 690648, hrt := by decide, hc1 := Block66560.hc1839441, hpExp := Block66560.hpExp839441, ht := by decide },
  { original := ⟨66680, by norm_num⟩, p := 839453, hp := Block66560.hp839453, r := 640251, t := 826270, hrt := by decide, hc1 := Block66560.hc1839453, hpExp := Block66560.hpExp839453, ht := by decide },
  { original := ⟨66681, by norm_num⟩, p := 839473, hp := Block66560.hp839473, r := 29827, t := 790981, hrt := by decide, hc1 := Block66560.hc1839473, hpExp := Block66560.hpExp839473, ht := by decide },
  { original := ⟨66682, by norm_num⟩, p := 839483, hp := Block66560.hp839483, r := 644542, t := 276254, hrt := by decide, hc1 := Block66560.hc1839483, hpExp := Block66560.hpExp839483, ht := by decide },
  { original := ⟨66683, by norm_num⟩, p := 839491, hp := Block66560.hp839491, r := 262624, t := 581885, hrt := by decide, hc1 := Block66560.hc1839491, hpExp := Block66560.hpExp839491, ht := by decide },
  { original := ⟨66684, by norm_num⟩, p := 839491, hp := Block66560.hp839491, r := 428143, t := 524335, hrt := by decide, hc1 := Block66560.hc1839491, hpExp := Block66560.hpExp839491, ht := by decide },
  { original := ⟨66685, by norm_num⟩, p := 839491, hp := Block66560.hp839491, r := 581233, t := 572762, hrt := by decide, hc1 := Block66560.hc1839491, hpExp := Block66560.hpExp839491, ht := by decide },
  { original := ⟨66686, by norm_num⟩, p := 839497, hp := Block66560.hp839497, r := 342664, t := 329192, hrt := by decide, hc1 := Block66560.hc1839497, hpExp := Block66560.hpExp839497, ht := by decide },
  { original := ⟨66687, by norm_num⟩, p := 839539, hp := Block66560.hp839539, r := 612445, t := 700895, hrt := by decide, hc1 := Block66560.hc1839539, hpExp := Block66560.hpExp839539, ht := by decide },
  { original := ⟨66688, by norm_num⟩, p := 839551, hp := Block66560.hp839551, r := 598610, t := 67170, hrt := by decide, hc1 := Block66560.hc1839551, hpExp := Block66560.hpExp839551, ht := by decide },
  { original := ⟨66689, by norm_num⟩, p := 839563, hp := Block66560.hp839563, r := 126907, t := 62828, hrt := by decide, hc1 := Block66560.hc1839563, hpExp := Block66560.hpExp839563, ht := by decide },
  { original := ⟨66690, by norm_num⟩, p := 839563, hp := Block66560.hp839563, r := 295684, t := 780220, hrt := by decide, hc1 := Block66560.hc1839563, hpExp := Block66560.hpExp839563, ht := by decide },
  { original := ⟨66691, by norm_num⟩, p := 839563, hp := Block66560.hp839563, r := 765366, t := 836078, hrt := by decide, hc1 := Block66560.hc1839563, hpExp := Block66560.hpExp839563, ht := by decide },
  { original := ⟨66692, by norm_num⟩, p := 839599, hp := Block66560.hp839599, r := 839552, t := 650557, hrt := by decide, hc1 := Block66560.hc1839599, hpExp := Block66560.hpExp839599, ht := by decide },
  { original := ⟨66693, by norm_num⟩, p := 839603, hp := Block66560.hp839603, r := 59876, t := 132354, hrt := by decide, hc1 := Block66560.hc1839603, hpExp := Block66560.hpExp839603, ht := by decide },
  { original := ⟨66694, by norm_num⟩, p := 839603, hp := Block66560.hp839603, r := 384377, t := 50916, hrt := by decide, hc1 := Block66560.hc1839603, hpExp := Block66560.hpExp839603, ht := by decide },
  { original := ⟨66695, by norm_num⟩, p := 839603, hp := Block66560.hp839603, r := 769830, t := 656333, hrt := by decide, hc1 := Block66560.hc1839603, hpExp := Block66560.hpExp839603, ht := by decide },
  { original := ⟨66696, by norm_num⟩, p := 839609, hp := Block66560.hp839609, r := 718677, t := 120148, hrt := by decide, hc1 := Block66560.hc1839609, hpExp := Block66560.hpExp839609, ht := by decide },
  { original := ⟨66697, by norm_num⟩, p := 839617, hp := Block66560.hp839617, r := 280500, t := 36174, hrt := by decide, hc1 := Block66560.hc1839617, hpExp := Block66560.hpExp839617, ht := by decide },
  { original := ⟨66698, by norm_num⟩, p := 839617, hp := Block66560.hp839617, r := 508263, t := 447272, hrt := by decide, hc1 := Block66560.hc1839617, hpExp := Block66560.hpExp839617, ht := by decide },
  { original := ⟨66699, by norm_num⟩, p := 839617, hp := Block66560.hp839617, r := 619352, t := 356171, hrt := by decide, hc1 := Block66560.hc1839617, hpExp := Block66560.hpExp839617, ht := by decide },
  { original := ⟨66700, by norm_num⟩, p := 839621, hp := Block66560.hp839621, r := 245458, t := 557990, hrt := by decide, hc1 := Block66560.hc1839621, hpExp := Block66560.hpExp839621, ht := by decide },
  { original := ⟨66701, by norm_num⟩, p := 839621, hp := Block66560.hp839621, r := 256725, t := 401227, hrt := by decide, hc1 := Block66560.hc1839621, hpExp := Block66560.hpExp839621, ht := by decide },
  { original := ⟨66702, by norm_num⟩, p := 839621, hp := Block66560.hp839621, r := 587843, t := 720025, hrt := by decide, hc1 := Block66560.hc1839621, hpExp := Block66560.hpExp839621, ht := by decide },
  { original := ⟨66703, by norm_num⟩, p := 839633, hp := Block66560.hp839633, r := 117902, t := 80035, hrt := by decide, hc1 := Block66560.hc1839633, hpExp := Block66560.hpExp839633, ht := by decide },
  { original := ⟨66704, by norm_num⟩, p := 839651, hp := Block66560.hp839651, r := 42028, t := 585116, hrt := by decide, hc1 := Block66560.hc1839651, hpExp := Block66560.hpExp839651, ht := by decide },
  { original := ⟨66705, by norm_num⟩, p := 839653, hp := Block66560.hp839653, r := 523903, t := 783332, hrt := by decide, hc1 := Block66560.hc1839653, hpExp := Block66560.hpExp839653, ht := by decide },
  { original := ⟨66706, by norm_num⟩, p := 839669, hp := Block66560.hp839669, r := 221216, t := 674091, hrt := by decide, hc1 := Block66560.hc1839669, hpExp := Block66560.hpExp839669, ht := by decide },
  { original := ⟨66707, by norm_num⟩, p := 839731, hp := Block66560.hp839731, r := 42165, t := 50087, hrt := by decide, hc1 := Block66560.hc1839731, hpExp := Block66560.hpExp839731, ht := by decide },
  { original := ⟨66708, by norm_num⟩, p := 839767, hp := Block66560.hp839767, r := 366329, t := 342249, hrt := by decide, hc1 := Block66560.hc1839767, hpExp := Block66560.hpExp839767, ht := by decide },
  { original := ⟨66709, by norm_num⟩, p := 839767, hp := Block66560.hp839767, r := 664693, t := 453472, hrt := by decide, hc1 := Block66560.hc1839767, hpExp := Block66560.hpExp839767, ht := by decide },
  { original := ⟨66710, by norm_num⟩, p := 839767, hp := Block66560.hp839767, r := 736198, t := 44046, hrt := by decide, hc1 := Block66560.hc1839767, hpExp := Block66560.hpExp839767, ht := by decide },
  { original := ⟨66711, by norm_num⟩, p := 839771, hp := Block66560.hp839771, r := 276816, t := 647116, hrt := by decide, hc1 := Block66560.hc1839771, hpExp := Block66560.hpExp839771, ht := by decide },
  { original := ⟨66712, by norm_num⟩, p := 839791, hp := Block66560.hp839791, r := 629195, t := 472581, hrt := by decide, hc1 := Block66560.hc1839791, hpExp := Block66560.hpExp839791, ht := by decide },
  { original := ⟨66713, by norm_num⟩, p := 839837, hp := Block66560.hp839837, r := 562310, t := 184533, hrt := by decide, hc1 := Block66560.hc1839837, hpExp := Block66560.hpExp839837, ht := by decide },
  { original := ⟨66714, by norm_num⟩, p := 839873, hp := Block66560.hp839873, r := 316241, t := 341299, hrt := by decide, hc1 := Block66560.hc1839873, hpExp := Block66560.hpExp839873, ht := by decide },
  { original := ⟨66715, by norm_num⟩, p := 839879, hp := Block66560.hp839879, r := 531764, t := 580761, hrt := by decide, hc1 := Block66560.hc1839879, hpExp := Block66560.hpExp839879, ht := by decide },
  { original := ⟨66716, by norm_num⟩, p := 839887, hp := Block66560.hp839887, r := 218785, t := 403720, hrt := by decide, hc1 := Block66560.hc1839887, hpExp := Block66560.hpExp839887, ht := by decide },
  { original := ⟨66717, by norm_num⟩, p := 839899, hp := Block66560.hp839899, r := 723771, t := 376724, hrt := by decide, hc1 := Block66560.hc1839899, hpExp := Block66560.hpExp839899, ht := by decide },
  { original := ⟨66718, by norm_num⟩, p := 839903, hp := Block66560.hp839903, r := 222847, t := 349640, hrt := by decide, hc1 := Block66560.hc1839903, hpExp := Block66560.hpExp839903, ht := by decide },
  { original := ⟨66719, by norm_num⟩, p := 839903, hp := Block66560.hp839903, r := 331970, t := 199595, hrt := by decide, hc1 := Block66560.hc1839903, hpExp := Block66560.hpExp839903, ht := by decide },
  { original := ⟨66720, by norm_num⟩, p := 839903, hp := Block66560.hp839903, r := 473370, t := 290668, hrt := by decide, hc1 := Block66560.hc1839903, hpExp := Block66560.hpExp839903, ht := by decide },
  { original := ⟨66721, by norm_num⟩, p := 839921, hp := Block66560.hp839921, r := 97675, t := 399456, hrt := by decide, hc1 := Block66560.hc1839921, hpExp := Block66560.hpExp839921, ht := by decide },
  { original := ⟨66722, by norm_num⟩, p := 839921, hp := Block66560.hp839921, r := 499347, t := 19540, hrt := by decide, hc1 := Block66560.hc1839921, hpExp := Block66560.hpExp839921, ht := by decide },
  { original := ⟨66723, by norm_num⟩, p := 839921, hp := Block66560.hp839921, r := 777801, t := 420925, hrt := by decide, hc1 := Block66560.hc1839921, hpExp := Block66560.hpExp839921, ht := by decide },
  { original := ⟨66724, by norm_num⟩, p := 839959, hp := Block66560.hp839959, r := 394944, t := 262280, hrt := by decide, hc1 := Block66560.hc1839959, hpExp := Block66560.hpExp839959, ht := by decide },
  { original := ⟨66725, by norm_num⟩, p := 839981, hp := Block66560.hp839981, r := 627364, t := 345123, hrt := by decide, hc1 := Block66560.hc1839981, hpExp := Block66560.hpExp839981, ht := by decide },
  { original := ⟨66726, by norm_num⟩, p := 840023, hp := Block66560.hp840023, r := 307961, t := 571747, hrt := by decide, hc1 := Block66560.hc1840023, hpExp := Block66560.hpExp840023, ht := by decide },
  { original := ⟨66727, by norm_num⟩, p := 840023, hp := Block66560.hp840023, r := 633122, t := 236043, hrt := by decide, hc1 := Block66560.hc1840023, hpExp := Block66560.hpExp840023, ht := by decide },
  { original := ⟨66728, by norm_num⟩, p := 840023, hp := Block66560.hp840023, r := 778549, t := 32233, hrt := by decide, hc1 := Block66560.hc1840023, hpExp := Block66560.hpExp840023, ht := by decide },
  { original := ⟨66729, by norm_num⟩, p := 840053, hp := Block66560.hp840053, r := 263245, t := 99056, hrt := by decide, hc1 := Block66560.hc1840053, hpExp := Block66560.hpExp840053, ht := by decide },
  { original := ⟨66730, by norm_num⟩, p := 840053, hp := Block66560.hp840053, r := 415724, t := 829498, hrt := by decide, hc1 := Block66560.hc1840053, hpExp := Block66560.hpExp840053, ht := by decide },
  { original := ⟨66731, by norm_num⟩, p := 840053, hp := Block66560.hp840053, r := 569448, t := 751552, hrt := by decide, hc1 := Block66560.hc1840053, hpExp := Block66560.hpExp840053, ht := by decide },
  { original := ⟨66732, by norm_num⟩, p := 840067, hp := Block66560.hp840067, r := 511554, t := 488096, hrt := by decide, hc1 := Block66560.hc1840067, hpExp := Block66560.hpExp840067, ht := by decide },
  { original := ⟨66733, by norm_num⟩, p := 840083, hp := Block66560.hp840083, r := 771896, t := 301113, hrt := by decide, hc1 := Block66560.hc1840083, hpExp := Block66560.hpExp840083, ht := by decide },
  { original := ⟨66734, by norm_num⟩, p := 840109, hp := Block66560.hp840109, r := 612067, t := 801978, hrt := by decide, hc1 := Block66560.hc1840109, hpExp := Block66560.hpExp840109, ht := by decide },
  { original := ⟨66735, by norm_num⟩, p := 840137, hp := Block66560.hp840137, r := 737163, t := 163797, hrt := by decide, hc1 := Block66560.hc1840137, hpExp := Block66560.hpExp840137, ht := by decide },
  { original := ⟨66736, by norm_num⟩, p := 840163, hp := Block66560.hp840163, r := 208284, t := 276379, hrt := by decide, hc1 := Block66560.hc1840163, hpExp := Block66560.hpExp840163, ht := by decide },
  { original := ⟨66737, by norm_num⟩, p := 840197, hp := Block66560.hp840197, r := 528815, t := 308850, hrt := by decide, hc1 := Block66560.hc1840197, hpExp := Block66560.hpExp840197, ht := by decide },
  { original := ⟨66738, by norm_num⟩, p := 840223, hp := Block66560.hp840223, r := 318126, t := 824149, hrt := by decide, hc1 := Block66560.hc1840223, hpExp := Block66560.hpExp840223, ht := by decide },
  { original := ⟨66739, by norm_num⟩, p := 840223, hp := Block66560.hp840223, r := 793533, t := 60020, hrt := by decide, hc1 := Block66560.hc1840223, hpExp := Block66560.hpExp840223, ht := by decide },
  { original := ⟨66740, by norm_num⟩, p := 840223, hp := Block66560.hp840223, r := 834531, t := 796277, hrt := by decide, hc1 := Block66560.hc1840223, hpExp := Block66560.hpExp840223, ht := by decide },
  { original := ⟨66741, by norm_num⟩, p := 840239, hp := Block66560.hp840239, r := 634800, t := 123663, hrt := by decide, hc1 := Block66560.hc1840239, hpExp := Block66560.hpExp840239, ht := by decide },
  { original := ⟨66742, by norm_num⟩, p := 840253, hp := Block66560.hp840253, r := 131731, t := 339112, hrt := by decide, hc1 := Block66560.hc1840253, hpExp := Block66560.hpExp840253, ht := by decide },
  { original := ⟨66743, by norm_num⟩, p := 840253, hp := Block66560.hp840253, r := 298660, t := 242605, hrt := by decide, hc1 := Block66560.hc1840253, hpExp := Block66560.hpExp840253, ht := by decide },
  { original := ⟨66744, by norm_num⟩, p := 840253, hp := Block66560.hp840253, r := 409148, t := 258536, hrt := by decide, hc1 := Block66560.hc1840253, hpExp := Block66560.hpExp840253, ht := by decide },
  { original := ⟨66745, by norm_num⟩, p := 840269, hp := Block66560.hp840269, r := 122136, t := 794575, hrt := by decide, hc1 := Block66560.hc1840269, hpExp := Block66560.hpExp840269, ht := by decide },
  { original := ⟨66746, by norm_num⟩, p := 840269, hp := Block66560.hp840269, r := 581985, t := 732702, hrt := by decide, hc1 := Block66560.hc1840269, hpExp := Block66560.hpExp840269, ht := by decide },
  { original := ⟨66747, by norm_num⟩, p := 840269, hp := Block66560.hp840269, r := 623137, t := 153261, hrt := by decide, hc1 := Block66560.hc1840269, hpExp := Block66560.hpExp840269, ht := by decide },
  { original := ⟨66748, by norm_num⟩, p := 840277, hp := Block66560.hp840277, r := 141889, t := 114907, hrt := by decide, hc1 := Block66560.hc1840277, hpExp := Block66560.hpExp840277, ht := by decide },
  { original := ⟨66749, by norm_num⟩, p := 840277, hp := Block66560.hp840277, r := 209740, t := 749184, hrt := by decide, hc1 := Block66560.hc1840277, hpExp := Block66560.hpExp840277, ht := by decide },
  { original := ⟨66750, by norm_num⟩, p := 840277, hp := Block66560.hp840277, r := 511360, t := 816463, hrt := by decide, hc1 := Block66560.hc1840277, hpExp := Block66560.hpExp840277, ht := by decide },
  { original := ⟨66751, by norm_num⟩, p := 840289, hp := Block66560.hp840289, r := 596102, t := 97171, hrt := by decide, hc1 := Block66560.hc1840289, hpExp := Block66560.hpExp840289, ht := by decide },
  { original := ⟨66752, by norm_num⟩, p := 840299, hp := Block66560.hp840299, r := 729916, t := 42413, hrt := by decide, hc1 := Block66560.hc1840299, hpExp := Block66560.hpExp840299, ht := by decide },
  { original := ⟨66753, by norm_num⟩, p := 840319, hp := Block66560.hp840319, r := 610339, t := 271838, hrt := by decide, hc1 := Block66560.hc1840319, hpExp := Block66560.hpExp840319, ht := by decide },
  { original := ⟨66754, by norm_num⟩, p := 840331, hp := Block66560.hp840331, r := 703603, t := 55720, hrt := by decide, hc1 := Block66560.hc1840331, hpExp := Block66560.hpExp840331, ht := by decide },
  { original := ⟨66755, by norm_num⟩, p := 840353, hp := Block66560.hp840353, r := 194197, t := 625570, hrt := by decide, hc1 := Block66560.hc1840353, hpExp := Block66560.hpExp840353, ht := by decide },
  { original := ⟨66756, by norm_num⟩, p := 840439, hp := Block66560.hp840439, r := 59498, t := 757821, hrt := by decide, hc1 := Block66560.hc1840439, hpExp := Block66560.hpExp840439, ht := by decide },
  { original := ⟨66757, by norm_num⟩, p := 840451, hp := Block66560.hp840451, r := 14814, t := 298784, hrt := by decide, hc1 := Block66560.hc1840451, hpExp := Block66560.hpExp840451, ht := by decide },
  { original := ⟨66758, by norm_num⟩, p := 840451, hp := Block66560.hp840451, r := 550191, t := 619907, hrt := by decide, hc1 := Block66560.hc1840451, hpExp := Block66560.hpExp840451, ht := by decide },
  { original := ⟨66759, by norm_num⟩, p := 840451, hp := Block66560.hp840451, r := 666619, t := 762211, hrt := by decide, hc1 := Block66560.hc1840451, hpExp := Block66560.hpExp840451, ht := by decide },
  { original := ⟨66760, by norm_num⟩, p := 840457, hp := Block66560.hp840457, r := 25995, t := 184328, hrt := by decide, hc1 := Block66560.hc1840457, hpExp := Block66560.hpExp840457, ht := by decide },
  { original := ⟨66761, by norm_num⟩, p := 840467, hp := Block66560.hp840467, r := 606030, t := 243391, hrt := by decide, hc1 := Block66560.hc1840467, hpExp := Block66560.hpExp840467, ht := by decide },
  { original := ⟨66762, by norm_num⟩, p := 840473, hp := Block66560.hp840473, r := 571177, t := 627358, hrt := by decide, hc1 := Block66560.hc1840473, hpExp := Block66560.hpExp840473, ht := by decide },
  { original := ⟨66763, by norm_num⟩, p := 840491, hp := Block66560.hp840491, r := 29533, t := 5875, hrt := by decide, hc1 := Block66560.hc1840491, hpExp := Block66560.hpExp840491, ht := by decide },
  { original := ⟨66764, by norm_num⟩, p := 840523, hp := Block66560.hp840523, r := 13319, t := 549161, hrt := by decide, hc1 := Block66560.hc1840523, hpExp := Block66560.hpExp840523, ht := by decide },
  { original := ⟨66765, by norm_num⟩, p := 840523, hp := Block66560.hp840523, r := 641777, t := 674969, hrt := by decide, hc1 := Block66560.hc1840523, hpExp := Block66560.hpExp840523, ht := by decide },
  { original := ⟨66766, by norm_num⟩, p := 840523, hp := Block66560.hp840523, r := 733013, t := 456916, hrt := by decide, hc1 := Block66560.hc1840523, hpExp := Block66560.hpExp840523, ht := by decide },
  { original := ⟨66767, by norm_num⟩, p := 840547, hp := Block66560.hp840547, r := 261455, t := 419646, hrt := by decide, hc1 := Block66560.hc1840547, hpExp := Block66560.hpExp840547, ht := by decide },
  { original := ⟨66768, by norm_num⟩, p := 840571, hp := Block66560.hp840571, r := 291768, t := 787586, hrt := by decide, hc1 := Block66560.hc1840571, hpExp := Block66560.hpExp840571, ht := by decide },
  { original := ⟨66769, by norm_num⟩, p := 840571, hp := Block66560.hp840571, r := 592654, t := 425966, hrt := by decide, hc1 := Block66560.hc1840571, hpExp := Block66560.hpExp840571, ht := by decide },
  { original := ⟨66770, by norm_num⟩, p := 840571, hp := Block66560.hp840571, r := 835524, t := 467590, hrt := by decide, hc1 := Block66560.hc1840571, hpExp := Block66560.hpExp840571, ht := by decide },
  { original := ⟨66771, by norm_num⟩, p := 840589, hp := Block66560.hp840589, r := 301817, t := 166362, hrt := by decide, hc1 := Block66560.hc1840589, hpExp := Block66560.hpExp840589, ht := by decide },
  { original := ⟨66772, by norm_num⟩, p := 840643, hp := Block66560.hp840643, r := 685296, t := 128323, hrt := by decide, hc1 := Block66560.hc1840643, hpExp := Block66560.hpExp840643, ht := by decide },
  { original := ⟨66773, by norm_num⟩, p := 840661, hp := Block66560.hp840661, r := 430356, t := 524066, hrt := by decide, hc1 := Block66560.hc1840661, hpExp := Block66560.hpExp840661, ht := by decide },
  { original := ⟨66774, by norm_num⟩, p := 840661, hp := Block66560.hp840661, r := 527299, t := 743589, hrt := by decide, hc1 := Block66560.hc1840661, hpExp := Block66560.hpExp840661, ht := by decide },
  { original := ⟨66775, by norm_num⟩, p := 840661, hp := Block66560.hp840661, r := 632963, t := 413667, hrt := by decide, hc1 := Block66560.hc1840661, hpExp := Block66560.hpExp840661, ht := by decide },
  { original := ⟨66776, by norm_num⟩, p := 840703, hp := Block66560.hp840703, r := 747087, t := 266631, hrt := by decide, hc1 := Block66560.hc1840703, hpExp := Block66560.hpExp840703, ht := by decide },
  { original := ⟨66777, by norm_num⟩, p := 840709, hp := Block66560.hp840709, r := 575325, t := 315209, hrt := by decide, hc1 := Block66560.hc1840709, hpExp := Block66560.hpExp840709, ht := by decide },
  { original := ⟨66778, by norm_num⟩, p := 840713, hp := Block66560.hp840713, r := 525483, t := 66687, hrt := by decide, hc1 := Block66560.hc1840713, hpExp := Block66560.hpExp840713, ht := by decide },
  { original := ⟨66779, by norm_num⟩, p := 840757, hp := Block66560.hp840757, r := 806880, t := 701182, hrt := by decide, hc1 := Block66560.hc1840757, hpExp := Block66560.hpExp840757, ht := by decide },
  { original := ⟨66780, by norm_num⟩, p := 840761, hp := Block66560.hp840761, r := 22063, t := 268793, hrt := by decide, hc1 := Block66560.hc1840761, hpExp := Block66560.hpExp840761, ht := by decide },
  { original := ⟨66781, by norm_num⟩, p := 840761, hp := Block66560.hp840761, r := 524698, t := 381473, hrt := by decide, hc1 := Block66560.hc1840761, hpExp := Block66560.hpExp840761, ht := by decide },
  { original := ⟨66782, by norm_num⟩, p := 840761, hp := Block66560.hp840761, r := 807466, t := 190495, hrt := by decide, hc1 := Block66560.hc1840761, hpExp := Block66560.hpExp840761, ht := by decide },
  { original := ⟨66783, by norm_num⟩, p := 840767, hp := Block66560.hp840767, r := 578342, t := 113446, hrt := by decide, hc1 := Block66560.hc1840767, hpExp := Block66560.hpExp840767, ht := by decide },
  { original := ⟨66784, by norm_num⟩, p := 840817, hp := Block66560.hp840817, r := 346809, t := 820507, hrt := by decide, hc1 := Block66560.hc1840817, hpExp := Block66560.hpExp840817, ht := by decide },
  { original := ⟨66785, by norm_num⟩, p := 840821, hp := Block66560.hp840821, r := 147429, t := 389150, hrt := by decide, hc1 := Block66560.hc1840821, hpExp := Block66560.hpExp840821, ht := by decide },
  { original := ⟨66786, by norm_num⟩, p := 840839, hp := Block66560.hp840839, r := 349720, t := 411806, hrt := by decide, hc1 := Block66560.hc1840839, hpExp := Block66560.hpExp840839, ht := by decide },
  { original := ⟨66787, by norm_num⟩, p := 840863, hp := Block66560.hp840863, r := 424314, t := 812883, hrt := by decide, hc1 := Block66560.hc1840863, hpExp := Block66560.hpExp840863, ht := by decide },
  { original := ⟨66788, by norm_num⟩, p := 840907, hp := Block66560.hp840907, r := 175706, t := 799695, hrt := by decide, hc1 := Block66560.hc1840907, hpExp := Block66560.hpExp840907, ht := by decide },
  { original := ⟨66789, by norm_num⟩, p := 840907, hp := Block66560.hp840907, r := 584557, t := 64940, hrt := by decide, hc1 := Block66560.hc1840907, hpExp := Block66560.hpExp840907, ht := by decide },
  { original := ⟨66790, by norm_num⟩, p := 840907, hp := Block66560.hp840907, r := 753998, t := 817179, hrt := by decide, hc1 := Block66560.hc1840907, hpExp := Block66560.hpExp840907, ht := by decide },
  { original := ⟨66791, by norm_num⟩, p := 840911, hp := Block66560.hp840911, r := 396307, t := 692375, hrt := by decide, hc1 := Block66560.hc1840911, hpExp := Block66560.hpExp840911, ht := by decide },
  { original := ⟨66792, by norm_num⟩, p := 840923, hp := Block66560.hp840923, r := 34843, t := 378019, hrt := by decide, hc1 := Block66560.hc1840923, hpExp := Block66560.hpExp840923, ht := by decide },
  { original := ⟨66793, by norm_num⟩, p := 840941, hp := Block66560.hp840941, r := 653265, t := 617489, hrt := by decide, hc1 := Block66560.hc1840941, hpExp := Block66560.hpExp840941, ht := by decide },
  { original := ⟨66794, by norm_num⟩, p := 840943, hp := Block66560.hp840943, r := 550839, t := 279221, hrt := by decide, hc1 := Block66560.hc1840943, hpExp := Block66560.hpExp840943, ht := by decide },
  { original := ⟨66795, by norm_num⟩, p := 840979, hp := Block66560.hp840979, r := 578265, t := 372264, hrt := by decide, hc1 := Block66560.hc1840979, hpExp := Block66560.hpExp840979, ht := by decide },
  { original := ⟨66796, by norm_num⟩, p := 840989, hp := Block66560.hp840989, r := 17438, t := 488891, hrt := by decide, hc1 := Block66560.hc1840989, hpExp := Block66560.hpExp840989, ht := by decide },
  { original := ⟨66797, by norm_num⟩, p := 840989, hp := Block66560.hp840989, r := 430029, t := 573409, hrt := by decide, hc1 := Block66560.hc1840989, hpExp := Block66560.hpExp840989, ht := by decide },
  { original := ⟨66798, by norm_num⟩, p := 840989, hp := Block66560.hp840989, r := 703075, t := 619678, hrt := by decide, hc1 := Block66560.hc1840989, hpExp := Block66560.hpExp840989, ht := by decide },
  { original := ⟨66799, by norm_num⟩, p := 841003, hp := Block66560.hp841003, r := 78124, t := 84929, hrt := by decide, hc1 := Block66560.hc1841003, hpExp := Block66560.hpExp841003, ht := by decide },
  { original := ⟨66800, by norm_num⟩, p := 841013, hp := Block66560.hp841013, r := 315341, t := 201488, hrt := by decide, hc1 := Block66560.hc1841013, hpExp := Block66560.hpExp841013, ht := by decide },
  { original := ⟨66801, by norm_num⟩, p := 841021, hp := Block66560.hp841021, r := 5082, t := 538539, hrt := by decide, hc1 := Block66560.hc1841021, hpExp := Block66560.hpExp841021, ht := by decide },
  { original := ⟨66802, by norm_num⟩, p := 841063, hp := Block66560.hp841063, r := 566426, t := 385540, hrt := by decide, hc1 := Block66560.hc1841063, hpExp := Block66560.hpExp841063, ht := by decide },
  { original := ⟨66803, by norm_num⟩, p := 841069, hp := Block66560.hp841069, r := 783081, t := 552784, hrt := by decide, hc1 := Block66560.hc1841069, hpExp := Block66560.hpExp841069, ht := by decide },
  { original := ⟨66804, by norm_num⟩, p := 841079, hp := Block66560.hp841079, r := 128525, t := 621787, hrt := by decide, hc1 := Block66560.hc1841079, hpExp := Block66560.hpExp841079, ht := by decide },
  { original := ⟨66805, by norm_num⟩, p := 841081, hp := Block66560.hp841081, r := 582627, t := 702587, hrt := by decide, hc1 := Block66560.hc1841081, hpExp := Block66560.hpExp841081, ht := by decide },
  { original := ⟨66806, by norm_num⟩, p := 841081, hp := Block66560.hp841081, r := 663542, t := 10632, hrt := by decide, hc1 := Block66560.hc1841081, hpExp := Block66560.hpExp841081, ht := by decide },
  { original := ⟨66807, by norm_num⟩, p := 841081, hp := Block66560.hp841081, r := 786044, t := 127862, hrt := by decide, hc1 := Block66560.hc1841081, hpExp := Block66560.hpExp841081, ht := by decide },
  { original := ⟨66808, by norm_num⟩, p := 841091, hp := Block66560.hp841091, r := 354059, t := 352035, hrt := by decide, hc1 := Block66560.hc1841091, hpExp := Block66560.hpExp841091, ht := by decide },
  { original := ⟨66809, by norm_num⟩, p := 841097, hp := Block66560.hp841097, r := 377495, t := 107079, hrt := by decide, hc1 := Block66560.hc1841097, hpExp := Block66560.hpExp841097, ht := by decide },
  { original := ⟨66810, by norm_num⟩, p := 841103, hp := Block66560.hp841103, r := 353118, t := 536476, hrt := by decide, hc1 := Block66560.hc1841103, hpExp := Block66560.hpExp841103, ht := by decide },
  { original := ⟨66811, by norm_num⟩, p := 841147, hp := Block66560.hp841147, r := 203179, t := 71035, hrt := by decide, hc1 := Block66560.hc1841147, hpExp := Block66560.hpExp841147, ht := by decide },
  { original := ⟨66812, by norm_num⟩, p := 841147, hp := Block66560.hp841147, r := 369088, t := 353781, hrt := by decide, hc1 := Block66560.hc1841147, hpExp := Block66560.hpExp841147, ht := by decide },
  { original := ⟨66813, by norm_num⟩, p := 841147, hp := Block66560.hp841147, r := 435320, t := 416331, hrt := by decide, hc1 := Block66560.hc1841147, hpExp := Block66560.hpExp841147, ht := by decide },
  { original := ⟨66814, by norm_num⟩, p := 841157, hp := Block66560.hp841157, r := 834056, t := 98468, hrt := by decide, hc1 := Block66560.hc1841157, hpExp := Block66560.hpExp841157, ht := by decide },
  { original := ⟨66815, by norm_num⟩, p := 841207, hp := Block66560.hp841207, r := 396121, t := 35014, hrt := by decide, hc1 := Block66560.hc1841207, hpExp := Block66560.hpExp841207, ht := by decide },
  { original := ⟨66816, by norm_num⟩, p := 841207, hp := Block66560.hp841207, r := 575067, t := 256837, hrt := by decide, hc1 := Block66560.hc1841207, hpExp := Block66560.hpExp841207, ht := by decide },
  { original := ⟨66817, by norm_num⟩, p := 841207, hp := Block66560.hp841207, r := 712912, t := 549356, hrt := by decide, hc1 := Block66560.hc1841207, hpExp := Block66560.hpExp841207, ht := by decide },
  { original := ⟨66818, by norm_num⟩, p := 841223, hp := Block66560.hp841223, r := 197742, t := 820812, hrt := by decide, hc1 := Block66560.hc1841223, hpExp := Block66560.hpExp841223, ht := by decide },
  { original := ⟨66819, by norm_num⟩, p := 841231, hp := Block66560.hp841231, r := 95288, t := 558591, hrt := by decide, hc1 := Block66560.hc1841231, hpExp := Block66560.hpExp841231, ht := by decide },
  { original := ⟨66820, by norm_num⟩, p := 841241, hp := Block66560.hp841241, r := 603036, t := 264061, hrt := by decide, hc1 := Block66560.hc1841241, hpExp := Block66560.hpExp841241, ht := by decide },
  { original := ⟨66821, by norm_num⟩, p := 841259, hp := Block66560.hp841259, r := 531520, t := 192376, hrt := by decide, hc1 := Block66560.hc1841259, hpExp := Block66560.hpExp841259, ht := by decide },
  { original := ⟨66822, by norm_num⟩, p := 841273, hp := Block66560.hp841273, r := 681105, t := 297913, hrt := by decide, hc1 := Block66560.hc1841273, hpExp := Block66560.hpExp841273, ht := by decide },
  { original := ⟨66823, by norm_num⟩, p := 841283, hp := Block66560.hp841283, r := 564586, t := 417821, hrt := by decide, hc1 := Block66560.hc1841283, hpExp := Block66560.hpExp841283, ht := by decide },
  { original := ⟨66824, by norm_num⟩, p := 841307, hp := Block66560.hp841307, r := 85012, t := 108342, hrt := by decide, hc1 := Block66560.hc1841307, hpExp := Block66560.hpExp841307, ht := by decide },
  { original := ⟨66825, by norm_num⟩, p := 841307, hp := Block66560.hp841307, r := 126974, t := 709375, hrt := by decide, hc1 := Block66560.hc1841307, hpExp := Block66560.hpExp841307, ht := by decide },
  { original := ⟨66826, by norm_num⟩, p := 841307, hp := Block66560.hp841307, r := 193414, t := 23590, hrt := by decide, hc1 := Block66560.hc1841307, hpExp := Block66560.hpExp841307, ht := by decide },
  { original := ⟨66827, by norm_num⟩, p := 841327, hp := Block66560.hp841327, r := 72596, t := 334283, hrt := by decide, hc1 := Block66560.hc1841327, hpExp := Block66560.hpExp841327, ht := by decide },
  { original := ⟨66828, by norm_num⟩, p := 841327, hp := Block66560.hp841327, r := 158062, t := 648230, hrt := by decide, hc1 := Block66560.hc1841327, hpExp := Block66560.hpExp841327, ht := by decide },
  { original := ⟨66829, by norm_num⟩, p := 841327, hp := Block66560.hp841327, r := 643805, t := 700141, hrt := by decide, hc1 := Block66560.hc1841327, hpExp := Block66560.hpExp841327, ht := by decide },
  { original := ⟨66830, by norm_num⟩, p := 841369, hp := Block66560.hp841369, r := 4238, t := 316605, hrt := by decide, hc1 := Block66560.hc1841369, hpExp := Block66560.hpExp841369, ht := by decide },
  { original := ⟨66831, by norm_num⟩, p := 841397, hp := Block66560.hp841397, r := 106756, t := 82505, hrt := by decide, hc1 := Block66560.hc1841397, hpExp := Block66560.hpExp841397, ht := by decide },
  { original := ⟨66832, by norm_num⟩, p := 841411, hp := Block66560.hp841411, r := 487984, t := 631638, hrt := by decide, hc1 := Block66560.hc1841411, hpExp := Block66560.hpExp841411, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime66560 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert66560 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert66560_original : CertSeq 66560 cert66560 := by intro i; fin_cases i <;> rfl

theorem cert66560_rawRoot (i : Fin 256) : rawEval (cert66560 i).p (cert66560 i).r = 0 := by
  exact cert_rawRoot (cert66560 i)

@[simp] theorem prime66560_absNorm (i : Fin 256) :
    (prime66560 i).asIdeal.absNorm = (cert66560 i).p := by
  simp [prime66560]

@[simp] theorem prime66560_inertiaDeg (i : Fin 256) :
    (prime66560 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime66560]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert66560_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert66560_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66560_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66560_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
