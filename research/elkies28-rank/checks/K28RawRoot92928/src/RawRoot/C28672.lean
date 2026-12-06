import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block28672
theorem hp333911 : Nat.Prime 333911 := by norm_num
theorem hc1333911 : (K28Cubic.c1 : ZMod 333911) ≠ 0 := by decide
theorem hpExp333911 : ¬ 333911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333923 : Nat.Prime 333923 := by norm_num
theorem hc1333923 : (K28Cubic.c1 : ZMod 333923) ≠ 0 := by decide
theorem hpExp333923 : ¬ 333923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333929 : Nat.Prime 333929 := by norm_num
theorem hc1333929 : (K28Cubic.c1 : ZMod 333929) ≠ 0 := by decide
theorem hpExp333929 : ¬ 333929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333941 : Nat.Prime 333941 := by norm_num
theorem hc1333941 : (K28Cubic.c1 : ZMod 333941) ≠ 0 := by decide
theorem hpExp333941 : ¬ 333941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333959 : Nat.Prime 333959 := by norm_num
theorem hc1333959 : (K28Cubic.c1 : ZMod 333959) ≠ 0 := by decide
theorem hpExp333959 : ¬ 333959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333973 : Nat.Prime 333973 := by norm_num
theorem hc1333973 : (K28Cubic.c1 : ZMod 333973) ≠ 0 := by decide
theorem hpExp333973 : ¬ 333973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333989 : Nat.Prime 333989 := by norm_num
theorem hc1333989 : (K28Cubic.c1 : ZMod 333989) ≠ 0 := by decide
theorem hpExp333989 : ¬ 333989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333997 : Nat.Prime 333997 := by norm_num
theorem hc1333997 : (K28Cubic.c1 : ZMod 333997) ≠ 0 := by decide
theorem hpExp333997 : ¬ 333997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334031 : Nat.Prime 334031 := by norm_num
theorem hc1334031 : (K28Cubic.c1 : ZMod 334031) ≠ 0 := by decide
theorem hpExp334031 : ¬ 334031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334049 : Nat.Prime 334049 := by norm_num
theorem hc1334049 : (K28Cubic.c1 : ZMod 334049) ≠ 0 := by decide
theorem hpExp334049 : ¬ 334049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334057 : Nat.Prime 334057 := by norm_num
theorem hc1334057 : (K28Cubic.c1 : ZMod 334057) ≠ 0 := by decide
theorem hpExp334057 : ¬ 334057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334127 : Nat.Prime 334127 := by norm_num
theorem hc1334127 : (K28Cubic.c1 : ZMod 334127) ≠ 0 := by decide
theorem hpExp334127 : ¬ 334127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334133 : Nat.Prime 334133 := by norm_num
theorem hc1334133 : (K28Cubic.c1 : ZMod 334133) ≠ 0 := by decide
theorem hpExp334133 : ¬ 334133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334157 : Nat.Prime 334157 := by norm_num
theorem hc1334157 : (K28Cubic.c1 : ZMod 334157) ≠ 0 := by decide
theorem hpExp334157 : ¬ 334157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334171 : Nat.Prime 334171 := by norm_num
theorem hc1334171 : (K28Cubic.c1 : ZMod 334171) ≠ 0 := by decide
theorem hpExp334171 : ¬ 334171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334199 : Nat.Prime 334199 := by norm_num
theorem hc1334199 : (K28Cubic.c1 : ZMod 334199) ≠ 0 := by decide
theorem hpExp334199 : ¬ 334199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334231 : Nat.Prime 334231 := by norm_num
theorem hc1334231 : (K28Cubic.c1 : ZMod 334231) ≠ 0 := by decide
theorem hpExp334231 : ¬ 334231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334289 : Nat.Prime 334289 := by norm_num
theorem hc1334289 : (K28Cubic.c1 : ZMod 334289) ≠ 0 := by decide
theorem hpExp334289 : ¬ 334289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334297 : Nat.Prime 334297 := by norm_num
theorem hc1334297 : (K28Cubic.c1 : ZMod 334297) ≠ 0 := by decide
theorem hpExp334297 : ¬ 334297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334319 : Nat.Prime 334319 := by norm_num
theorem hc1334319 : (K28Cubic.c1 : ZMod 334319) ≠ 0 := by decide
theorem hpExp334319 : ¬ 334319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334333 : Nat.Prime 334333 := by norm_num
theorem hc1334333 : (K28Cubic.c1 : ZMod 334333) ≠ 0 := by decide
theorem hpExp334333 : ¬ 334333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334349 : Nat.Prime 334349 := by norm_num
theorem hc1334349 : (K28Cubic.c1 : ZMod 334349) ≠ 0 := by decide
theorem hpExp334349 : ¬ 334349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334379 : Nat.Prime 334379 := by norm_num
theorem hc1334379 : (K28Cubic.c1 : ZMod 334379) ≠ 0 := by decide
theorem hpExp334379 : ¬ 334379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334387 : Nat.Prime 334387 := by norm_num
theorem hc1334387 : (K28Cubic.c1 : ZMod 334387) ≠ 0 := by decide
theorem hpExp334387 : ¬ 334387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334393 : Nat.Prime 334393 := by norm_num
theorem hc1334393 : (K28Cubic.c1 : ZMod 334393) ≠ 0 := by decide
theorem hpExp334393 : ¬ 334393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334403 : Nat.Prime 334403 := by norm_num
theorem hc1334403 : (K28Cubic.c1 : ZMod 334403) ≠ 0 := by decide
theorem hpExp334403 : ¬ 334403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334421 : Nat.Prime 334421 := by norm_num
theorem hc1334421 : (K28Cubic.c1 : ZMod 334421) ≠ 0 := by decide
theorem hpExp334421 : ¬ 334421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334427 : Nat.Prime 334427 := by norm_num
theorem hc1334427 : (K28Cubic.c1 : ZMod 334427) ≠ 0 := by decide
theorem hpExp334427 : ¬ 334427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334429 : Nat.Prime 334429 := by norm_num
theorem hc1334429 : (K28Cubic.c1 : ZMod 334429) ≠ 0 := by decide
theorem hpExp334429 : ¬ 334429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334487 : Nat.Prime 334487 := by norm_num
theorem hc1334487 : (K28Cubic.c1 : ZMod 334487) ≠ 0 := by decide
theorem hpExp334487 : ¬ 334487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334493 : Nat.Prime 334493 := by norm_num
theorem hc1334493 : (K28Cubic.c1 : ZMod 334493) ≠ 0 := by decide
theorem hpExp334493 : ¬ 334493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334507 : Nat.Prime 334507 := by norm_num
theorem hc1334507 : (K28Cubic.c1 : ZMod 334507) ≠ 0 := by decide
theorem hpExp334507 : ¬ 334507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334511 : Nat.Prime 334511 := by norm_num
theorem hc1334511 : (K28Cubic.c1 : ZMod 334511) ≠ 0 := by decide
theorem hpExp334511 : ¬ 334511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334541 : Nat.Prime 334541 := by norm_num
theorem hc1334541 : (K28Cubic.c1 : ZMod 334541) ≠ 0 := by decide
theorem hpExp334541 : ¬ 334541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334547 : Nat.Prime 334547 := by norm_num
theorem hc1334547 : (K28Cubic.c1 : ZMod 334547) ≠ 0 := by decide
theorem hpExp334547 : ¬ 334547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334561 : Nat.Prime 334561 := by norm_num
theorem hc1334561 : (K28Cubic.c1 : ZMod 334561) ≠ 0 := by decide
theorem hpExp334561 : ¬ 334561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334603 : Nat.Prime 334603 := by norm_num
theorem hc1334603 : (K28Cubic.c1 : ZMod 334603) ≠ 0 := by decide
theorem hpExp334603 : ¬ 334603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334619 : Nat.Prime 334619 := by norm_num
theorem hc1334619 : (K28Cubic.c1 : ZMod 334619) ≠ 0 := by decide
theorem hpExp334619 : ¬ 334619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334637 : Nat.Prime 334637 := by norm_num
theorem hc1334637 : (K28Cubic.c1 : ZMod 334637) ≠ 0 := by decide
theorem hpExp334637 : ¬ 334637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334643 : Nat.Prime 334643 := by norm_num
theorem hc1334643 : (K28Cubic.c1 : ZMod 334643) ≠ 0 := by decide
theorem hpExp334643 : ¬ 334643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334681 : Nat.Prime 334681 := by norm_num
theorem hc1334681 : (K28Cubic.c1 : ZMod 334681) ≠ 0 := by decide
theorem hpExp334681 : ¬ 334681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334699 : Nat.Prime 334699 := by norm_num
theorem hc1334699 : (K28Cubic.c1 : ZMod 334699) ≠ 0 := by decide
theorem hpExp334699 : ¬ 334699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334727 : Nat.Prime 334727 := by norm_num
theorem hc1334727 : (K28Cubic.c1 : ZMod 334727) ≠ 0 := by decide
theorem hpExp334727 : ¬ 334727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334759 : Nat.Prime 334759 := by norm_num
theorem hc1334759 : (K28Cubic.c1 : ZMod 334759) ≠ 0 := by decide
theorem hpExp334759 : ¬ 334759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334771 : Nat.Prime 334771 := by norm_num
theorem hc1334771 : (K28Cubic.c1 : ZMod 334771) ≠ 0 := by decide
theorem hpExp334771 : ¬ 334771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334777 : Nat.Prime 334777 := by norm_num
theorem hc1334777 : (K28Cubic.c1 : ZMod 334777) ≠ 0 := by decide
theorem hpExp334777 : ¬ 334777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334787 : Nat.Prime 334787 := by norm_num
theorem hc1334787 : (K28Cubic.c1 : ZMod 334787) ≠ 0 := by decide
theorem hpExp334787 : ¬ 334787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334793 : Nat.Prime 334793 := by norm_num
theorem hc1334793 : (K28Cubic.c1 : ZMod 334793) ≠ 0 := by decide
theorem hpExp334793 : ¬ 334793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334861 : Nat.Prime 334861 := by norm_num
theorem hc1334861 : (K28Cubic.c1 : ZMod 334861) ≠ 0 := by decide
theorem hpExp334861 : ¬ 334861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334877 : Nat.Prime 334877 := by norm_num
theorem hc1334877 : (K28Cubic.c1 : ZMod 334877) ≠ 0 := by decide
theorem hpExp334877 : ¬ 334877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334897 : Nat.Prime 334897 := by norm_num
theorem hc1334897 : (K28Cubic.c1 : ZMod 334897) ≠ 0 := by decide
theorem hpExp334897 : ¬ 334897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334931 : Nat.Prime 334931 := by norm_num
theorem hc1334931 : (K28Cubic.c1 : ZMod 334931) ≠ 0 := by decide
theorem hpExp334931 : ¬ 334931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334963 : Nat.Prime 334963 := by norm_num
theorem hc1334963 : (K28Cubic.c1 : ZMod 334963) ≠ 0 := by decide
theorem hpExp334963 : ¬ 334963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334991 : Nat.Prime 334991 := by norm_num
theorem hc1334991 : (K28Cubic.c1 : ZMod 334991) ≠ 0 := by decide
theorem hpExp334991 : ¬ 334991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp334993 : Nat.Prime 334993 := by norm_num
theorem hc1334993 : (K28Cubic.c1 : ZMod 334993) ≠ 0 := by decide
theorem hpExp334993 : ¬ 334993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 334993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335009 : Nat.Prime 335009 := by norm_num
theorem hc1335009 : (K28Cubic.c1 : ZMod 335009) ≠ 0 := by decide
theorem hpExp335009 : ¬ 335009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335033 : Nat.Prime 335033 := by norm_num
theorem hc1335033 : (K28Cubic.c1 : ZMod 335033) ≠ 0 := by decide
theorem hpExp335033 : ¬ 335033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335047 : Nat.Prime 335047 := by norm_num
theorem hc1335047 : (K28Cubic.c1 : ZMod 335047) ≠ 0 := by decide
theorem hpExp335047 : ¬ 335047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335057 : Nat.Prime 335057 := by norm_num
theorem hc1335057 : (K28Cubic.c1 : ZMod 335057) ≠ 0 := by decide
theorem hpExp335057 : ¬ 335057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335077 : Nat.Prime 335077 := by norm_num
theorem hc1335077 : (K28Cubic.c1 : ZMod 335077) ≠ 0 := by decide
theorem hpExp335077 : ¬ 335077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335081 : Nat.Prime 335081 := by norm_num
theorem hc1335081 : (K28Cubic.c1 : ZMod 335081) ≠ 0 := by decide
theorem hpExp335081 : ¬ 335081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335107 : Nat.Prime 335107 := by norm_num
theorem hc1335107 : (K28Cubic.c1 : ZMod 335107) ≠ 0 := by decide
theorem hpExp335107 : ¬ 335107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335113 : Nat.Prime 335113 := by norm_num
theorem hc1335113 : (K28Cubic.c1 : ZMod 335113) ≠ 0 := by decide
theorem hpExp335113 : ¬ 335113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335131 : Nat.Prime 335131 := by norm_num
theorem hc1335131 : (K28Cubic.c1 : ZMod 335131) ≠ 0 := by decide
theorem hpExp335131 : ¬ 335131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335161 : Nat.Prime 335161 := by norm_num
theorem hc1335161 : (K28Cubic.c1 : ZMod 335161) ≠ 0 := by decide
theorem hpExp335161 : ¬ 335161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335173 : Nat.Prime 335173 := by norm_num
theorem hc1335173 : (K28Cubic.c1 : ZMod 335173) ≠ 0 := by decide
theorem hpExp335173 : ¬ 335173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335207 : Nat.Prime 335207 := by norm_num
theorem hc1335207 : (K28Cubic.c1 : ZMod 335207) ≠ 0 := by decide
theorem hpExp335207 : ¬ 335207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335213 : Nat.Prime 335213 := by norm_num
theorem hc1335213 : (K28Cubic.c1 : ZMod 335213) ≠ 0 := by decide
theorem hpExp335213 : ¬ 335213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335221 : Nat.Prime 335221 := by norm_num
theorem hc1335221 : (K28Cubic.c1 : ZMod 335221) ≠ 0 := by decide
theorem hpExp335221 : ¬ 335221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335249 : Nat.Prime 335249 := by norm_num
theorem hc1335249 : (K28Cubic.c1 : ZMod 335249) ≠ 0 := by decide
theorem hpExp335249 : ¬ 335249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335261 : Nat.Prime 335261 := by norm_num
theorem hc1335261 : (K28Cubic.c1 : ZMod 335261) ≠ 0 := by decide
theorem hpExp335261 : ¬ 335261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335281 : Nat.Prime 335281 := by norm_num
theorem hc1335281 : (K28Cubic.c1 : ZMod 335281) ≠ 0 := by decide
theorem hpExp335281 : ¬ 335281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335299 : Nat.Prime 335299 := by norm_num
theorem hc1335299 : (K28Cubic.c1 : ZMod 335299) ≠ 0 := by decide
theorem hpExp335299 : ¬ 335299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335347 : Nat.Prime 335347 := by norm_num
theorem hc1335347 : (K28Cubic.c1 : ZMod 335347) ≠ 0 := by decide
theorem hpExp335347 : ¬ 335347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335381 : Nat.Prime 335381 := by norm_num
theorem hc1335381 : (K28Cubic.c1 : ZMod 335381) ≠ 0 := by decide
theorem hpExp335381 : ¬ 335381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335411 : Nat.Prime 335411 := by norm_num
theorem hc1335411 : (K28Cubic.c1 : ZMod 335411) ≠ 0 := by decide
theorem hpExp335411 : ¬ 335411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335417 : Nat.Prime 335417 := by norm_num
theorem hc1335417 : (K28Cubic.c1 : ZMod 335417) ≠ 0 := by decide
theorem hpExp335417 : ¬ 335417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335429 : Nat.Prime 335429 := by norm_num
theorem hc1335429 : (K28Cubic.c1 : ZMod 335429) ≠ 0 := by decide
theorem hpExp335429 : ¬ 335429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335449 : Nat.Prime 335449 := by norm_num
theorem hc1335449 : (K28Cubic.c1 : ZMod 335449) ≠ 0 := by decide
theorem hpExp335449 : ¬ 335449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335459 : Nat.Prime 335459 := by norm_num
theorem hc1335459 : (K28Cubic.c1 : ZMod 335459) ≠ 0 := by decide
theorem hpExp335459 : ¬ 335459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335473 : Nat.Prime 335473 := by norm_num
theorem hc1335473 : (K28Cubic.c1 : ZMod 335473) ≠ 0 := by decide
theorem hpExp335473 : ¬ 335473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335477 : Nat.Prime 335477 := by norm_num
theorem hc1335477 : (K28Cubic.c1 : ZMod 335477) ≠ 0 := by decide
theorem hpExp335477 : ¬ 335477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335507 : Nat.Prime 335507 := by norm_num
theorem hc1335507 : (K28Cubic.c1 : ZMod 335507) ≠ 0 := by decide
theorem hpExp335507 : ¬ 335507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335519 : Nat.Prime 335519 := by norm_num
theorem hc1335519 : (K28Cubic.c1 : ZMod 335519) ≠ 0 := by decide
theorem hpExp335519 : ¬ 335519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335527 : Nat.Prime 335527 := by norm_num
theorem hc1335527 : (K28Cubic.c1 : ZMod 335527) ≠ 0 := by decide
theorem hpExp335527 : ¬ 335527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335557 : Nat.Prime 335557 := by norm_num
theorem hc1335557 : (K28Cubic.c1 : ZMod 335557) ≠ 0 := by decide
theorem hpExp335557 : ¬ 335557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335567 : Nat.Prime 335567 := by norm_num
theorem hc1335567 : (K28Cubic.c1 : ZMod 335567) ≠ 0 := by decide
theorem hpExp335567 : ¬ 335567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335579 : Nat.Prime 335579 := by norm_num
theorem hc1335579 : (K28Cubic.c1 : ZMod 335579) ≠ 0 := by decide
theorem hpExp335579 : ¬ 335579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335591 : Nat.Prime 335591 := by norm_num
theorem hc1335591 : (K28Cubic.c1 : ZMod 335591) ≠ 0 := by decide
theorem hpExp335591 : ¬ 335591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335633 : Nat.Prime 335633 := by norm_num
theorem hc1335633 : (K28Cubic.c1 : ZMod 335633) ≠ 0 := by decide
theorem hpExp335633 : ¬ 335633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335641 : Nat.Prime 335641 := by norm_num
theorem hc1335641 : (K28Cubic.c1 : ZMod 335641) ≠ 0 := by decide
theorem hpExp335641 : ¬ 335641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335653 : Nat.Prime 335653 := by norm_num
theorem hc1335653 : (K28Cubic.c1 : ZMod 335653) ≠ 0 := by decide
theorem hpExp335653 : ¬ 335653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335663 : Nat.Prime 335663 := by norm_num
theorem hc1335663 : (K28Cubic.c1 : ZMod 335663) ≠ 0 := by decide
theorem hpExp335663 : ¬ 335663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335681 : Nat.Prime 335681 := by norm_num
theorem hc1335681 : (K28Cubic.c1 : ZMod 335681) ≠ 0 := by decide
theorem hpExp335681 : ¬ 335681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335693 : Nat.Prime 335693 := by norm_num
theorem hc1335693 : (K28Cubic.c1 : ZMod 335693) ≠ 0 := by decide
theorem hpExp335693 : ¬ 335693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335719 : Nat.Prime 335719 := by norm_num
theorem hc1335719 : (K28Cubic.c1 : ZMod 335719) ≠ 0 := by decide
theorem hpExp335719 : ¬ 335719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335729 : Nat.Prime 335729 := by norm_num
theorem hc1335729 : (K28Cubic.c1 : ZMod 335729) ≠ 0 := by decide
theorem hpExp335729 : ¬ 335729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335743 : Nat.Prime 335743 := by norm_num
theorem hc1335743 : (K28Cubic.c1 : ZMod 335743) ≠ 0 := by decide
theorem hpExp335743 : ¬ 335743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335747 : Nat.Prime 335747 := by norm_num
theorem hc1335747 : (K28Cubic.c1 : ZMod 335747) ≠ 0 := by decide
theorem hpExp335747 : ¬ 335747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335771 : Nat.Prime 335771 := by norm_num
theorem hc1335771 : (K28Cubic.c1 : ZMod 335771) ≠ 0 := by decide
theorem hpExp335771 : ¬ 335771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335807 : Nat.Prime 335807 := by norm_num
theorem hc1335807 : (K28Cubic.c1 : ZMod 335807) ≠ 0 := by decide
theorem hpExp335807 : ¬ 335807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335821 : Nat.Prime 335821 := by norm_num
theorem hc1335821 : (K28Cubic.c1 : ZMod 335821) ≠ 0 := by decide
theorem hpExp335821 : ¬ 335821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335833 : Nat.Prime 335833 := by norm_num
theorem hc1335833 : (K28Cubic.c1 : ZMod 335833) ≠ 0 := by decide
theorem hpExp335833 : ¬ 335833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335843 : Nat.Prime 335843 := by norm_num
theorem hc1335843 : (K28Cubic.c1 : ZMod 335843) ≠ 0 := by decide
theorem hpExp335843 : ¬ 335843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335897 : Nat.Prime 335897 := by norm_num
theorem hc1335897 : (K28Cubic.c1 : ZMod 335897) ≠ 0 := by decide
theorem hpExp335897 : ¬ 335897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp335999 : Nat.Prime 335999 := by norm_num
theorem hc1335999 : (K28Cubic.c1 : ZMod 335999) ≠ 0 := by decide
theorem hpExp335999 : ¬ 335999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 335999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336041 : Nat.Prime 336041 := by norm_num
theorem hc1336041 : (K28Cubic.c1 : ZMod 336041) ≠ 0 := by decide
theorem hpExp336041 : ¬ 336041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336059 : Nat.Prime 336059 := by norm_num
theorem hc1336059 : (K28Cubic.c1 : ZMod 336059) ≠ 0 := by decide
theorem hpExp336059 : ¬ 336059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336079 : Nat.Prime 336079 := by norm_num
theorem hc1336079 : (K28Cubic.c1 : ZMod 336079) ≠ 0 := by decide
theorem hpExp336079 : ¬ 336079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336109 : Nat.Prime 336109 := by norm_num
theorem hc1336109 : (K28Cubic.c1 : ZMod 336109) ≠ 0 := by decide
theorem hpExp336109 : ¬ 336109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336113 : Nat.Prime 336113 := by norm_num
theorem hc1336113 : (K28Cubic.c1 : ZMod 336113) ≠ 0 := by decide
theorem hpExp336113 : ¬ 336113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336121 : Nat.Prime 336121 := by norm_num
theorem hc1336121 : (K28Cubic.c1 : ZMod 336121) ≠ 0 := by decide
theorem hpExp336121 : ¬ 336121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336151 : Nat.Prime 336151 := by norm_num
theorem hc1336151 : (K28Cubic.c1 : ZMod 336151) ≠ 0 := by decide
theorem hpExp336151 : ¬ 336151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336157 : Nat.Prime 336157 := by norm_num
theorem hc1336157 : (K28Cubic.c1 : ZMod 336157) ≠ 0 := by decide
theorem hpExp336157 : ¬ 336157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336163 : Nat.Prime 336163 := by norm_num
theorem hc1336163 : (K28Cubic.c1 : ZMod 336163) ≠ 0 := by decide
theorem hpExp336163 : ¬ 336163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336181 : Nat.Prime 336181 := by norm_num
theorem hc1336181 : (K28Cubic.c1 : ZMod 336181) ≠ 0 := by decide
theorem hpExp336181 : ¬ 336181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336199 : Nat.Prime 336199 := by norm_num
theorem hc1336199 : (K28Cubic.c1 : ZMod 336199) ≠ 0 := by decide
theorem hpExp336199 : ¬ 336199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336211 : Nat.Prime 336211 := by norm_num
theorem hc1336211 : (K28Cubic.c1 : ZMod 336211) ≠ 0 := by decide
theorem hpExp336211 : ¬ 336211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336223 : Nat.Prime 336223 := by norm_num
theorem hc1336223 : (K28Cubic.c1 : ZMod 336223) ≠ 0 := by decide
theorem hpExp336223 : ¬ 336223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336227 : Nat.Prime 336227 := by norm_num
theorem hc1336227 : (K28Cubic.c1 : ZMod 336227) ≠ 0 := by decide
theorem hpExp336227 : ¬ 336227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336239 : Nat.Prime 336239 := by norm_num
theorem hc1336239 : (K28Cubic.c1 : ZMod 336239) ≠ 0 := by decide
theorem hpExp336239 : ¬ 336239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336247 : Nat.Prime 336247 := by norm_num
theorem hc1336247 : (K28Cubic.c1 : ZMod 336247) ≠ 0 := by decide
theorem hpExp336247 : ¬ 336247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336253 : Nat.Prime 336253 := by norm_num
theorem hc1336253 : (K28Cubic.c1 : ZMod 336253) ≠ 0 := by decide
theorem hpExp336253 : ¬ 336253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336307 : Nat.Prime 336307 := by norm_num
theorem hc1336307 : (K28Cubic.c1 : ZMod 336307) ≠ 0 := by decide
theorem hpExp336307 : ¬ 336307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336317 : Nat.Prime 336317 := by norm_num
theorem hc1336317 : (K28Cubic.c1 : ZMod 336317) ≠ 0 := by decide
theorem hpExp336317 : ¬ 336317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336361 : Nat.Prime 336361 := by norm_num
theorem hc1336361 : (K28Cubic.c1 : ZMod 336361) ≠ 0 := by decide
theorem hpExp336361 : ¬ 336361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336373 : Nat.Prime 336373 := by norm_num
theorem hc1336373 : (K28Cubic.c1 : ZMod 336373) ≠ 0 := by decide
theorem hpExp336373 : ¬ 336373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336403 : Nat.Prime 336403 := by norm_num
theorem hc1336403 : (K28Cubic.c1 : ZMod 336403) ≠ 0 := by decide
theorem hpExp336403 : ¬ 336403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336419 : Nat.Prime 336419 := by norm_num
theorem hc1336419 : (K28Cubic.c1 : ZMod 336419) ≠ 0 := by decide
theorem hpExp336419 : ¬ 336419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336437 : Nat.Prime 336437 := by norm_num
theorem hc1336437 : (K28Cubic.c1 : ZMod 336437) ≠ 0 := by decide
theorem hpExp336437 : ¬ 336437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336491 : Nat.Prime 336491 := by norm_num
theorem hc1336491 : (K28Cubic.c1 : ZMod 336491) ≠ 0 := by decide
theorem hpExp336491 : ¬ 336491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336521 : Nat.Prime 336521 := by norm_num
theorem hc1336521 : (K28Cubic.c1 : ZMod 336521) ≠ 0 := by decide
theorem hpExp336521 : ¬ 336521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336527 : Nat.Prime 336527 := by norm_num
theorem hc1336527 : (K28Cubic.c1 : ZMod 336527) ≠ 0 := by decide
theorem hpExp336527 : ¬ 336527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336529 : Nat.Prime 336529 := by norm_num
theorem hc1336529 : (K28Cubic.c1 : ZMod 336529) ≠ 0 := by decide
theorem hpExp336529 : ¬ 336529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336533 : Nat.Prime 336533 := by norm_num
theorem hc1336533 : (K28Cubic.c1 : ZMod 336533) ≠ 0 := by decide
theorem hpExp336533 : ¬ 336533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336571 : Nat.Prime 336571 := by norm_num
theorem hc1336571 : (K28Cubic.c1 : ZMod 336571) ≠ 0 := by decide
theorem hpExp336571 : ¬ 336571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336577 : Nat.Prime 336577 := by norm_num
theorem hc1336577 : (K28Cubic.c1 : ZMod 336577) ≠ 0 := by decide
theorem hpExp336577 : ¬ 336577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336587 : Nat.Prime 336587 := by norm_num
theorem hc1336587 : (K28Cubic.c1 : ZMod 336587) ≠ 0 := by decide
theorem hpExp336587 : ¬ 336587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336593 : Nat.Prime 336593 := by norm_num
theorem hc1336593 : (K28Cubic.c1 : ZMod 336593) ≠ 0 := by decide
theorem hpExp336593 : ¬ 336593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336599 : Nat.Prime 336599 := by norm_num
theorem hc1336599 : (K28Cubic.c1 : ZMod 336599) ≠ 0 := by decide
theorem hpExp336599 : ¬ 336599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336613 : Nat.Prime 336613 := by norm_num
theorem hc1336613 : (K28Cubic.c1 : ZMod 336613) ≠ 0 := by decide
theorem hpExp336613 : ¬ 336613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336631 : Nat.Prime 336631 := by norm_num
theorem hc1336631 : (K28Cubic.c1 : ZMod 336631) ≠ 0 := by decide
theorem hpExp336631 : ¬ 336631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336643 : Nat.Prime 336643 := by norm_num
theorem hc1336643 : (K28Cubic.c1 : ZMod 336643) ≠ 0 := by decide
theorem hpExp336643 : ¬ 336643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336649 : Nat.Prime 336649 := by norm_num
theorem hc1336649 : (K28Cubic.c1 : ZMod 336649) ≠ 0 := by decide
theorem hpExp336649 : ¬ 336649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336671 : Nat.Prime 336671 := by norm_num
theorem hc1336671 : (K28Cubic.c1 : ZMod 336671) ≠ 0 := by decide
theorem hpExp336671 : ¬ 336671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336683 : Nat.Prime 336683 := by norm_num
theorem hc1336683 : (K28Cubic.c1 : ZMod 336683) ≠ 0 := by decide
theorem hpExp336683 : ¬ 336683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336689 : Nat.Prime 336689 := by norm_num
theorem hc1336689 : (K28Cubic.c1 : ZMod 336689) ≠ 0 := by decide
theorem hpExp336689 : ¬ 336689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336703 : Nat.Prime 336703 := by norm_num
theorem hc1336703 : (K28Cubic.c1 : ZMod 336703) ≠ 0 := by decide
theorem hpExp336703 : ¬ 336703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336757 : Nat.Prime 336757 := by norm_num
theorem hc1336757 : (K28Cubic.c1 : ZMod 336757) ≠ 0 := by decide
theorem hpExp336757 : ¬ 336757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336761 : Nat.Prime 336761 := by norm_num
theorem hc1336761 : (K28Cubic.c1 : ZMod 336761) ≠ 0 := by decide
theorem hpExp336761 : ¬ 336761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336767 : Nat.Prime 336767 := by norm_num
theorem hc1336767 : (K28Cubic.c1 : ZMod 336767) ≠ 0 := by decide
theorem hpExp336767 : ¬ 336767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336769 : Nat.Prime 336769 := by norm_num
theorem hc1336769 : (K28Cubic.c1 : ZMod 336769) ≠ 0 := by decide
theorem hpExp336769 : ¬ 336769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336773 : Nat.Prime 336773 := by norm_num
theorem hc1336773 : (K28Cubic.c1 : ZMod 336773) ≠ 0 := by decide
theorem hpExp336773 : ¬ 336773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336793 : Nat.Prime 336793 := by norm_num
theorem hc1336793 : (K28Cubic.c1 : ZMod 336793) ≠ 0 := by decide
theorem hpExp336793 : ¬ 336793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336799 : Nat.Prime 336799 := by norm_num
theorem hc1336799 : (K28Cubic.c1 : ZMod 336799) ≠ 0 := by decide
theorem hpExp336799 : ¬ 336799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336823 : Nat.Prime 336823 := by norm_num
theorem hc1336823 : (K28Cubic.c1 : ZMod 336823) ≠ 0 := by decide
theorem hpExp336823 : ¬ 336823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336829 : Nat.Prime 336829 := by norm_num
theorem hc1336829 : (K28Cubic.c1 : ZMod 336829) ≠ 0 := by decide
theorem hpExp336829 : ¬ 336829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336863 : Nat.Prime 336863 := by norm_num
theorem hc1336863 : (K28Cubic.c1 : ZMod 336863) ≠ 0 := by decide
theorem hpExp336863 : ¬ 336863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336901 : Nat.Prime 336901 := by norm_num
theorem hc1336901 : (K28Cubic.c1 : ZMod 336901) ≠ 0 := by decide
theorem hpExp336901 : ¬ 336901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336911 : Nat.Prime 336911 := by norm_num
theorem hc1336911 : (K28Cubic.c1 : ZMod 336911) ≠ 0 := by decide
theorem hpExp336911 : ¬ 336911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336961 : Nat.Prime 336961 := by norm_num
theorem hc1336961 : (K28Cubic.c1 : ZMod 336961) ≠ 0 := by decide
theorem hpExp336961 : ¬ 336961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336977 : Nat.Prime 336977 := by norm_num
theorem hc1336977 : (K28Cubic.c1 : ZMod 336977) ≠ 0 := by decide
theorem hpExp336977 : ¬ 336977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336983 : Nat.Prime 336983 := by norm_num
theorem hc1336983 : (K28Cubic.c1 : ZMod 336983) ≠ 0 := by decide
theorem hpExp336983 : ¬ 336983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336989 : Nat.Prime 336989 := by norm_num
theorem hc1336989 : (K28Cubic.c1 : ZMod 336989) ≠ 0 := by decide
theorem hpExp336989 : ¬ 336989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp336997 : Nat.Prime 336997 := by norm_num
theorem hc1336997 : (K28Cubic.c1 : ZMod 336997) ≠ 0 := by decide
theorem hpExp336997 : ¬ 336997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 336997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337021 : Nat.Prime 337021 := by norm_num
theorem hc1337021 : (K28Cubic.c1 : ZMod 337021) ≠ 0 := by decide
theorem hpExp337021 : ¬ 337021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337031 : Nat.Prime 337031 := by norm_num
theorem hc1337031 : (K28Cubic.c1 : ZMod 337031) ≠ 0 := by decide
theorem hpExp337031 : ¬ 337031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337039 : Nat.Prime 337039 := by norm_num
theorem hc1337039 : (K28Cubic.c1 : ZMod 337039) ≠ 0 := by decide
theorem hpExp337039 : ¬ 337039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337049 : Nat.Prime 337049 := by norm_num
theorem hc1337049 : (K28Cubic.c1 : ZMod 337049) ≠ 0 := by decide
theorem hpExp337049 : ¬ 337049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337069 : Nat.Prime 337069 := by norm_num
theorem hc1337069 : (K28Cubic.c1 : ZMod 337069) ≠ 0 := by decide
theorem hpExp337069 : ¬ 337069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337081 : Nat.Prime 337081 := by norm_num
theorem hc1337081 : (K28Cubic.c1 : ZMod 337081) ≠ 0 := by decide
theorem hpExp337081 : ¬ 337081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337091 : Nat.Prime 337091 := by norm_num
theorem hc1337091 : (K28Cubic.c1 : ZMod 337091) ≠ 0 := by decide
theorem hpExp337091 : ¬ 337091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337097 : Nat.Prime 337097 := by norm_num
theorem hc1337097 : (K28Cubic.c1 : ZMod 337097) ≠ 0 := by decide
theorem hpExp337097 : ¬ 337097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337121 : Nat.Prime 337121 := by norm_num
theorem hc1337121 : (K28Cubic.c1 : ZMod 337121) ≠ 0 := by decide
theorem hpExp337121 : ¬ 337121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337213 : Nat.Prime 337213 := by norm_num
theorem hc1337213 : (K28Cubic.c1 : ZMod 337213) ≠ 0 := by decide
theorem hpExp337213 : ¬ 337213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337217 : Nat.Prime 337217 := by norm_num
theorem hc1337217 : (K28Cubic.c1 : ZMod 337217) ≠ 0 := by decide
theorem hpExp337217 : ¬ 337217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337223 : Nat.Prime 337223 := by norm_num
theorem hc1337223 : (K28Cubic.c1 : ZMod 337223) ≠ 0 := by decide
theorem hpExp337223 : ¬ 337223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337261 : Nat.Prime 337261 := by norm_num
theorem hc1337261 : (K28Cubic.c1 : ZMod 337261) ≠ 0 := by decide
theorem hpExp337261 : ¬ 337261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337277 : Nat.Prime 337277 := by norm_num
theorem hc1337277 : (K28Cubic.c1 : ZMod 337277) ≠ 0 := by decide
theorem hpExp337277 : ¬ 337277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337283 : Nat.Prime 337283 := by norm_num
theorem hc1337283 : (K28Cubic.c1 : ZMod 337283) ≠ 0 := by decide
theorem hpExp337283 : ¬ 337283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block28672

/-- Raw-root certificates 28672 through 28927; original columns are stored explicitly. -/
def cert28672 : Fin 256 → RootCert := ![
  { original := ⟨28689, by norm_num⟩, p := 333911, hp := Block28672.hp333911, r := 8520, t := 57188, hrt := by decide, hc1 := Block28672.hc1333911, hpExp := Block28672.hpExp333911, ht := by decide },
  { original := ⟨28690, by norm_num⟩, p := 333923, hp := Block28672.hp333923, r := 112970, t := 276693, hrt := by decide, hc1 := Block28672.hc1333923, hpExp := Block28672.hpExp333923, ht := by decide },
  { original := ⟨28691, by norm_num⟩, p := 333929, hp := Block28672.hp333929, r := 241150, t := 250934, hrt := by decide, hc1 := Block28672.hc1333929, hpExp := Block28672.hpExp333929, ht := by decide },
  { original := ⟨28692, by norm_num⟩, p := 333941, hp := Block28672.hp333941, r := 191528, t := 200763, hrt := by decide, hc1 := Block28672.hc1333941, hpExp := Block28672.hpExp333941, ht := by decide },
  { original := ⟨28693, by norm_num⟩, p := 333959, hp := Block28672.hp333959, r := 230375, t := 20510, hrt := by decide, hc1 := Block28672.hc1333959, hpExp := Block28672.hpExp333959, ht := by decide },
  { original := ⟨28694, by norm_num⟩, p := 333973, hp := Block28672.hp333973, r := 84692, t := 333060, hrt := by decide, hc1 := Block28672.hc1333973, hpExp := Block28672.hpExp333973, ht := by decide },
  { original := ⟨28695, by norm_num⟩, p := 333989, hp := Block28672.hp333989, r := 84306, t := 236271, hrt := by decide, hc1 := Block28672.hc1333989, hpExp := Block28672.hpExp333989, ht := by decide },
  { original := ⟨28696, by norm_num⟩, p := 333997, hp := Block28672.hp333997, r := 8842, t := 84261, hrt := by decide, hc1 := Block28672.hc1333997, hpExp := Block28672.hpExp333997, ht := by decide },
  { original := ⟨28697, by norm_num⟩, p := 333997, hp := Block28672.hp333997, r := 92897, t := 186365, hrt := by decide, hc1 := Block28672.hc1333997, hpExp := Block28672.hpExp333997, ht := by decide },
  { original := ⟨28698, by norm_num⟩, p := 333997, hp := Block28672.hp333997, r := 307814, t := 63371, hrt := by decide, hc1 := Block28672.hc1333997, hpExp := Block28672.hpExp333997, ht := by decide },
  { original := ⟨28699, by norm_num⟩, p := 334031, hp := Block28672.hp334031, r := 303375, t := 180992, hrt := by decide, hc1 := Block28672.hc1334031, hpExp := Block28672.hpExp334031, ht := by decide },
  { original := ⟨28700, by norm_num⟩, p := 334049, hp := Block28672.hp334049, r := 149423, t := 9352, hrt := by decide, hc1 := Block28672.hc1334049, hpExp := Block28672.hpExp334049, ht := by decide },
  { original := ⟨28701, by norm_num⟩, p := 334057, hp := Block28672.hp334057, r := 325408, t := 59006, hrt := by decide, hc1 := Block28672.hc1334057, hpExp := Block28672.hpExp334057, ht := by decide },
  { original := ⟨28702, by norm_num⟩, p := 334127, hp := Block28672.hp334127, r := 170721, t := 297563, hrt := by decide, hc1 := Block28672.hc1334127, hpExp := Block28672.hpExp334127, ht := by decide },
  { original := ⟨28703, by norm_num⟩, p := 334133, hp := Block28672.hp334133, r := 66690, t := 189397, hrt := by decide, hc1 := Block28672.hc1334133, hpExp := Block28672.hpExp334133, ht := by decide },
  { original := ⟨28704, by norm_num⟩, p := 334133, hp := Block28672.hp334133, r := 251880, t := 11349, hrt := by decide, hc1 := Block28672.hc1334133, hpExp := Block28672.hpExp334133, ht := by decide },
  { original := ⟨28705, by norm_num⟩, p := 334133, hp := Block28672.hp334133, r := 264967, t := 133387, hrt := by decide, hc1 := Block28672.hc1334133, hpExp := Block28672.hpExp334133, ht := by decide },
  { original := ⟨28706, by norm_num⟩, p := 334157, hp := Block28672.hp334157, r := 32316, t := 240220, hrt := by decide, hc1 := Block28672.hc1334157, hpExp := Block28672.hpExp334157, ht := by decide },
  { original := ⟨28707, by norm_num⟩, p := 334171, hp := Block28672.hp334171, r := 59919, t := 276240, hrt := by decide, hc1 := Block28672.hc1334171, hpExp := Block28672.hpExp334171, ht := by decide },
  { original := ⟨28708, by norm_num⟩, p := 334171, hp := Block28672.hp334171, r := 167953, t := 257431, hrt := by decide, hc1 := Block28672.hc1334171, hpExp := Block28672.hpExp334171, ht := by decide },
  { original := ⟨28709, by norm_num⟩, p := 334171, hp := Block28672.hp334171, r := 212512, t := 134671, hrt := by decide, hc1 := Block28672.hc1334171, hpExp := Block28672.hpExp334171, ht := by decide },
  { original := ⟨28710, by norm_num⟩, p := 334199, hp := Block28672.hp334199, r := 11676, t := 312759, hrt := by decide, hc1 := Block28672.hc1334199, hpExp := Block28672.hpExp334199, ht := by decide },
  { original := ⟨28711, by norm_num⟩, p := 334231, hp := Block28672.hp334231, r := 174727, t := 137224, hrt := by decide, hc1 := Block28672.hc1334231, hpExp := Block28672.hpExp334231, ht := by decide },
  { original := ⟨28712, by norm_num⟩, p := 334289, hp := Block28672.hp334289, r := 30223, t := 123795, hrt := by decide, hc1 := Block28672.hc1334289, hpExp := Block28672.hpExp334289, ht := by decide },
  { original := ⟨28713, by norm_num⟩, p := 334289, hp := Block28672.hp334289, r := 33698, t := 110080, hrt := by decide, hc1 := Block28672.hc1334289, hpExp := Block28672.hpExp334289, ht := by decide },
  { original := ⟨28714, by norm_num⟩, p := 334289, hp := Block28672.hp334289, r := 236623, t := 100414, hrt := by decide, hc1 := Block28672.hc1334289, hpExp := Block28672.hpExp334289, ht := by decide },
  { original := ⟨28715, by norm_num⟩, p := 334297, hp := Block28672.hp334297, r := 221393, t := 324808, hrt := by decide, hc1 := Block28672.hc1334297, hpExp := Block28672.hpExp334297, ht := by decide },
  { original := ⟨28716, by norm_num⟩, p := 334319, hp := Block28672.hp334319, r := 46872, t := 262270, hrt := by decide, hc1 := Block28672.hc1334319, hpExp := Block28672.hpExp334319, ht := by decide },
  { original := ⟨28717, by norm_num⟩, p := 334333, hp := Block28672.hp334333, r := 41772, t := 332273, hrt := by decide, hc1 := Block28672.hc1334333, hpExp := Block28672.hpExp334333, ht := by decide },
  { original := ⟨28718, by norm_num⟩, p := 334349, hp := Block28672.hp334349, r := 241033, t := 119776, hrt := by decide, hc1 := Block28672.hc1334349, hpExp := Block28672.hpExp334349, ht := by decide },
  { original := ⟨28719, by norm_num⟩, p := 334379, hp := Block28672.hp334379, r := 219750, t := 246225, hrt := by decide, hc1 := Block28672.hc1334379, hpExp := Block28672.hpExp334379, ht := by decide },
  { original := ⟨28720, by norm_num⟩, p := 334387, hp := Block28672.hp334387, r := 199373, t := 325931, hrt := by decide, hc1 := Block28672.hc1334387, hpExp := Block28672.hpExp334387, ht := by decide },
  { original := ⟨28721, by norm_num⟩, p := 334393, hp := Block28672.hp334393, r := 6675, t := 184806, hrt := by decide, hc1 := Block28672.hc1334393, hpExp := Block28672.hpExp334393, ht := by decide },
  { original := ⟨28722, by norm_num⟩, p := 334403, hp := Block28672.hp334403, r := 277228, t := 57558, hrt := by decide, hc1 := Block28672.hc1334403, hpExp := Block28672.hpExp334403, ht := by decide },
  { original := ⟨28723, by norm_num⟩, p := 334421, hp := Block28672.hp334421, r := 112145, t := 302380, hrt := by decide, hc1 := Block28672.hc1334421, hpExp := Block28672.hpExp334421, ht := by decide },
  { original := ⟨28724, by norm_num⟩, p := 334427, hp := Block28672.hp334427, r := 123923, t := 62678, hrt := by decide, hc1 := Block28672.hc1334427, hpExp := Block28672.hpExp334427, ht := by decide },
  { original := ⟨28725, by norm_num⟩, p := 334429, hp := Block28672.hp334429, r := 42892, t := 35375, hrt := by decide, hc1 := Block28672.hc1334429, hpExp := Block28672.hpExp334429, ht := by decide },
  { original := ⟨28726, by norm_num⟩, p := 334429, hp := Block28672.hp334429, r := 77173, t := 64186, hrt := by decide, hc1 := Block28672.hc1334429, hpExp := Block28672.hpExp334429, ht := by decide },
  { original := ⟨28727, by norm_num⟩, p := 334429, hp := Block28672.hp334429, r := 216894, t := 234868, hrt := by decide, hc1 := Block28672.hc1334429, hpExp := Block28672.hpExp334429, ht := by decide },
  { original := ⟨28728, by norm_num⟩, p := 334487, hp := Block28672.hp334487, r := 14573, t := 259006, hrt := by decide, hc1 := Block28672.hc1334487, hpExp := Block28672.hpExp334487, ht := by decide },
  { original := ⟨28729, by norm_num⟩, p := 334487, hp := Block28672.hp334487, r := 241658, t := 307355, hrt := by decide, hc1 := Block28672.hc1334487, hpExp := Block28672.hpExp334487, ht := by decide },
  { original := ⟨28730, by norm_num⟩, p := 334487, hp := Block28672.hp334487, r := 298391, t := 102613, hrt := by decide, hc1 := Block28672.hc1334487, hpExp := Block28672.hpExp334487, ht := by decide },
  { original := ⟨28731, by norm_num⟩, p := 334493, hp := Block28672.hp334493, r := 81994, t := 102726, hrt := by decide, hc1 := Block28672.hc1334493, hpExp := Block28672.hpExp334493, ht := by decide },
  { original := ⟨28732, by norm_num⟩, p := 334493, hp := Block28672.hp334493, r := 182232, t := 252331, hrt := by decide, hc1 := Block28672.hc1334493, hpExp := Block28672.hpExp334493, ht := by decide },
  { original := ⟨28733, by norm_num⟩, p := 334493, hp := Block28672.hp334493, r := 198791, t := 313929, hrt := by decide, hc1 := Block28672.hc1334493, hpExp := Block28672.hpExp334493, ht := by decide },
  { original := ⟨28734, by norm_num⟩, p := 334507, hp := Block28672.hp334507, r := 19993, t := 78705, hrt := by decide, hc1 := Block28672.hc1334507, hpExp := Block28672.hpExp334507, ht := by decide },
  { original := ⟨28735, by norm_num⟩, p := 334511, hp := Block28672.hp334511, r := 93748, t := 113488, hrt := by decide, hc1 := Block28672.hc1334511, hpExp := Block28672.hpExp334511, ht := by decide },
  { original := ⟨28736, by norm_num⟩, p := 334541, hp := Block28672.hp334541, r := 79141, t := 86507, hrt := by decide, hc1 := Block28672.hc1334541, hpExp := Block28672.hpExp334541, ht := by decide },
  { original := ⟨28737, by norm_num⟩, p := 334541, hp := Block28672.hp334541, r := 95880, t := 211440, hrt := by decide, hc1 := Block28672.hc1334541, hpExp := Block28672.hpExp334541, ht := by decide },
  { original := ⟨28738, by norm_num⟩, p := 334541, hp := Block28672.hp334541, r := 277538, t := 36594, hrt := by decide, hc1 := Block28672.hc1334541, hpExp := Block28672.hpExp334541, ht := by decide },
  { original := ⟨28739, by norm_num⟩, p := 334547, hp := Block28672.hp334547, r := 73102, t := 180579, hrt := by decide, hc1 := Block28672.hc1334547, hpExp := Block28672.hpExp334547, ht := by decide },
  { original := ⟨28740, by norm_num⟩, p := 334561, hp := Block28672.hp334561, r := 55753, t := 13191, hrt := by decide, hc1 := Block28672.hc1334561, hpExp := Block28672.hpExp334561, ht := by decide },
  { original := ⟨28741, by norm_num⟩, p := 334561, hp := Block28672.hp334561, r := 207638, t := 71272, hrt := by decide, hc1 := Block28672.hc1334561, hpExp := Block28672.hpExp334561, ht := by decide },
  { original := ⟨28742, by norm_num⟩, p := 334561, hp := Block28672.hp334561, r := 255540, t := 250098, hrt := by decide, hc1 := Block28672.hc1334561, hpExp := Block28672.hpExp334561, ht := by decide },
  { original := ⟨28743, by norm_num⟩, p := 334603, hp := Block28672.hp334603, r := 282477, t := 10603, hrt := by decide, hc1 := Block28672.hc1334603, hpExp := Block28672.hpExp334603, ht := by decide },
  { original := ⟨28744, by norm_num⟩, p := 334619, hp := Block28672.hp334619, r := 77899, t := 120020, hrt := by decide, hc1 := Block28672.hc1334619, hpExp := Block28672.hpExp334619, ht := by decide },
  { original := ⟨28745, by norm_num⟩, p := 334619, hp := Block28672.hp334619, r := 281240, t := 218451, hrt := by decide, hc1 := Block28672.hc1334619, hpExp := Block28672.hpExp334619, ht := by decide },
  { original := ⟨28746, by norm_num⟩, p := 334619, hp := Block28672.hp334619, r := 306645, t := 330767, hrt := by decide, hc1 := Block28672.hc1334619, hpExp := Block28672.hpExp334619, ht := by decide },
  { original := ⟨28747, by norm_num⟩, p := 334637, hp := Block28672.hp334637, r := 269769, t := 283937, hrt := by decide, hc1 := Block28672.hc1334637, hpExp := Block28672.hpExp334637, ht := by decide },
  { original := ⟨28748, by norm_num⟩, p := 334643, hp := Block28672.hp334643, r := 310088, t := 87242, hrt := by decide, hc1 := Block28672.hc1334643, hpExp := Block28672.hpExp334643, ht := by decide },
  { original := ⟨28749, by norm_num⟩, p := 334681, hp := Block28672.hp334681, r := 38634, t := 47471, hrt := by decide, hc1 := Block28672.hc1334681, hpExp := Block28672.hpExp334681, ht := by decide },
  { original := ⟨28750, by norm_num⟩, p := 334699, hp := Block28672.hp334699, r := 294337, t := 134837, hrt := by decide, hc1 := Block28672.hc1334699, hpExp := Block28672.hpExp334699, ht := by decide },
  { original := ⟨28751, by norm_num⟩, p := 334727, hp := Block28672.hp334727, r := 154354, t := 91237, hrt := by decide, hc1 := Block28672.hc1334727, hpExp := Block28672.hpExp334727, ht := by decide },
  { original := ⟨28752, by norm_num⟩, p := 334759, hp := Block28672.hp334759, r := 290445, t := 243716, hrt := by decide, hc1 := Block28672.hc1334759, hpExp := Block28672.hpExp334759, ht := by decide },
  { original := ⟨28753, by norm_num⟩, p := 334771, hp := Block28672.hp334771, r := 64558, t := 18550, hrt := by decide, hc1 := Block28672.hc1334771, hpExp := Block28672.hpExp334771, ht := by decide },
  { original := ⟨28754, by norm_num⟩, p := 334777, hp := Block28672.hp334777, r := 280710, t := 70271, hrt := by decide, hc1 := Block28672.hc1334777, hpExp := Block28672.hpExp334777, ht := by decide },
  { original := ⟨28755, by norm_num⟩, p := 334787, hp := Block28672.hp334787, r := 242377, t := 230209, hrt := by decide, hc1 := Block28672.hc1334787, hpExp := Block28672.hpExp334787, ht := by decide },
  { original := ⟨28756, by norm_num⟩, p := 334793, hp := Block28672.hp334793, r := 188673, t := 64224, hrt := by decide, hc1 := Block28672.hc1334793, hpExp := Block28672.hpExp334793, ht := by decide },
  { original := ⟨28757, by norm_num⟩, p := 334861, hp := Block28672.hp334861, r := 6709, t := 239449, hrt := by decide, hc1 := Block28672.hc1334861, hpExp := Block28672.hpExp334861, ht := by decide },
  { original := ⟨28758, by norm_num⟩, p := 334877, hp := Block28672.hp334877, r := 49411, t := 181502, hrt := by decide, hc1 := Block28672.hc1334877, hpExp := Block28672.hpExp334877, ht := by decide },
  { original := ⟨28759, by norm_num⟩, p := 334897, hp := Block28672.hp334897, r := 144813, t := 296926, hrt := by decide, hc1 := Block28672.hc1334897, hpExp := Block28672.hpExp334897, ht := by decide },
  { original := ⟨28760, by norm_num⟩, p := 334931, hp := Block28672.hp334931, r := 124022, t := 29127, hrt := by decide, hc1 := Block28672.hc1334931, hpExp := Block28672.hpExp334931, ht := by decide },
  { original := ⟨28761, by norm_num⟩, p := 334963, hp := Block28672.hp334963, r := 73219, t := 229536, hrt := by decide, hc1 := Block28672.hc1334963, hpExp := Block28672.hpExp334963, ht := by decide },
  { original := ⟨28762, by norm_num⟩, p := 334963, hp := Block28672.hp334963, r := 255444, t := 76324, hrt := by decide, hc1 := Block28672.hc1334963, hpExp := Block28672.hpExp334963, ht := by decide },
  { original := ⟨28763, by norm_num⟩, p := 334963, hp := Block28672.hp334963, r := 323520, t := 29103, hrt := by decide, hc1 := Block28672.hc1334963, hpExp := Block28672.hpExp334963, ht := by decide },
  { original := ⟨28764, by norm_num⟩, p := 334991, hp := Block28672.hp334991, r := 329794, t := 23726, hrt := by decide, hc1 := Block28672.hc1334991, hpExp := Block28672.hpExp334991, ht := by decide },
  { original := ⟨28765, by norm_num⟩, p := 334993, hp := Block28672.hp334993, r := 305420, t := 62310, hrt := by decide, hc1 := Block28672.hc1334993, hpExp := Block28672.hpExp334993, ht := by decide },
  { original := ⟨28766, by norm_num⟩, p := 335009, hp := Block28672.hp335009, r := 72690, t := 183915, hrt := by decide, hc1 := Block28672.hc1335009, hpExp := Block28672.hpExp335009, ht := by decide },
  { original := ⟨28767, by norm_num⟩, p := 335009, hp := Block28672.hp335009, r := 106473, t := 104141, hrt := by decide, hc1 := Block28672.hc1335009, hpExp := Block28672.hpExp335009, ht := by decide },
  { original := ⟨28768, by norm_num⟩, p := 335009, hp := Block28672.hp335009, r := 143466, t := 46953, hrt := by decide, hc1 := Block28672.hc1335009, hpExp := Block28672.hpExp335009, ht := by decide },
  { original := ⟨28769, by norm_num⟩, p := 335033, hp := Block28672.hp335033, r := 122337, t := 210669, hrt := by decide, hc1 := Block28672.hc1335033, hpExp := Block28672.hpExp335033, ht := by decide },
  { original := ⟨28770, by norm_num⟩, p := 335047, hp := Block28672.hp335047, r := 317209, t := 271077, hrt := by decide, hc1 := Block28672.hc1335047, hpExp := Block28672.hpExp335047, ht := by decide },
  { original := ⟨28771, by norm_num⟩, p := 335057, hp := Block28672.hp335057, r := 91291, t := 155689, hrt := by decide, hc1 := Block28672.hc1335057, hpExp := Block28672.hpExp335057, ht := by decide },
  { original := ⟨28772, by norm_num⟩, p := 335077, hp := Block28672.hp335077, r := 176910, t := 95838, hrt := by decide, hc1 := Block28672.hc1335077, hpExp := Block28672.hpExp335077, ht := by decide },
  { original := ⟨28773, by norm_num⟩, p := 335081, hp := Block28672.hp335081, r := 12827, t := 213307, hrt := by decide, hc1 := Block28672.hc1335081, hpExp := Block28672.hpExp335081, ht := by decide },
  { original := ⟨28774, by norm_num⟩, p := 335107, hp := Block28672.hp335107, r := 94773, t := 117124, hrt := by decide, hc1 := Block28672.hc1335107, hpExp := Block28672.hpExp335107, ht := by decide },
  { original := ⟨28775, by norm_num⟩, p := 335113, hp := Block28672.hp335113, r := 64272, t := 29570, hrt := by decide, hc1 := Block28672.hc1335113, hpExp := Block28672.hpExp335113, ht := by decide },
  { original := ⟨28776, by norm_num⟩, p := 335113, hp := Block28672.hp335113, r := 263599, t := 268397, hrt := by decide, hc1 := Block28672.hc1335113, hpExp := Block28672.hpExp335113, ht := by decide },
  { original := ⟨28777, by norm_num⟩, p := 335113, hp := Block28672.hp335113, r := 311372, t := 37146, hrt := by decide, hc1 := Block28672.hc1335113, hpExp := Block28672.hpExp335113, ht := by decide },
  { original := ⟨28778, by norm_num⟩, p := 335131, hp := Block28672.hp335131, r := 249571, t := 269491, hrt := by decide, hc1 := Block28672.hc1335131, hpExp := Block28672.hpExp335131, ht := by decide },
  { original := ⟨28779, by norm_num⟩, p := 335161, hp := Block28672.hp335161, r := 113654, t := 29110, hrt := by decide, hc1 := Block28672.hc1335161, hpExp := Block28672.hpExp335161, ht := by decide },
  { original := ⟨28780, by norm_num⟩, p := 335161, hp := Block28672.hp335161, r := 155613, t := 209021, hrt := by decide, hc1 := Block28672.hc1335161, hpExp := Block28672.hpExp335161, ht := by decide },
  { original := ⟨28781, by norm_num⟩, p := 335161, hp := Block28672.hp335161, r := 243675, t := 97030, hrt := by decide, hc1 := Block28672.hc1335161, hpExp := Block28672.hpExp335161, ht := by decide },
  { original := ⟨28782, by norm_num⟩, p := 335173, hp := Block28672.hp335173, r := 331184, t := 84463, hrt := by decide, hc1 := Block28672.hc1335173, hpExp := Block28672.hpExp335173, ht := by decide },
  { original := ⟨28783, by norm_num⟩, p := 335207, hp := Block28672.hp335207, r := 312664, t := 236105, hrt := by decide, hc1 := Block28672.hc1335207, hpExp := Block28672.hpExp335207, ht := by decide },
  { original := ⟨28784, by norm_num⟩, p := 335213, hp := Block28672.hp335213, r := 39783, t := 314278, hrt := by decide, hc1 := Block28672.hc1335213, hpExp := Block28672.hpExp335213, ht := by decide },
  { original := ⟨28785, by norm_num⟩, p := 335221, hp := Block28672.hp335221, r := 268413, t := 64969, hrt := by decide, hc1 := Block28672.hc1335221, hpExp := Block28672.hpExp335221, ht := by decide },
  { original := ⟨28786, by norm_num⟩, p := 335249, hp := Block28672.hp335249, r := 174709, t := 56824, hrt := by decide, hc1 := Block28672.hc1335249, hpExp := Block28672.hpExp335249, ht := by decide },
  { original := ⟨28787, by norm_num⟩, p := 335249, hp := Block28672.hp335249, r := 241976, t := 307137, hrt := by decide, hc1 := Block28672.hc1335249, hpExp := Block28672.hpExp335249, ht := by decide },
  { original := ⟨28788, by norm_num⟩, p := 335249, hp := Block28672.hp335249, r := 302131, t := 306537, hrt := by decide, hc1 := Block28672.hc1335249, hpExp := Block28672.hpExp335249, ht := by decide },
  { original := ⟨28789, by norm_num⟩, p := 335261, hp := Block28672.hp335261, r := 87102, t := 105068, hrt := by decide, hc1 := Block28672.hc1335261, hpExp := Block28672.hpExp335261, ht := by decide },
  { original := ⟨28790, by norm_num⟩, p := 335281, hp := Block28672.hp335281, r := 233903, t := 19956, hrt := by decide, hc1 := Block28672.hc1335281, hpExp := Block28672.hpExp335281, ht := by decide },
  { original := ⟨28791, by norm_num⟩, p := 335299, hp := Block28672.hp335299, r := 137014, t := 215654, hrt := by decide, hc1 := Block28672.hc1335299, hpExp := Block28672.hpExp335299, ht := by decide },
  { original := ⟨28792, by norm_num⟩, p := 335299, hp := Block28672.hp335299, r := 142397, t := 197204, hrt := by decide, hc1 := Block28672.hc1335299, hpExp := Block28672.hpExp335299, ht := by decide },
  { original := ⟨28793, by norm_num⟩, p := 335299, hp := Block28672.hp335299, r := 234902, t := 257740, hrt := by decide, hc1 := Block28672.hc1335299, hpExp := Block28672.hpExp335299, ht := by decide },
  { original := ⟨28794, by norm_num⟩, p := 335347, hp := Block28672.hp335347, r := 297898, t := 221431, hrt := by decide, hc1 := Block28672.hc1335347, hpExp := Block28672.hpExp335347, ht := by decide },
  { original := ⟨28795, by norm_num⟩, p := 335381, hp := Block28672.hp335381, r := 24398, t := 217891, hrt := by decide, hc1 := Block28672.hc1335381, hpExp := Block28672.hpExp335381, ht := by decide },
  { original := ⟨28796, by norm_num⟩, p := 335381, hp := Block28672.hp335381, r := 121609, t := 317457, hrt := by decide, hc1 := Block28672.hc1335381, hpExp := Block28672.hpExp335381, ht := by decide },
  { original := ⟨28797, by norm_num⟩, p := 335381, hp := Block28672.hp335381, r := 274857, t := 135414, hrt := by decide, hc1 := Block28672.hc1335381, hpExp := Block28672.hpExp335381, ht := by decide },
  { original := ⟨28798, by norm_num⟩, p := 335411, hp := Block28672.hp335411, r := 23408, t := 333311, hrt := by decide, hc1 := Block28672.hc1335411, hpExp := Block28672.hpExp335411, ht := by decide },
  { original := ⟨28799, by norm_num⟩, p := 335411, hp := Block28672.hp335411, r := 50201, t := 219195, hrt := by decide, hc1 := Block28672.hc1335411, hpExp := Block28672.hpExp335411, ht := by decide },
  { original := ⟨28800, by norm_num⟩, p := 335411, hp := Block28672.hp335411, r := 293889, t := 118316, hrt := by decide, hc1 := Block28672.hc1335411, hpExp := Block28672.hpExp335411, ht := by decide },
  { original := ⟨28801, by norm_num⟩, p := 335417, hp := Block28672.hp335417, r := 301824, t := 279387, hrt := by decide, hc1 := Block28672.hc1335417, hpExp := Block28672.hpExp335417, ht := by decide },
  { original := ⟨28802, by norm_num⟩, p := 335429, hp := Block28672.hp335429, r := 221036, t := 284171, hrt := by decide, hc1 := Block28672.hc1335429, hpExp := Block28672.hpExp335429, ht := by decide },
  { original := ⟨28803, by norm_num⟩, p := 335449, hp := Block28672.hp335449, r := 122823, t := 204702, hrt := by decide, hc1 := Block28672.hc1335449, hpExp := Block28672.hpExp335449, ht := by decide },
  { original := ⟨28804, by norm_num⟩, p := 335459, hp := Block28672.hp335459, r := 218959, t := 315754, hrt := by decide, hc1 := Block28672.hc1335459, hpExp := Block28672.hpExp335459, ht := by decide },
  { original := ⟨28805, by norm_num⟩, p := 335473, hp := Block28672.hp335473, r := 208126, t := 200378, hrt := by decide, hc1 := Block28672.hc1335473, hpExp := Block28672.hpExp335473, ht := by decide },
  { original := ⟨28806, by norm_num⟩, p := 335477, hp := Block28672.hp335477, r := 219389, t := 1631, hrt := by decide, hc1 := Block28672.hc1335477, hpExp := Block28672.hpExp335477, ht := by decide },
  { original := ⟨28807, by norm_num⟩, p := 335477, hp := Block28672.hp335477, r := 221367, t := 147458, hrt := by decide, hc1 := Block28672.hc1335477, hpExp := Block28672.hpExp335477, ht := by decide },
  { original := ⟨28808, by norm_num⟩, p := 335477, hp := Block28672.hp335477, r := 251245, t := 186388, hrt := by decide, hc1 := Block28672.hc1335477, hpExp := Block28672.hpExp335477, ht := by decide },
  { original := ⟨28809, by norm_num⟩, p := 335507, hp := Block28672.hp335507, r := 26775, t := 331955, hrt := by decide, hc1 := Block28672.hc1335507, hpExp := Block28672.hpExp335507, ht := by decide },
  { original := ⟨28810, by norm_num⟩, p := 335507, hp := Block28672.hp335507, r := 71190, t := 295489, hrt := by decide, hc1 := Block28672.hc1335507, hpExp := Block28672.hpExp335507, ht := by decide },
  { original := ⟨28811, by norm_num⟩, p := 335507, hp := Block28672.hp335507, r := 319057, t := 43570, hrt := by decide, hc1 := Block28672.hc1335507, hpExp := Block28672.hpExp335507, ht := by decide },
  { original := ⟨28812, by norm_num⟩, p := 335519, hp := Block28672.hp335519, r := 307240, t := 226511, hrt := by decide, hc1 := Block28672.hc1335519, hpExp := Block28672.hpExp335519, ht := by decide },
  { original := ⟨28813, by norm_num⟩, p := 335527, hp := Block28672.hp335527, r := 31590, t := 22075, hrt := by decide, hc1 := Block28672.hc1335527, hpExp := Block28672.hpExp335527, ht := by decide },
  { original := ⟨28814, by norm_num⟩, p := 335557, hp := Block28672.hp335557, r := 31229, t := 33459, hrt := by decide, hc1 := Block28672.hc1335557, hpExp := Block28672.hpExp335557, ht := by decide },
  { original := ⟨28815, by norm_num⟩, p := 335567, hp := Block28672.hp335567, r := 298274, t := 80682, hrt := by decide, hc1 := Block28672.hc1335567, hpExp := Block28672.hpExp335567, ht := by decide },
  { original := ⟨28816, by norm_num⟩, p := 335579, hp := Block28672.hp335579, r := 194252, t := 304570, hrt := by decide, hc1 := Block28672.hc1335579, hpExp := Block28672.hpExp335579, ht := by decide },
  { original := ⟨28817, by norm_num⟩, p := 335591, hp := Block28672.hp335591, r := 36296, t := 40756, hrt := by decide, hc1 := Block28672.hc1335591, hpExp := Block28672.hpExp335591, ht := by decide },
  { original := ⟨28818, by norm_num⟩, p := 335633, hp := Block28672.hp335633, r := 247144, t := 153847, hrt := by decide, hc1 := Block28672.hc1335633, hpExp := Block28672.hpExp335633, ht := by decide },
  { original := ⟨28819, by norm_num⟩, p := 335641, hp := Block28672.hp335641, r := 242203, t := 37303, hrt := by decide, hc1 := Block28672.hc1335641, hpExp := Block28672.hpExp335641, ht := by decide },
  { original := ⟨28820, by norm_num⟩, p := 335653, hp := Block28672.hp335653, r := 208395, t := 116925, hrt := by decide, hc1 := Block28672.hc1335653, hpExp := Block28672.hpExp335653, ht := by decide },
  { original := ⟨28821, by norm_num⟩, p := 335663, hp := Block28672.hp335663, r := 47842, t := 131569, hrt := by decide, hc1 := Block28672.hc1335663, hpExp := Block28672.hpExp335663, ht := by decide },
  { original := ⟨28822, by norm_num⟩, p := 335681, hp := Block28672.hp335681, r := 129429, t := 248546, hrt := by decide, hc1 := Block28672.hc1335681, hpExp := Block28672.hpExp335681, ht := by decide },
  { original := ⟨28823, by norm_num⟩, p := 335681, hp := Block28672.hp335681, r := 172497, t := 227283, hrt := by decide, hc1 := Block28672.hc1335681, hpExp := Block28672.hpExp335681, ht := by decide },
  { original := ⟨28824, by norm_num⟩, p := 335681, hp := Block28672.hp335681, r := 241353, t := 195533, hrt := by decide, hc1 := Block28672.hc1335681, hpExp := Block28672.hpExp335681, ht := by decide },
  { original := ⟨28825, by norm_num⟩, p := 335693, hp := Block28672.hp335693, r := 124643, t := 205506, hrt := by decide, hc1 := Block28672.hc1335693, hpExp := Block28672.hpExp335693, ht := by decide },
  { original := ⟨28826, by norm_num⟩, p := 335719, hp := Block28672.hp335719, r := 160866, t := 42929, hrt := by decide, hc1 := Block28672.hc1335719, hpExp := Block28672.hpExp335719, ht := by decide },
  { original := ⟨28827, by norm_num⟩, p := 335729, hp := Block28672.hp335729, r := 79620, t := 285768, hrt := by decide, hc1 := Block28672.hc1335729, hpExp := Block28672.hpExp335729, ht := by decide },
  { original := ⟨28828, by norm_num⟩, p := 335743, hp := Block28672.hp335743, r := 267314, t := 2804, hrt := by decide, hc1 := Block28672.hc1335743, hpExp := Block28672.hpExp335743, ht := by decide },
  { original := ⟨28829, by norm_num⟩, p := 335747, hp := Block28672.hp335747, r := 318633, t := 316149, hrt := by decide, hc1 := Block28672.hc1335747, hpExp := Block28672.hpExp335747, ht := by decide },
  { original := ⟨28830, by norm_num⟩, p := 335771, hp := Block28672.hp335771, r := 319212, t := 257878, hrt := by decide, hc1 := Block28672.hc1335771, hpExp := Block28672.hpExp335771, ht := by decide },
  { original := ⟨28831, by norm_num⟩, p := 335807, hp := Block28672.hp335807, r := 136028, t := 171622, hrt := by decide, hc1 := Block28672.hc1335807, hpExp := Block28672.hpExp335807, ht := by decide },
  { original := ⟨28832, by norm_num⟩, p := 335821, hp := Block28672.hp335821, r := 93595, t := 296023, hrt := by decide, hc1 := Block28672.hc1335821, hpExp := Block28672.hpExp335821, ht := by decide },
  { original := ⟨28833, by norm_num⟩, p := 335821, hp := Block28672.hp335821, r := 166868, t := 306478, hrt := by decide, hc1 := Block28672.hc1335821, hpExp := Block28672.hpExp335821, ht := by decide },
  { original := ⟨28834, by norm_num⟩, p := 335821, hp := Block28672.hp335821, r := 211557, t := 69141, hrt := by decide, hc1 := Block28672.hc1335821, hpExp := Block28672.hpExp335821, ht := by decide },
  { original := ⟨28835, by norm_num⟩, p := 335833, hp := Block28672.hp335833, r := 77623, t := 180765, hrt := by decide, hc1 := Block28672.hc1335833, hpExp := Block28672.hpExp335833, ht := by decide },
  { original := ⟨28836, by norm_num⟩, p := 335843, hp := Block28672.hp335843, r := 106978, t := 9407, hrt := by decide, hc1 := Block28672.hc1335843, hpExp := Block28672.hpExp335843, ht := by decide },
  { original := ⟨28837, by norm_num⟩, p := 335897, hp := Block28672.hp335897, r := 32835, t := 76970, hrt := by decide, hc1 := Block28672.hc1335897, hpExp := Block28672.hpExp335897, ht := by decide },
  { original := ⟨28838, by norm_num⟩, p := 335897, hp := Block28672.hp335897, r := 96571, t := 246552, hrt := by decide, hc1 := Block28672.hc1335897, hpExp := Block28672.hpExp335897, ht := by decide },
  { original := ⟨28839, by norm_num⟩, p := 335897, hp := Block28672.hp335897, r := 208790, t := 12375, hrt := by decide, hc1 := Block28672.hc1335897, hpExp := Block28672.hpExp335897, ht := by decide },
  { original := ⟨28840, by norm_num⟩, p := 335999, hp := Block28672.hp335999, r := 43528, t := 149232, hrt := by decide, hc1 := Block28672.hc1335999, hpExp := Block28672.hpExp335999, ht := by decide },
  { original := ⟨28841, by norm_num⟩, p := 336041, hp := Block28672.hp336041, r := 107535, t := 206389, hrt := by decide, hc1 := Block28672.hc1336041, hpExp := Block28672.hpExp336041, ht := by decide },
  { original := ⟨28842, by norm_num⟩, p := 336059, hp := Block28672.hp336059, r := 127987, t := 87133, hrt := by decide, hc1 := Block28672.hc1336059, hpExp := Block28672.hpExp336059, ht := by decide },
  { original := ⟨28843, by norm_num⟩, p := 336079, hp := Block28672.hp336079, r := 31595, t := 125149, hrt := by decide, hc1 := Block28672.hc1336079, hpExp := Block28672.hpExp336079, ht := by decide },
  { original := ⟨28844, by norm_num⟩, p := 336109, hp := Block28672.hp336109, r := 1370, t := 203676, hrt := by decide, hc1 := Block28672.hc1336109, hpExp := Block28672.hpExp336109, ht := by decide },
  { original := ⟨28845, by norm_num⟩, p := 336109, hp := Block28672.hp336109, r := 1906, t := 328946, hrt := by decide, hc1 := Block28672.hc1336109, hpExp := Block28672.hpExp336109, ht := by decide },
  { original := ⟨28846, by norm_num⟩, p := 336109, hp := Block28672.hp336109, r := 126315, t := 139596, hrt := by decide, hc1 := Block28672.hc1336109, hpExp := Block28672.hpExp336109, ht := by decide },
  { original := ⟨28847, by norm_num⟩, p := 336113, hp := Block28672.hp336113, r := 329135, t := 37625, hrt := by decide, hc1 := Block28672.hc1336113, hpExp := Block28672.hpExp336113, ht := by decide },
  { original := ⟨28848, by norm_num⟩, p := 336121, hp := Block28672.hp336121, r := 93555, t := 210341, hrt := by decide, hc1 := Block28672.hc1336121, hpExp := Block28672.hpExp336121, ht := by decide },
  { original := ⟨28849, by norm_num⟩, p := 336151, hp := Block28672.hp336151, r := 133682, t := 314453, hrt := by decide, hc1 := Block28672.hc1336151, hpExp := Block28672.hpExp336151, ht := by decide },
  { original := ⟨28850, by norm_num⟩, p := 336157, hp := Block28672.hp336157, r := 328382, t := 130424, hrt := by decide, hc1 := Block28672.hc1336157, hpExp := Block28672.hpExp336157, ht := by decide },
  { original := ⟨28851, by norm_num⟩, p := 336163, hp := Block28672.hp336163, r := 41370, t := 58330, hrt := by decide, hc1 := Block28672.hc1336163, hpExp := Block28672.hpExp336163, ht := by decide },
  { original := ⟨28852, by norm_num⟩, p := 336181, hp := Block28672.hp336181, r := 214376, t := 278492, hrt := by decide, hc1 := Block28672.hc1336181, hpExp := Block28672.hpExp336181, ht := by decide },
  { original := ⟨28853, by norm_num⟩, p := 336199, hp := Block28672.hp336199, r := 16275, t := 158873, hrt := by decide, hc1 := Block28672.hc1336199, hpExp := Block28672.hpExp336199, ht := by decide },
  { original := ⟨28854, by norm_num⟩, p := 336199, hp := Block28672.hp336199, r := 50930, t := 11630, hrt := by decide, hc1 := Block28672.hc1336199, hpExp := Block28672.hpExp336199, ht := by decide },
  { original := ⟨28855, by norm_num⟩, p := 336199, hp := Block28672.hp336199, r := 187688, t := 165696, hrt := by decide, hc1 := Block28672.hc1336199, hpExp := Block28672.hpExp336199, ht := by decide },
  { original := ⟨28856, by norm_num⟩, p := 336211, hp := Block28672.hp336211, r := 274423, t := 299498, hrt := by decide, hc1 := Block28672.hc1336211, hpExp := Block28672.hpExp336211, ht := by decide },
  { original := ⟨28857, by norm_num⟩, p := 336223, hp := Block28672.hp336223, r := 60336, t := 67773, hrt := by decide, hc1 := Block28672.hc1336223, hpExp := Block28672.hpExp336223, ht := by decide },
  { original := ⟨28858, by norm_num⟩, p := 336223, hp := Block28672.hp336223, r := 82239, t := 246568, hrt := by decide, hc1 := Block28672.hc1336223, hpExp := Block28672.hpExp336223, ht := by decide },
  { original := ⟨28859, by norm_num⟩, p := 336223, hp := Block28672.hp336223, r := 182223, t := 21882, hrt := by decide, hc1 := Block28672.hc1336223, hpExp := Block28672.hpExp336223, ht := by decide },
  { original := ⟨28860, by norm_num⟩, p := 336227, hp := Block28672.hp336227, r := 67191, t := 7505, hrt := by decide, hc1 := Block28672.hc1336227, hpExp := Block28672.hpExp336227, ht := by decide },
  { original := ⟨28861, by norm_num⟩, p := 336227, hp := Block28672.hp336227, r := 181855, t := 47468, hrt := by decide, hc1 := Block28672.hc1336227, hpExp := Block28672.hpExp336227, ht := by decide },
  { original := ⟨28862, by norm_num⟩, p := 336227, hp := Block28672.hp336227, r := 233315, t := 281254, hrt := by decide, hc1 := Block28672.hc1336227, hpExp := Block28672.hpExp336227, ht := by decide },
  { original := ⟨28863, by norm_num⟩, p := 336239, hp := Block28672.hp336239, r := 314469, t := 134909, hrt := by decide, hc1 := Block28672.hc1336239, hpExp := Block28672.hpExp336239, ht := by decide },
  { original := ⟨28864, by norm_num⟩, p := 336247, hp := Block28672.hp336247, r := 244733, t := 64711, hrt := by decide, hc1 := Block28672.hc1336247, hpExp := Block28672.hpExp336247, ht := by decide },
  { original := ⟨28865, by norm_num⟩, p := 336253, hp := Block28672.hp336253, r := 62428, t := 70057, hrt := by decide, hc1 := Block28672.hc1336253, hpExp := Block28672.hpExp336253, ht := by decide },
  { original := ⟨28866, by norm_num⟩, p := 336307, hp := Block28672.hp336307, r := 121808, t := 273590, hrt := by decide, hc1 := Block28672.hc1336307, hpExp := Block28672.hpExp336307, ht := by decide },
  { original := ⟨28867, by norm_num⟩, p := 336317, hp := Block28672.hp336317, r := 91798, t := 164682, hrt := by decide, hc1 := Block28672.hc1336317, hpExp := Block28672.hpExp336317, ht := by decide },
  { original := ⟨28868, by norm_num⟩, p := 336361, hp := Block28672.hp336361, r := 88213, t := 11637, hrt := by decide, hc1 := Block28672.hc1336361, hpExp := Block28672.hpExp336361, ht := by decide },
  { original := ⟨28869, by norm_num⟩, p := 336373, hp := Block28672.hp336373, r := 18087, t := 235044, hrt := by decide, hc1 := Block28672.hc1336373, hpExp := Block28672.hpExp336373, ht := by decide },
  { original := ⟨28870, by norm_num⟩, p := 336373, hp := Block28672.hp336373, r := 193849, t := 87413, hrt := by decide, hc1 := Block28672.hc1336373, hpExp := Block28672.hpExp336373, ht := by decide },
  { original := ⟨28871, by norm_num⟩, p := 336373, hp := Block28672.hp336373, r := 209882, t := 13916, hrt := by decide, hc1 := Block28672.hc1336373, hpExp := Block28672.hpExp336373, ht := by decide },
  { original := ⟨28872, by norm_num⟩, p := 336403, hp := Block28672.hp336403, r := 211299, t := 50142, hrt := by decide, hc1 := Block28672.hc1336403, hpExp := Block28672.hpExp336403, ht := by decide },
  { original := ⟨28873, by norm_num⟩, p := 336419, hp := Block28672.hp336419, r := 282535, t := 92619, hrt := by decide, hc1 := Block28672.hc1336419, hpExp := Block28672.hpExp336419, ht := by decide },
  { original := ⟨28874, by norm_num⟩, p := 336437, hp := Block28672.hp336437, r := 88678, t := 14325, hrt := by decide, hc1 := Block28672.hc1336437, hpExp := Block28672.hpExp336437, ht := by decide },
  { original := ⟨28875, by norm_num⟩, p := 336437, hp := Block28672.hp336437, r := 191594, t := 255377, hrt := by decide, hc1 := Block28672.hc1336437, hpExp := Block28672.hpExp336437, ht := by decide },
  { original := ⟨28876, by norm_num⟩, p := 336437, hp := Block28672.hp336437, r := 207782, t := 66735, hrt := by decide, hc1 := Block28672.hc1336437, hpExp := Block28672.hpExp336437, ht := by decide },
  { original := ⟨28877, by norm_num⟩, p := 336491, hp := Block28672.hp336491, r := 136873, t := 66977, hrt := by decide, hc1 := Block28672.hc1336491, hpExp := Block28672.hpExp336491, ht := by decide },
  { original := ⟨28878, by norm_num⟩, p := 336491, hp := Block28672.hp336491, r := 175149, t := 191811, hrt := by decide, hc1 := Block28672.hc1336491, hpExp := Block28672.hpExp336491, ht := by decide },
  { original := ⟨28879, by norm_num⟩, p := 336491, hp := Block28672.hp336491, r := 249098, t := 77703, hrt := by decide, hc1 := Block28672.hc1336491, hpExp := Block28672.hpExp336491, ht := by decide },
  { original := ⟨28880, by norm_num⟩, p := 336521, hp := Block28672.hp336521, r := 295923, t := 218870, hrt := by decide, hc1 := Block28672.hc1336521, hpExp := Block28672.hpExp336521, ht := by decide },
  { original := ⟨28881, by norm_num⟩, p := 336527, hp := Block28672.hp336527, r := 228237, t := 310002, hrt := by decide, hc1 := Block28672.hc1336527, hpExp := Block28672.hpExp336527, ht := by decide },
  { original := ⟨28882, by norm_num⟩, p := 336529, hp := Block28672.hp336529, r := 96849, t := 246890, hrt := by decide, hc1 := Block28672.hc1336529, hpExp := Block28672.hpExp336529, ht := by decide },
  { original := ⟨28883, by norm_num⟩, p := 336533, hp := Block28672.hp336533, r := 138033, t := 37039, hrt := by decide, hc1 := Block28672.hc1336533, hpExp := Block28672.hpExp336533, ht := by decide },
  { original := ⟨28884, by norm_num⟩, p := 336571, hp := Block28672.hp336571, r := 20949, t := 208131, hrt := by decide, hc1 := Block28672.hc1336571, hpExp := Block28672.hpExp336571, ht := by decide },
  { original := ⟨28885, by norm_num⟩, p := 336571, hp := Block28672.hp336571, r := 69875, t := 294273, hrt := by decide, hc1 := Block28672.hc1336571, hpExp := Block28672.hpExp336571, ht := by decide },
  { original := ⟨28886, by norm_num⟩, p := 336571, hp := Block28672.hp336571, r := 285606, t := 170738, hrt := by decide, hc1 := Block28672.hc1336571, hpExp := Block28672.hpExp336571, ht := by decide },
  { original := ⟨28887, by norm_num⟩, p := 336577, hp := Block28672.hp336577, r := 266099, t := 239098, hrt := by decide, hc1 := Block28672.hc1336577, hpExp := Block28672.hpExp336577, ht := by decide },
  { original := ⟨28888, by norm_num⟩, p := 336587, hp := Block28672.hp336587, r := 14981, t := 199039, hrt := by decide, hc1 := Block28672.hc1336587, hpExp := Block28672.hpExp336587, ht := by decide },
  { original := ⟨28889, by norm_num⟩, p := 336593, hp := Block28672.hp336593, r := 78097, t := 49400, hrt := by decide, hc1 := Block28672.hc1336593, hpExp := Block28672.hpExp336593, ht := by decide },
  { original := ⟨28890, by norm_num⟩, p := 336593, hp := Block28672.hp336593, r := 124114, t := 77495, hrt := by decide, hc1 := Block28672.hc1336593, hpExp := Block28672.hpExp336593, ht := by decide },
  { original := ⟨28891, by norm_num⟩, p := 336593, hp := Block28672.hp336593, r := 284797, t := 209698, hrt := by decide, hc1 := Block28672.hc1336593, hpExp := Block28672.hpExp336593, ht := by decide },
  { original := ⟨28892, by norm_num⟩, p := 336599, hp := Block28672.hp336599, r := 195819, t := 91437, hrt := by decide, hc1 := Block28672.hc1336599, hpExp := Block28672.hpExp336599, ht := by decide },
  { original := ⟨28893, by norm_num⟩, p := 336613, hp := Block28672.hp336613, r := 112393, t := 194177, hrt := by decide, hc1 := Block28672.hc1336613, hpExp := Block28672.hpExp336613, ht := by decide },
  { original := ⟨28894, by norm_num⟩, p := 336631, hp := Block28672.hp336631, r := 39002, t := 241994, hrt := by decide, hc1 := Block28672.hc1336631, hpExp := Block28672.hpExp336631, ht := by decide },
  { original := ⟨28895, by norm_num⟩, p := 336643, hp := Block28672.hp336643, r := 156482, t := 101010, hrt := by decide, hc1 := Block28672.hc1336643, hpExp := Block28672.hpExp336643, ht := by decide },
  { original := ⟨28896, by norm_num⟩, p := 336649, hp := Block28672.hp336649, r := 149082, t := 118071, hrt := by decide, hc1 := Block28672.hc1336649, hpExp := Block28672.hpExp336649, ht := by decide },
  { original := ⟨28897, by norm_num⟩, p := 336649, hp := Block28672.hp336649, r := 213475, t := 276528, hrt := by decide, hc1 := Block28672.hc1336649, hpExp := Block28672.hpExp336649, ht := by decide },
  { original := ⟨28898, by norm_num⟩, p := 336649, hp := Block28672.hp336649, r := 324585, t := 278699, hrt := by decide, hc1 := Block28672.hc1336649, hpExp := Block28672.hpExp336649, ht := by decide },
  { original := ⟨28899, by norm_num⟩, p := 336671, hp := Block28672.hp336671, r := 312768, t := 180541, hrt := by decide, hc1 := Block28672.hc1336671, hpExp := Block28672.hpExp336671, ht := by decide },
  { original := ⟨28900, by norm_num⟩, p := 336683, hp := Block28672.hp336683, r := 291682, t := 311234, hrt := by decide, hc1 := Block28672.hc1336683, hpExp := Block28672.hpExp336683, ht := by decide },
  { original := ⟨28901, by norm_num⟩, p := 336689, hp := Block28672.hp336689, r := 182866, t := 317180, hrt := by decide, hc1 := Block28672.hc1336689, hpExp := Block28672.hpExp336689, ht := by decide },
  { original := ⟨28902, by norm_num⟩, p := 336689, hp := Block28672.hp336689, r := 186368, t := 186682, hrt := by decide, hc1 := Block28672.hc1336689, hpExp := Block28672.hpExp336689, ht := by decide },
  { original := ⟨28903, by norm_num⟩, p := 336689, hp := Block28672.hp336689, r := 230457, t := 169516, hrt := by decide, hc1 := Block28672.hc1336689, hpExp := Block28672.hpExp336689, ht := by decide },
  { original := ⟨28904, by norm_num⟩, p := 336703, hp := Block28672.hp336703, r := 9186, t := 175342, hrt := by decide, hc1 := Block28672.hc1336703, hpExp := Block28672.hpExp336703, ht := by decide },
  { original := ⟨28905, by norm_num⟩, p := 336757, hp := Block28672.hp336757, r := 137053, t := 323920, hrt := by decide, hc1 := Block28672.hc1336757, hpExp := Block28672.hpExp336757, ht := by decide },
  { original := ⟨28906, by norm_num⟩, p := 336761, hp := Block28672.hp336761, r := 265570, t := 194921, hrt := by decide, hc1 := Block28672.hc1336761, hpExp := Block28672.hpExp336761, ht := by decide },
  { original := ⟨28907, by norm_num⟩, p := 336767, hp := Block28672.hp336767, r := 113297, t := 227159, hrt := by decide, hc1 := Block28672.hc1336767, hpExp := Block28672.hpExp336767, ht := by decide },
  { original := ⟨28908, by norm_num⟩, p := 336769, hp := Block28672.hp336769, r := 96127, t := 309226, hrt := by decide, hc1 := Block28672.hc1336769, hpExp := Block28672.hpExp336769, ht := by decide },
  { original := ⟨28909, by norm_num⟩, p := 336773, hp := Block28672.hp336773, r := 225750, t := 105565, hrt := by decide, hc1 := Block28672.hc1336773, hpExp := Block28672.hpExp336773, ht := by decide },
  { original := ⟨28910, by norm_num⟩, p := 336793, hp := Block28672.hp336793, r := 60335, t := 41028, hrt := by decide, hc1 := Block28672.hc1336793, hpExp := Block28672.hpExp336793, ht := by decide },
  { original := ⟨28911, by norm_num⟩, p := 336799, hp := Block28672.hp336799, r := 43329, t := 209958, hrt := by decide, hc1 := Block28672.hc1336799, hpExp := Block28672.hpExp336799, ht := by decide },
  { original := ⟨28912, by norm_num⟩, p := 336823, hp := Block28672.hp336823, r := 181741, t := 328212, hrt := by decide, hc1 := Block28672.hc1336823, hpExp := Block28672.hpExp336823, ht := by decide },
  { original := ⟨28913, by norm_num⟩, p := 336829, hp := Block28672.hp336829, r := 313105, t := 81111, hrt := by decide, hc1 := Block28672.hc1336829, hpExp := Block28672.hpExp336829, ht := by decide },
  { original := ⟨28914, by norm_num⟩, p := 336863, hp := Block28672.hp336863, r := 18973, t := 104022, hrt := by decide, hc1 := Block28672.hc1336863, hpExp := Block28672.hpExp336863, ht := by decide },
  { original := ⟨28915, by norm_num⟩, p := 336901, hp := Block28672.hp336901, r := 334860, t := 236360, hrt := by decide, hc1 := Block28672.hc1336901, hpExp := Block28672.hpExp336901, ht := by decide },
  { original := ⟨28916, by norm_num⟩, p := 336911, hp := Block28672.hp336911, r := 335853, t := 280195, hrt := by decide, hc1 := Block28672.hc1336911, hpExp := Block28672.hpExp336911, ht := by decide },
  { original := ⟨28917, by norm_num⟩, p := 336961, hp := Block28672.hp336961, r := 55216, t := 104885, hrt := by decide, hc1 := Block28672.hc1336961, hpExp := Block28672.hpExp336961, ht := by decide },
  { original := ⟨28918, by norm_num⟩, p := 336961, hp := Block28672.hp336961, r := 61178, t := 106196, hrt := by decide, hc1 := Block28672.hc1336961, hpExp := Block28672.hpExp336961, ht := by decide },
  { original := ⟨28919, by norm_num⟩, p := 336961, hp := Block28672.hp336961, r := 87209, t := 125880, hrt := by decide, hc1 := Block28672.hc1336961, hpExp := Block28672.hpExp336961, ht := by decide },
  { original := ⟨28920, by norm_num⟩, p := 336977, hp := Block28672.hp336977, r := 118931, t := 93278, hrt := by decide, hc1 := Block28672.hc1336977, hpExp := Block28672.hpExp336977, ht := by decide },
  { original := ⟨28921, by norm_num⟩, p := 336977, hp := Block28672.hp336977, r := 145977, t := 6703, hrt := by decide, hc1 := Block28672.hc1336977, hpExp := Block28672.hpExp336977, ht := by decide },
  { original := ⟨28922, by norm_num⟩, p := 336977, hp := Block28672.hp336977, r := 214114, t := 236996, hrt := by decide, hc1 := Block28672.hc1336977, hpExp := Block28672.hpExp336977, ht := by decide },
  { original := ⟨28923, by norm_num⟩, p := 336983, hp := Block28672.hp336983, r := 279799, t := 64066, hrt := by decide, hc1 := Block28672.hc1336983, hpExp := Block28672.hpExp336983, ht := by decide },
  { original := ⟨28924, by norm_num⟩, p := 336989, hp := Block28672.hp336989, r := 37887, t := 240397, hrt := by decide, hc1 := Block28672.hc1336989, hpExp := Block28672.hpExp336989, ht := by decide },
  { original := ⟨28925, by norm_num⟩, p := 336997, hp := Block28672.hp336997, r := 132913, t := 170899, hrt := by decide, hc1 := Block28672.hc1336997, hpExp := Block28672.hpExp336997, ht := by decide },
  { original := ⟨28926, by norm_num⟩, p := 337021, hp := Block28672.hp337021, r := 159334, t := 130582, hrt := by decide, hc1 := Block28672.hc1337021, hpExp := Block28672.hpExp337021, ht := by decide },
  { original := ⟨28927, by norm_num⟩, p := 337031, hp := Block28672.hp337031, r := 91573, t := 129848, hrt := by decide, hc1 := Block28672.hc1337031, hpExp := Block28672.hpExp337031, ht := by decide },
  { original := ⟨28928, by norm_num⟩, p := 337039, hp := Block28672.hp337039, r := 99258, t := 114805, hrt := by decide, hc1 := Block28672.hc1337039, hpExp := Block28672.hpExp337039, ht := by decide },
  { original := ⟨28929, by norm_num⟩, p := 337049, hp := Block28672.hp337049, r := 308225, t := 238614, hrt := by decide, hc1 := Block28672.hc1337049, hpExp := Block28672.hpExp337049, ht := by decide },
  { original := ⟨28930, by norm_num⟩, p := 337069, hp := Block28672.hp337069, r := 286827, t := 318085, hrt := by decide, hc1 := Block28672.hc1337069, hpExp := Block28672.hpExp337069, ht := by decide },
  { original := ⟨28931, by norm_num⟩, p := 337081, hp := Block28672.hp337081, r := 235122, t := 20512, hrt := by decide, hc1 := Block28672.hc1337081, hpExp := Block28672.hpExp337081, ht := by decide },
  { original := ⟨28932, by norm_num⟩, p := 337091, hp := Block28672.hp337091, r := 244342, t := 200352, hrt := by decide, hc1 := Block28672.hc1337091, hpExp := Block28672.hpExp337091, ht := by decide },
  { original := ⟨28933, by norm_num⟩, p := 337097, hp := Block28672.hp337097, r := 305898, t := 44051, hrt := by decide, hc1 := Block28672.hc1337097, hpExp := Block28672.hpExp337097, ht := by decide },
  { original := ⟨28934, by norm_num⟩, p := 337121, hp := Block28672.hp337121, r := 53345, t := 168237, hrt := by decide, hc1 := Block28672.hc1337121, hpExp := Block28672.hpExp337121, ht := by decide },
  { original := ⟨28935, by norm_num⟩, p := 337121, hp := Block28672.hp337121, r := 111678, t := 277325, hrt := by decide, hc1 := Block28672.hc1337121, hpExp := Block28672.hpExp337121, ht := by decide },
  { original := ⟨28936, by norm_num⟩, p := 337121, hp := Block28672.hp337121, r := 278359, t := 228680, hrt := by decide, hc1 := Block28672.hc1337121, hpExp := Block28672.hpExp337121, ht := by decide },
  { original := ⟨28937, by norm_num⟩, p := 337213, hp := Block28672.hp337213, r := 273075, t := 229697, hrt := by decide, hc1 := Block28672.hc1337213, hpExp := Block28672.hpExp337213, ht := by decide },
  { original := ⟨28938, by norm_num⟩, p := 337217, hp := Block28672.hp337217, r := 287489, t := 154772, hrt := by decide, hc1 := Block28672.hc1337217, hpExp := Block28672.hpExp337217, ht := by decide },
  { original := ⟨28939, by norm_num⟩, p := 337223, hp := Block28672.hp337223, r := 115771, t := 65174, hrt := by decide, hc1 := Block28672.hc1337223, hpExp := Block28672.hpExp337223, ht := by decide },
  { original := ⟨28940, by norm_num⟩, p := 337261, hp := Block28672.hp337261, r := 114854, t := 90842, hrt := by decide, hc1 := Block28672.hc1337261, hpExp := Block28672.hpExp337261, ht := by decide },
  { original := ⟨28941, by norm_num⟩, p := 337261, hp := Block28672.hp337261, r := 149119, t := 292069, hrt := by decide, hc1 := Block28672.hc1337261, hpExp := Block28672.hpExp337261, ht := by decide },
  { original := ⟨28942, by norm_num⟩, p := 337261, hp := Block28672.hp337261, r := 153816, t := 291611, hrt := by decide, hc1 := Block28672.hc1337261, hpExp := Block28672.hpExp337261, ht := by decide },
  { original := ⟨28943, by norm_num⟩, p := 337277, hp := Block28672.hp337277, r := 54092, t := 270442, hrt := by decide, hc1 := Block28672.hc1337277, hpExp := Block28672.hpExp337277, ht := by decide },
  { original := ⟨28944, by norm_num⟩, p := 337283, hp := Block28672.hp337283, r := 253034, t := 274520, hrt := by decide, hc1 := Block28672.hc1337283, hpExp := Block28672.hpExp337283, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime28672 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert28672 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert28672_original : CertSeq 28672 cert28672 := by intro i; fin_cases i <;> rfl

theorem cert28672_rawRoot (i : Fin 256) : rawEval (cert28672 i).p (cert28672 i).r = 0 := by
  exact cert_rawRoot (cert28672 i)

@[simp] theorem prime28672_absNorm (i : Fin 256) :
    (prime28672 i).asIdeal.absNorm = (cert28672 i).p := by
  simp [prime28672]

@[simp] theorem prime28672_inertiaDeg (i : Fin 256) :
    (prime28672 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime28672]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert28672_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert28672_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28672_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28672_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
