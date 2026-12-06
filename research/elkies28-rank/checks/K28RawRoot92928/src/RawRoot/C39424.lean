import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block39424
theorem hp473443 : Nat.Prime 473443 := by norm_num
theorem hc1473443 : (K28Cubic.c1 : ZMod 473443) ≠ 0 := by decide
theorem hpExp473443 : ¬ 473443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473453 : Nat.Prime 473453 := by norm_num
theorem hc1473453 : (K28Cubic.c1 : ZMod 473453) ≠ 0 := by decide
theorem hpExp473453 : ¬ 473453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473471 : Nat.Prime 473471 := by norm_num
theorem hc1473471 : (K28Cubic.c1 : ZMod 473471) ≠ 0 := by decide
theorem hpExp473471 : ¬ 473471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473477 : Nat.Prime 473477 := by norm_num
theorem hc1473477 : (K28Cubic.c1 : ZMod 473477) ≠ 0 := by decide
theorem hpExp473477 : ¬ 473477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473479 : Nat.Prime 473479 := by norm_num
theorem hc1473479 : (K28Cubic.c1 : ZMod 473479) ≠ 0 := by decide
theorem hpExp473479 : ¬ 473479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473497 : Nat.Prime 473497 := by norm_num
theorem hc1473497 : (K28Cubic.c1 : ZMod 473497) ≠ 0 := by decide
theorem hpExp473497 : ¬ 473497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473503 : Nat.Prime 473503 := by norm_num
theorem hc1473503 : (K28Cubic.c1 : ZMod 473503) ≠ 0 := by decide
theorem hpExp473503 : ¬ 473503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473507 : Nat.Prime 473507 := by norm_num
theorem hc1473507 : (K28Cubic.c1 : ZMod 473507) ≠ 0 := by decide
theorem hpExp473507 : ¬ 473507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473513 : Nat.Prime 473513 := by norm_num
theorem hc1473513 : (K28Cubic.c1 : ZMod 473513) ≠ 0 := by decide
theorem hpExp473513 : ¬ 473513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473531 : Nat.Prime 473531 := by norm_num
theorem hc1473531 : (K28Cubic.c1 : ZMod 473531) ≠ 0 := by decide
theorem hpExp473531 : ¬ 473531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473533 : Nat.Prime 473533 := by norm_num
theorem hc1473533 : (K28Cubic.c1 : ZMod 473533) ≠ 0 := by decide
theorem hpExp473533 : ¬ 473533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473549 : Nat.Prime 473549 := by norm_num
theorem hc1473549 : (K28Cubic.c1 : ZMod 473549) ≠ 0 := by decide
theorem hpExp473549 : ¬ 473549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473597 : Nat.Prime 473597 := by norm_num
theorem hc1473597 : (K28Cubic.c1 : ZMod 473597) ≠ 0 := by decide
theorem hpExp473597 : ¬ 473597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473617 : Nat.Prime 473617 := by norm_num
theorem hc1473617 : (K28Cubic.c1 : ZMod 473617) ≠ 0 := by decide
theorem hpExp473617 : ¬ 473617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473647 : Nat.Prime 473647 := by norm_num
theorem hc1473647 : (K28Cubic.c1 : ZMod 473647) ≠ 0 := by decide
theorem hpExp473647 : ¬ 473647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473719 : Nat.Prime 473719 := by norm_num
theorem hc1473719 : (K28Cubic.c1 : ZMod 473719) ≠ 0 := by decide
theorem hpExp473719 : ¬ 473719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473741 : Nat.Prime 473741 := by norm_num
theorem hc1473741 : (K28Cubic.c1 : ZMod 473741) ≠ 0 := by decide
theorem hpExp473741 : ¬ 473741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473839 : Nat.Prime 473839 := by norm_num
theorem hc1473839 : (K28Cubic.c1 : ZMod 473839) ≠ 0 := by decide
theorem hpExp473839 : ¬ 473839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473857 : Nat.Prime 473857 := by norm_num
theorem hc1473857 : (K28Cubic.c1 : ZMod 473857) ≠ 0 := by decide
theorem hpExp473857 : ¬ 473857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473861 : Nat.Prime 473861 := by norm_num
theorem hc1473861 : (K28Cubic.c1 : ZMod 473861) ≠ 0 := by decide
theorem hpExp473861 : ¬ 473861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473899 : Nat.Prime 473899 := by norm_num
theorem hc1473899 : (K28Cubic.c1 : ZMod 473899) ≠ 0 := by decide
theorem hpExp473899 : ¬ 473899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473923 : Nat.Prime 473923 := by norm_num
theorem hc1473923 : (K28Cubic.c1 : ZMod 473923) ≠ 0 := by decide
theorem hpExp473923 : ¬ 473923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473929 : Nat.Prime 473929 := by norm_num
theorem hc1473929 : (K28Cubic.c1 : ZMod 473929) ≠ 0 := by decide
theorem hpExp473929 : ¬ 473929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473939 : Nat.Prime 473939 := by norm_num
theorem hc1473939 : (K28Cubic.c1 : ZMod 473939) ≠ 0 := by decide
theorem hpExp473939 : ¬ 473939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473951 : Nat.Prime 473951 := by norm_num
theorem hc1473951 : (K28Cubic.c1 : ZMod 473951) ≠ 0 := by decide
theorem hpExp473951 : ¬ 473951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473953 : Nat.Prime 473953 := by norm_num
theorem hc1473953 : (K28Cubic.c1 : ZMod 473953) ≠ 0 := by decide
theorem hpExp473953 : ¬ 473953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473971 : Nat.Prime 473971 := by norm_num
theorem hc1473971 : (K28Cubic.c1 : ZMod 473971) ≠ 0 := by decide
theorem hpExp473971 : ¬ 473971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473981 : Nat.Prime 473981 := by norm_num
theorem hc1473981 : (K28Cubic.c1 : ZMod 473981) ≠ 0 := by decide
theorem hpExp473981 : ¬ 473981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474037 : Nat.Prime 474037 := by norm_num
theorem hc1474037 : (K28Cubic.c1 : ZMod 474037) ≠ 0 := by decide
theorem hpExp474037 : ¬ 474037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474043 : Nat.Prime 474043 := by norm_num
theorem hc1474043 : (K28Cubic.c1 : ZMod 474043) ≠ 0 := by decide
theorem hpExp474043 : ¬ 474043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474059 : Nat.Prime 474059 := by norm_num
theorem hc1474059 : (K28Cubic.c1 : ZMod 474059) ≠ 0 := by decide
theorem hpExp474059 : ¬ 474059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474073 : Nat.Prime 474073 := by norm_num
theorem hc1474073 : (K28Cubic.c1 : ZMod 474073) ≠ 0 := by decide
theorem hpExp474073 : ¬ 474073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474101 : Nat.Prime 474101 := by norm_num
theorem hc1474101 : (K28Cubic.c1 : ZMod 474101) ≠ 0 := by decide
theorem hpExp474101 : ¬ 474101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474119 : Nat.Prime 474119 := by norm_num
theorem hc1474119 : (K28Cubic.c1 : ZMod 474119) ≠ 0 := by decide
theorem hpExp474119 : ¬ 474119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474151 : Nat.Prime 474151 := by norm_num
theorem hc1474151 : (K28Cubic.c1 : ZMod 474151) ≠ 0 := by decide
theorem hpExp474151 : ¬ 474151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474163 : Nat.Prime 474163 := by norm_num
theorem hc1474163 : (K28Cubic.c1 : ZMod 474163) ≠ 0 := by decide
theorem hpExp474163 : ¬ 474163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474169 : Nat.Prime 474169 := by norm_num
theorem hc1474169 : (K28Cubic.c1 : ZMod 474169) ≠ 0 := by decide
theorem hpExp474169 : ¬ 474169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474197 : Nat.Prime 474197 := by norm_num
theorem hc1474197 : (K28Cubic.c1 : ZMod 474197) ≠ 0 := by decide
theorem hpExp474197 : ¬ 474197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474211 : Nat.Prime 474211 := by norm_num
theorem hc1474211 : (K28Cubic.c1 : ZMod 474211) ≠ 0 := by decide
theorem hpExp474211 : ¬ 474211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474263 : Nat.Prime 474263 := by norm_num
theorem hc1474263 : (K28Cubic.c1 : ZMod 474263) ≠ 0 := by decide
theorem hpExp474263 : ¬ 474263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474307 : Nat.Prime 474307 := by norm_num
theorem hc1474307 : (K28Cubic.c1 : ZMod 474307) ≠ 0 := by decide
theorem hpExp474307 : ¬ 474307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474337 : Nat.Prime 474337 := by norm_num
theorem hc1474337 : (K28Cubic.c1 : ZMod 474337) ≠ 0 := by decide
theorem hpExp474337 : ¬ 474337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474343 : Nat.Prime 474343 := by norm_num
theorem hc1474343 : (K28Cubic.c1 : ZMod 474343) ≠ 0 := by decide
theorem hpExp474343 : ¬ 474343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474347 : Nat.Prime 474347 := by norm_num
theorem hc1474347 : (K28Cubic.c1 : ZMod 474347) ≠ 0 := by decide
theorem hpExp474347 : ¬ 474347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474359 : Nat.Prime 474359 := by norm_num
theorem hc1474359 : (K28Cubic.c1 : ZMod 474359) ≠ 0 := by decide
theorem hpExp474359 : ¬ 474359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474379 : Nat.Prime 474379 := by norm_num
theorem hc1474379 : (K28Cubic.c1 : ZMod 474379) ≠ 0 := by decide
theorem hpExp474379 : ¬ 474379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474389 : Nat.Prime 474389 := by norm_num
theorem hc1474389 : (K28Cubic.c1 : ZMod 474389) ≠ 0 := by decide
theorem hpExp474389 : ¬ 474389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474391 : Nat.Prime 474391 := by norm_num
theorem hc1474391 : (K28Cubic.c1 : ZMod 474391) ≠ 0 := by decide
theorem hpExp474391 : ¬ 474391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474413 : Nat.Prime 474413 := by norm_num
theorem hc1474413 : (K28Cubic.c1 : ZMod 474413) ≠ 0 := by decide
theorem hpExp474413 : ¬ 474413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474437 : Nat.Prime 474437 := by norm_num
theorem hc1474437 : (K28Cubic.c1 : ZMod 474437) ≠ 0 := by decide
theorem hpExp474437 : ¬ 474437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474491 : Nat.Prime 474491 := by norm_num
theorem hc1474491 : (K28Cubic.c1 : ZMod 474491) ≠ 0 := by decide
theorem hpExp474491 : ¬ 474491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474499 : Nat.Prime 474499 := by norm_num
theorem hc1474499 : (K28Cubic.c1 : ZMod 474499) ≠ 0 := by decide
theorem hpExp474499 : ¬ 474499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474503 : Nat.Prime 474503 := by norm_num
theorem hc1474503 : (K28Cubic.c1 : ZMod 474503) ≠ 0 := by decide
theorem hpExp474503 : ¬ 474503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474533 : Nat.Prime 474533 := by norm_num
theorem hc1474533 : (K28Cubic.c1 : ZMod 474533) ≠ 0 := by decide
theorem hpExp474533 : ¬ 474533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474571 : Nat.Prime 474571 := by norm_num
theorem hc1474571 : (K28Cubic.c1 : ZMod 474571) ≠ 0 := by decide
theorem hpExp474571 : ¬ 474571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474583 : Nat.Prime 474583 := by norm_num
theorem hc1474583 : (K28Cubic.c1 : ZMod 474583) ≠ 0 := by decide
theorem hpExp474583 : ¬ 474583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474619 : Nat.Prime 474619 := by norm_num
theorem hc1474619 : (K28Cubic.c1 : ZMod 474619) ≠ 0 := by decide
theorem hpExp474619 : ¬ 474619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474629 : Nat.Prime 474629 := by norm_num
theorem hc1474629 : (K28Cubic.c1 : ZMod 474629) ≠ 0 := by decide
theorem hpExp474629 : ¬ 474629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474647 : Nat.Prime 474647 := by norm_num
theorem hc1474647 : (K28Cubic.c1 : ZMod 474647) ≠ 0 := by decide
theorem hpExp474647 : ¬ 474647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474659 : Nat.Prime 474659 := by norm_num
theorem hc1474659 : (K28Cubic.c1 : ZMod 474659) ≠ 0 := by decide
theorem hpExp474659 : ¬ 474659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474667 : Nat.Prime 474667 := by norm_num
theorem hc1474667 : (K28Cubic.c1 : ZMod 474667) ≠ 0 := by decide
theorem hpExp474667 : ¬ 474667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474671 : Nat.Prime 474671 := by norm_num
theorem hc1474671 : (K28Cubic.c1 : ZMod 474671) ≠ 0 := by decide
theorem hpExp474671 : ¬ 474671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474707 : Nat.Prime 474707 := by norm_num
theorem hc1474707 : (K28Cubic.c1 : ZMod 474707) ≠ 0 := by decide
theorem hpExp474707 : ¬ 474707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474709 : Nat.Prime 474709 := by norm_num
theorem hc1474709 : (K28Cubic.c1 : ZMod 474709) ≠ 0 := by decide
theorem hpExp474709 : ¬ 474709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474751 : Nat.Prime 474751 := by norm_num
theorem hc1474751 : (K28Cubic.c1 : ZMod 474751) ≠ 0 := by decide
theorem hpExp474751 : ¬ 474751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474757 : Nat.Prime 474757 := by norm_num
theorem hc1474757 : (K28Cubic.c1 : ZMod 474757) ≠ 0 := by decide
theorem hpExp474757 : ¬ 474757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474787 : Nat.Prime 474787 := by norm_num
theorem hc1474787 : (K28Cubic.c1 : ZMod 474787) ≠ 0 := by decide
theorem hpExp474787 : ¬ 474787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474809 : Nat.Prime 474809 := by norm_num
theorem hc1474809 : (K28Cubic.c1 : ZMod 474809) ≠ 0 := by decide
theorem hpExp474809 : ¬ 474809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474811 : Nat.Prime 474811 := by norm_num
theorem hc1474811 : (K28Cubic.c1 : ZMod 474811) ≠ 0 := by decide
theorem hpExp474811 : ¬ 474811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474839 : Nat.Prime 474839 := by norm_num
theorem hc1474839 : (K28Cubic.c1 : ZMod 474839) ≠ 0 := by decide
theorem hpExp474839 : ¬ 474839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474899 : Nat.Prime 474899 := by norm_num
theorem hc1474899 : (K28Cubic.c1 : ZMod 474899) ≠ 0 := by decide
theorem hpExp474899 : ¬ 474899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474907 : Nat.Prime 474907 := by norm_num
theorem hc1474907 : (K28Cubic.c1 : ZMod 474907) ≠ 0 := by decide
theorem hpExp474907 : ¬ 474907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474911 : Nat.Prime 474911 := by norm_num
theorem hc1474911 : (K28Cubic.c1 : ZMod 474911) ≠ 0 := by decide
theorem hpExp474911 : ¬ 474911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474917 : Nat.Prime 474917 := by norm_num
theorem hc1474917 : (K28Cubic.c1 : ZMod 474917) ≠ 0 := by decide
theorem hpExp474917 : ¬ 474917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474937 : Nat.Prime 474937 := by norm_num
theorem hc1474937 : (K28Cubic.c1 : ZMod 474937) ≠ 0 := by decide
theorem hpExp474937 : ¬ 474937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474941 : Nat.Prime 474941 := by norm_num
theorem hc1474941 : (K28Cubic.c1 : ZMod 474941) ≠ 0 := by decide
theorem hpExp474941 : ¬ 474941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474949 : Nat.Prime 474949 := by norm_num
theorem hc1474949 : (K28Cubic.c1 : ZMod 474949) ≠ 0 := by decide
theorem hpExp474949 : ¬ 474949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474959 : Nat.Prime 474959 := by norm_num
theorem hc1474959 : (K28Cubic.c1 : ZMod 474959) ≠ 0 := by decide
theorem hpExp474959 : ¬ 474959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474977 : Nat.Prime 474977 := by norm_num
theorem hc1474977 : (K28Cubic.c1 : ZMod 474977) ≠ 0 := by decide
theorem hpExp474977 : ¬ 474977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp474983 : Nat.Prime 474983 := by norm_num
theorem hc1474983 : (K28Cubic.c1 : ZMod 474983) ≠ 0 := by decide
theorem hpExp474983 : ¬ 474983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 474983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475037 : Nat.Prime 475037 := by norm_num
theorem hc1475037 : (K28Cubic.c1 : ZMod 475037) ≠ 0 := by decide
theorem hpExp475037 : ¬ 475037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475073 : Nat.Prime 475073 := by norm_num
theorem hc1475073 : (K28Cubic.c1 : ZMod 475073) ≠ 0 := by decide
theorem hpExp475073 : ¬ 475073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475081 : Nat.Prime 475081 := by norm_num
theorem hc1475081 : (K28Cubic.c1 : ZMod 475081) ≠ 0 := by decide
theorem hpExp475081 : ¬ 475081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475091 : Nat.Prime 475091 := by norm_num
theorem hc1475091 : (K28Cubic.c1 : ZMod 475091) ≠ 0 := by decide
theorem hpExp475091 : ¬ 475091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475093 : Nat.Prime 475093 := by norm_num
theorem hc1475093 : (K28Cubic.c1 : ZMod 475093) ≠ 0 := by decide
theorem hpExp475093 : ¬ 475093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475103 : Nat.Prime 475103 := by norm_num
theorem hc1475103 : (K28Cubic.c1 : ZMod 475103) ≠ 0 := by decide
theorem hpExp475103 : ¬ 475103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475109 : Nat.Prime 475109 := by norm_num
theorem hc1475109 : (K28Cubic.c1 : ZMod 475109) ≠ 0 := by decide
theorem hpExp475109 : ¬ 475109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475141 : Nat.Prime 475141 := by norm_num
theorem hc1475141 : (K28Cubic.c1 : ZMod 475141) ≠ 0 := by decide
theorem hpExp475141 : ¬ 475141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475147 : Nat.Prime 475147 := by norm_num
theorem hc1475147 : (K28Cubic.c1 : ZMod 475147) ≠ 0 := by decide
theorem hpExp475147 : ¬ 475147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475151 : Nat.Prime 475151 := by norm_num
theorem hc1475151 : (K28Cubic.c1 : ZMod 475151) ≠ 0 := by decide
theorem hpExp475151 : ¬ 475151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475159 : Nat.Prime 475159 := by norm_num
theorem hc1475159 : (K28Cubic.c1 : ZMod 475159) ≠ 0 := by decide
theorem hpExp475159 : ¬ 475159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475169 : Nat.Prime 475169 := by norm_num
theorem hc1475169 : (K28Cubic.c1 : ZMod 475169) ≠ 0 := by decide
theorem hpExp475169 : ¬ 475169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475207 : Nat.Prime 475207 := by norm_num
theorem hc1475207 : (K28Cubic.c1 : ZMod 475207) ≠ 0 := by decide
theorem hpExp475207 : ¬ 475207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475219 : Nat.Prime 475219 := by norm_num
theorem hc1475219 : (K28Cubic.c1 : ZMod 475219) ≠ 0 := by decide
theorem hpExp475219 : ¬ 475219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475243 : Nat.Prime 475243 := by norm_num
theorem hc1475243 : (K28Cubic.c1 : ZMod 475243) ≠ 0 := by decide
theorem hpExp475243 : ¬ 475243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475271 : Nat.Prime 475271 := by norm_num
theorem hc1475271 : (K28Cubic.c1 : ZMod 475271) ≠ 0 := by decide
theorem hpExp475271 : ¬ 475271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475273 : Nat.Prime 475273 := by norm_num
theorem hc1475273 : (K28Cubic.c1 : ZMod 475273) ≠ 0 := by decide
theorem hpExp475273 : ¬ 475273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475301 : Nat.Prime 475301 := by norm_num
theorem hc1475301 : (K28Cubic.c1 : ZMod 475301) ≠ 0 := by decide
theorem hpExp475301 : ¬ 475301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475327 : Nat.Prime 475327 := by norm_num
theorem hc1475327 : (K28Cubic.c1 : ZMod 475327) ≠ 0 := by decide
theorem hpExp475327 : ¬ 475327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475333 : Nat.Prime 475333 := by norm_num
theorem hc1475333 : (K28Cubic.c1 : ZMod 475333) ≠ 0 := by decide
theorem hpExp475333 : ¬ 475333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475351 : Nat.Prime 475351 := by norm_num
theorem hc1475351 : (K28Cubic.c1 : ZMod 475351) ≠ 0 := by decide
theorem hpExp475351 : ¬ 475351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475367 : Nat.Prime 475367 := by norm_num
theorem hc1475367 : (K28Cubic.c1 : ZMod 475367) ≠ 0 := by decide
theorem hpExp475367 : ¬ 475367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475369 : Nat.Prime 475369 := by norm_num
theorem hc1475369 : (K28Cubic.c1 : ZMod 475369) ≠ 0 := by decide
theorem hpExp475369 : ¬ 475369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475381 : Nat.Prime 475381 := by norm_num
theorem hc1475381 : (K28Cubic.c1 : ZMod 475381) ≠ 0 := by decide
theorem hpExp475381 : ¬ 475381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475421 : Nat.Prime 475421 := by norm_num
theorem hc1475421 : (K28Cubic.c1 : ZMod 475421) ≠ 0 := by decide
theorem hpExp475421 : ¬ 475421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475429 : Nat.Prime 475429 := by norm_num
theorem hc1475429 : (K28Cubic.c1 : ZMod 475429) ≠ 0 := by decide
theorem hpExp475429 : ¬ 475429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475457 : Nat.Prime 475457 := by norm_num
theorem hc1475457 : (K28Cubic.c1 : ZMod 475457) ≠ 0 := by decide
theorem hpExp475457 : ¬ 475457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475469 : Nat.Prime 475469 := by norm_num
theorem hc1475469 : (K28Cubic.c1 : ZMod 475469) ≠ 0 := by decide
theorem hpExp475469 : ¬ 475469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475483 : Nat.Prime 475483 := by norm_num
theorem hc1475483 : (K28Cubic.c1 : ZMod 475483) ≠ 0 := by decide
theorem hpExp475483 : ¬ 475483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475523 : Nat.Prime 475523 := by norm_num
theorem hc1475523 : (K28Cubic.c1 : ZMod 475523) ≠ 0 := by decide
theorem hpExp475523 : ¬ 475523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475529 : Nat.Prime 475529 := by norm_num
theorem hc1475529 : (K28Cubic.c1 : ZMod 475529) ≠ 0 := by decide
theorem hpExp475529 : ¬ 475529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475549 : Nat.Prime 475549 := by norm_num
theorem hc1475549 : (K28Cubic.c1 : ZMod 475549) ≠ 0 := by decide
theorem hpExp475549 : ¬ 475549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475583 : Nat.Prime 475583 := by norm_num
theorem hc1475583 : (K28Cubic.c1 : ZMod 475583) ≠ 0 := by decide
theorem hpExp475583 : ¬ 475583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475613 : Nat.Prime 475613 := by norm_num
theorem hc1475613 : (K28Cubic.c1 : ZMod 475613) ≠ 0 := by decide
theorem hpExp475613 : ¬ 475613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475621 : Nat.Prime 475621 := by norm_num
theorem hc1475621 : (K28Cubic.c1 : ZMod 475621) ≠ 0 := by decide
theorem hpExp475621 : ¬ 475621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475649 : Nat.Prime 475649 := by norm_num
theorem hc1475649 : (K28Cubic.c1 : ZMod 475649) ≠ 0 := by decide
theorem hpExp475649 : ¬ 475649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475669 : Nat.Prime 475669 := by norm_num
theorem hc1475669 : (K28Cubic.c1 : ZMod 475669) ≠ 0 := by decide
theorem hpExp475669 : ¬ 475669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475679 : Nat.Prime 475679 := by norm_num
theorem hc1475679 : (K28Cubic.c1 : ZMod 475679) ≠ 0 := by decide
theorem hpExp475679 : ¬ 475679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475691 : Nat.Prime 475691 := by norm_num
theorem hc1475691 : (K28Cubic.c1 : ZMod 475691) ≠ 0 := by decide
theorem hpExp475691 : ¬ 475691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475693 : Nat.Prime 475693 := by norm_num
theorem hc1475693 : (K28Cubic.c1 : ZMod 475693) ≠ 0 := by decide
theorem hpExp475693 : ¬ 475693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475721 : Nat.Prime 475721 := by norm_num
theorem hc1475721 : (K28Cubic.c1 : ZMod 475721) ≠ 0 := by decide
theorem hpExp475721 : ¬ 475721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475729 : Nat.Prime 475729 := by norm_num
theorem hc1475729 : (K28Cubic.c1 : ZMod 475729) ≠ 0 := by decide
theorem hpExp475729 : ¬ 475729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475753 : Nat.Prime 475753 := by norm_num
theorem hc1475753 : (K28Cubic.c1 : ZMod 475753) ≠ 0 := by decide
theorem hpExp475753 : ¬ 475753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475759 : Nat.Prime 475759 := by norm_num
theorem hc1475759 : (K28Cubic.c1 : ZMod 475759) ≠ 0 := by decide
theorem hpExp475759 : ¬ 475759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475763 : Nat.Prime 475763 := by norm_num
theorem hc1475763 : (K28Cubic.c1 : ZMod 475763) ≠ 0 := by decide
theorem hpExp475763 : ¬ 475763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475793 : Nat.Prime 475793 := by norm_num
theorem hc1475793 : (K28Cubic.c1 : ZMod 475793) ≠ 0 := by decide
theorem hpExp475793 : ¬ 475793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475823 : Nat.Prime 475823 := by norm_num
theorem hc1475823 : (K28Cubic.c1 : ZMod 475823) ≠ 0 := by decide
theorem hpExp475823 : ¬ 475823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475831 : Nat.Prime 475831 := by norm_num
theorem hc1475831 : (K28Cubic.c1 : ZMod 475831) ≠ 0 := by decide
theorem hpExp475831 : ¬ 475831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475841 : Nat.Prime 475841 := by norm_num
theorem hc1475841 : (K28Cubic.c1 : ZMod 475841) ≠ 0 := by decide
theorem hpExp475841 : ¬ 475841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475859 : Nat.Prime 475859 := by norm_num
theorem hc1475859 : (K28Cubic.c1 : ZMod 475859) ≠ 0 := by decide
theorem hpExp475859 : ¬ 475859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475877 : Nat.Prime 475877 := by norm_num
theorem hc1475877 : (K28Cubic.c1 : ZMod 475877) ≠ 0 := by decide
theorem hpExp475877 : ¬ 475877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475879 : Nat.Prime 475879 := by norm_num
theorem hc1475879 : (K28Cubic.c1 : ZMod 475879) ≠ 0 := by decide
theorem hpExp475879 : ¬ 475879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475889 : Nat.Prime 475889 := by norm_num
theorem hc1475889 : (K28Cubic.c1 : ZMod 475889) ≠ 0 := by decide
theorem hpExp475889 : ¬ 475889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475903 : Nat.Prime 475903 := by norm_num
theorem hc1475903 : (K28Cubic.c1 : ZMod 475903) ≠ 0 := by decide
theorem hpExp475903 : ¬ 475903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475907 : Nat.Prime 475907 := by norm_num
theorem hc1475907 : (K28Cubic.c1 : ZMod 475907) ≠ 0 := by decide
theorem hpExp475907 : ¬ 475907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475933 : Nat.Prime 475933 := by norm_num
theorem hc1475933 : (K28Cubic.c1 : ZMod 475933) ≠ 0 := by decide
theorem hpExp475933 : ¬ 475933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp475991 : Nat.Prime 475991 := by norm_num
theorem hc1475991 : (K28Cubic.c1 : ZMod 475991) ≠ 0 := by decide
theorem hpExp475991 : ¬ 475991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 475991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476023 : Nat.Prime 476023 := by norm_num
theorem hc1476023 : (K28Cubic.c1 : ZMod 476023) ≠ 0 := by decide
theorem hpExp476023 : ¬ 476023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476027 : Nat.Prime 476027 := by norm_num
theorem hc1476027 : (K28Cubic.c1 : ZMod 476027) ≠ 0 := by decide
theorem hpExp476027 : ¬ 476027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476039 : Nat.Prime 476039 := by norm_num
theorem hc1476039 : (K28Cubic.c1 : ZMod 476039) ≠ 0 := by decide
theorem hpExp476039 : ¬ 476039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476087 : Nat.Prime 476087 := by norm_num
theorem hc1476087 : (K28Cubic.c1 : ZMod 476087) ≠ 0 := by decide
theorem hpExp476087 : ¬ 476087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476089 : Nat.Prime 476089 := by norm_num
theorem hc1476089 : (K28Cubic.c1 : ZMod 476089) ≠ 0 := by decide
theorem hpExp476089 : ¬ 476089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476101 : Nat.Prime 476101 := by norm_num
theorem hc1476101 : (K28Cubic.c1 : ZMod 476101) ≠ 0 := by decide
theorem hpExp476101 : ¬ 476101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476137 : Nat.Prime 476137 := by norm_num
theorem hc1476137 : (K28Cubic.c1 : ZMod 476137) ≠ 0 := by decide
theorem hpExp476137 : ¬ 476137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476143 : Nat.Prime 476143 := by norm_num
theorem hc1476143 : (K28Cubic.c1 : ZMod 476143) ≠ 0 := by decide
theorem hpExp476143 : ¬ 476143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476183 : Nat.Prime 476183 := by norm_num
theorem hc1476183 : (K28Cubic.c1 : ZMod 476183) ≠ 0 := by decide
theorem hpExp476183 : ¬ 476183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476233 : Nat.Prime 476233 := by norm_num
theorem hc1476233 : (K28Cubic.c1 : ZMod 476233) ≠ 0 := by decide
theorem hpExp476233 : ¬ 476233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476237 : Nat.Prime 476237 := by norm_num
theorem hc1476237 : (K28Cubic.c1 : ZMod 476237) ≠ 0 := by decide
theorem hpExp476237 : ¬ 476237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476243 : Nat.Prime 476243 := by norm_num
theorem hc1476243 : (K28Cubic.c1 : ZMod 476243) ≠ 0 := by decide
theorem hpExp476243 : ¬ 476243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476249 : Nat.Prime 476249 := by norm_num
theorem hc1476249 : (K28Cubic.c1 : ZMod 476249) ≠ 0 := by decide
theorem hpExp476249 : ¬ 476249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476279 : Nat.Prime 476279 := by norm_num
theorem hc1476279 : (K28Cubic.c1 : ZMod 476279) ≠ 0 := by decide
theorem hpExp476279 : ¬ 476279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476317 : Nat.Prime 476317 := by norm_num
theorem hc1476317 : (K28Cubic.c1 : ZMod 476317) ≠ 0 := by decide
theorem hpExp476317 : ¬ 476317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476347 : Nat.Prime 476347 := by norm_num
theorem hc1476347 : (K28Cubic.c1 : ZMod 476347) ≠ 0 := by decide
theorem hpExp476347 : ¬ 476347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476351 : Nat.Prime 476351 := by norm_num
theorem hc1476351 : (K28Cubic.c1 : ZMod 476351) ≠ 0 := by decide
theorem hpExp476351 : ¬ 476351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476363 : Nat.Prime 476363 := by norm_num
theorem hc1476363 : (K28Cubic.c1 : ZMod 476363) ≠ 0 := by decide
theorem hpExp476363 : ¬ 476363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476369 : Nat.Prime 476369 := by norm_num
theorem hc1476369 : (K28Cubic.c1 : ZMod 476369) ≠ 0 := by decide
theorem hpExp476369 : ¬ 476369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476401 : Nat.Prime 476401 := by norm_num
theorem hc1476401 : (K28Cubic.c1 : ZMod 476401) ≠ 0 := by decide
theorem hpExp476401 : ¬ 476401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476419 : Nat.Prime 476419 := by norm_num
theorem hc1476419 : (K28Cubic.c1 : ZMod 476419) ≠ 0 := by decide
theorem hpExp476419 : ¬ 476419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476423 : Nat.Prime 476423 := by norm_num
theorem hc1476423 : (K28Cubic.c1 : ZMod 476423) ≠ 0 := by decide
theorem hpExp476423 : ¬ 476423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476467 : Nat.Prime 476467 := by norm_num
theorem hc1476467 : (K28Cubic.c1 : ZMod 476467) ≠ 0 := by decide
theorem hpExp476467 : ¬ 476467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476477 : Nat.Prime 476477 := by norm_num
theorem hc1476477 : (K28Cubic.c1 : ZMod 476477) ≠ 0 := by decide
theorem hpExp476477 : ¬ 476477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476479 : Nat.Prime 476479 := by norm_num
theorem hc1476479 : (K28Cubic.c1 : ZMod 476479) ≠ 0 := by decide
theorem hpExp476479 : ¬ 476479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476519 : Nat.Prime 476519 := by norm_num
theorem hc1476519 : (K28Cubic.c1 : ZMod 476519) ≠ 0 := by decide
theorem hpExp476519 : ¬ 476519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476579 : Nat.Prime 476579 := by norm_num
theorem hc1476579 : (K28Cubic.c1 : ZMod 476579) ≠ 0 := by decide
theorem hpExp476579 : ¬ 476579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476587 : Nat.Prime 476587 := by norm_num
theorem hc1476587 : (K28Cubic.c1 : ZMod 476587) ≠ 0 := by decide
theorem hpExp476587 : ¬ 476587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476591 : Nat.Prime 476591 := by norm_num
theorem hc1476591 : (K28Cubic.c1 : ZMod 476591) ≠ 0 := by decide
theorem hpExp476591 : ¬ 476591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476599 : Nat.Prime 476599 := by norm_num
theorem hc1476599 : (K28Cubic.c1 : ZMod 476599) ≠ 0 := by decide
theorem hpExp476599 : ¬ 476599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476603 : Nat.Prime 476603 := by norm_num
theorem hc1476603 : (K28Cubic.c1 : ZMod 476603) ≠ 0 := by decide
theorem hpExp476603 : ¬ 476603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476611 : Nat.Prime 476611 := by norm_num
theorem hc1476611 : (K28Cubic.c1 : ZMod 476611) ≠ 0 := by decide
theorem hpExp476611 : ¬ 476611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476633 : Nat.Prime 476633 := by norm_num
theorem hc1476633 : (K28Cubic.c1 : ZMod 476633) ≠ 0 := by decide
theorem hpExp476633 : ¬ 476633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476647 : Nat.Prime 476647 := by norm_num
theorem hc1476647 : (K28Cubic.c1 : ZMod 476647) ≠ 0 := by decide
theorem hpExp476647 : ¬ 476647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476659 : Nat.Prime 476659 := by norm_num
theorem hc1476659 : (K28Cubic.c1 : ZMod 476659) ≠ 0 := by decide
theorem hpExp476659 : ¬ 476659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476683 : Nat.Prime 476683 := by norm_num
theorem hc1476683 : (K28Cubic.c1 : ZMod 476683) ≠ 0 := by decide
theorem hpExp476683 : ¬ 476683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476701 : Nat.Prime 476701 := by norm_num
theorem hc1476701 : (K28Cubic.c1 : ZMod 476701) ≠ 0 := by decide
theorem hpExp476701 : ¬ 476701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476719 : Nat.Prime 476719 := by norm_num
theorem hc1476719 : (K28Cubic.c1 : ZMod 476719) ≠ 0 := by decide
theorem hpExp476719 : ¬ 476719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block39424

/-- Raw-root certificates 39424 through 39679; original columns are stored explicitly. -/
def cert39424 : Fin 256 → RootCert := ![
  { original := ⟨39441, by norm_num⟩, p := 473443, hp := Block39424.hp473443, r := 184007, t := 368584, hrt := by decide, hc1 := Block39424.hc1473443, hpExp := Block39424.hpExp473443, ht := by decide },
  { original := ⟨39442, by norm_num⟩, p := 473443, hp := Block39424.hp473443, r := 214935, t := 372742, hrt := by decide, hc1 := Block39424.hc1473443, hpExp := Block39424.hpExp473443, ht := by decide },
  { original := ⟨39443, by norm_num⟩, p := 473453, hp := Block39424.hp473453, r := 22668, t := 359620, hrt := by decide, hc1 := Block39424.hc1473453, hpExp := Block39424.hpExp473453, ht := by decide },
  { original := ⟨39444, by norm_num⟩, p := 473471, hp := Block39424.hp473471, r := 143023, t := 185548, hrt := by decide, hc1 := Block39424.hc1473471, hpExp := Block39424.hpExp473471, ht := by decide },
  { original := ⟨39445, by norm_num⟩, p := 473477, hp := Block39424.hp473477, r := 472463, t := 418988, hrt := by decide, hc1 := Block39424.hc1473477, hpExp := Block39424.hpExp473477, ht := by decide },
  { original := ⟨39446, by norm_num⟩, p := 473479, hp := Block39424.hp473479, r := 216662, t := 96918, hrt := by decide, hc1 := Block39424.hc1473479, hpExp := Block39424.hpExp473479, ht := by decide },
  { original := ⟨39447, by norm_num⟩, p := 473497, hp := Block39424.hp473497, r := 455119, t := 344074, hrt := by decide, hc1 := Block39424.hc1473497, hpExp := Block39424.hpExp473497, ht := by decide },
  { original := ⟨39448, by norm_num⟩, p := 473503, hp := Block39424.hp473503, r := 353365, t := 97973, hrt := by decide, hc1 := Block39424.hc1473503, hpExp := Block39424.hpExp473503, ht := by decide },
  { original := ⟨39449, by norm_num⟩, p := 473507, hp := Block39424.hp473507, r := 100081, t := 151839, hrt := by decide, hc1 := Block39424.hc1473507, hpExp := Block39424.hpExp473507, ht := by decide },
  { original := ⟨39450, by norm_num⟩, p := 473513, hp := Block39424.hp473513, r := 228691, t := 298255, hrt := by decide, hc1 := Block39424.hc1473513, hpExp := Block39424.hpExp473513, ht := by decide },
  { original := ⟨39451, by norm_num⟩, p := 473531, hp := Block39424.hp473531, r := 63350, t := 300905, hrt := by decide, hc1 := Block39424.hc1473531, hpExp := Block39424.hpExp473531, ht := by decide },
  { original := ⟨39452, by norm_num⟩, p := 473533, hp := Block39424.hp473533, r := 150888, t := 240221, hrt := by decide, hc1 := Block39424.hc1473533, hpExp := Block39424.hpExp473533, ht := by decide },
  { original := ⟨39453, by norm_num⟩, p := 473549, hp := Block39424.hp473549, r := 71573, t := 146629, hrt := by decide, hc1 := Block39424.hc1473549, hpExp := Block39424.hpExp473549, ht := by decide },
  { original := ⟨39454, by norm_num⟩, p := 473597, hp := Block39424.hp473597, r := 419945, t := 102476, hrt := by decide, hc1 := Block39424.hc1473597, hpExp := Block39424.hpExp473597, ht := by decide },
  { original := ⟨39455, by norm_num⟩, p := 473617, hp := Block39424.hp473617, r := 268264, t := 341001, hrt := by decide, hc1 := Block39424.hc1473617, hpExp := Block39424.hpExp473617, ht := by decide },
  { original := ⟨39456, by norm_num⟩, p := 473647, hp := Block39424.hp473647, r := 76705, t := 27207, hrt := by decide, hc1 := Block39424.hc1473647, hpExp := Block39424.hpExp473647, ht := by decide },
  { original := ⟨39457, by norm_num⟩, p := 473647, hp := Block39424.hp473647, r := 348535, t := 46374, hrt := by decide, hc1 := Block39424.hc1473647, hpExp := Block39424.hpExp473647, ht := by decide },
  { original := ⟨39458, by norm_num⟩, p := 473647, hp := Block39424.hp473647, r := 412830, t := 400066, hrt := by decide, hc1 := Block39424.hc1473647, hpExp := Block39424.hpExp473647, ht := by decide },
  { original := ⟨39459, by norm_num⟩, p := 473719, hp := Block39424.hp473719, r := 175030, t := 436270, hrt := by decide, hc1 := Block39424.hc1473719, hpExp := Block39424.hpExp473719, ht := by decide },
  { original := ⟨39460, by norm_num⟩, p := 473741, hp := Block39424.hp473741, r := 368910, t := 162979, hrt := by decide, hc1 := Block39424.hc1473741, hpExp := Block39424.hpExp473741, ht := by decide },
  { original := ⟨39461, by norm_num⟩, p := 473839, hp := Block39424.hp473839, r := 250308, t := 169543, hrt := by decide, hc1 := Block39424.hc1473839, hpExp := Block39424.hpExp473839, ht := by decide },
  { original := ⟨39462, by norm_num⟩, p := 473857, hp := Block39424.hp473857, r := 379877, t := 420798, hrt := by decide, hc1 := Block39424.hc1473857, hpExp := Block39424.hpExp473857, ht := by decide },
  { original := ⟨39463, by norm_num⟩, p := 473861, hp := Block39424.hp473861, r := 339633, t := 126534, hrt := by decide, hc1 := Block39424.hc1473861, hpExp := Block39424.hpExp473861, ht := by decide },
  { original := ⟨39464, by norm_num⟩, p := 473899, hp := Block39424.hp473899, r := 85608, t := 379745, hrt := by decide, hc1 := Block39424.hc1473899, hpExp := Block39424.hpExp473899, ht := by decide },
  { original := ⟨39465, by norm_num⟩, p := 473923, hp := Block39424.hp473923, r := 29364, t := 181649, hrt := by decide, hc1 := Block39424.hc1473923, hpExp := Block39424.hpExp473923, ht := by decide },
  { original := ⟨39466, by norm_num⟩, p := 473929, hp := Block39424.hp473929, r := 151858, t := 44751, hrt := by decide, hc1 := Block39424.hc1473929, hpExp := Block39424.hpExp473929, ht := by decide },
  { original := ⟨39467, by norm_num⟩, p := 473939, hp := Block39424.hp473939, r := 120403, t := 309942, hrt := by decide, hc1 := Block39424.hc1473939, hpExp := Block39424.hpExp473939, ht := by decide },
  { original := ⟨39468, by norm_num⟩, p := 473951, hp := Block39424.hp473951, r := 471982, t := 145227, hrt := by decide, hc1 := Block39424.hc1473951, hpExp := Block39424.hpExp473951, ht := by decide },
  { original := ⟨39469, by norm_num⟩, p := 473953, hp := Block39424.hp473953, r := 360701, t := 240842, hrt := by decide, hc1 := Block39424.hc1473953, hpExp := Block39424.hpExp473953, ht := by decide },
  { original := ⟨39470, by norm_num⟩, p := 473971, hp := Block39424.hp473971, r := 233327, t := 10236, hrt := by decide, hc1 := Block39424.hc1473971, hpExp := Block39424.hpExp473971, ht := by decide },
  { original := ⟨39471, by norm_num⟩, p := 473981, hp := Block39424.hp473981, r := 39274, t := 424783, hrt := by decide, hc1 := Block39424.hc1473981, hpExp := Block39424.hpExp473981, ht := by decide },
  { original := ⟨39472, by norm_num⟩, p := 474037, hp := Block39424.hp474037, r := 416612, t := 438696, hrt := by decide, hc1 := Block39424.hc1474037, hpExp := Block39424.hpExp474037, ht := by decide },
  { original := ⟨39473, by norm_num⟩, p := 474043, hp := Block39424.hp474043, r := 253513, t := 133532, hrt := by decide, hc1 := Block39424.hc1474043, hpExp := Block39424.hpExp474043, ht := by decide },
  { original := ⟨39474, by norm_num⟩, p := 474059, hp := Block39424.hp474059, r := 222956, t := 308364, hrt := by decide, hc1 := Block39424.hc1474059, hpExp := Block39424.hpExp474059, ht := by decide },
  { original := ⟨39475, by norm_num⟩, p := 474073, hp := Block39424.hp474073, r := 165686, t := 290738, hrt := by decide, hc1 := Block39424.hc1474073, hpExp := Block39424.hpExp474073, ht := by decide },
  { original := ⟨39476, by norm_num⟩, p := 474101, hp := Block39424.hp474101, r := 280011, t := 167638, hrt := by decide, hc1 := Block39424.hc1474101, hpExp := Block39424.hpExp474101, ht := by decide },
  { original := ⟨39477, by norm_num⟩, p := 474101, hp := Block39424.hp474101, r := 304614, t := 430116, hrt := by decide, hc1 := Block39424.hc1474101, hpExp := Block39424.hpExp474101, ht := by decide },
  { original := ⟨39478, by norm_num⟩, p := 474101, hp := Block39424.hp474101, r := 470178, t := 350448, hrt := by decide, hc1 := Block39424.hc1474101, hpExp := Block39424.hpExp474101, ht := by decide },
  { original := ⟨39479, by norm_num⟩, p := 474119, hp := Block39424.hp474119, r := 38024, t := 90848, hrt := by decide, hc1 := Block39424.hc1474119, hpExp := Block39424.hpExp474119, ht := by decide },
  { original := ⟨39480, by norm_num⟩, p := 474151, hp := Block39424.hp474151, r := 164382, t := 137769, hrt := by decide, hc1 := Block39424.hc1474151, hpExp := Block39424.hpExp474151, ht := by decide },
  { original := ⟨39481, by norm_num⟩, p := 474163, hp := Block39424.hp474163, r := 149631, t := 427077, hrt := by decide, hc1 := Block39424.hc1474163, hpExp := Block39424.hpExp474163, ht := by decide },
  { original := ⟨39482, by norm_num⟩, p := 474169, hp := Block39424.hp474169, r := 178097, t := 68563, hrt := by decide, hc1 := Block39424.hc1474169, hpExp := Block39424.hpExp474169, ht := by decide },
  { original := ⟨39483, by norm_num⟩, p := 474197, hp := Block39424.hp474197, r := 465367, t := 261530, hrt := by decide, hc1 := Block39424.hc1474197, hpExp := Block39424.hpExp474197, ht := by decide },
  { original := ⟨39484, by norm_num⟩, p := 474211, hp := Block39424.hp474211, r := 40545, t := 205821, hrt := by decide, hc1 := Block39424.hc1474211, hpExp := Block39424.hpExp474211, ht := by decide },
  { original := ⟨39485, by norm_num⟩, p := 474211, hp := Block39424.hp474211, r := 61786, t := 90469, hrt := by decide, hc1 := Block39424.hc1474211, hpExp := Block39424.hpExp474211, ht := by decide },
  { original := ⟨39486, by norm_num⟩, p := 474211, hp := Block39424.hp474211, r := 283676, t := 177921, hrt := by decide, hc1 := Block39424.hc1474211, hpExp := Block39424.hpExp474211, ht := by decide },
  { original := ⟨39487, by norm_num⟩, p := 474263, hp := Block39424.hp474263, r := 354621, t := 349462, hrt := by decide, hc1 := Block39424.hc1474263, hpExp := Block39424.hpExp474263, ht := by decide },
  { original := ⟨39488, by norm_num⟩, p := 474307, hp := Block39424.hp474307, r := 374841, t := 466843, hrt := by decide, hc1 := Block39424.hc1474307, hpExp := Block39424.hpExp474307, ht := by decide },
  { original := ⟨39489, by norm_num⟩, p := 474337, hp := Block39424.hp474337, r := 423718, t := 303181, hrt := by decide, hc1 := Block39424.hc1474337, hpExp := Block39424.hpExp474337, ht := by decide },
  { original := ⟨39490, by norm_num⟩, p := 474343, hp := Block39424.hp474343, r := 99530, t := 236460, hrt := by decide, hc1 := Block39424.hc1474343, hpExp := Block39424.hpExp474343, ht := by decide },
  { original := ⟨39491, by norm_num⟩, p := 474343, hp := Block39424.hp474343, r := 418684, t := 49104, hrt := by decide, hc1 := Block39424.hc1474343, hpExp := Block39424.hpExp474343, ht := by decide },
  { original := ⟨39492, by norm_num⟩, p := 474343, hp := Block39424.hp474343, r := 465947, t := 188779, hrt := by decide, hc1 := Block39424.hc1474343, hpExp := Block39424.hpExp474343, ht := by decide },
  { original := ⟨39493, by norm_num⟩, p := 474347, hp := Block39424.hp474347, r := 465205, t := 359875, hrt := by decide, hc1 := Block39424.hc1474347, hpExp := Block39424.hpExp474347, ht := by decide },
  { original := ⟨39494, by norm_num⟩, p := 474359, hp := Block39424.hp474359, r := 330, t := 212514, hrt := by decide, hc1 := Block39424.hc1474359, hpExp := Block39424.hpExp474359, ht := by decide },
  { original := ⟨39495, by norm_num⟩, p := 474379, hp := Block39424.hp474379, r := 80733, t := 128470, hrt := by decide, hc1 := Block39424.hc1474379, hpExp := Block39424.hpExp474379, ht := by decide },
  { original := ⟨39496, by norm_num⟩, p := 474389, hp := Block39424.hp474389, r := 12222, t := 25216, hrt := by decide, hc1 := Block39424.hc1474389, hpExp := Block39424.hpExp474389, ht := by decide },
  { original := ⟨39497, by norm_num⟩, p := 474391, hp := Block39424.hp474391, r := 279126, t := 371481, hrt := by decide, hc1 := Block39424.hc1474391, hpExp := Block39424.hpExp474391, ht := by decide },
  { original := ⟨39498, by norm_num⟩, p := 474413, hp := Block39424.hp474413, r := 119562, t := 277301, hrt := by decide, hc1 := Block39424.hc1474413, hpExp := Block39424.hpExp474413, ht := by decide },
  { original := ⟨39499, by norm_num⟩, p := 474413, hp := Block39424.hp474413, r := 140420, t := 22508, hrt := by decide, hc1 := Block39424.hc1474413, hpExp := Block39424.hpExp474413, ht := by decide },
  { original := ⟨39500, by norm_num⟩, p := 474413, hp := Block39424.hp474413, r := 243656, t := 174604, hrt := by decide, hc1 := Block39424.hc1474413, hpExp := Block39424.hpExp474413, ht := by decide },
  { original := ⟨39501, by norm_num⟩, p := 474437, hp := Block39424.hp474437, r := 51696, t := 221251, hrt := by decide, hc1 := Block39424.hc1474437, hpExp := Block39424.hpExp474437, ht := by decide },
  { original := ⟨39502, by norm_num⟩, p := 474491, hp := Block39424.hp474491, r := 467509, t := 268033, hrt := by decide, hc1 := Block39424.hc1474491, hpExp := Block39424.hpExp474491, ht := by decide },
  { original := ⟨39503, by norm_num⟩, p := 474499, hp := Block39424.hp474499, r := 176104, t := 161751, hrt := by decide, hc1 := Block39424.hc1474499, hpExp := Block39424.hpExp474499, ht := by decide },
  { original := ⟨39504, by norm_num⟩, p := 474503, hp := Block39424.hp474503, r := 200396, t := 399542, hrt := by decide, hc1 := Block39424.hc1474503, hpExp := Block39424.hpExp474503, ht := by decide },
  { original := ⟨39505, by norm_num⟩, p := 474503, hp := Block39424.hp474503, r := 274232, t := 406662, hrt := by decide, hc1 := Block39424.hc1474503, hpExp := Block39424.hpExp474503, ht := by decide },
  { original := ⟨39506, by norm_num⟩, p := 474503, hp := Block39424.hp474503, r := 390294, t := 142802, hrt := by decide, hc1 := Block39424.hc1474503, hpExp := Block39424.hpExp474503, ht := by decide },
  { original := ⟨39507, by norm_num⟩, p := 474533, hp := Block39424.hp474533, r := 195727, t := 102078, hrt := by decide, hc1 := Block39424.hc1474533, hpExp := Block39424.hpExp474533, ht := by decide },
  { original := ⟨39508, by norm_num⟩, p := 474533, hp := Block39424.hp474533, r := 204183, t := 3477, hrt := by decide, hc1 := Block39424.hc1474533, hpExp := Block39424.hpExp474533, ht := by decide },
  { original := ⟨39509, by norm_num⟩, p := 474533, hp := Block39424.hp474533, r := 474500, t := 368978, hrt := by decide, hc1 := Block39424.hc1474533, hpExp := Block39424.hpExp474533, ht := by decide },
  { original := ⟨39510, by norm_num⟩, p := 474571, hp := Block39424.hp474571, r := 340164, t := 16383, hrt := by decide, hc1 := Block39424.hc1474571, hpExp := Block39424.hpExp474571, ht := by decide },
  { original := ⟨39511, by norm_num⟩, p := 474583, hp := Block39424.hp474583, r := 41678, t := 259917, hrt := by decide, hc1 := Block39424.hc1474583, hpExp := Block39424.hpExp474583, ht := by decide },
  { original := ⟨39512, by norm_num⟩, p := 474619, hp := Block39424.hp474619, r := 58464, t := 226839, hrt := by decide, hc1 := Block39424.hc1474619, hpExp := Block39424.hpExp474619, ht := by decide },
  { original := ⟨39513, by norm_num⟩, p := 474629, hp := Block39424.hp474629, r := 50658, t := 342052, hrt := by decide, hc1 := Block39424.hc1474629, hpExp := Block39424.hpExp474629, ht := by decide },
  { original := ⟨39514, by norm_num⟩, p := 474629, hp := Block39424.hp474629, r := 167291, t := 330586, hrt := by decide, hc1 := Block39424.hc1474629, hpExp := Block39424.hpExp474629, ht := by decide },
  { original := ⟨39515, by norm_num⟩, p := 474629, hp := Block39424.hp474629, r := 419356, t := 276620, hrt := by decide, hc1 := Block39424.hc1474629, hpExp := Block39424.hpExp474629, ht := by decide },
  { original := ⟨39516, by norm_num⟩, p := 474647, hp := Block39424.hp474647, r := 291794, t := 7802, hrt := by decide, hc1 := Block39424.hc1474647, hpExp := Block39424.hpExp474647, ht := by decide },
  { original := ⟨39517, by norm_num⟩, p := 474647, hp := Block39424.hp474647, r := 418597, t := 44579, hrt := by decide, hc1 := Block39424.hc1474647, hpExp := Block39424.hpExp474647, ht := by decide },
  { original := ⟨39518, by norm_num⟩, p := 474647, hp := Block39424.hp474647, r := 462567, t := 422266, hrt := by decide, hc1 := Block39424.hc1474647, hpExp := Block39424.hpExp474647, ht := by decide },
  { original := ⟨39519, by norm_num⟩, p := 474659, hp := Block39424.hp474659, r := 188364, t := 80336, hrt := by decide, hc1 := Block39424.hc1474659, hpExp := Block39424.hpExp474659, ht := by decide },
  { original := ⟨39520, by norm_num⟩, p := 474667, hp := Block39424.hp474667, r := 111561, t := 183012, hrt := by decide, hc1 := Block39424.hc1474667, hpExp := Block39424.hpExp474667, ht := by decide },
  { original := ⟨39521, by norm_num⟩, p := 474667, hp := Block39424.hp474667, r := 197302, t := 196412, hrt := by decide, hc1 := Block39424.hc1474667, hpExp := Block39424.hpExp474667, ht := by decide },
  { original := ⟨39522, by norm_num⟩, p := 474667, hp := Block39424.hp474667, r := 360688, t := 95243, hrt := by decide, hc1 := Block39424.hc1474667, hpExp := Block39424.hpExp474667, ht := by decide },
  { original := ⟨39523, by norm_num⟩, p := 474671, hp := Block39424.hp474671, r := 463335, t := 219153, hrt := by decide, hc1 := Block39424.hc1474671, hpExp := Block39424.hpExp474671, ht := by decide },
  { original := ⟨39524, by norm_num⟩, p := 474707, hp := Block39424.hp474707, r := 82438, t := 362937, hrt := by decide, hc1 := Block39424.hc1474707, hpExp := Block39424.hpExp474707, ht := by decide },
  { original := ⟨39525, by norm_num⟩, p := 474709, hp := Block39424.hp474709, r := 1095, t := 211740, hrt := by decide, hc1 := Block39424.hc1474709, hpExp := Block39424.hpExp474709, ht := by decide },
  { original := ⟨39526, by norm_num⟩, p := 474709, hp := Block39424.hp474709, r := 24690, t := 142142, hrt := by decide, hc1 := Block39424.hc1474709, hpExp := Block39424.hpExp474709, ht := by decide },
  { original := ⟨39527, by norm_num⟩, p := 474709, hp := Block39424.hp474709, r := 31200, t := 120827, hrt := by decide, hc1 := Block39424.hc1474709, hpExp := Block39424.hpExp474709, ht := by decide },
  { original := ⟨39528, by norm_num⟩, p := 474751, hp := Block39424.hp474751, r := 137173, t := 129375, hrt := by decide, hc1 := Block39424.hc1474751, hpExp := Block39424.hpExp474751, ht := by decide },
  { original := ⟨39529, by norm_num⟩, p := 474757, hp := Block39424.hp474757, r := 242537, t := 447185, hrt := by decide, hc1 := Block39424.hc1474757, hpExp := Block39424.hpExp474757, ht := by decide },
  { original := ⟨39530, by norm_num⟩, p := 474787, hp := Block39424.hp474787, r := 42021, t := 35891, hrt := by decide, hc1 := Block39424.hc1474787, hpExp := Block39424.hpExp474787, ht := by decide },
  { original := ⟨39531, by norm_num⟩, p := 474809, hp := Block39424.hp474809, r := 23168, t := 470893, hrt := by decide, hc1 := Block39424.hc1474809, hpExp := Block39424.hpExp474809, ht := by decide },
  { original := ⟨39532, by norm_num⟩, p := 474811, hp := Block39424.hp474811, r := 191316, t := 290178, hrt := by decide, hc1 := Block39424.hc1474811, hpExp := Block39424.hpExp474811, ht := by decide },
  { original := ⟨39533, by norm_num⟩, p := 474811, hp := Block39424.hp474811, r := 263726, t := 244707, hrt := by decide, hc1 := Block39424.hc1474811, hpExp := Block39424.hpExp474811, ht := by decide },
  { original := ⟨39534, by norm_num⟩, p := 474811, hp := Block39424.hp474811, r := 458731, t := 414737, hrt := by decide, hc1 := Block39424.hc1474811, hpExp := Block39424.hpExp474811, ht := by decide },
  { original := ⟨39535, by norm_num⟩, p := 474839, hp := Block39424.hp474839, r := 47720, t := 83998, hrt := by decide, hc1 := Block39424.hc1474839, hpExp := Block39424.hpExp474839, ht := by decide },
  { original := ⟨39536, by norm_num⟩, p := 474839, hp := Block39424.hp474839, r := 120146, t := 45028, hrt := by decide, hc1 := Block39424.hc1474839, hpExp := Block39424.hpExp474839, ht := by decide },
  { original := ⟨39537, by norm_num⟩, p := 474839, hp := Block39424.hp474839, r := 161355, t := 345813, hrt := by decide, hc1 := Block39424.hc1474839, hpExp := Block39424.hpExp474839, ht := by decide },
  { original := ⟨39538, by norm_num⟩, p := 474899, hp := Block39424.hp474899, r := 386606, t := 415698, hrt := by decide, hc1 := Block39424.hc1474899, hpExp := Block39424.hpExp474899, ht := by decide },
  { original := ⟨39539, by norm_num⟩, p := 474907, hp := Block39424.hp474907, r := 120950, t := 89309, hrt := by decide, hc1 := Block39424.hc1474907, hpExp := Block39424.hpExp474907, ht := by decide },
  { original := ⟨39540, by norm_num⟩, p := 474911, hp := Block39424.hp474911, r := 381855, t := 109330, hrt := by decide, hc1 := Block39424.hc1474911, hpExp := Block39424.hpExp474911, ht := by decide },
  { original := ⟨39541, by norm_num⟩, p := 474917, hp := Block39424.hp474917, r := 363045, t := 134516, hrt := by decide, hc1 := Block39424.hc1474917, hpExp := Block39424.hpExp474917, ht := by decide },
  { original := ⟨39542, by norm_num⟩, p := 474937, hp := Block39424.hp474937, r := 372204, t := 382636, hrt := by decide, hc1 := Block39424.hc1474937, hpExp := Block39424.hpExp474937, ht := by decide },
  { original := ⟨39543, by norm_num⟩, p := 474941, hp := Block39424.hp474941, r := 120027, t := 300439, hrt := by decide, hc1 := Block39424.hc1474941, hpExp := Block39424.hpExp474941, ht := by decide },
  { original := ⟨39544, by norm_num⟩, p := 474949, hp := Block39424.hp474949, r := 425154, t := 279695, hrt := by decide, hc1 := Block39424.hc1474949, hpExp := Block39424.hpExp474949, ht := by decide },
  { original := ⟨39545, by norm_num⟩, p := 474959, hp := Block39424.hp474959, r := 56033, t := 96870, hrt := by decide, hc1 := Block39424.hc1474959, hpExp := Block39424.hpExp474959, ht := by decide },
  { original := ⟨39546, by norm_num⟩, p := 474959, hp := Block39424.hp474959, r := 315076, t := 99827, hrt := by decide, hc1 := Block39424.hc1474959, hpExp := Block39424.hpExp474959, ht := by decide },
  { original := ⟨39547, by norm_num⟩, p := 474959, hp := Block39424.hp474959, r := 369942, t := 278262, hrt := by decide, hc1 := Block39424.hc1474959, hpExp := Block39424.hpExp474959, ht := by decide },
  { original := ⟨39548, by norm_num⟩, p := 474977, hp := Block39424.hp474977, r := 450053, t := 334219, hrt := by decide, hc1 := Block39424.hc1474977, hpExp := Block39424.hpExp474977, ht := by decide },
  { original := ⟨39549, by norm_num⟩, p := 474983, hp := Block39424.hp474983, r := 258944, t := 110805, hrt := by decide, hc1 := Block39424.hc1474983, hpExp := Block39424.hpExp474983, ht := by decide },
  { original := ⟨39550, by norm_num⟩, p := 475037, hp := Block39424.hp475037, r := 386169, t := 267455, hrt := by decide, hc1 := Block39424.hc1475037, hpExp := Block39424.hpExp475037, ht := by decide },
  { original := ⟨39551, by norm_num⟩, p := 475073, hp := Block39424.hp475073, r := 16762, t := 34662, hrt := by decide, hc1 := Block39424.hc1475073, hpExp := Block39424.hpExp475073, ht := by decide },
  { original := ⟨39552, by norm_num⟩, p := 475073, hp := Block39424.hp475073, r := 283702, t := 376879, hrt := by decide, hc1 := Block39424.hc1475073, hpExp := Block39424.hpExp475073, ht := by decide },
  { original := ⟨39553, by norm_num⟩, p := 475073, hp := Block39424.hp475073, r := 335478, t := 63532, hrt := by decide, hc1 := Block39424.hc1475073, hpExp := Block39424.hpExp475073, ht := by decide },
  { original := ⟨39554, by norm_num⟩, p := 475081, hp := Block39424.hp475081, r := 117501, t := 183599, hrt := by decide, hc1 := Block39424.hc1475081, hpExp := Block39424.hpExp475081, ht := by decide },
  { original := ⟨39555, by norm_num⟩, p := 475091, hp := Block39424.hp475091, r := 3740, t := 44420, hrt := by decide, hc1 := Block39424.hc1475091, hpExp := Block39424.hpExp475091, ht := by decide },
  { original := ⟨39556, by norm_num⟩, p := 475091, hp := Block39424.hp475091, r := 21937, t := 69076, hrt := by decide, hc1 := Block39424.hc1475091, hpExp := Block39424.hpExp475091, ht := by decide },
  { original := ⟨39557, by norm_num⟩, p := 475091, hp := Block39424.hp475091, r := 238732, t := 361595, hrt := by decide, hc1 := Block39424.hc1475091, hpExp := Block39424.hpExp475091, ht := by decide },
  { original := ⟨39558, by norm_num⟩, p := 475093, hp := Block39424.hp475093, r := 334520, t := 352256, hrt := by decide, hc1 := Block39424.hc1475093, hpExp := Block39424.hpExp475093, ht := by decide },
  { original := ⟨39559, by norm_num⟩, p := 475103, hp := Block39424.hp475103, r := 370428, t := 3303, hrt := by decide, hc1 := Block39424.hc1475103, hpExp := Block39424.hpExp475103, ht := by decide },
  { original := ⟨39560, by norm_num⟩, p := 475109, hp := Block39424.hp475109, r := 306814, t := 400820, hrt := by decide, hc1 := Block39424.hc1475109, hpExp := Block39424.hpExp475109, ht := by decide },
  { original := ⟨39561, by norm_num⟩, p := 475141, hp := Block39424.hp475141, r := 271514, t := 82032, hrt := by decide, hc1 := Block39424.hc1475141, hpExp := Block39424.hpExp475141, ht := by decide },
  { original := ⟨39562, by norm_num⟩, p := 475141, hp := Block39424.hp475141, r := 315396, t := 229215, hrt := by decide, hc1 := Block39424.hc1475141, hpExp := Block39424.hpExp475141, ht := by decide },
  { original := ⟨39563, by norm_num⟩, p := 475141, hp := Block39424.hp475141, r := 401229, t := 163894, hrt := by decide, hc1 := Block39424.hc1475141, hpExp := Block39424.hpExp475141, ht := by decide },
  { original := ⟨39564, by norm_num⟩, p := 475147, hp := Block39424.hp475147, r := 38621, t := 156880, hrt := by decide, hc1 := Block39424.hc1475147, hpExp := Block39424.hpExp475147, ht := by decide },
  { original := ⟨39565, by norm_num⟩, p := 475147, hp := Block39424.hp475147, r := 273562, t := 474860, hrt := by decide, hc1 := Block39424.hc1475147, hpExp := Block39424.hpExp475147, ht := by decide },
  { original := ⟨39566, by norm_num⟩, p := 475147, hp := Block39424.hp475147, r := 351101, t := 318554, hrt := by decide, hc1 := Block39424.hc1475147, hpExp := Block39424.hpExp475147, ht := by decide },
  { original := ⟨39567, by norm_num⟩, p := 475151, hp := Block39424.hp475151, r := 40509, t := 15416, hrt := by decide, hc1 := Block39424.hc1475151, hpExp := Block39424.hpExp475151, ht := by decide },
  { original := ⟨39568, by norm_num⟩, p := 475159, hp := Block39424.hp475159, r := 280973, t := 214317, hrt := by decide, hc1 := Block39424.hc1475159, hpExp := Block39424.hpExp475159, ht := by decide },
  { original := ⟨39569, by norm_num⟩, p := 475159, hp := Block39424.hp475159, r := 377217, t := 391178, hrt := by decide, hc1 := Block39424.hc1475159, hpExp := Block39424.hpExp475159, ht := by decide },
  { original := ⟨39570, by norm_num⟩, p := 475159, hp := Block39424.hp475159, r := 462299, t := 344823, hrt := by decide, hc1 := Block39424.hc1475159, hpExp := Block39424.hpExp475159, ht := by decide },
  { original := ⟨39571, by norm_num⟩, p := 475169, hp := Block39424.hp475169, r := 34890, t := 104460, hrt := by decide, hc1 := Block39424.hc1475169, hpExp := Block39424.hpExp475169, ht := by decide },
  { original := ⟨39572, by norm_num⟩, p := 475169, hp := Block39424.hp475169, r := 51772, t := 225906, hrt := by decide, hc1 := Block39424.hc1475169, hpExp := Block39424.hpExp475169, ht := by decide },
  { original := ⟨39573, by norm_num⟩, p := 475169, hp := Block39424.hp475169, r := 250307, t := 144803, hrt := by decide, hc1 := Block39424.hc1475169, hpExp := Block39424.hpExp475169, ht := by decide },
  { original := ⟨39574, by norm_num⟩, p := 475207, hp := Block39424.hp475207, r := 357646, t := 423879, hrt := by decide, hc1 := Block39424.hc1475207, hpExp := Block39424.hpExp475207, ht := by decide },
  { original := ⟨39575, by norm_num⟩, p := 475219, hp := Block39424.hp475219, r := 50891, t := 7780, hrt := by decide, hc1 := Block39424.hc1475219, hpExp := Block39424.hpExp475219, ht := by decide },
  { original := ⟨39576, by norm_num⟩, p := 475243, hp := Block39424.hp475243, r := 222611, t := 121370, hrt := by decide, hc1 := Block39424.hc1475243, hpExp := Block39424.hpExp475243, ht := by decide },
  { original := ⟨39577, by norm_num⟩, p := 475271, hp := Block39424.hp475271, r := 22199, t := 165307, hrt := by decide, hc1 := Block39424.hc1475271, hpExp := Block39424.hpExp475271, ht := by decide },
  { original := ⟨39578, by norm_num⟩, p := 475271, hp := Block39424.hp475271, r := 160016, t := 284022, hrt := by decide, hc1 := Block39424.hc1475271, hpExp := Block39424.hpExp475271, ht := by decide },
  { original := ⟨39579, by norm_num⟩, p := 475271, hp := Block39424.hp475271, r := 373513, t := 25942, hrt := by decide, hc1 := Block39424.hc1475271, hpExp := Block39424.hpExp475271, ht := by decide },
  { original := ⟨39580, by norm_num⟩, p := 475273, hp := Block39424.hp475273, r := 291760, t := 378688, hrt := by decide, hc1 := Block39424.hc1475273, hpExp := Block39424.hpExp475273, ht := by decide },
  { original := ⟨39581, by norm_num⟩, p := 475301, hp := Block39424.hp475301, r := 105646, t := 384072, hrt := by decide, hc1 := Block39424.hc1475301, hpExp := Block39424.hpExp475301, ht := by decide },
  { original := ⟨39582, by norm_num⟩, p := 475327, hp := Block39424.hp475327, r := 217088, t := 219555, hrt := by decide, hc1 := Block39424.hc1475327, hpExp := Block39424.hpExp475327, ht := by decide },
  { original := ⟨39583, by norm_num⟩, p := 475333, hp := Block39424.hp475333, r := 378033, t := 368960, hrt := by decide, hc1 := Block39424.hc1475333, hpExp := Block39424.hpExp475333, ht := by decide },
  { original := ⟨39584, by norm_num⟩, p := 475351, hp := Block39424.hp475351, r := 305955, t := 255868, hrt := by decide, hc1 := Block39424.hc1475351, hpExp := Block39424.hpExp475351, ht := by decide },
  { original := ⟨39585, by norm_num⟩, p := 475367, hp := Block39424.hp475367, r := 69207, t := 414809, hrt := by decide, hc1 := Block39424.hc1475367, hpExp := Block39424.hpExp475367, ht := by decide },
  { original := ⟨39586, by norm_num⟩, p := 475369, hp := Block39424.hp475369, r := 94209, t := 40573, hrt := by decide, hc1 := Block39424.hc1475369, hpExp := Block39424.hpExp475369, ht := by decide },
  { original := ⟨39587, by norm_num⟩, p := 475369, hp := Block39424.hp475369, r := 292652, t := 265384, hrt := by decide, hc1 := Block39424.hc1475369, hpExp := Block39424.hpExp475369, ht := by decide },
  { original := ⟨39588, by norm_num⟩, p := 475369, hp := Block39424.hp475369, r := 353416, t := 169412, hrt := by decide, hc1 := Block39424.hc1475369, hpExp := Block39424.hpExp475369, ht := by decide },
  { original := ⟨39589, by norm_num⟩, p := 475381, hp := Block39424.hp475381, r := 139534, t := 148426, hrt := by decide, hc1 := Block39424.hc1475381, hpExp := Block39424.hpExp475381, ht := by decide },
  { original := ⟨39590, by norm_num⟩, p := 475421, hp := Block39424.hp475421, r := 75555, t := 217524, hrt := by decide, hc1 := Block39424.hc1475421, hpExp := Block39424.hpExp475421, ht := by decide },
  { original := ⟨39591, by norm_num⟩, p := 475429, hp := Block39424.hp475429, r := 344074, t := 72660, hrt := by decide, hc1 := Block39424.hc1475429, hpExp := Block39424.hpExp475429, ht := by decide },
  { original := ⟨39592, by norm_num⟩, p := 475457, hp := Block39424.hp475457, r := 323789, t := 299667, hrt := by decide, hc1 := Block39424.hc1475457, hpExp := Block39424.hpExp475457, ht := by decide },
  { original := ⟨39593, by norm_num⟩, p := 475469, hp := Block39424.hp475469, r := 41837, t := 243518, hrt := by decide, hc1 := Block39424.hc1475469, hpExp := Block39424.hpExp475469, ht := by decide },
  { original := ⟨39594, by norm_num⟩, p := 475483, hp := Block39424.hp475483, r := 407301, t := 350592, hrt := by decide, hc1 := Block39424.hc1475483, hpExp := Block39424.hpExp475483, ht := by decide },
  { original := ⟨39595, by norm_num⟩, p := 475523, hp := Block39424.hp475523, r := 451866, t := 73414, hrt := by decide, hc1 := Block39424.hc1475523, hpExp := Block39424.hpExp475523, ht := by decide },
  { original := ⟨39596, by norm_num⟩, p := 475529, hp := Block39424.hp475529, r := 134839, t := 74120, hrt := by decide, hc1 := Block39424.hc1475529, hpExp := Block39424.hpExp475529, ht := by decide },
  { original := ⟨39597, by norm_num⟩, p := 475549, hp := Block39424.hp475549, r := 180500, t := 53879, hrt := by decide, hc1 := Block39424.hc1475549, hpExp := Block39424.hpExp475549, ht := by decide },
  { original := ⟨39598, by norm_num⟩, p := 475549, hp := Block39424.hp475549, r := 215680, t := 336451, hrt := by decide, hc1 := Block39424.hc1475549, hpExp := Block39424.hpExp475549, ht := by decide },
  { original := ⟨39599, by norm_num⟩, p := 475549, hp := Block39424.hp475549, r := 473711, t := 85219, hrt := by decide, hc1 := Block39424.hc1475549, hpExp := Block39424.hpExp475549, ht := by decide },
  { original := ⟨39600, by norm_num⟩, p := 475583, hp := Block39424.hp475583, r := 198280, t := 41913, hrt := by decide, hc1 := Block39424.hc1475583, hpExp := Block39424.hpExp475583, ht := by decide },
  { original := ⟨39601, by norm_num⟩, p := 475613, hp := Block39424.hp475613, r := 60132, t := 393594, hrt := by decide, hc1 := Block39424.hc1475613, hpExp := Block39424.hpExp475613, ht := by decide },
  { original := ⟨39602, by norm_num⟩, p := 475613, hp := Block39424.hp475613, r := 282039, t := 421683, hrt := by decide, hc1 := Block39424.hc1475613, hpExp := Block39424.hpExp475613, ht := by decide },
  { original := ⟨39603, by norm_num⟩, p := 475613, hp := Block39424.hp475613, r := 328602, t := 135949, hrt := by decide, hc1 := Block39424.hc1475613, hpExp := Block39424.hpExp475613, ht := by decide },
  { original := ⟨39604, by norm_num⟩, p := 475621, hp := Block39424.hp475621, r := 446079, t := 5177, hrt := by decide, hc1 := Block39424.hc1475621, hpExp := Block39424.hpExp475621, ht := by decide },
  { original := ⟨39605, by norm_num⟩, p := 475649, hp := Block39424.hp475649, r := 190747, t := 91371, hrt := by decide, hc1 := Block39424.hc1475649, hpExp := Block39424.hpExp475649, ht := by decide },
  { original := ⟨39606, by norm_num⟩, p := 475649, hp := Block39424.hp475649, r := 200770, t := 122524, hrt := by decide, hc1 := Block39424.hc1475649, hpExp := Block39424.hpExp475649, ht := by decide },
  { original := ⟨39607, by norm_num⟩, p := 475649, hp := Block39424.hp475649, r := 461747, t := 261754, hrt := by decide, hc1 := Block39424.hc1475649, hpExp := Block39424.hpExp475649, ht := by decide },
  { original := ⟨39608, by norm_num⟩, p := 475669, hp := Block39424.hp475669, r := 46580, t := 419042, hrt := by decide, hc1 := Block39424.hc1475669, hpExp := Block39424.hpExp475669, ht := by decide },
  { original := ⟨39609, by norm_num⟩, p := 475679, hp := Block39424.hp475679, r := 122799, t := 93792, hrt := by decide, hc1 := Block39424.hc1475679, hpExp := Block39424.hpExp475679, ht := by decide },
  { original := ⟨39610, by norm_num⟩, p := 475691, hp := Block39424.hp475691, r := 193380, t := 72583, hrt := by decide, hc1 := Block39424.hc1475691, hpExp := Block39424.hpExp475691, ht := by decide },
  { original := ⟨39611, by norm_num⟩, p := 475691, hp := Block39424.hp475691, r := 217233, t := 172145, hrt := by decide, hc1 := Block39424.hc1475691, hpExp := Block39424.hpExp475691, ht := by decide },
  { original := ⟨39612, by norm_num⟩, p := 475691, hp := Block39424.hp475691, r := 238434, t := 230963, hrt := by decide, hc1 := Block39424.hc1475691, hpExp := Block39424.hpExp475691, ht := by decide },
  { original := ⟨39613, by norm_num⟩, p := 475693, hp := Block39424.hp475693, r := 43428, t := 373281, hrt := by decide, hc1 := Block39424.hc1475693, hpExp := Block39424.hpExp475693, ht := by decide },
  { original := ⟨39614, by norm_num⟩, p := 475693, hp := Block39424.hp475693, r := 223836, t := 286050, hrt := by decide, hc1 := Block39424.hc1475693, hpExp := Block39424.hpExp475693, ht := by decide },
  { original := ⟨39615, by norm_num⟩, p := 475693, hp := Block39424.hp475693, r := 383865, t := 292055, hrt := by decide, hc1 := Block39424.hc1475693, hpExp := Block39424.hpExp475693, ht := by decide },
  { original := ⟨39616, by norm_num⟩, p := 475721, hp := Block39424.hp475721, r := 131201, t := 7264, hrt := by decide, hc1 := Block39424.hc1475721, hpExp := Block39424.hpExp475721, ht := by decide },
  { original := ⟨39617, by norm_num⟩, p := 475729, hp := Block39424.hp475729, r := 370943, t := 467864, hrt := by decide, hc1 := Block39424.hc1475729, hpExp := Block39424.hpExp475729, ht := by decide },
  { original := ⟨39618, by norm_num⟩, p := 475753, hp := Block39424.hp475753, r := 181600, t := 372927, hrt := by decide, hc1 := Block39424.hc1475753, hpExp := Block39424.hpExp475753, ht := by decide },
  { original := ⟨39619, by norm_num⟩, p := 475753, hp := Block39424.hp475753, r := 195616, t := 2281, hrt := by decide, hc1 := Block39424.hc1475753, hpExp := Block39424.hpExp475753, ht := by decide },
  { original := ⟨39620, by norm_num⟩, p := 475753, hp := Block39424.hp475753, r := 239277, t := 100545, hrt := by decide, hc1 := Block39424.hc1475753, hpExp := Block39424.hpExp475753, ht := by decide },
  { original := ⟨39621, by norm_num⟩, p := 475759, hp := Block39424.hp475759, r := 194191, t := 215483, hrt := by decide, hc1 := Block39424.hc1475759, hpExp := Block39424.hpExp475759, ht := by decide },
  { original := ⟨39622, by norm_num⟩, p := 475759, hp := Block39424.hp475759, r := 275592, t := 471995, hrt := by decide, hc1 := Block39424.hc1475759, hpExp := Block39424.hpExp475759, ht := by decide },
  { original := ⟨39623, by norm_num⟩, p := 475759, hp := Block39424.hp475759, r := 311901, t := 264040, hrt := by decide, hc1 := Block39424.hc1475759, hpExp := Block39424.hpExp475759, ht := by decide },
  { original := ⟨39624, by norm_num⟩, p := 475763, hp := Block39424.hp475763, r := 144831, t := 438297, hrt := by decide, hc1 := Block39424.hc1475763, hpExp := Block39424.hpExp475763, ht := by decide },
  { original := ⟨39625, by norm_num⟩, p := 475763, hp := Block39424.hp475763, r := 174516, t := 286969, hrt := by decide, hc1 := Block39424.hc1475763, hpExp := Block39424.hpExp475763, ht := by decide },
  { original := ⟨39626, by norm_num⟩, p := 475763, hp := Block39424.hp475763, r := 354678, t := 226260, hrt := by decide, hc1 := Block39424.hc1475763, hpExp := Block39424.hpExp475763, ht := by decide },
  { original := ⟨39627, by norm_num⟩, p := 475793, hp := Block39424.hp475793, r := 145763, t := 61586, hrt := by decide, hc1 := Block39424.hc1475793, hpExp := Block39424.hpExp475793, ht := by decide },
  { original := ⟨39628, by norm_num⟩, p := 475793, hp := Block39424.hp475793, r := 145859, t := 414245, hrt := by decide, hc1 := Block39424.hc1475793, hpExp := Block39424.hpExp475793, ht := by decide },
  { original := ⟨39629, by norm_num⟩, p := 475793, hp := Block39424.hp475793, r := 404894, t := 475755, hrt := by decide, hc1 := Block39424.hc1475793, hpExp := Block39424.hpExp475793, ht := by decide },
  { original := ⟨39630, by norm_num⟩, p := 475823, hp := Block39424.hp475823, r := 262947, t := 326834, hrt := by decide, hc1 := Block39424.hc1475823, hpExp := Block39424.hpExp475823, ht := by decide },
  { original := ⟨39631, by norm_num⟩, p := 475831, hp := Block39424.hp475831, r := 258760, t := 247798, hrt := by decide, hc1 := Block39424.hc1475831, hpExp := Block39424.hpExp475831, ht := by decide },
  { original := ⟨39632, by norm_num⟩, p := 475831, hp := Block39424.hp475831, r := 283448, t := 179382, hrt := by decide, hc1 := Block39424.hc1475831, hpExp := Block39424.hpExp475831, ht := by decide },
  { original := ⟨39633, by norm_num⟩, p := 475831, hp := Block39424.hp475831, r := 290228, t := 48651, hrt := by decide, hc1 := Block39424.hc1475831, hpExp := Block39424.hpExp475831, ht := by decide },
  { original := ⟨39634, by norm_num⟩, p := 475841, hp := Block39424.hp475841, r := 125532, t := 99639, hrt := by decide, hc1 := Block39424.hc1475841, hpExp := Block39424.hpExp475841, ht := by decide },
  { original := ⟨39635, by norm_num⟩, p := 475841, hp := Block39424.hp475841, r := 332243, t := 344295, hrt := by decide, hc1 := Block39424.hc1475841, hpExp := Block39424.hpExp475841, ht := by decide },
  { original := ⟨39636, by norm_num⟩, p := 475841, hp := Block39424.hp475841, r := 471942, t := 31907, hrt := by decide, hc1 := Block39424.hc1475841, hpExp := Block39424.hpExp475841, ht := by decide },
  { original := ⟨39637, by norm_num⟩, p := 475859, hp := Block39424.hp475859, r := 310080, t := 356618, hrt := by decide, hc1 := Block39424.hc1475859, hpExp := Block39424.hpExp475859, ht := by decide },
  { original := ⟨39638, by norm_num⟩, p := 475877, hp := Block39424.hp475877, r := 285376, t := 46807, hrt := by decide, hc1 := Block39424.hc1475877, hpExp := Block39424.hpExp475877, ht := by decide },
  { original := ⟨39639, by norm_num⟩, p := 475879, hp := Block39424.hp475879, r := 292777, t := 372034, hrt := by decide, hc1 := Block39424.hc1475879, hpExp := Block39424.hpExp475879, ht := by decide },
  { original := ⟨39640, by norm_num⟩, p := 475889, hp := Block39424.hp475889, r := 112391, t := 302135, hrt := by decide, hc1 := Block39424.hc1475889, hpExp := Block39424.hpExp475889, ht := by decide },
  { original := ⟨39641, by norm_num⟩, p := 475889, hp := Block39424.hp475889, r := 133326, t := 462748, hrt := by decide, hc1 := Block39424.hc1475889, hpExp := Block39424.hpExp475889, ht := by decide },
  { original := ⟨39642, by norm_num⟩, p := 475889, hp := Block39424.hp475889, r := 291654, t := 186895, hrt := by decide, hc1 := Block39424.hc1475889, hpExp := Block39424.hpExp475889, ht := by decide },
  { original := ⟨39643, by norm_num⟩, p := 475903, hp := Block39424.hp475903, r := 157134, t := 219321, hrt := by decide, hc1 := Block39424.hc1475903, hpExp := Block39424.hpExp475903, ht := by decide },
  { original := ⟨39644, by norm_num⟩, p := 475907, hp := Block39424.hp475907, r := 225639, t := 167344, hrt := by decide, hc1 := Block39424.hc1475907, hpExp := Block39424.hpExp475907, ht := by decide },
  { original := ⟨39645, by norm_num⟩, p := 475933, hp := Block39424.hp475933, r := 72947, t := 468030, hrt := by decide, hc1 := Block39424.hc1475933, hpExp := Block39424.hpExp475933, ht := by decide },
  { original := ⟨39646, by norm_num⟩, p := 475991, hp := Block39424.hp475991, r := 160724, t := 449759, hrt := by decide, hc1 := Block39424.hc1475991, hpExp := Block39424.hpExp475991, ht := by decide },
  { original := ⟨39647, by norm_num⟩, p := 476023, hp := Block39424.hp476023, r := 141216, t := 456193, hrt := by decide, hc1 := Block39424.hc1476023, hpExp := Block39424.hpExp476023, ht := by decide },
  { original := ⟨39648, by norm_num⟩, p := 476027, hp := Block39424.hp476027, r := 394035, t := 126230, hrt := by decide, hc1 := Block39424.hc1476027, hpExp := Block39424.hpExp476027, ht := by decide },
  { original := ⟨39649, by norm_num⟩, p := 476039, hp := Block39424.hp476039, r := 347966, t := 99882, hrt := by decide, hc1 := Block39424.hc1476039, hpExp := Block39424.hpExp476039, ht := by decide },
  { original := ⟨39650, by norm_num⟩, p := 476087, hp := Block39424.hp476087, r := 145091, t := 321731, hrt := by decide, hc1 := Block39424.hc1476087, hpExp := Block39424.hpExp476087, ht := by decide },
  { original := ⟨39651, by norm_num⟩, p := 476089, hp := Block39424.hp476089, r := 194243, t := 55987, hrt := by decide, hc1 := Block39424.hc1476089, hpExp := Block39424.hpExp476089, ht := by decide },
  { original := ⟨39652, by norm_num⟩, p := 476101, hp := Block39424.hp476101, r := 404578, t := 104383, hrt := by decide, hc1 := Block39424.hc1476101, hpExp := Block39424.hpExp476101, ht := by decide },
  { original := ⟨39653, by norm_num⟩, p := 476101, hp := Block39424.hp476101, r := 408498, t := 369454, hrt := by decide, hc1 := Block39424.hc1476101, hpExp := Block39424.hpExp476101, ht := by decide },
  { original := ⟨39654, by norm_num⟩, p := 476101, hp := Block39424.hp476101, r := 440632, t := 2264, hrt := by decide, hc1 := Block39424.hc1476101, hpExp := Block39424.hpExp476101, ht := by decide },
  { original := ⟨39655, by norm_num⟩, p := 476137, hp := Block39424.hp476137, r := 430761, t := 135728, hrt := by decide, hc1 := Block39424.hc1476137, hpExp := Block39424.hpExp476137, ht := by decide },
  { original := ⟨39656, by norm_num⟩, p := 476143, hp := Block39424.hp476143, r := 275078, t := 357813, hrt := by decide, hc1 := Block39424.hc1476143, hpExp := Block39424.hpExp476143, ht := by decide },
  { original := ⟨39657, by norm_num⟩, p := 476183, hp := Block39424.hp476183, r := 333920, t := 28965, hrt := by decide, hc1 := Block39424.hc1476183, hpExp := Block39424.hpExp476183, ht := by decide },
  { original := ⟨39658, by norm_num⟩, p := 476233, hp := Block39424.hp476233, r := 147084, t := 44517, hrt := by decide, hc1 := Block39424.hc1476233, hpExp := Block39424.hpExp476233, ht := by decide },
  { original := ⟨39659, by norm_num⟩, p := 476237, hp := Block39424.hp476237, r := 146919, t := 204395, hrt := by decide, hc1 := Block39424.hc1476237, hpExp := Block39424.hpExp476237, ht := by decide },
  { original := ⟨39660, by norm_num⟩, p := 476243, hp := Block39424.hp476243, r := 25573, t := 215891, hrt := by decide, hc1 := Block39424.hc1476243, hpExp := Block39424.hpExp476243, ht := by decide },
  { original := ⟨39661, by norm_num⟩, p := 476249, hp := Block39424.hp476249, r := 301081, t := 276960, hrt := by decide, hc1 := Block39424.hc1476249, hpExp := Block39424.hpExp476249, ht := by decide },
  { original := ⟨39662, by norm_num⟩, p := 476279, hp := Block39424.hp476279, r := 62222, t := 242500, hrt := by decide, hc1 := Block39424.hc1476279, hpExp := Block39424.hpExp476279, ht := by decide },
  { original := ⟨39663, by norm_num⟩, p := 476317, hp := Block39424.hp476317, r := 92434, t := 235758, hrt := by decide, hc1 := Block39424.hc1476317, hpExp := Block39424.hpExp476317, ht := by decide },
  { original := ⟨39664, by norm_num⟩, p := 476347, hp := Block39424.hp476347, r := 202458, t := 224377, hrt := by decide, hc1 := Block39424.hc1476347, hpExp := Block39424.hpExp476347, ht := by decide },
  { original := ⟨39665, by norm_num⟩, p := 476351, hp := Block39424.hp476351, r := 305234, t := 291325, hrt := by decide, hc1 := Block39424.hc1476351, hpExp := Block39424.hpExp476351, ht := by decide },
  { original := ⟨39666, by norm_num⟩, p := 476363, hp := Block39424.hp476363, r := 332755, t := 59893, hrt := by decide, hc1 := Block39424.hc1476363, hpExp := Block39424.hpExp476363, ht := by decide },
  { original := ⟨39667, by norm_num⟩, p := 476369, hp := Block39424.hp476369, r := 127801, t := 255961, hrt := by decide, hc1 := Block39424.hc1476369, hpExp := Block39424.hpExp476369, ht := by decide },
  { original := ⟨39668, by norm_num⟩, p := 476401, hp := Block39424.hp476401, r := 252876, t := 112915, hrt := by decide, hc1 := Block39424.hc1476401, hpExp := Block39424.hpExp476401, ht := by decide },
  { original := ⟨39669, by norm_num⟩, p := 476419, hp := Block39424.hp476419, r := 317575, t := 83071, hrt := by decide, hc1 := Block39424.hc1476419, hpExp := Block39424.hpExp476419, ht := by decide },
  { original := ⟨39670, by norm_num⟩, p := 476423, hp := Block39424.hp476423, r := 38986, t := 388900, hrt := by decide, hc1 := Block39424.hc1476423, hpExp := Block39424.hpExp476423, ht := by decide },
  { original := ⟨39671, by norm_num⟩, p := 476423, hp := Block39424.hp476423, r := 96673, t := 428849, hrt := by decide, hc1 := Block39424.hc1476423, hpExp := Block39424.hpExp476423, ht := by decide },
  { original := ⟨39672, by norm_num⟩, p := 476423, hp := Block39424.hp476423, r := 434667, t := 135097, hrt := by decide, hc1 := Block39424.hc1476423, hpExp := Block39424.hpExp476423, ht := by decide },
  { original := ⟨39673, by norm_num⟩, p := 476467, hp := Block39424.hp476467, r := 356085, t := 282147, hrt := by decide, hc1 := Block39424.hc1476467, hpExp := Block39424.hpExp476467, ht := by decide },
  { original := ⟨39674, by norm_num⟩, p := 476477, hp := Block39424.hp476477, r := 79581, t := 350615, hrt := by decide, hc1 := Block39424.hc1476477, hpExp := Block39424.hpExp476477, ht := by decide },
  { original := ⟨39675, by norm_num⟩, p := 476477, hp := Block39424.hp476477, r := 156694, t := 109576, hrt := by decide, hc1 := Block39424.hc1476477, hpExp := Block39424.hpExp476477, ht := by decide },
  { original := ⟨39676, by norm_num⟩, p := 476477, hp := Block39424.hp476477, r := 254107, t := 16286, hrt := by decide, hc1 := Block39424.hc1476477, hpExp := Block39424.hpExp476477, ht := by decide },
  { original := ⟨39677, by norm_num⟩, p := 476479, hp := Block39424.hp476479, r := 17557, t := 318388, hrt := by decide, hc1 := Block39424.hc1476479, hpExp := Block39424.hpExp476479, ht := by decide },
  { original := ⟨39678, by norm_num⟩, p := 476519, hp := Block39424.hp476519, r := 469899, t := 180786, hrt := by decide, hc1 := Block39424.hc1476519, hpExp := Block39424.hpExp476519, ht := by decide },
  { original := ⟨39679, by norm_num⟩, p := 476579, hp := Block39424.hp476579, r := 197784, t := 307216, hrt := by decide, hc1 := Block39424.hc1476579, hpExp := Block39424.hpExp476579, ht := by decide },
  { original := ⟨39680, by norm_num⟩, p := 476587, hp := Block39424.hp476587, r := 422593, t := 149484, hrt := by decide, hc1 := Block39424.hc1476587, hpExp := Block39424.hpExp476587, ht := by decide },
  { original := ⟨39681, by norm_num⟩, p := 476591, hp := Block39424.hp476591, r := 164281, t := 143223, hrt := by decide, hc1 := Block39424.hc1476591, hpExp := Block39424.hpExp476591, ht := by decide },
  { original := ⟨39682, by norm_num⟩, p := 476591, hp := Block39424.hp476591, r := 196722, t := 331713, hrt := by decide, hc1 := Block39424.hc1476591, hpExp := Block39424.hpExp476591, ht := by decide },
  { original := ⟨39683, by norm_num⟩, p := 476591, hp := Block39424.hp476591, r := 465097, t := 1655, hrt := by decide, hc1 := Block39424.hc1476591, hpExp := Block39424.hpExp476591, ht := by decide },
  { original := ⟨39684, by norm_num⟩, p := 476599, hp := Block39424.hp476599, r := 439321, t := 181635, hrt := by decide, hc1 := Block39424.hc1476599, hpExp := Block39424.hpExp476599, ht := by decide },
  { original := ⟨39685, by norm_num⟩, p := 476603, hp := Block39424.hp476603, r := 401433, t := 313354, hrt := by decide, hc1 := Block39424.hc1476603, hpExp := Block39424.hpExp476603, ht := by decide },
  { original := ⟨39686, by norm_num⟩, p := 476611, hp := Block39424.hp476611, r := 78491, t := 3925, hrt := by decide, hc1 := Block39424.hc1476611, hpExp := Block39424.hpExp476611, ht := by decide },
  { original := ⟨39687, by norm_num⟩, p := 476611, hp := Block39424.hp476611, r := 297859, t := 258825, hrt := by decide, hc1 := Block39424.hc1476611, hpExp := Block39424.hpExp476611, ht := by decide },
  { original := ⟨39688, by norm_num⟩, p := 476611, hp := Block39424.hp476611, r := 365801, t := 213861, hrt := by decide, hc1 := Block39424.hc1476611, hpExp := Block39424.hpExp476611, ht := by decide },
  { original := ⟨39689, by norm_num⟩, p := 476633, hp := Block39424.hp476633, r := 102113, t := 418067, hrt := by decide, hc1 := Block39424.hc1476633, hpExp := Block39424.hpExp476633, ht := by decide },
  { original := ⟨39690, by norm_num⟩, p := 476647, hp := Block39424.hp476647, r := 389319, t := 314322, hrt := by decide, hc1 := Block39424.hc1476647, hpExp := Block39424.hpExp476647, ht := by decide },
  { original := ⟨39691, by norm_num⟩, p := 476659, hp := Block39424.hp476659, r := 413217, t := 18997, hrt := by decide, hc1 := Block39424.hc1476659, hpExp := Block39424.hpExp476659, ht := by decide },
  { original := ⟨39692, by norm_num⟩, p := 476683, hp := Block39424.hp476683, r := 206323, t := 93001, hrt := by decide, hc1 := Block39424.hc1476683, hpExp := Block39424.hpExp476683, ht := by decide },
  { original := ⟨39693, by norm_num⟩, p := 476701, hp := Block39424.hp476701, r := 36034, t := 32928, hrt := by decide, hc1 := Block39424.hc1476701, hpExp := Block39424.hpExp476701, ht := by decide },
  { original := ⟨39694, by norm_num⟩, p := 476701, hp := Block39424.hp476701, r := 162009, t := 394356, hrt := by decide, hc1 := Block39424.hc1476701, hpExp := Block39424.hpExp476701, ht := by decide },
  { original := ⟨39695, by norm_num⟩, p := 476701, hp := Block39424.hp476701, r := 296902, t := 49417, hrt := by decide, hc1 := Block39424.hc1476701, hpExp := Block39424.hpExp476701, ht := by decide },
  { original := ⟨39696, by norm_num⟩, p := 476719, hp := Block39424.hp476719, r := 320142, t := 275043, hrt := by decide, hc1 := Block39424.hc1476719, hpExp := Block39424.hpExp476719, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime39424 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert39424 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert39424_original : CertSeq 39424 cert39424 := by intro i; fin_cases i <;> rfl

theorem cert39424_rawRoot (i : Fin 256) : rawEval (cert39424 i).p (cert39424 i).r = 0 := by
  exact cert_rawRoot (cert39424 i)

@[simp] theorem prime39424_absNorm (i : Fin 256) :
    (prime39424 i).asIdeal.absNorm = (cert39424 i).p := by
  simp [prime39424]

@[simp] theorem prime39424_inertiaDeg (i : Fin 256) :
    (prime39424 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime39424]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert39424_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert39424_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39424_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39424_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
