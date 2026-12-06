import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block48640
theorem hp594751 : Nat.Prime 594751 := by norm_num
theorem hc1594751 : (K28Cubic.c1 : ZMod 594751) ≠ 0 := by decide
theorem hpExp594751 : ¬ 594751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594773 : Nat.Prime 594773 := by norm_num
theorem hc1594773 : (K28Cubic.c1 : ZMod 594773) ≠ 0 := by decide
theorem hpExp594773 : ¬ 594773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594793 : Nat.Prime 594793 := by norm_num
theorem hc1594793 : (K28Cubic.c1 : ZMod 594793) ≠ 0 := by decide
theorem hpExp594793 : ¬ 594793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594821 : Nat.Prime 594821 := by norm_num
theorem hc1594821 : (K28Cubic.c1 : ZMod 594821) ≠ 0 := by decide
theorem hpExp594821 : ¬ 594821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594829 : Nat.Prime 594829 := by norm_num
theorem hc1594829 : (K28Cubic.c1 : ZMod 594829) ≠ 0 := by decide
theorem hpExp594829 : ¬ 594829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594889 : Nat.Prime 594889 := by norm_num
theorem hc1594889 : (K28Cubic.c1 : ZMod 594889) ≠ 0 := by decide
theorem hpExp594889 : ¬ 594889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594899 : Nat.Prime 594899 := by norm_num
theorem hc1594899 : (K28Cubic.c1 : ZMod 594899) ≠ 0 := by decide
theorem hpExp594899 : ¬ 594899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594917 : Nat.Prime 594917 := by norm_num
theorem hc1594917 : (K28Cubic.c1 : ZMod 594917) ≠ 0 := by decide
theorem hpExp594917 : ¬ 594917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594929 : Nat.Prime 594929 := by norm_num
theorem hc1594929 : (K28Cubic.c1 : ZMod 594929) ≠ 0 := by decide
theorem hpExp594929 : ¬ 594929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594977 : Nat.Prime 594977 := by norm_num
theorem hc1594977 : (K28Cubic.c1 : ZMod 594977) ≠ 0 := by decide
theorem hpExp594977 : ¬ 594977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594989 : Nat.Prime 594989 := by norm_num
theorem hc1594989 : (K28Cubic.c1 : ZMod 594989) ≠ 0 := by decide
theorem hpExp594989 : ¬ 594989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595003 : Nat.Prime 595003 := by norm_num
theorem hc1595003 : (K28Cubic.c1 : ZMod 595003) ≠ 0 := by decide
theorem hpExp595003 : ¬ 595003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595037 : Nat.Prime 595037 := by norm_num
theorem hc1595037 : (K28Cubic.c1 : ZMod 595037) ≠ 0 := by decide
theorem hpExp595037 : ¬ 595037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595043 : Nat.Prime 595043 := by norm_num
theorem hc1595043 : (K28Cubic.c1 : ZMod 595043) ≠ 0 := by decide
theorem hpExp595043 : ¬ 595043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595057 : Nat.Prime 595057 := by norm_num
theorem hc1595057 : (K28Cubic.c1 : ZMod 595057) ≠ 0 := by decide
theorem hpExp595057 : ¬ 595057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595073 : Nat.Prime 595073 := by norm_num
theorem hc1595073 : (K28Cubic.c1 : ZMod 595073) ≠ 0 := by decide
theorem hpExp595073 : ¬ 595073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595081 : Nat.Prime 595081 := by norm_num
theorem hc1595081 : (K28Cubic.c1 : ZMod 595081) ≠ 0 := by decide
theorem hpExp595081 : ¬ 595081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595097 : Nat.Prime 595097 := by norm_num
theorem hc1595097 : (K28Cubic.c1 : ZMod 595097) ≠ 0 := by decide
theorem hpExp595097 : ¬ 595097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595117 : Nat.Prime 595117 := by norm_num
theorem hc1595117 : (K28Cubic.c1 : ZMod 595117) ≠ 0 := by decide
theorem hpExp595117 : ¬ 595117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595123 : Nat.Prime 595123 := by norm_num
theorem hc1595123 : (K28Cubic.c1 : ZMod 595123) ≠ 0 := by decide
theorem hpExp595123 : ¬ 595123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595139 : Nat.Prime 595139 := by norm_num
theorem hc1595139 : (K28Cubic.c1 : ZMod 595139) ≠ 0 := by decide
theorem hpExp595139 : ¬ 595139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595141 : Nat.Prime 595141 := by norm_num
theorem hc1595141 : (K28Cubic.c1 : ZMod 595141) ≠ 0 := by decide
theorem hpExp595141 : ¬ 595141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595157 : Nat.Prime 595157 := by norm_num
theorem hc1595157 : (K28Cubic.c1 : ZMod 595157) ≠ 0 := by decide
theorem hpExp595157 : ¬ 595157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595181 : Nat.Prime 595181 := by norm_num
theorem hc1595181 : (K28Cubic.c1 : ZMod 595181) ≠ 0 := by decide
theorem hpExp595181 : ¬ 595181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595183 : Nat.Prime 595183 := by norm_num
theorem hc1595183 : (K28Cubic.c1 : ZMod 595183) ≠ 0 := by decide
theorem hpExp595183 : ¬ 595183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595229 : Nat.Prime 595229 := by norm_num
theorem hc1595229 : (K28Cubic.c1 : ZMod 595229) ≠ 0 := by decide
theorem hpExp595229 : ¬ 595229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595247 : Nat.Prime 595247 := by norm_num
theorem hc1595247 : (K28Cubic.c1 : ZMod 595247) ≠ 0 := by decide
theorem hpExp595247 : ¬ 595247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595253 : Nat.Prime 595253 := by norm_num
theorem hc1595253 : (K28Cubic.c1 : ZMod 595253) ≠ 0 := by decide
theorem hpExp595253 : ¬ 595253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595261 : Nat.Prime 595261 := by norm_num
theorem hc1595261 : (K28Cubic.c1 : ZMod 595261) ≠ 0 := by decide
theorem hpExp595261 : ¬ 595261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595267 : Nat.Prime 595267 := by norm_num
theorem hc1595267 : (K28Cubic.c1 : ZMod 595267) ≠ 0 := by decide
theorem hpExp595267 : ¬ 595267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595271 : Nat.Prime 595271 := by norm_num
theorem hc1595271 : (K28Cubic.c1 : ZMod 595271) ≠ 0 := by decide
theorem hpExp595271 : ¬ 595271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595277 : Nat.Prime 595277 := by norm_num
theorem hc1595277 : (K28Cubic.c1 : ZMod 595277) ≠ 0 := by decide
theorem hpExp595277 : ¬ 595277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595291 : Nat.Prime 595291 := by norm_num
theorem hc1595291 : (K28Cubic.c1 : ZMod 595291) ≠ 0 := by decide
theorem hpExp595291 : ¬ 595291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595303 : Nat.Prime 595303 := by norm_num
theorem hc1595303 : (K28Cubic.c1 : ZMod 595303) ≠ 0 := by decide
theorem hpExp595303 : ¬ 595303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595313 : Nat.Prime 595313 := by norm_num
theorem hc1595313 : (K28Cubic.c1 : ZMod 595313) ≠ 0 := by decide
theorem hpExp595313 : ¬ 595313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595319 : Nat.Prime 595319 := by norm_num
theorem hc1595319 : (K28Cubic.c1 : ZMod 595319) ≠ 0 := by decide
theorem hpExp595319 : ¬ 595319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595333 : Nat.Prime 595333 := by norm_num
theorem hc1595333 : (K28Cubic.c1 : ZMod 595333) ≠ 0 := by decide
theorem hpExp595333 : ¬ 595333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595339 : Nat.Prime 595339 := by norm_num
theorem hc1595339 : (K28Cubic.c1 : ZMod 595339) ≠ 0 := by decide
theorem hpExp595339 : ¬ 595339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595351 : Nat.Prime 595351 := by norm_num
theorem hc1595351 : (K28Cubic.c1 : ZMod 595351) ≠ 0 := by decide
theorem hpExp595351 : ¬ 595351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595363 : Nat.Prime 595363 := by norm_num
theorem hc1595363 : (K28Cubic.c1 : ZMod 595363) ≠ 0 := by decide
theorem hpExp595363 : ¬ 595363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595379 : Nat.Prime 595379 := by norm_num
theorem hc1595379 : (K28Cubic.c1 : ZMod 595379) ≠ 0 := by decide
theorem hpExp595379 : ¬ 595379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595381 : Nat.Prime 595381 := by norm_num
theorem hc1595381 : (K28Cubic.c1 : ZMod 595381) ≠ 0 := by decide
theorem hpExp595381 : ¬ 595381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595411 : Nat.Prime 595411 := by norm_num
theorem hc1595411 : (K28Cubic.c1 : ZMod 595411) ≠ 0 := by decide
theorem hpExp595411 : ¬ 595411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595451 : Nat.Prime 595451 := by norm_num
theorem hc1595451 : (K28Cubic.c1 : ZMod 595451) ≠ 0 := by decide
theorem hpExp595451 : ¬ 595451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595453 : Nat.Prime 595453 := by norm_num
theorem hc1595453 : (K28Cubic.c1 : ZMod 595453) ≠ 0 := by decide
theorem hpExp595453 : ¬ 595453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595481 : Nat.Prime 595481 := by norm_num
theorem hc1595481 : (K28Cubic.c1 : ZMod 595481) ≠ 0 := by decide
theorem hpExp595481 : ¬ 595481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595513 : Nat.Prime 595513 := by norm_num
theorem hc1595513 : (K28Cubic.c1 : ZMod 595513) ≠ 0 := by decide
theorem hpExp595513 : ¬ 595513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595519 : Nat.Prime 595519 := by norm_num
theorem hc1595519 : (K28Cubic.c1 : ZMod 595519) ≠ 0 := by decide
theorem hpExp595519 : ¬ 595519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595547 : Nat.Prime 595547 := by norm_num
theorem hc1595547 : (K28Cubic.c1 : ZMod 595547) ≠ 0 := by decide
theorem hpExp595547 : ¬ 595547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595579 : Nat.Prime 595579 := by norm_num
theorem hc1595579 : (K28Cubic.c1 : ZMod 595579) ≠ 0 := by decide
theorem hpExp595579 : ¬ 595579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595613 : Nat.Prime 595613 := by norm_num
theorem hc1595613 : (K28Cubic.c1 : ZMod 595613) ≠ 0 := by decide
theorem hpExp595613 : ¬ 595613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595627 : Nat.Prime 595627 := by norm_num
theorem hc1595627 : (K28Cubic.c1 : ZMod 595627) ≠ 0 := by decide
theorem hpExp595627 : ¬ 595627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595687 : Nat.Prime 595687 := by norm_num
theorem hc1595687 : (K28Cubic.c1 : ZMod 595687) ≠ 0 := by decide
theorem hpExp595687 : ¬ 595687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595703 : Nat.Prime 595703 := by norm_num
theorem hc1595703 : (K28Cubic.c1 : ZMod 595703) ≠ 0 := by decide
theorem hpExp595703 : ¬ 595703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595709 : Nat.Prime 595709 := by norm_num
theorem hc1595709 : (K28Cubic.c1 : ZMod 595709) ≠ 0 := by decide
theorem hpExp595709 : ¬ 595709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595717 : Nat.Prime 595717 := by norm_num
theorem hc1595717 : (K28Cubic.c1 : ZMod 595717) ≠ 0 := by decide
theorem hpExp595717 : ¬ 595717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595733 : Nat.Prime 595733 := by norm_num
theorem hc1595733 : (K28Cubic.c1 : ZMod 595733) ≠ 0 := by decide
theorem hpExp595733 : ¬ 595733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595741 : Nat.Prime 595741 := by norm_num
theorem hc1595741 : (K28Cubic.c1 : ZMod 595741) ≠ 0 := by decide
theorem hpExp595741 : ¬ 595741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595801 : Nat.Prime 595801 := by norm_num
theorem hc1595801 : (K28Cubic.c1 : ZMod 595801) ≠ 0 := by decide
theorem hpExp595801 : ¬ 595801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595807 : Nat.Prime 595807 := by norm_num
theorem hc1595807 : (K28Cubic.c1 : ZMod 595807) ≠ 0 := by decide
theorem hpExp595807 : ¬ 595807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595817 : Nat.Prime 595817 := by norm_num
theorem hc1595817 : (K28Cubic.c1 : ZMod 595817) ≠ 0 := by decide
theorem hpExp595817 : ¬ 595817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595843 : Nat.Prime 595843 := by norm_num
theorem hc1595843 : (K28Cubic.c1 : ZMod 595843) ≠ 0 := by decide
theorem hpExp595843 : ¬ 595843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595877 : Nat.Prime 595877 := by norm_num
theorem hc1595877 : (K28Cubic.c1 : ZMod 595877) ≠ 0 := by decide
theorem hpExp595877 : ¬ 595877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595927 : Nat.Prime 595927 := by norm_num
theorem hc1595927 : (K28Cubic.c1 : ZMod 595927) ≠ 0 := by decide
theorem hpExp595927 : ¬ 595927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595939 : Nat.Prime 595939 := by norm_num
theorem hc1595939 : (K28Cubic.c1 : ZMod 595939) ≠ 0 := by decide
theorem hpExp595939 : ¬ 595939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595943 : Nat.Prime 595943 := by norm_num
theorem hc1595943 : (K28Cubic.c1 : ZMod 595943) ≠ 0 := by decide
theorem hpExp595943 : ¬ 595943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595949 : Nat.Prime 595949 := by norm_num
theorem hc1595949 : (K28Cubic.c1 : ZMod 595949) ≠ 0 := by decide
theorem hpExp595949 : ¬ 595949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595951 : Nat.Prime 595951 := by norm_num
theorem hc1595951 : (K28Cubic.c1 : ZMod 595951) ≠ 0 := by decide
theorem hpExp595951 : ¬ 595951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595957 : Nat.Prime 595957 := by norm_num
theorem hc1595957 : (K28Cubic.c1 : ZMod 595957) ≠ 0 := by decide
theorem hpExp595957 : ¬ 595957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595967 : Nat.Prime 595967 := by norm_num
theorem hc1595967 : (K28Cubic.c1 : ZMod 595967) ≠ 0 := by decide
theorem hpExp595967 : ¬ 595967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp595981 : Nat.Prime 595981 := by norm_num
theorem hc1595981 : (K28Cubic.c1 : ZMod 595981) ≠ 0 := by decide
theorem hpExp595981 : ¬ 595981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 595981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596009 : Nat.Prime 596009 := by norm_num
theorem hc1596009 : (K28Cubic.c1 : ZMod 596009) ≠ 0 := by decide
theorem hpExp596009 : ¬ 596009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596021 : Nat.Prime 596021 := by norm_num
theorem hc1596021 : (K28Cubic.c1 : ZMod 596021) ≠ 0 := by decide
theorem hpExp596021 : ¬ 596021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596027 : Nat.Prime 596027 := by norm_num
theorem hc1596027 : (K28Cubic.c1 : ZMod 596027) ≠ 0 := by decide
theorem hpExp596027 : ¬ 596027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596047 : Nat.Prime 596047 := by norm_num
theorem hc1596047 : (K28Cubic.c1 : ZMod 596047) ≠ 0 := by decide
theorem hpExp596047 : ¬ 596047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596053 : Nat.Prime 596053 := by norm_num
theorem hc1596053 : (K28Cubic.c1 : ZMod 596053) ≠ 0 := by decide
theorem hpExp596053 : ¬ 596053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596059 : Nat.Prime 596059 := by norm_num
theorem hc1596059 : (K28Cubic.c1 : ZMod 596059) ≠ 0 := by decide
theorem hpExp596059 : ¬ 596059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596093 : Nat.Prime 596093 := by norm_num
theorem hc1596093 : (K28Cubic.c1 : ZMod 596093) ≠ 0 := by decide
theorem hpExp596093 : ¬ 596093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596117 : Nat.Prime 596117 := by norm_num
theorem hc1596117 : (K28Cubic.c1 : ZMod 596117) ≠ 0 := by decide
theorem hpExp596117 : ¬ 596117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596143 : Nat.Prime 596143 := by norm_num
theorem hc1596143 : (K28Cubic.c1 : ZMod 596143) ≠ 0 := by decide
theorem hpExp596143 : ¬ 596143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596147 : Nat.Prime 596147 := by norm_num
theorem hc1596147 : (K28Cubic.c1 : ZMod 596147) ≠ 0 := by decide
theorem hpExp596147 : ¬ 596147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596159 : Nat.Prime 596159 := by norm_num
theorem hc1596159 : (K28Cubic.c1 : ZMod 596159) ≠ 0 := by decide
theorem hpExp596159 : ¬ 596159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596179 : Nat.Prime 596179 := by norm_num
theorem hc1596179 : (K28Cubic.c1 : ZMod 596179) ≠ 0 := by decide
theorem hpExp596179 : ¬ 596179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596209 : Nat.Prime 596209 := by norm_num
theorem hc1596209 : (K28Cubic.c1 : ZMod 596209) ≠ 0 := by decide
theorem hpExp596209 : ¬ 596209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596227 : Nat.Prime 596227 := by norm_num
theorem hc1596227 : (K28Cubic.c1 : ZMod 596227) ≠ 0 := by decide
theorem hpExp596227 : ¬ 596227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596243 : Nat.Prime 596243 := by norm_num
theorem hc1596243 : (K28Cubic.c1 : ZMod 596243) ≠ 0 := by decide
theorem hpExp596243 : ¬ 596243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596291 : Nat.Prime 596291 := by norm_num
theorem hc1596291 : (K28Cubic.c1 : ZMod 596291) ≠ 0 := by decide
theorem hpExp596291 : ¬ 596291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596293 : Nat.Prime 596293 := by norm_num
theorem hc1596293 : (K28Cubic.c1 : ZMod 596293) ≠ 0 := by decide
theorem hpExp596293 : ¬ 596293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596317 : Nat.Prime 596317 := by norm_num
theorem hc1596317 : (K28Cubic.c1 : ZMod 596317) ≠ 0 := by decide
theorem hpExp596317 : ¬ 596317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596341 : Nat.Prime 596341 := by norm_num
theorem hc1596341 : (K28Cubic.c1 : ZMod 596341) ≠ 0 := by decide
theorem hpExp596341 : ¬ 596341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596363 : Nat.Prime 596363 := by norm_num
theorem hc1596363 : (K28Cubic.c1 : ZMod 596363) ≠ 0 := by decide
theorem hpExp596363 : ¬ 596363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596369 : Nat.Prime 596369 := by norm_num
theorem hc1596369 : (K28Cubic.c1 : ZMod 596369) ≠ 0 := by decide
theorem hpExp596369 : ¬ 596369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596399 : Nat.Prime 596399 := by norm_num
theorem hc1596399 : (K28Cubic.c1 : ZMod 596399) ≠ 0 := by decide
theorem hpExp596399 : ¬ 596399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596419 : Nat.Prime 596419 := by norm_num
theorem hc1596419 : (K28Cubic.c1 : ZMod 596419) ≠ 0 := by decide
theorem hpExp596419 : ¬ 596419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596489 : Nat.Prime 596489 := by norm_num
theorem hc1596489 : (K28Cubic.c1 : ZMod 596489) ≠ 0 := by decide
theorem hpExp596489 : ¬ 596489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596537 : Nat.Prime 596537 := by norm_num
theorem hc1596537 : (K28Cubic.c1 : ZMod 596537) ≠ 0 := by decide
theorem hpExp596537 : ¬ 596537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596573 : Nat.Prime 596573 := by norm_num
theorem hc1596573 : (K28Cubic.c1 : ZMod 596573) ≠ 0 := by decide
theorem hpExp596573 : ¬ 596573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596579 : Nat.Prime 596579 := by norm_num
theorem hc1596579 : (K28Cubic.c1 : ZMod 596579) ≠ 0 := by decide
theorem hpExp596579 : ¬ 596579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596599 : Nat.Prime 596599 := by norm_num
theorem hc1596599 : (K28Cubic.c1 : ZMod 596599) ≠ 0 := by decide
theorem hpExp596599 : ¬ 596599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596611 : Nat.Prime 596611 := by norm_num
theorem hc1596611 : (K28Cubic.c1 : ZMod 596611) ≠ 0 := by decide
theorem hpExp596611 : ¬ 596611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596663 : Nat.Prime 596663 := by norm_num
theorem hc1596663 : (K28Cubic.c1 : ZMod 596663) ≠ 0 := by decide
theorem hpExp596663 : ¬ 596663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596669 : Nat.Prime 596669 := by norm_num
theorem hc1596669 : (K28Cubic.c1 : ZMod 596669) ≠ 0 := by decide
theorem hpExp596669 : ¬ 596669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596671 : Nat.Prime 596671 := by norm_num
theorem hc1596671 : (K28Cubic.c1 : ZMod 596671) ≠ 0 := by decide
theorem hpExp596671 : ¬ 596671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596707 : Nat.Prime 596707 := by norm_num
theorem hc1596707 : (K28Cubic.c1 : ZMod 596707) ≠ 0 := by decide
theorem hpExp596707 : ¬ 596707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596737 : Nat.Prime 596737 := by norm_num
theorem hc1596737 : (K28Cubic.c1 : ZMod 596737) ≠ 0 := by decide
theorem hpExp596737 : ¬ 596737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596741 : Nat.Prime 596741 := by norm_num
theorem hc1596741 : (K28Cubic.c1 : ZMod 596741) ≠ 0 := by decide
theorem hpExp596741 : ¬ 596741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596767 : Nat.Prime 596767 := by norm_num
theorem hc1596767 : (K28Cubic.c1 : ZMod 596767) ≠ 0 := by decide
theorem hpExp596767 : ¬ 596767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596789 : Nat.Prime 596789 := by norm_num
theorem hc1596789 : (K28Cubic.c1 : ZMod 596789) ≠ 0 := by decide
theorem hpExp596789 : ¬ 596789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596803 : Nat.Prime 596803 := by norm_num
theorem hc1596803 : (K28Cubic.c1 : ZMod 596803) ≠ 0 := by decide
theorem hpExp596803 : ¬ 596803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596821 : Nat.Prime 596821 := by norm_num
theorem hc1596821 : (K28Cubic.c1 : ZMod 596821) ≠ 0 := by decide
theorem hpExp596821 : ¬ 596821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596831 : Nat.Prime 596831 := by norm_num
theorem hc1596831 : (K28Cubic.c1 : ZMod 596831) ≠ 0 := by decide
theorem hpExp596831 : ¬ 596831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596851 : Nat.Prime 596851 := by norm_num
theorem hc1596851 : (K28Cubic.c1 : ZMod 596851) ≠ 0 := by decide
theorem hpExp596851 : ¬ 596851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596857 : Nat.Prime 596857 := by norm_num
theorem hc1596857 : (K28Cubic.c1 : ZMod 596857) ≠ 0 := by decide
theorem hpExp596857 : ¬ 596857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596879 : Nat.Prime 596879 := by norm_num
theorem hc1596879 : (K28Cubic.c1 : ZMod 596879) ≠ 0 := by decide
theorem hpExp596879 : ¬ 596879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596899 : Nat.Prime 596899 := by norm_num
theorem hc1596899 : (K28Cubic.c1 : ZMod 596899) ≠ 0 := by decide
theorem hpExp596899 : ¬ 596899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596917 : Nat.Prime 596917 := by norm_num
theorem hc1596917 : (K28Cubic.c1 : ZMod 596917) ≠ 0 := by decide
theorem hpExp596917 : ¬ 596917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596927 : Nat.Prime 596927 := by norm_num
theorem hc1596927 : (K28Cubic.c1 : ZMod 596927) ≠ 0 := by decide
theorem hpExp596927 : ¬ 596927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596933 : Nat.Prime 596933 := by norm_num
theorem hc1596933 : (K28Cubic.c1 : ZMod 596933) ≠ 0 := by decide
theorem hpExp596933 : ¬ 596933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596941 : Nat.Prime 596941 := by norm_num
theorem hc1596941 : (K28Cubic.c1 : ZMod 596941) ≠ 0 := by decide
theorem hpExp596941 : ¬ 596941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596977 : Nat.Prime 596977 := by norm_num
theorem hc1596977 : (K28Cubic.c1 : ZMod 596977) ≠ 0 := by decide
theorem hpExp596977 : ¬ 596977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596983 : Nat.Prime 596983 := by norm_num
theorem hc1596983 : (K28Cubic.c1 : ZMod 596983) ≠ 0 := by decide
theorem hpExp596983 : ¬ 596983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp596987 : Nat.Prime 596987 := by norm_num
theorem hc1596987 : (K28Cubic.c1 : ZMod 596987) ≠ 0 := by decide
theorem hpExp596987 : ¬ 596987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 596987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597031 : Nat.Prime 597031 := by norm_num
theorem hc1597031 : (K28Cubic.c1 : ZMod 597031) ≠ 0 := by decide
theorem hpExp597031 : ¬ 597031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597049 : Nat.Prime 597049 := by norm_num
theorem hc1597049 : (K28Cubic.c1 : ZMod 597049) ≠ 0 := by decide
theorem hpExp597049 : ¬ 597049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597053 : Nat.Prime 597053 := by norm_num
theorem hc1597053 : (K28Cubic.c1 : ZMod 597053) ≠ 0 := by decide
theorem hpExp597053 : ¬ 597053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597059 : Nat.Prime 597059 := by norm_num
theorem hc1597059 : (K28Cubic.c1 : ZMod 597059) ≠ 0 := by decide
theorem hpExp597059 : ¬ 597059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597073 : Nat.Prime 597073 := by norm_num
theorem hc1597073 : (K28Cubic.c1 : ZMod 597073) ≠ 0 := by decide
theorem hpExp597073 : ¬ 597073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597127 : Nat.Prime 597127 := by norm_num
theorem hc1597127 : (K28Cubic.c1 : ZMod 597127) ≠ 0 := by decide
theorem hpExp597127 : ¬ 597127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597131 : Nat.Prime 597131 := by norm_num
theorem hc1597131 : (K28Cubic.c1 : ZMod 597131) ≠ 0 := by decide
theorem hpExp597131 : ¬ 597131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597209 : Nat.Prime 597209 := by norm_num
theorem hc1597209 : (K28Cubic.c1 : ZMod 597209) ≠ 0 := by decide
theorem hpExp597209 : ¬ 597209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597263 : Nat.Prime 597263 := by norm_num
theorem hc1597263 : (K28Cubic.c1 : ZMod 597263) ≠ 0 := by decide
theorem hpExp597263 : ¬ 597263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597271 : Nat.Prime 597271 := by norm_num
theorem hc1597271 : (K28Cubic.c1 : ZMod 597271) ≠ 0 := by decide
theorem hpExp597271 : ¬ 597271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597307 : Nat.Prime 597307 := by norm_num
theorem hc1597307 : (K28Cubic.c1 : ZMod 597307) ≠ 0 := by decide
theorem hpExp597307 : ¬ 597307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597353 : Nat.Prime 597353 := by norm_num
theorem hc1597353 : (K28Cubic.c1 : ZMod 597353) ≠ 0 := by decide
theorem hpExp597353 : ¬ 597353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597361 : Nat.Prime 597361 := by norm_num
theorem hc1597361 : (K28Cubic.c1 : ZMod 597361) ≠ 0 := by decide
theorem hpExp597361 : ¬ 597361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597383 : Nat.Prime 597383 := by norm_num
theorem hc1597383 : (K28Cubic.c1 : ZMod 597383) ≠ 0 := by decide
theorem hpExp597383 : ¬ 597383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597391 : Nat.Prime 597391 := by norm_num
theorem hc1597391 : (K28Cubic.c1 : ZMod 597391) ≠ 0 := by decide
theorem hpExp597391 : ¬ 597391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597403 : Nat.Prime 597403 := by norm_num
theorem hc1597403 : (K28Cubic.c1 : ZMod 597403) ≠ 0 := by decide
theorem hpExp597403 : ¬ 597403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597407 : Nat.Prime 597407 := by norm_num
theorem hc1597407 : (K28Cubic.c1 : ZMod 597407) ≠ 0 := by decide
theorem hpExp597407 : ¬ 597407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597409 : Nat.Prime 597409 := by norm_num
theorem hc1597409 : (K28Cubic.c1 : ZMod 597409) ≠ 0 := by decide
theorem hpExp597409 : ¬ 597409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597433 : Nat.Prime 597433 := by norm_num
theorem hc1597433 : (K28Cubic.c1 : ZMod 597433) ≠ 0 := by decide
theorem hpExp597433 : ¬ 597433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597451 : Nat.Prime 597451 := by norm_num
theorem hc1597451 : (K28Cubic.c1 : ZMod 597451) ≠ 0 := by decide
theorem hpExp597451 : ¬ 597451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597497 : Nat.Prime 597497 := by norm_num
theorem hc1597497 : (K28Cubic.c1 : ZMod 597497) ≠ 0 := by decide
theorem hpExp597497 : ¬ 597497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597521 : Nat.Prime 597521 := by norm_num
theorem hc1597521 : (K28Cubic.c1 : ZMod 597521) ≠ 0 := by decide
theorem hpExp597521 : ¬ 597521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597523 : Nat.Prime 597523 := by norm_num
theorem hc1597523 : (K28Cubic.c1 : ZMod 597523) ≠ 0 := by decide
theorem hpExp597523 : ¬ 597523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597559 : Nat.Prime 597559 := by norm_num
theorem hc1597559 : (K28Cubic.c1 : ZMod 597559) ≠ 0 := by decide
theorem hpExp597559 : ¬ 597559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597581 : Nat.Prime 597581 := by norm_num
theorem hc1597581 : (K28Cubic.c1 : ZMod 597581) ≠ 0 := by decide
theorem hpExp597581 : ¬ 597581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597589 : Nat.Prime 597589 := by norm_num
theorem hc1597589 : (K28Cubic.c1 : ZMod 597589) ≠ 0 := by decide
theorem hpExp597589 : ¬ 597589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597593 : Nat.Prime 597593 := by norm_num
theorem hc1597593 : (K28Cubic.c1 : ZMod 597593) ≠ 0 := by decide
theorem hpExp597593 : ¬ 597593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597613 : Nat.Prime 597613 := by norm_num
theorem hc1597613 : (K28Cubic.c1 : ZMod 597613) ≠ 0 := by decide
theorem hpExp597613 : ¬ 597613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597643 : Nat.Prime 597643 := by norm_num
theorem hc1597643 : (K28Cubic.c1 : ZMod 597643) ≠ 0 := by decide
theorem hpExp597643 : ¬ 597643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597659 : Nat.Prime 597659 := by norm_num
theorem hc1597659 : (K28Cubic.c1 : ZMod 597659) ≠ 0 := by decide
theorem hpExp597659 : ¬ 597659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597673 : Nat.Prime 597673 := by norm_num
theorem hc1597673 : (K28Cubic.c1 : ZMod 597673) ≠ 0 := by decide
theorem hpExp597673 : ¬ 597673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597677 : Nat.Prime 597677 := by norm_num
theorem hc1597677 : (K28Cubic.c1 : ZMod 597677) ≠ 0 := by decide
theorem hpExp597677 : ¬ 597677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597679 : Nat.Prime 597679 := by norm_num
theorem hc1597679 : (K28Cubic.c1 : ZMod 597679) ≠ 0 := by decide
theorem hpExp597679 : ¬ 597679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597697 : Nat.Prime 597697 := by norm_num
theorem hc1597697 : (K28Cubic.c1 : ZMod 597697) ≠ 0 := by decide
theorem hpExp597697 : ¬ 597697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597757 : Nat.Prime 597757 := by norm_num
theorem hc1597757 : (K28Cubic.c1 : ZMod 597757) ≠ 0 := by decide
theorem hpExp597757 : ¬ 597757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597767 : Nat.Prime 597767 := by norm_num
theorem hc1597767 : (K28Cubic.c1 : ZMod 597767) ≠ 0 := by decide
theorem hpExp597767 : ¬ 597767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597769 : Nat.Prime 597769 := by norm_num
theorem hc1597769 : (K28Cubic.c1 : ZMod 597769) ≠ 0 := by decide
theorem hpExp597769 : ¬ 597769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597803 : Nat.Prime 597803 := by norm_num
theorem hc1597803 : (K28Cubic.c1 : ZMod 597803) ≠ 0 := by decide
theorem hpExp597803 : ¬ 597803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597833 : Nat.Prime 597833 := by norm_num
theorem hc1597833 : (K28Cubic.c1 : ZMod 597833) ≠ 0 := by decide
theorem hpExp597833 : ¬ 597833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597859 : Nat.Prime 597859 := by norm_num
theorem hc1597859 : (K28Cubic.c1 : ZMod 597859) ≠ 0 := by decide
theorem hpExp597859 : ¬ 597859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597889 : Nat.Prime 597889 := by norm_num
theorem hc1597889 : (K28Cubic.c1 : ZMod 597889) ≠ 0 := by decide
theorem hpExp597889 : ¬ 597889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp597929 : Nat.Prime 597929 := by norm_num
theorem hc1597929 : (K28Cubic.c1 : ZMod 597929) ≠ 0 := by decide
theorem hpExp597929 : ¬ 597929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 597929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598049 : Nat.Prime 598049 := by norm_num
theorem hc1598049 : (K28Cubic.c1 : ZMod 598049) ≠ 0 := by decide
theorem hpExp598049 : ¬ 598049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598051 : Nat.Prime 598051 := by norm_num
theorem hc1598051 : (K28Cubic.c1 : ZMod 598051) ≠ 0 := by decide
theorem hpExp598051 : ¬ 598051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598057 : Nat.Prime 598057 := by norm_num
theorem hc1598057 : (K28Cubic.c1 : ZMod 598057) ≠ 0 := by decide
theorem hpExp598057 : ¬ 598057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598079 : Nat.Prime 598079 := by norm_num
theorem hc1598079 : (K28Cubic.c1 : ZMod 598079) ≠ 0 := by decide
theorem hpExp598079 : ¬ 598079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598099 : Nat.Prime 598099 := by norm_num
theorem hc1598099 : (K28Cubic.c1 : ZMod 598099) ≠ 0 := by decide
theorem hpExp598099 : ¬ 598099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598123 : Nat.Prime 598123 := by norm_num
theorem hc1598123 : (K28Cubic.c1 : ZMod 598123) ≠ 0 := by decide
theorem hpExp598123 : ¬ 598123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598159 : Nat.Prime 598159 := by norm_num
theorem hc1598159 : (K28Cubic.c1 : ZMod 598159) ≠ 0 := by decide
theorem hpExp598159 : ¬ 598159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598189 : Nat.Prime 598189 := by norm_num
theorem hc1598189 : (K28Cubic.c1 : ZMod 598189) ≠ 0 := by decide
theorem hpExp598189 : ¬ 598189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp598229 : Nat.Prime 598229 := by norm_num
theorem hc1598229 : (K28Cubic.c1 : ZMod 598229) ≠ 0 := by decide
theorem hpExp598229 : ¬ 598229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 598229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block48640

/-- Raw-root certificates 48640 through 48895; original columns are stored explicitly. -/
def cert48640 : Fin 256 → RootCert := ![
  { original := ⟨48657, by norm_num⟩, p := 594751, hp := Block48640.hp594751, r := 239087, t := 418714, hrt := by decide, hc1 := Block48640.hc1594751, hpExp := Block48640.hpExp594751, ht := by decide },
  { original := ⟨48658, by norm_num⟩, p := 594773, hp := Block48640.hp594773, r := 269204, t := 587000, hrt := by decide, hc1 := Block48640.hc1594773, hpExp := Block48640.hpExp594773, ht := by decide },
  { original := ⟨48659, by norm_num⟩, p := 594793, hp := Block48640.hp594793, r := 122857, t := 447385, hrt := by decide, hc1 := Block48640.hc1594793, hpExp := Block48640.hpExp594793, ht := by decide },
  { original := ⟨48660, by norm_num⟩, p := 594821, hp := Block48640.hp594821, r := 504640, t := 553561, hrt := by decide, hc1 := Block48640.hc1594821, hpExp := Block48640.hpExp594821, ht := by decide },
  { original := ⟨48661, by norm_num⟩, p := 594829, hp := Block48640.hp594829, r := 444604, t := 180071, hrt := by decide, hc1 := Block48640.hc1594829, hpExp := Block48640.hpExp594829, ht := by decide },
  { original := ⟨48662, by norm_num⟩, p := 594889, hp := Block48640.hp594889, r := 61419, t := 484669, hrt := by decide, hc1 := Block48640.hc1594889, hpExp := Block48640.hpExp594889, ht := by decide },
  { original := ⟨48663, by norm_num⟩, p := 594889, hp := Block48640.hp594889, r := 324669, t := 418902, hrt := by decide, hc1 := Block48640.hc1594889, hpExp := Block48640.hpExp594889, ht := by decide },
  { original := ⟨48664, by norm_num⟩, p := 594889, hp := Block48640.hp594889, r := 369463, t := 286207, hrt := by decide, hc1 := Block48640.hc1594889, hpExp := Block48640.hpExp594889, ht := by decide },
  { original := ⟨48665, by norm_num⟩, p := 594899, hp := Block48640.hp594899, r := 118012, t := 530177, hrt := by decide, hc1 := Block48640.hc1594899, hpExp := Block48640.hpExp594899, ht := by decide },
  { original := ⟨48666, by norm_num⟩, p := 594899, hp := Block48640.hp594899, r := 347900, t := 96399, hrt := by decide, hc1 := Block48640.hc1594899, hpExp := Block48640.hpExp594899, ht := by decide },
  { original := ⟨48667, by norm_num⟩, p := 594899, hp := Block48640.hp594899, r := 530771, t := 563222, hrt := by decide, hc1 := Block48640.hc1594899, hpExp := Block48640.hpExp594899, ht := by decide },
  { original := ⟨48668, by norm_num⟩, p := 594917, hp := Block48640.hp594917, r := 512889, t := 172776, hrt := by decide, hc1 := Block48640.hc1594917, hpExp := Block48640.hpExp594917, ht := by decide },
  { original := ⟨48669, by norm_num⟩, p := 594929, hp := Block48640.hp594929, r := 501047, t := 4358, hrt := by decide, hc1 := Block48640.hc1594929, hpExp := Block48640.hpExp594929, ht := by decide },
  { original := ⟨48670, by norm_num⟩, p := 594929, hp := Block48640.hp594929, r := 532579, t := 342050, hrt := by decide, hc1 := Block48640.hc1594929, hpExp := Block48640.hpExp594929, ht := by decide },
  { original := ⟨48671, by norm_num⟩, p := 594929, hp := Block48640.hp594929, r := 553873, t := 248521, hrt := by decide, hc1 := Block48640.hc1594929, hpExp := Block48640.hpExp594929, ht := by decide },
  { original := ⟨48672, by norm_num⟩, p := 594977, hp := Block48640.hp594977, r := 413104, t := 74047, hrt := by decide, hc1 := Block48640.hc1594977, hpExp := Block48640.hpExp594977, ht := by decide },
  { original := ⟨48673, by norm_num⟩, p := 594989, hp := Block48640.hp594989, r := 29807, t := 325461, hrt := by decide, hc1 := Block48640.hc1594989, hpExp := Block48640.hpExp594989, ht := by decide },
  { original := ⟨48674, by norm_num⟩, p := 594989, hp := Block48640.hp594989, r := 178907, t := 538670, hrt := by decide, hc1 := Block48640.hc1594989, hpExp := Block48640.hpExp594989, ht := by decide },
  { original := ⟨48675, by norm_num⟩, p := 594989, hp := Block48640.hp594989, r := 468207, t := 325847, hrt := by decide, hc1 := Block48640.hc1594989, hpExp := Block48640.hpExp594989, ht := by decide },
  { original := ⟨48676, by norm_num⟩, p := 595003, hp := Block48640.hp595003, r := 219862, t := 237694, hrt := by decide, hc1 := Block48640.hc1595003, hpExp := Block48640.hpExp595003, ht := by decide },
  { original := ⟨48677, by norm_num⟩, p := 595037, hp := Block48640.hp595037, r := 305124, t := 92490, hrt := by decide, hc1 := Block48640.hc1595037, hpExp := Block48640.hpExp595037, ht := by decide },
  { original := ⟨48678, by norm_num⟩, p := 595043, hp := Block48640.hp595043, r := 120924, t := 372151, hrt := by decide, hc1 := Block48640.hc1595043, hpExp := Block48640.hpExp595043, ht := by decide },
  { original := ⟨48679, by norm_num⟩, p := 595043, hp := Block48640.hp595043, r := 157467, t := 408481, hrt := by decide, hc1 := Block48640.hc1595043, hpExp := Block48640.hpExp595043, ht := by decide },
  { original := ⟨48680, by norm_num⟩, p := 595043, hp := Block48640.hp595043, r := 480732, t := 409454, hrt := by decide, hc1 := Block48640.hc1595043, hpExp := Block48640.hpExp595043, ht := by decide },
  { original := ⟨48681, by norm_num⟩, p := 595057, hp := Block48640.hp595057, r := 531954, t := 488654, hrt := by decide, hc1 := Block48640.hc1595057, hpExp := Block48640.hpExp595057, ht := by decide },
  { original := ⟨48682, by norm_num⟩, p := 595073, hp := Block48640.hp595073, r := 101154, t := 125678, hrt := by decide, hc1 := Block48640.hc1595073, hpExp := Block48640.hpExp595073, ht := by decide },
  { original := ⟨48683, by norm_num⟩, p := 595081, hp := Block48640.hp595081, r := 288884, t := 335030, hrt := by decide, hc1 := Block48640.hc1595081, hpExp := Block48640.hpExp595081, ht := by decide },
  { original := ⟨48684, by norm_num⟩, p := 595081, hp := Block48640.hp595081, r := 333619, t := 10785, hrt := by decide, hc1 := Block48640.hc1595081, hpExp := Block48640.hpExp595081, ht := by decide },
  { original := ⟨48685, by norm_num⟩, p := 595081, hp := Block48640.hp595081, r := 351664, t := 249266, hrt := by decide, hc1 := Block48640.hc1595081, hpExp := Block48640.hpExp595081, ht := by decide },
  { original := ⟨48686, by norm_num⟩, p := 595097, hp := Block48640.hp595097, r := 210452, t := 511308, hrt := by decide, hc1 := Block48640.hc1595097, hpExp := Block48640.hpExp595097, ht := by decide },
  { original := ⟨48687, by norm_num⟩, p := 595117, hp := Block48640.hp595117, r := 57647, t := 75761, hrt := by decide, hc1 := Block48640.hc1595117, hpExp := Block48640.hpExp595117, ht := by decide },
  { original := ⟨48688, by norm_num⟩, p := 595123, hp := Block48640.hp595123, r := 23803, t := 503166, hrt := by decide, hc1 := Block48640.hc1595123, hpExp := Block48640.hpExp595123, ht := by decide },
  { original := ⟨48689, by norm_num⟩, p := 595123, hp := Block48640.hp595123, r := 337990, t := 260761, hrt := by decide, hc1 := Block48640.hc1595123, hpExp := Block48640.hpExp595123, ht := by decide },
  { original := ⟨48690, by norm_num⟩, p := 595123, hp := Block48640.hp595123, r := 415148, t := 426319, hrt := by decide, hc1 := Block48640.hc1595123, hpExp := Block48640.hpExp595123, ht := by decide },
  { original := ⟨48691, by norm_num⟩, p := 595139, hp := Block48640.hp595139, r := 477711, t := 319076, hrt := by decide, hc1 := Block48640.hc1595139, hpExp := Block48640.hpExp595139, ht := by decide },
  { original := ⟨48692, by norm_num⟩, p := 595141, hp := Block48640.hp595141, r := 209000, t := 155105, hrt := by decide, hc1 := Block48640.hc1595141, hpExp := Block48640.hpExp595141, ht := by decide },
  { original := ⟨48693, by norm_num⟩, p := 595157, hp := Block48640.hp595157, r := 77142, t := 234482, hrt := by decide, hc1 := Block48640.hc1595157, hpExp := Block48640.hpExp595157, ht := by decide },
  { original := ⟨48694, by norm_num⟩, p := 595181, hp := Block48640.hp595181, r := 380832, t := 545664, hrt := by decide, hc1 := Block48640.hc1595181, hpExp := Block48640.hpExp595181, ht := by decide },
  { original := ⟨48695, by norm_num⟩, p := 595183, hp := Block48640.hp595183, r := 395709, t := 255464, hrt := by decide, hc1 := Block48640.hc1595183, hpExp := Block48640.hpExp595183, ht := by decide },
  { original := ⟨48696, by norm_num⟩, p := 595229, hp := Block48640.hp595229, r := 505493, t := 539379, hrt := by decide, hc1 := Block48640.hc1595229, hpExp := Block48640.hpExp595229, ht := by decide },
  { original := ⟨48697, by norm_num⟩, p := 595247, hp := Block48640.hp595247, r := 212231, t := 516767, hrt := by decide, hc1 := Block48640.hc1595247, hpExp := Block48640.hpExp595247, ht := by decide },
  { original := ⟨48698, by norm_num⟩, p := 595253, hp := Block48640.hp595253, r := 17054, t := 28937, hrt := by decide, hc1 := Block48640.hc1595253, hpExp := Block48640.hpExp595253, ht := by decide },
  { original := ⟨48699, by norm_num⟩, p := 595261, hp := Block48640.hp595261, r := 374953, t := 541837, hrt := by decide, hc1 := Block48640.hc1595261, hpExp := Block48640.hpExp595261, ht := by decide },
  { original := ⟨48700, by norm_num⟩, p := 595267, hp := Block48640.hp595267, r := 264236, t := 321928, hrt := by decide, hc1 := Block48640.hc1595267, hpExp := Block48640.hpExp595267, ht := by decide },
  { original := ⟨48701, by norm_num⟩, p := 595271, hp := Block48640.hp595271, r := 466208, t := 107862, hrt := by decide, hc1 := Block48640.hc1595271, hpExp := Block48640.hpExp595271, ht := by decide },
  { original := ⟨48702, by norm_num⟩, p := 595277, hp := Block48640.hp595277, r := 509734, t := 574929, hrt := by decide, hc1 := Block48640.hc1595277, hpExp := Block48640.hpExp595277, ht := by decide },
  { original := ⟨48703, by norm_num⟩, p := 595291, hp := Block48640.hp595291, r := 170050, t := 422158, hrt := by decide, hc1 := Block48640.hc1595291, hpExp := Block48640.hpExp595291, ht := by decide },
  { original := ⟨48704, by norm_num⟩, p := 595303, hp := Block48640.hp595303, r := 107501, t := 440240, hrt := by decide, hc1 := Block48640.hc1595303, hpExp := Block48640.hpExp595303, ht := by decide },
  { original := ⟨48705, by norm_num⟩, p := 595313, hp := Block48640.hp595313, r := 225421, t := 285730, hrt := by decide, hc1 := Block48640.hc1595313, hpExp := Block48640.hpExp595313, ht := by decide },
  { original := ⟨48706, by norm_num⟩, p := 595319, hp := Block48640.hp595319, r := 327591, t := 554087, hrt := by decide, hc1 := Block48640.hc1595319, hpExp := Block48640.hpExp595319, ht := by decide },
  { original := ⟨48707, by norm_num⟩, p := 595333, hp := Block48640.hp595333, r := 49355, t := 464262, hrt := by decide, hc1 := Block48640.hc1595333, hpExp := Block48640.hpExp595333, ht := by decide },
  { original := ⟨48708, by norm_num⟩, p := 595333, hp := Block48640.hp595333, r := 506619, t := 298380, hrt := by decide, hc1 := Block48640.hc1595333, hpExp := Block48640.hpExp595333, ht := by decide },
  { original := ⟨48709, by norm_num⟩, p := 595333, hp := Block48640.hp595333, r := 531321, t := 428024, hrt := by decide, hc1 := Block48640.hc1595333, hpExp := Block48640.hpExp595333, ht := by decide },
  { original := ⟨48710, by norm_num⟩, p := 595339, hp := Block48640.hp595339, r := 177314, t := 34986, hrt := by decide, hc1 := Block48640.hc1595339, hpExp := Block48640.hpExp595339, ht := by decide },
  { original := ⟨48711, by norm_num⟩, p := 595351, hp := Block48640.hp595351, r := 29025, t := 22885, hrt := by decide, hc1 := Block48640.hc1595351, hpExp := Block48640.hpExp595351, ht := by decide },
  { original := ⟨48712, by norm_num⟩, p := 595363, hp := Block48640.hp595363, r := 38999, t := 191074, hrt := by decide, hc1 := Block48640.hc1595363, hpExp := Block48640.hpExp595363, ht := by decide },
  { original := ⟨48713, by norm_num⟩, p := 595379, hp := Block48640.hp595379, r := 249026, t := 207337, hrt := by decide, hc1 := Block48640.hc1595379, hpExp := Block48640.hpExp595379, ht := by decide },
  { original := ⟨48714, by norm_num⟩, p := 595379, hp := Block48640.hp595379, r := 323308, t := 470548, hrt := by decide, hc1 := Block48640.hc1595379, hpExp := Block48640.hpExp595379, ht := by decide },
  { original := ⟨48715, by norm_num⟩, p := 595379, hp := Block48640.hp595379, r := 569264, t := 512873, hrt := by decide, hc1 := Block48640.hc1595379, hpExp := Block48640.hpExp595379, ht := by decide },
  { original := ⟨48716, by norm_num⟩, p := 595381, hp := Block48640.hp595381, r := 219143, t := 261434, hrt := by decide, hc1 := Block48640.hc1595381, hpExp := Block48640.hpExp595381, ht := by decide },
  { original := ⟨48717, by norm_num⟩, p := 595381, hp := Block48640.hp595381, r := 279814, t := 439317, hrt := by decide, hc1 := Block48640.hc1595381, hpExp := Block48640.hpExp595381, ht := by decide },
  { original := ⟨48718, by norm_num⟩, p := 595381, hp := Block48640.hp595381, r := 594348, t := 490011, hrt := by decide, hc1 := Block48640.hc1595381, hpExp := Block48640.hpExp595381, ht := by decide },
  { original := ⟨48719, by norm_num⟩, p := 595411, hp := Block48640.hp595411, r := 51877, t := 526973, hrt := by decide, hc1 := Block48640.hc1595411, hpExp := Block48640.hpExp595411, ht := by decide },
  { original := ⟨48720, by norm_num⟩, p := 595411, hp := Block48640.hp595411, r := 171877, t := 487069, hrt := by decide, hc1 := Block48640.hc1595411, hpExp := Block48640.hpExp595411, ht := by decide },
  { original := ⟨48721, by norm_num⟩, p := 595411, hp := Block48640.hp595411, r := 565437, t := 176780, hrt := by decide, hc1 := Block48640.hc1595411, hpExp := Block48640.hpExp595411, ht := by decide },
  { original := ⟨48722, by norm_num⟩, p := 595451, hp := Block48640.hp595451, r := 357253, t := 439792, hrt := by decide, hc1 := Block48640.hc1595451, hpExp := Block48640.hpExp595451, ht := by decide },
  { original := ⟨48723, by norm_num⟩, p := 595453, hp := Block48640.hp595453, r := 338399, t := 535064, hrt := by decide, hc1 := Block48640.hc1595453, hpExp := Block48640.hpExp595453, ht := by decide },
  { original := ⟨48724, by norm_num⟩, p := 595481, hp := Block48640.hp595481, r := 9471, t := 492466, hrt := by decide, hc1 := Block48640.hc1595481, hpExp := Block48640.hpExp595481, ht := by decide },
  { original := ⟨48725, by norm_num⟩, p := 595513, hp := Block48640.hp595513, r := 179140, t := 396110, hrt := by decide, hc1 := Block48640.hc1595513, hpExp := Block48640.hpExp595513, ht := by decide },
  { original := ⟨48726, by norm_num⟩, p := 595519, hp := Block48640.hp595519, r := 101678, t := 13317, hrt := by decide, hc1 := Block48640.hc1595519, hpExp := Block48640.hpExp595519, ht := by decide },
  { original := ⟨48727, by norm_num⟩, p := 595519, hp := Block48640.hp595519, r := 186173, t := 369939, hrt := by decide, hc1 := Block48640.hc1595519, hpExp := Block48640.hpExp595519, ht := by decide },
  { original := ⟨48728, by norm_num⟩, p := 595519, hp := Block48640.hp595519, r := 477629, t := 212263, hrt := by decide, hc1 := Block48640.hc1595519, hpExp := Block48640.hpExp595519, ht := by decide },
  { original := ⟨48729, by norm_num⟩, p := 595547, hp := Block48640.hp595547, r := 119968, t := 198481, hrt := by decide, hc1 := Block48640.hc1595547, hpExp := Block48640.hpExp595547, ht := by decide },
  { original := ⟨48730, by norm_num⟩, p := 595547, hp := Block48640.hp595547, r := 303327, t := 315841, hrt := by decide, hc1 := Block48640.hc1595547, hpExp := Block48640.hpExp595547, ht := by decide },
  { original := ⟨48731, by norm_num⟩, p := 595547, hp := Block48640.hp595547, r := 433629, t := 81225, hrt := by decide, hc1 := Block48640.hc1595547, hpExp := Block48640.hpExp595547, ht := by decide },
  { original := ⟨48732, by norm_num⟩, p := 595579, hp := Block48640.hp595579, r := 18628, t := 310692, hrt := by decide, hc1 := Block48640.hc1595579, hpExp := Block48640.hpExp595579, ht := by decide },
  { original := ⟨48733, by norm_num⟩, p := 595613, hp := Block48640.hp595613, r := 290959, t := 298682, hrt := by decide, hc1 := Block48640.hc1595613, hpExp := Block48640.hpExp595613, ht := by decide },
  { original := ⟨48734, by norm_num⟩, p := 595613, hp := Block48640.hp595613, r := 367118, t := 343906, hrt := by decide, hc1 := Block48640.hc1595613, hpExp := Block48640.hpExp595613, ht := by decide },
  { original := ⟨48735, by norm_num⟩, p := 595613, hp := Block48640.hp595613, r := 562333, t := 548638, hrt := by decide, hc1 := Block48640.hc1595613, hpExp := Block48640.hpExp595613, ht := by decide },
  { original := ⟨48736, by norm_num⟩, p := 595627, hp := Block48640.hp595627, r := 566129, t := 303847, hrt := by decide, hc1 := Block48640.hc1595627, hpExp := Block48640.hpExp595627, ht := by decide },
  { original := ⟨48737, by norm_num⟩, p := 595687, hp := Block48640.hp595687, r := 302852, t := 466379, hrt := by decide, hc1 := Block48640.hc1595687, hpExp := Block48640.hpExp595687, ht := by decide },
  { original := ⟨48738, by norm_num⟩, p := 595703, hp := Block48640.hp595703, r := 416968, t := 509113, hrt := by decide, hc1 := Block48640.hc1595703, hpExp := Block48640.hpExp595703, ht := by decide },
  { original := ⟨48739, by norm_num⟩, p := 595709, hp := Block48640.hp595709, r := 314943, t := 375838, hrt := by decide, hc1 := Block48640.hc1595709, hpExp := Block48640.hpExp595709, ht := by decide },
  { original := ⟨48740, by norm_num⟩, p := 595717, hp := Block48640.hp595717, r := 566147, t := 146582, hrt := by decide, hc1 := Block48640.hc1595717, hpExp := Block48640.hpExp595717, ht := by decide },
  { original := ⟨48741, by norm_num⟩, p := 595733, hp := Block48640.hp595733, r := 115109, t := 4562, hrt := by decide, hc1 := Block48640.hc1595733, hpExp := Block48640.hpExp595733, ht := by decide },
  { original := ⟨48742, by norm_num⟩, p := 595741, hp := Block48640.hp595741, r := 234605, t := 430140, hrt := by decide, hc1 := Block48640.hc1595741, hpExp := Block48640.hpExp595741, ht := by decide },
  { original := ⟨48743, by norm_num⟩, p := 595801, hp := Block48640.hp595801, r := 32120, t := 220734, hrt := by decide, hc1 := Block48640.hc1595801, hpExp := Block48640.hpExp595801, ht := by decide },
  { original := ⟨48744, by norm_num⟩, p := 595801, hp := Block48640.hp595801, r := 102524, t := 445860, hrt := by decide, hc1 := Block48640.hc1595801, hpExp := Block48640.hpExp595801, ht := by decide },
  { original := ⟨48745, by norm_num⟩, p := 595801, hp := Block48640.hp595801, r := 504342, t := 525008, hrt := by decide, hc1 := Block48640.hc1595801, hpExp := Block48640.hpExp595801, ht := by decide },
  { original := ⟨48746, by norm_num⟩, p := 595807, hp := Block48640.hp595807, r := 42124, t := 502994, hrt := by decide, hc1 := Block48640.hc1595807, hpExp := Block48640.hpExp595807, ht := by decide },
  { original := ⟨48747, by norm_num⟩, p := 595807, hp := Block48640.hp595807, r := 254788, t := 308592, hrt := by decide, hc1 := Block48640.hc1595807, hpExp := Block48640.hpExp595807, ht := by decide },
  { original := ⟨48748, by norm_num⟩, p := 595807, hp := Block48640.hp595807, r := 331617, t := 380028, hrt := by decide, hc1 := Block48640.hc1595807, hpExp := Block48640.hpExp595807, ht := by decide },
  { original := ⟨48749, by norm_num⟩, p := 595817, hp := Block48640.hp595817, r := 119914, t := 355626, hrt := by decide, hc1 := Block48640.hc1595817, hpExp := Block48640.hpExp595817, ht := by decide },
  { original := ⟨48750, by norm_num⟩, p := 595843, hp := Block48640.hp595843, r := 84851, t := 500763, hrt := by decide, hc1 := Block48640.hc1595843, hpExp := Block48640.hpExp595843, ht := by decide },
  { original := ⟨48751, by norm_num⟩, p := 595877, hp := Block48640.hp595877, r := 378197, t := 562172, hrt := by decide, hc1 := Block48640.hc1595877, hpExp := Block48640.hpExp595877, ht := by decide },
  { original := ⟨48752, by norm_num⟩, p := 595927, hp := Block48640.hp595927, r := 452014, t := 268823, hrt := by decide, hc1 := Block48640.hc1595927, hpExp := Block48640.hpExp595927, ht := by decide },
  { original := ⟨48753, by norm_num⟩, p := 595939, hp := Block48640.hp595939, r := 88554, t := 538356, hrt := by decide, hc1 := Block48640.hc1595939, hpExp := Block48640.hpExp595939, ht := by decide },
  { original := ⟨48754, by norm_num⟩, p := 595939, hp := Block48640.hp595939, r := 123215, t := 62138, hrt := by decide, hc1 := Block48640.hc1595939, hpExp := Block48640.hpExp595939, ht := by decide },
  { original := ⟨48755, by norm_num⟩, p := 595939, hp := Block48640.hp595939, r := 526471, t := 591384, hrt := by decide, hc1 := Block48640.hc1595939, hpExp := Block48640.hpExp595939, ht := by decide },
  { original := ⟨48756, by norm_num⟩, p := 595943, hp := Block48640.hp595943, r := 256185, t := 424362, hrt := by decide, hc1 := Block48640.hc1595943, hpExp := Block48640.hpExp595943, ht := by decide },
  { original := ⟨48757, by norm_num⟩, p := 595949, hp := Block48640.hp595949, r := 353422, t := 313071, hrt := by decide, hc1 := Block48640.hc1595949, hpExp := Block48640.hpExp595949, ht := by decide },
  { original := ⟨48758, by norm_num⟩, p := 595951, hp := Block48640.hp595951, r := 301917, t := 233932, hrt := by decide, hc1 := Block48640.hc1595951, hpExp := Block48640.hpExp595951, ht := by decide },
  { original := ⟨48759, by norm_num⟩, p := 595957, hp := Block48640.hp595957, r := 309105, t := 396962, hrt := by decide, hc1 := Block48640.hc1595957, hpExp := Block48640.hpExp595957, ht := by decide },
  { original := ⟨48760, by norm_num⟩, p := 595967, hp := Block48640.hp595967, r := 29962, t := 547819, hrt := by decide, hc1 := Block48640.hc1595967, hpExp := Block48640.hpExp595967, ht := by decide },
  { original := ⟨48761, by norm_num⟩, p := 595967, hp := Block48640.hp595967, r := 203664, t := 435762, hrt := by decide, hc1 := Block48640.hc1595967, hpExp := Block48640.hpExp595967, ht := by decide },
  { original := ⟨48762, by norm_num⟩, p := 595967, hp := Block48640.hp595967, r := 380508, t := 208353, hrt := by decide, hc1 := Block48640.hc1595967, hpExp := Block48640.hpExp595967, ht := by decide },
  { original := ⟨48763, by norm_num⟩, p := 595981, hp := Block48640.hp595981, r := 67472, t := 46541, hrt := by decide, hc1 := Block48640.hc1595981, hpExp := Block48640.hpExp595981, ht := by decide },
  { original := ⟨48764, by norm_num⟩, p := 596009, hp := Block48640.hp596009, r := 133167, t := 326921, hrt := by decide, hc1 := Block48640.hc1596009, hpExp := Block48640.hpExp596009, ht := by decide },
  { original := ⟨48765, by norm_num⟩, p := 596021, hp := Block48640.hp596021, r := 32277, t := 436235, hrt := by decide, hc1 := Block48640.hc1596021, hpExp := Block48640.hpExp596021, ht := by decide },
  { original := ⟨48766, by norm_num⟩, p := 596021, hp := Block48640.hp596021, r := 339481, t := 373959, hrt := by decide, hc1 := Block48640.hc1596021, hpExp := Block48640.hpExp596021, ht := by decide },
  { original := ⟨48767, by norm_num⟩, p := 596021, hp := Block48640.hp596021, r := 499328, t := 381848, hrt := by decide, hc1 := Block48640.hc1596021, hpExp := Block48640.hpExp596021, ht := by decide },
  { original := ⟨48768, by norm_num⟩, p := 596027, hp := Block48640.hp596027, r := 280768, t := 74358, hrt := by decide, hc1 := Block48640.hc1596027, hpExp := Block48640.hpExp596027, ht := by decide },
  { original := ⟨48769, by norm_num⟩, p := 596047, hp := Block48640.hp596047, r := 54841, t := 148908, hrt := by decide, hc1 := Block48640.hc1596047, hpExp := Block48640.hpExp596047, ht := by decide },
  { original := ⟨48770, by norm_num⟩, p := 596047, hp := Block48640.hp596047, r := 360249, t := 202988, hrt := by decide, hc1 := Block48640.hc1596047, hpExp := Block48640.hpExp596047, ht := by decide },
  { original := ⟨48771, by norm_num⟩, p := 596047, hp := Block48640.hp596047, r := 523583, t := 244151, hrt := by decide, hc1 := Block48640.hc1596047, hpExp := Block48640.hpExp596047, ht := by decide },
  { original := ⟨48772, by norm_num⟩, p := 596053, hp := Block48640.hp596053, r := 114364, t := 369616, hrt := by decide, hc1 := Block48640.hc1596053, hpExp := Block48640.hpExp596053, ht := by decide },
  { original := ⟨48773, by norm_num⟩, p := 596059, hp := Block48640.hp596059, r := 584528, t := 70396, hrt := by decide, hc1 := Block48640.hc1596059, hpExp := Block48640.hpExp596059, ht := by decide },
  { original := ⟨48774, by norm_num⟩, p := 596093, hp := Block48640.hp596093, r := 347047, t := 204352, hrt := by decide, hc1 := Block48640.hc1596093, hpExp := Block48640.hpExp596093, ht := by decide },
  { original := ⟨48775, by norm_num⟩, p := 596117, hp := Block48640.hp596117, r := 319293, t := 559290, hrt := by decide, hc1 := Block48640.hc1596117, hpExp := Block48640.hpExp596117, ht := by decide },
  { original := ⟨48776, by norm_num⟩, p := 596143, hp := Block48640.hp596143, r := 49921, t := 418183, hrt := by decide, hc1 := Block48640.hc1596143, hpExp := Block48640.hpExp596143, ht := by decide },
  { original := ⟨48777, by norm_num⟩, p := 596143, hp := Block48640.hp596143, r := 50273, t := 31965, hrt := by decide, hc1 := Block48640.hc1596143, hpExp := Block48640.hpExp596143, ht := by decide },
  { original := ⟨48778, by norm_num⟩, p := 596143, hp := Block48640.hp596143, r := 137234, t := 145995, hrt := by decide, hc1 := Block48640.hc1596143, hpExp := Block48640.hpExp596143, ht := by decide },
  { original := ⟨48779, by norm_num⟩, p := 596147, hp := Block48640.hp596147, r := 256406, t := 324112, hrt := by decide, hc1 := Block48640.hc1596147, hpExp := Block48640.hpExp596147, ht := by decide },
  { original := ⟨48780, by norm_num⟩, p := 596147, hp := Block48640.hp596147, r := 506291, t := 178710, hrt := by decide, hc1 := Block48640.hc1596147, hpExp := Block48640.hpExp596147, ht := by decide },
  { original := ⟨48781, by norm_num⟩, p := 596147, hp := Block48640.hp596147, r := 589150, t := 93325, hrt := by decide, hc1 := Block48640.hc1596147, hpExp := Block48640.hpExp596147, ht := by decide },
  { original := ⟨48782, by norm_num⟩, p := 596159, hp := Block48640.hp596159, r := 480138, t := 523644, hrt := by decide, hc1 := Block48640.hc1596159, hpExp := Block48640.hpExp596159, ht := by decide },
  { original := ⟨48783, by norm_num⟩, p := 596179, hp := Block48640.hp596179, r := 498836, t := 446214, hrt := by decide, hc1 := Block48640.hc1596179, hpExp := Block48640.hpExp596179, ht := by decide },
  { original := ⟨48784, by norm_num⟩, p := 596209, hp := Block48640.hp596209, r := 360046, t := 343630, hrt := by decide, hc1 := Block48640.hc1596209, hpExp := Block48640.hpExp596209, ht := by decide },
  { original := ⟨48785, by norm_num⟩, p := 596209, hp := Block48640.hp596209, r := 395485, t := 60233, hrt := by decide, hc1 := Block48640.hc1596209, hpExp := Block48640.hpExp596209, ht := by decide },
  { original := ⟨48786, by norm_num⟩, p := 596209, hp := Block48640.hp596209, r := 464698, t := 192346, hrt := by decide, hc1 := Block48640.hc1596209, hpExp := Block48640.hpExp596209, ht := by decide },
  { original := ⟨48787, by norm_num⟩, p := 596227, hp := Block48640.hp596227, r := 487997, t := 53044, hrt := by decide, hc1 := Block48640.hc1596227, hpExp := Block48640.hpExp596227, ht := by decide },
  { original := ⟨48788, by norm_num⟩, p := 596243, hp := Block48640.hp596243, r := 559895, t := 456505, hrt := by decide, hc1 := Block48640.hc1596243, hpExp := Block48640.hpExp596243, ht := by decide },
  { original := ⟨48789, by norm_num⟩, p := 596291, hp := Block48640.hp596291, r := 223357, t := 393804, hrt := by decide, hc1 := Block48640.hc1596291, hpExp := Block48640.hpExp596291, ht := by decide },
  { original := ⟨48790, by norm_num⟩, p := 596293, hp := Block48640.hp596293, r := 146789, t := 563360, hrt := by decide, hc1 := Block48640.hc1596293, hpExp := Block48640.hpExp596293, ht := by decide },
  { original := ⟨48791, by norm_num⟩, p := 596317, hp := Block48640.hp596317, r := 456259, t := 162542, hrt := by decide, hc1 := Block48640.hc1596317, hpExp := Block48640.hpExp596317, ht := by decide },
  { original := ⟨48792, by norm_num⟩, p := 596341, hp := Block48640.hp596341, r := 38183, t := 243666, hrt := by decide, hc1 := Block48640.hc1596341, hpExp := Block48640.hpExp596341, ht := by decide },
  { original := ⟨48793, by norm_num⟩, p := 596341, hp := Block48640.hp596341, r := 107491, t := 508995, hrt := by decide, hc1 := Block48640.hc1596341, hpExp := Block48640.hpExp596341, ht := by decide },
  { original := ⟨48794, by norm_num⟩, p := 596341, hp := Block48640.hp596341, r := 355092, t := 440021, hrt := by decide, hc1 := Block48640.hc1596341, hpExp := Block48640.hpExp596341, ht := by decide },
  { original := ⟨48795, by norm_num⟩, p := 596363, hp := Block48640.hp596363, r := 373514, t := 94783, hrt := by decide, hc1 := Block48640.hc1596363, hpExp := Block48640.hpExp596363, ht := by decide },
  { original := ⟨48796, by norm_num⟩, p := 596369, hp := Block48640.hp596369, r := 575704, t := 294092, hrt := by decide, hc1 := Block48640.hc1596369, hpExp := Block48640.hpExp596369, ht := by decide },
  { original := ⟨48797, by norm_num⟩, p := 596399, hp := Block48640.hp596399, r := 557872, t := 167356, hrt := by decide, hc1 := Block48640.hc1596399, hpExp := Block48640.hpExp596399, ht := by decide },
  { original := ⟨48798, by norm_num⟩, p := 596419, hp := Block48640.hp596419, r := 98145, t := 75317, hrt := by decide, hc1 := Block48640.hc1596419, hpExp := Block48640.hpExp596419, ht := by decide },
  { original := ⟨48799, by norm_num⟩, p := 596489, hp := Block48640.hp596489, r := 283381, t := 496812, hrt := by decide, hc1 := Block48640.hc1596489, hpExp := Block48640.hpExp596489, ht := by decide },
  { original := ⟨48800, by norm_num⟩, p := 596537, hp := Block48640.hp596537, r := 487132, t := 142570, hrt := by decide, hc1 := Block48640.hc1596537, hpExp := Block48640.hpExp596537, ht := by decide },
  { original := ⟨48801, by norm_num⟩, p := 596573, hp := Block48640.hp596573, r := 129071, t := 177810, hrt := by decide, hc1 := Block48640.hc1596573, hpExp := Block48640.hpExp596573, ht := by decide },
  { original := ⟨48802, by norm_num⟩, p := 596573, hp := Block48640.hp596573, r := 380491, t := 428429, hrt := by decide, hc1 := Block48640.hc1596573, hpExp := Block48640.hpExp596573, ht := by decide },
  { original := ⟨48803, by norm_num⟩, p := 596573, hp := Block48640.hp596573, r := 595860, t := 586907, hrt := by decide, hc1 := Block48640.hc1596573, hpExp := Block48640.hpExp596573, ht := by decide },
  { original := ⟨48804, by norm_num⟩, p := 596579, hp := Block48640.hp596579, r := 87146, t := 214154, hrt := by decide, hc1 := Block48640.hc1596579, hpExp := Block48640.hpExp596579, ht := by decide },
  { original := ⟨48805, by norm_num⟩, p := 596599, hp := Block48640.hp596599, r := 195765, t := 210050, hrt := by decide, hc1 := Block48640.hc1596599, hpExp := Block48640.hpExp596599, ht := by decide },
  { original := ⟨48806, by norm_num⟩, p := 596611, hp := Block48640.hp596611, r := 111493, t := 381722, hrt := by decide, hc1 := Block48640.hc1596611, hpExp := Block48640.hpExp596611, ht := by decide },
  { original := ⟨48807, by norm_num⟩, p := 596611, hp := Block48640.hp596611, r := 247258, t := 356082, hrt := by decide, hc1 := Block48640.hc1596611, hpExp := Block48640.hpExp596611, ht := by decide },
  { original := ⟨48808, by norm_num⟩, p := 596611, hp := Block48640.hp596611, r := 363487, t := 455418, hrt := by decide, hc1 := Block48640.hc1596611, hpExp := Block48640.hpExp596611, ht := by decide },
  { original := ⟨48809, by norm_num⟩, p := 596663, hp := Block48640.hp596663, r := 117412, t := 585493, hrt := by decide, hc1 := Block48640.hc1596663, hpExp := Block48640.hpExp596663, ht := by decide },
  { original := ⟨48810, by norm_num⟩, p := 596663, hp := Block48640.hp596663, r := 205289, t := 16329, hrt := by decide, hc1 := Block48640.hc1596663, hpExp := Block48640.hpExp596663, ht := by decide },
  { original := ⟨48811, by norm_num⟩, p := 596663, hp := Block48640.hp596663, r := 574414, t := 591504, hrt := by decide, hc1 := Block48640.hc1596663, hpExp := Block48640.hpExp596663, ht := by decide },
  { original := ⟨48812, by norm_num⟩, p := 596669, hp := Block48640.hp596669, r := 33473, t := 113438, hrt := by decide, hc1 := Block48640.hc1596669, hpExp := Block48640.hpExp596669, ht := by decide },
  { original := ⟨48813, by norm_num⟩, p := 596671, hp := Block48640.hp596671, r := 129332, t := 541976, hrt := by decide, hc1 := Block48640.hc1596671, hpExp := Block48640.hpExp596671, ht := by decide },
  { original := ⟨48814, by norm_num⟩, p := 596707, hp := Block48640.hp596707, r := 90267, t := 2493, hrt := by decide, hc1 := Block48640.hc1596707, hpExp := Block48640.hpExp596707, ht := by decide },
  { original := ⟨48815, by norm_num⟩, p := 596707, hp := Block48640.hp596707, r := 111867, t := 345720, hrt := by decide, hc1 := Block48640.hc1596707, hpExp := Block48640.hpExp596707, ht := by decide },
  { original := ⟨48816, by norm_num⟩, p := 596707, hp := Block48640.hp596707, r := 412997, t := 248494, hrt := by decide, hc1 := Block48640.hc1596707, hpExp := Block48640.hpExp596707, ht := by decide },
  { original := ⟨48817, by norm_num⟩, p := 596737, hp := Block48640.hp596737, r := 128784, t := 13945, hrt := by decide, hc1 := Block48640.hc1596737, hpExp := Block48640.hpExp596737, ht := by decide },
  { original := ⟨48818, by norm_num⟩, p := 596737, hp := Block48640.hp596737, r := 222129, t := 534248, hrt := by decide, hc1 := Block48640.hc1596737, hpExp := Block48640.hpExp596737, ht := by decide },
  { original := ⟨48819, by norm_num⟩, p := 596737, hp := Block48640.hp596737, r := 531237, t := 48544, hrt := by decide, hc1 := Block48640.hc1596737, hpExp := Block48640.hpExp596737, ht := by decide },
  { original := ⟨48820, by norm_num⟩, p := 596741, hp := Block48640.hp596741, r := 107509, t := 300996, hrt := by decide, hc1 := Block48640.hc1596741, hpExp := Block48640.hpExp596741, ht := by decide },
  { original := ⟨48821, by norm_num⟩, p := 596767, hp := Block48640.hp596767, r := 509177, t := 393187, hrt := by decide, hc1 := Block48640.hc1596767, hpExp := Block48640.hpExp596767, ht := by decide },
  { original := ⟨48822, by norm_num⟩, p := 596789, hp := Block48640.hp596789, r := 486869, t := 113754, hrt := by decide, hc1 := Block48640.hc1596789, hpExp := Block48640.hpExp596789, ht := by decide },
  { original := ⟨48823, by norm_num⟩, p := 596803, hp := Block48640.hp596803, r := 595566, t := 239094, hrt := by decide, hc1 := Block48640.hc1596803, hpExp := Block48640.hpExp596803, ht := by decide },
  { original := ⟨48824, by norm_num⟩, p := 596821, hp := Block48640.hp596821, r := 140008, t := 255734, hrt := by decide, hc1 := Block48640.hc1596821, hpExp := Block48640.hpExp596821, ht := by decide },
  { original := ⟨48825, by norm_num⟩, p := 596831, hp := Block48640.hp596831, r := 461875, t := 264322, hrt := by decide, hc1 := Block48640.hc1596831, hpExp := Block48640.hpExp596831, ht := by decide },
  { original := ⟨48826, by norm_num⟩, p := 596851, hp := Block48640.hp596851, r := 186084, t := 83260, hrt := by decide, hc1 := Block48640.hc1596851, hpExp := Block48640.hpExp596851, ht := by decide },
  { original := ⟨48827, by norm_num⟩, p := 596851, hp := Block48640.hp596851, r := 200506, t := 320214, hrt := by decide, hc1 := Block48640.hc1596851, hpExp := Block48640.hpExp596851, ht := by decide },
  { original := ⟨48828, by norm_num⟩, p := 596851, hp := Block48640.hp596851, r := 566563, t := 193377, hrt := by decide, hc1 := Block48640.hc1596851, hpExp := Block48640.hpExp596851, ht := by decide },
  { original := ⟨48829, by norm_num⟩, p := 596857, hp := Block48640.hp596857, r := 593607, t := 332596, hrt := by decide, hc1 := Block48640.hc1596857, hpExp := Block48640.hpExp596857, ht := by decide },
  { original := ⟨48830, by norm_num⟩, p := 596879, hp := Block48640.hp596879, r := 407232, t := 506064, hrt := by decide, hc1 := Block48640.hc1596879, hpExp := Block48640.hpExp596879, ht := by decide },
  { original := ⟨48831, by norm_num⟩, p := 596899, hp := Block48640.hp596899, r := 368234, t := 316112, hrt := by decide, hc1 := Block48640.hc1596899, hpExp := Block48640.hpExp596899, ht := by decide },
  { original := ⟨48832, by norm_num⟩, p := 596917, hp := Block48640.hp596917, r := 362398, t := 281036, hrt := by decide, hc1 := Block48640.hc1596917, hpExp := Block48640.hpExp596917, ht := by decide },
  { original := ⟨48833, by norm_num⟩, p := 596927, hp := Block48640.hp596927, r := 205545, t := 475680, hrt := by decide, hc1 := Block48640.hc1596927, hpExp := Block48640.hpExp596927, ht := by decide },
  { original := ⟨48834, by norm_num⟩, p := 596927, hp := Block48640.hp596927, r := 311674, t := 488197, hrt := by decide, hc1 := Block48640.hc1596927, hpExp := Block48640.hpExp596927, ht := by decide },
  { original := ⟨48835, by norm_num⟩, p := 596927, hp := Block48640.hp596927, r := 375553, t := 229977, hrt := by decide, hc1 := Block48640.hc1596927, hpExp := Block48640.hpExp596927, ht := by decide },
  { original := ⟨48836, by norm_num⟩, p := 596933, hp := Block48640.hp596933, r := 517914, t := 47357, hrt := by decide, hc1 := Block48640.hc1596933, hpExp := Block48640.hpExp596933, ht := by decide },
  { original := ⟨48837, by norm_num⟩, p := 596941, hp := Block48640.hp596941, r := 179876, t := 161296, hrt := by decide, hc1 := Block48640.hc1596941, hpExp := Block48640.hpExp596941, ht := by decide },
  { original := ⟨48838, by norm_num⟩, p := 596977, hp := Block48640.hp596977, r := 554002, t := 579616, hrt := by decide, hc1 := Block48640.hc1596977, hpExp := Block48640.hpExp596977, ht := by decide },
  { original := ⟨48839, by norm_num⟩, p := 596983, hp := Block48640.hp596983, r := 507472, t := 60135, hrt := by decide, hc1 := Block48640.hc1596983, hpExp := Block48640.hpExp596983, ht := by decide },
  { original := ⟨48840, by norm_num⟩, p := 596987, hp := Block48640.hp596987, r := 336425, t := 233540, hrt := by decide, hc1 := Block48640.hc1596987, hpExp := Block48640.hpExp596987, ht := by decide },
  { original := ⟨48841, by norm_num⟩, p := 597031, hp := Block48640.hp597031, r := 385849, t := 117707, hrt := by decide, hc1 := Block48640.hc1597031, hpExp := Block48640.hpExp597031, ht := by decide },
  { original := ⟨48842, by norm_num⟩, p := 597031, hp := Block48640.hp597031, r := 393096, t := 70173, hrt := by decide, hc1 := Block48640.hc1597031, hpExp := Block48640.hpExp597031, ht := by decide },
  { original := ⟨48843, by norm_num⟩, p := 597031, hp := Block48640.hp597031, r := 520221, t := 409151, hrt := by decide, hc1 := Block48640.hc1597031, hpExp := Block48640.hpExp597031, ht := by decide },
  { original := ⟨48844, by norm_num⟩, p := 597049, hp := Block48640.hp597049, r := 434249, t := 480143, hrt := by decide, hc1 := Block48640.hc1597049, hpExp := Block48640.hpExp597049, ht := by decide },
  { original := ⟨48845, by norm_num⟩, p := 597049, hp := Block48640.hp597049, r := 452903, t := 298679, hrt := by decide, hc1 := Block48640.hc1597049, hpExp := Block48640.hpExp597049, ht := by decide },
  { original := ⟨48846, by norm_num⟩, p := 597049, hp := Block48640.hp597049, r := 484920, t := 415276, hrt := by decide, hc1 := Block48640.hc1597049, hpExp := Block48640.hpExp597049, ht := by decide },
  { original := ⟨48847, by norm_num⟩, p := 597053, hp := Block48640.hp597053, r := 457920, t := 434093, hrt := by decide, hc1 := Block48640.hc1597053, hpExp := Block48640.hpExp597053, ht := by decide },
  { original := ⟨48848, by norm_num⟩, p := 597059, hp := Block48640.hp597059, r := 366887, t := 577207, hrt := by decide, hc1 := Block48640.hc1597059, hpExp := Block48640.hpExp597059, ht := by decide },
  { original := ⟨48849, by norm_num⟩, p := 597073, hp := Block48640.hp597073, r := 385468, t := 361199, hrt := by decide, hc1 := Block48640.hc1597073, hpExp := Block48640.hpExp597073, ht := by decide },
  { original := ⟨48850, by norm_num⟩, p := 597127, hp := Block48640.hp597127, r := 349820, t := 207668, hrt := by decide, hc1 := Block48640.hc1597127, hpExp := Block48640.hpExp597127, ht := by decide },
  { original := ⟨48851, by norm_num⟩, p := 597131, hp := Block48640.hp597131, r := 84743, t := 392393, hrt := by decide, hc1 := Block48640.hc1597131, hpExp := Block48640.hpExp597131, ht := by decide },
  { original := ⟨48852, by norm_num⟩, p := 597209, hp := Block48640.hp597209, r := 416301, t := 81142, hrt := by decide, hc1 := Block48640.hc1597209, hpExp := Block48640.hpExp597209, ht := by decide },
  { original := ⟨48853, by norm_num⟩, p := 597263, hp := Block48640.hp597263, r := 333827, t := 234967, hrt := by decide, hc1 := Block48640.hc1597263, hpExp := Block48640.hpExp597263, ht := by decide },
  { original := ⟨48854, by norm_num⟩, p := 597271, hp := Block48640.hp597271, r := 287945, t := 27444, hrt := by decide, hc1 := Block48640.hc1597271, hpExp := Block48640.hpExp597271, ht := by decide },
  { original := ⟨48855, by norm_num⟩, p := 597307, hp := Block48640.hp597307, r := 408312, t := 83496, hrt := by decide, hc1 := Block48640.hc1597307, hpExp := Block48640.hpExp597307, ht := by decide },
  { original := ⟨48856, by norm_num⟩, p := 597353, hp := Block48640.hp597353, r := 406684, t := 122670, hrt := by decide, hc1 := Block48640.hc1597353, hpExp := Block48640.hpExp597353, ht := by decide },
  { original := ⟨48857, by norm_num⟩, p := 597361, hp := Block48640.hp597361, r := 255487, t := 379729, hrt := by decide, hc1 := Block48640.hc1597361, hpExp := Block48640.hpExp597361, ht := by decide },
  { original := ⟨48858, by norm_num⟩, p := 597383, hp := Block48640.hp597383, r := 128535, t := 425320, hrt := by decide, hc1 := Block48640.hc1597383, hpExp := Block48640.hpExp597383, ht := by decide },
  { original := ⟨48859, by norm_num⟩, p := 597383, hp := Block48640.hp597383, r := 394249, t := 164626, hrt := by decide, hc1 := Block48640.hc1597383, hpExp := Block48640.hpExp597383, ht := by decide },
  { original := ⟨48860, by norm_num⟩, p := 597383, hp := Block48640.hp597383, r := 408514, t := 7437, hrt := by decide, hc1 := Block48640.hc1597383, hpExp := Block48640.hpExp597383, ht := by decide },
  { original := ⟨48861, by norm_num⟩, p := 597391, hp := Block48640.hp597391, r := 481749, t := 142339, hrt := by decide, hc1 := Block48640.hc1597391, hpExp := Block48640.hpExp597391, ht := by decide },
  { original := ⟨48862, by norm_num⟩, p := 597403, hp := Block48640.hp597403, r := 163971, t := 207152, hrt := by decide, hc1 := Block48640.hc1597403, hpExp := Block48640.hpExp597403, ht := by decide },
  { original := ⟨48863, by norm_num⟩, p := 597407, hp := Block48640.hp597407, r := 153843, t := 467333, hrt := by decide, hc1 := Block48640.hc1597407, hpExp := Block48640.hpExp597407, ht := by decide },
  { original := ⟨48864, by norm_num⟩, p := 597407, hp := Block48640.hp597407, r := 406941, t := 59538, hrt := by decide, hc1 := Block48640.hc1597407, hpExp := Block48640.hpExp597407, ht := by decide },
  { original := ⟨48865, by norm_num⟩, p := 597407, hp := Block48640.hp597407, r := 531870, t := 70536, hrt := by decide, hc1 := Block48640.hc1597407, hpExp := Block48640.hpExp597407, ht := by decide },
  { original := ⟨48866, by norm_num⟩, p := 597409, hp := Block48640.hp597409, r := 361274, t := 524744, hrt := by decide, hc1 := Block48640.hc1597409, hpExp := Block48640.hpExp597409, ht := by decide },
  { original := ⟨48867, by norm_num⟩, p := 597433, hp := Block48640.hp597433, r := 364110, t := 194049, hrt := by decide, hc1 := Block48640.hc1597433, hpExp := Block48640.hpExp597433, ht := by decide },
  { original := ⟨48868, by norm_num⟩, p := 597451, hp := Block48640.hp597451, r := 550442, t := 482340, hrt := by decide, hc1 := Block48640.hc1597451, hpExp := Block48640.hpExp597451, ht := by decide },
  { original := ⟨48869, by norm_num⟩, p := 597497, hp := Block48640.hp597497, r := 188489, t := 239586, hrt := by decide, hc1 := Block48640.hc1597497, hpExp := Block48640.hpExp597497, ht := by decide },
  { original := ⟨48870, by norm_num⟩, p := 597497, hp := Block48640.hp597497, r := 234321, t := 477632, hrt := by decide, hc1 := Block48640.hc1597497, hpExp := Block48640.hpExp597497, ht := by decide },
  { original := ⟨48871, by norm_num⟩, p := 597497, hp := Block48640.hp597497, r := 364352, t := 477776, hrt := by decide, hc1 := Block48640.hc1597497, hpExp := Block48640.hpExp597497, ht := by decide },
  { original := ⟨48872, by norm_num⟩, p := 597521, hp := Block48640.hp597521, r := 341514, t := 146376, hrt := by decide, hc1 := Block48640.hc1597521, hpExp := Block48640.hpExp597521, ht := by decide },
  { original := ⟨48873, by norm_num⟩, p := 597523, hp := Block48640.hp597523, r := 576880, t := 180280, hrt := by decide, hc1 := Block48640.hc1597523, hpExp := Block48640.hpExp597523, ht := by decide },
  { original := ⟨48874, by norm_num⟩, p := 597559, hp := Block48640.hp597559, r := 165572, t := 308239, hrt := by decide, hc1 := Block48640.hc1597559, hpExp := Block48640.hpExp597559, ht := by decide },
  { original := ⟨48875, by norm_num⟩, p := 597559, hp := Block48640.hp597559, r := 191315, t := 83949, hrt := by decide, hc1 := Block48640.hc1597559, hpExp := Block48640.hpExp597559, ht := by decide },
  { original := ⟨48876, by norm_num⟩, p := 597559, hp := Block48640.hp597559, r := 572787, t := 205371, hrt := by decide, hc1 := Block48640.hc1597559, hpExp := Block48640.hpExp597559, ht := by decide },
  { original := ⟨48877, by norm_num⟩, p := 597581, hp := Block48640.hp597581, r := 385082, t := 117590, hrt := by decide, hc1 := Block48640.hc1597581, hpExp := Block48640.hpExp597581, ht := by decide },
  { original := ⟨48878, by norm_num⟩, p := 597589, hp := Block48640.hp597589, r := 320344, t := 68184, hrt := by decide, hc1 := Block48640.hc1597589, hpExp := Block48640.hpExp597589, ht := by decide },
  { original := ⟨48879, by norm_num⟩, p := 597593, hp := Block48640.hp597593, r := 197854, t := 219071, hrt := by decide, hc1 := Block48640.hc1597593, hpExp := Block48640.hpExp597593, ht := by decide },
  { original := ⟨48880, by norm_num⟩, p := 597613, hp := Block48640.hp597613, r := 502281, t := 9960, hrt := by decide, hc1 := Block48640.hc1597613, hpExp := Block48640.hpExp597613, ht := by decide },
  { original := ⟨48881, by norm_num⟩, p := 597643, hp := Block48640.hp597643, r := 64952, t := 148900, hrt := by decide, hc1 := Block48640.hc1597643, hpExp := Block48640.hpExp597643, ht := by decide },
  { original := ⟨48882, by norm_num⟩, p := 597659, hp := Block48640.hp597659, r := 81493, t := 107398, hrt := by decide, hc1 := Block48640.hc1597659, hpExp := Block48640.hpExp597659, ht := by decide },
  { original := ⟨48883, by norm_num⟩, p := 597673, hp := Block48640.hp597673, r := 132355, t := 563506, hrt := by decide, hc1 := Block48640.hc1597673, hpExp := Block48640.hpExp597673, ht := by decide },
  { original := ⟨48884, by norm_num⟩, p := 597673, hp := Block48640.hp597673, r := 284084, t := 540218, hrt := by decide, hc1 := Block48640.hc1597673, hpExp := Block48640.hpExp597673, ht := by decide },
  { original := ⟨48885, by norm_num⟩, p := 597673, hp := Block48640.hp597673, r := 373175, t := 91622, hrt := by decide, hc1 := Block48640.hc1597673, hpExp := Block48640.hpExp597673, ht := by decide },
  { original := ⟨48886, by norm_num⟩, p := 597677, hp := Block48640.hp597677, r := 36695, t := 2041, hrt := by decide, hc1 := Block48640.hc1597677, hpExp := Block48640.hpExp597677, ht := by decide },
  { original := ⟨48887, by norm_num⟩, p := 597677, hp := Block48640.hp597677, r := 53992, t := 166509, hrt := by decide, hc1 := Block48640.hc1597677, hpExp := Block48640.hpExp597677, ht := by decide },
  { original := ⟨48888, by norm_num⟩, p := 597677, hp := Block48640.hp597677, r := 521391, t := 429127, hrt := by decide, hc1 := Block48640.hc1597677, hpExp := Block48640.hpExp597677, ht := by decide },
  { original := ⟨48889, by norm_num⟩, p := 597679, hp := Block48640.hp597679, r := 149828, t := 363861, hrt := by decide, hc1 := Block48640.hc1597679, hpExp := Block48640.hpExp597679, ht := by decide },
  { original := ⟨48890, by norm_num⟩, p := 597697, hp := Block48640.hp597697, r := 462539, t := 158935, hrt := by decide, hc1 := Block48640.hc1597697, hpExp := Block48640.hpExp597697, ht := by decide },
  { original := ⟨48891, by norm_num⟩, p := 597757, hp := Block48640.hp597757, r := 130919, t := 194646, hrt := by decide, hc1 := Block48640.hc1597757, hpExp := Block48640.hpExp597757, ht := by decide },
  { original := ⟨48892, by norm_num⟩, p := 597767, hp := Block48640.hp597767, r := 568168, t := 577705, hrt := by decide, hc1 := Block48640.hc1597767, hpExp := Block48640.hpExp597767, ht := by decide },
  { original := ⟨48893, by norm_num⟩, p := 597769, hp := Block48640.hp597769, r := 41212, t := 568440, hrt := by decide, hc1 := Block48640.hc1597769, hpExp := Block48640.hpExp597769, ht := by decide },
  { original := ⟨48894, by norm_num⟩, p := 597769, hp := Block48640.hp597769, r := 456509, t := 574896, hrt := by decide, hc1 := Block48640.hc1597769, hpExp := Block48640.hpExp597769, ht := by decide },
  { original := ⟨48895, by norm_num⟩, p := 597769, hp := Block48640.hp597769, r := 483451, t := 52202, hrt := by decide, hc1 := Block48640.hc1597769, hpExp := Block48640.hpExp597769, ht := by decide },
  { original := ⟨48896, by norm_num⟩, p := 597803, hp := Block48640.hp597803, r := 67794, t := 293011, hrt := by decide, hc1 := Block48640.hc1597803, hpExp := Block48640.hpExp597803, ht := by decide },
  { original := ⟨48897, by norm_num⟩, p := 597833, hp := Block48640.hp597833, r := 64080, t := 255943, hrt := by decide, hc1 := Block48640.hc1597833, hpExp := Block48640.hpExp597833, ht := by decide },
  { original := ⟨48898, by norm_num⟩, p := 597859, hp := Block48640.hp597859, r := 272974, t := 8716, hrt := by decide, hc1 := Block48640.hc1597859, hpExp := Block48640.hpExp597859, ht := by decide },
  { original := ⟨48899, by norm_num⟩, p := 597889, hp := Block48640.hp597889, r := 404483, t := 150676, hrt := by decide, hc1 := Block48640.hc1597889, hpExp := Block48640.hpExp597889, ht := by decide },
  { original := ⟨48900, by norm_num⟩, p := 597929, hp := Block48640.hp597929, r := 78898, t := 593478, hrt := by decide, hc1 := Block48640.hc1597929, hpExp := Block48640.hpExp597929, ht := by decide },
  { original := ⟨48901, by norm_num⟩, p := 598049, hp := Block48640.hp598049, r := 412792, t := 574986, hrt := by decide, hc1 := Block48640.hc1598049, hpExp := Block48640.hpExp598049, ht := by decide },
  { original := ⟨48902, by norm_num⟩, p := 598051, hp := Block48640.hp598051, r := 455472, t := 401193, hrt := by decide, hc1 := Block48640.hc1598051, hpExp := Block48640.hpExp598051, ht := by decide },
  { original := ⟨48903, by norm_num⟩, p := 598057, hp := Block48640.hp598057, r := 416319, t := 565171, hrt := by decide, hc1 := Block48640.hc1598057, hpExp := Block48640.hpExp598057, ht := by decide },
  { original := ⟨48904, by norm_num⟩, p := 598079, hp := Block48640.hp598079, r := 274083, t := 410314, hrt := by decide, hc1 := Block48640.hc1598079, hpExp := Block48640.hpExp598079, ht := by decide },
  { original := ⟨48905, by norm_num⟩, p := 598079, hp := Block48640.hp598079, r := 476353, t := 370413, hrt := by decide, hc1 := Block48640.hc1598079, hpExp := Block48640.hpExp598079, ht := by decide },
  { original := ⟨48906, by norm_num⟩, p := 598079, hp := Block48640.hp598079, r := 547745, t := 415431, hrt := by decide, hc1 := Block48640.hc1598079, hpExp := Block48640.hpExp598079, ht := by decide },
  { original := ⟨48907, by norm_num⟩, p := 598099, hp := Block48640.hp598099, r := 407626, t := 493528, hrt := by decide, hc1 := Block48640.hc1598099, hpExp := Block48640.hpExp598099, ht := by decide },
  { original := ⟨48908, by norm_num⟩, p := 598123, hp := Block48640.hp598123, r := 319646, t := 383931, hrt := by decide, hc1 := Block48640.hc1598123, hpExp := Block48640.hpExp598123, ht := by decide },
  { original := ⟨48909, by norm_num⟩, p := 598159, hp := Block48640.hp598159, r := 152271, t := 62874, hrt := by decide, hc1 := Block48640.hc1598159, hpExp := Block48640.hpExp598159, ht := by decide },
  { original := ⟨48910, by norm_num⟩, p := 598189, hp := Block48640.hp598189, r := 42323, t := 137674, hrt := by decide, hc1 := Block48640.hc1598189, hpExp := Block48640.hpExp598189, ht := by decide },
  { original := ⟨48911, by norm_num⟩, p := 598229, hp := Block48640.hp598229, r := 113623, t := 555332, hrt := by decide, hc1 := Block48640.hc1598229, hpExp := Block48640.hpExp598229, ht := by decide },
  { original := ⟨48912, by norm_num⟩, p := 598229, hp := Block48640.hp598229, r := 203688, t := 540288, hrt := by decide, hc1 := Block48640.hc1598229, hpExp := Block48640.hpExp598229, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime48640 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert48640 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert48640_original : CertSeq 48640 cert48640 := by intro i; fin_cases i <;> rfl

theorem cert48640_rawRoot (i : Fin 256) : rawEval (cert48640 i).p (cert48640 i).r = 0 := by
  exact cert_rawRoot (cert48640 i)

@[simp] theorem prime48640_absNorm (i : Fin 256) :
    (prime48640 i).asIdeal.absNorm = (cert48640 i).p := by
  simp [prime48640]

@[simp] theorem prime48640_inertiaDeg (i : Fin 256) :
    (prime48640 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime48640]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert48640_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert48640_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48640_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48640_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
