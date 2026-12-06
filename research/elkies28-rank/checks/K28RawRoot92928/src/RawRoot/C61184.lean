import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block61184
theorem hp766477 : Nat.Prime 766477 := by norm_num
theorem hc1766477 : (K28Cubic.c1 : ZMod 766477) ≠ 0 := by decide
theorem hpExp766477 : ¬ 766477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766553 : Nat.Prime 766553 := by norm_num
theorem hc1766553 : (K28Cubic.c1 : ZMod 766553) ≠ 0 := by decide
theorem hpExp766553 : ¬ 766553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766559 : Nat.Prime 766559 := by norm_num
theorem hc1766559 : (K28Cubic.c1 : ZMod 766559) ≠ 0 := by decide
theorem hpExp766559 : ¬ 766559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766609 : Nat.Prime 766609 := by norm_num
theorem hc1766609 : (K28Cubic.c1 : ZMod 766609) ≠ 0 := by decide
theorem hpExp766609 : ¬ 766609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766637 : Nat.Prime 766637 := by norm_num
theorem hc1766637 : (K28Cubic.c1 : ZMod 766637) ≠ 0 := by decide
theorem hpExp766637 : ¬ 766637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766651 : Nat.Prime 766651 := by norm_num
theorem hc1766651 : (K28Cubic.c1 : ZMod 766651) ≠ 0 := by decide
theorem hpExp766651 : ¬ 766651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766679 : Nat.Prime 766679 := by norm_num
theorem hc1766679 : (K28Cubic.c1 : ZMod 766679) ≠ 0 := by decide
theorem hpExp766679 : ¬ 766679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766721 : Nat.Prime 766721 := by norm_num
theorem hc1766721 : (K28Cubic.c1 : ZMod 766721) ≠ 0 := by decide
theorem hpExp766721 : ¬ 766721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766757 : Nat.Prime 766757 := by norm_num
theorem hc1766757 : (K28Cubic.c1 : ZMod 766757) ≠ 0 := by decide
theorem hpExp766757 : ¬ 766757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766769 : Nat.Prime 766769 := by norm_num
theorem hc1766769 : (K28Cubic.c1 : ZMod 766769) ≠ 0 := by decide
theorem hpExp766769 : ¬ 766769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766807 : Nat.Prime 766807 := by norm_num
theorem hc1766807 : (K28Cubic.c1 : ZMod 766807) ≠ 0 := by decide
theorem hpExp766807 : ¬ 766807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766813 : Nat.Prime 766813 := by norm_num
theorem hc1766813 : (K28Cubic.c1 : ZMod 766813) ≠ 0 := by decide
theorem hpExp766813 : ¬ 766813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766861 : Nat.Prime 766861 := by norm_num
theorem hc1766861 : (K28Cubic.c1 : ZMod 766861) ≠ 0 := by decide
theorem hpExp766861 : ¬ 766861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766867 : Nat.Prime 766867 := by norm_num
theorem hc1766867 : (K28Cubic.c1 : ZMod 766867) ≠ 0 := by decide
theorem hpExp766867 : ¬ 766867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766873 : Nat.Prime 766873 := by norm_num
theorem hc1766873 : (K28Cubic.c1 : ZMod 766873) ≠ 0 := by decide
theorem hpExp766873 : ¬ 766873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766901 : Nat.Prime 766901 := by norm_num
theorem hc1766901 : (K28Cubic.c1 : ZMod 766901) ≠ 0 := by decide
theorem hpExp766901 : ¬ 766901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766907 : Nat.Prime 766907 := by norm_num
theorem hc1766907 : (K28Cubic.c1 : ZMod 766907) ≠ 0 := by decide
theorem hpExp766907 : ¬ 766907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766937 : Nat.Prime 766937 := by norm_num
theorem hc1766937 : (K28Cubic.c1 : ZMod 766937) ≠ 0 := by decide
theorem hpExp766937 : ¬ 766937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp766943 : Nat.Prime 766943 := by norm_num
theorem hc1766943 : (K28Cubic.c1 : ZMod 766943) ≠ 0 := by decide
theorem hpExp766943 : ¬ 766943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 766943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767017 : Nat.Prime 767017 := by norm_num
theorem hc1767017 : (K28Cubic.c1 : ZMod 767017) ≠ 0 := by decide
theorem hpExp767017 : ¬ 767017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767051 : Nat.Prime 767051 := by norm_num
theorem hc1767051 : (K28Cubic.c1 : ZMod 767051) ≠ 0 := by decide
theorem hpExp767051 : ¬ 767051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767071 : Nat.Prime 767071 := by norm_num
theorem hc1767071 : (K28Cubic.c1 : ZMod 767071) ≠ 0 := by decide
theorem hpExp767071 : ¬ 767071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767089 : Nat.Prime 767089 := by norm_num
theorem hc1767089 : (K28Cubic.c1 : ZMod 767089) ≠ 0 := by decide
theorem hpExp767089 : ¬ 767089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767093 : Nat.Prime 767093 := by norm_num
theorem hc1767093 : (K28Cubic.c1 : ZMod 767093) ≠ 0 := by decide
theorem hpExp767093 : ¬ 767093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767101 : Nat.Prime 767101 := by norm_num
theorem hc1767101 : (K28Cubic.c1 : ZMod 767101) ≠ 0 := by decide
theorem hpExp767101 : ¬ 767101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767111 : Nat.Prime 767111 := by norm_num
theorem hc1767111 : (K28Cubic.c1 : ZMod 767111) ≠ 0 := by decide
theorem hpExp767111 : ¬ 767111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767131 : Nat.Prime 767131 := by norm_num
theorem hc1767131 : (K28Cubic.c1 : ZMod 767131) ≠ 0 := by decide
theorem hpExp767131 : ¬ 767131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767147 : Nat.Prime 767147 := by norm_num
theorem hc1767147 : (K28Cubic.c1 : ZMod 767147) ≠ 0 := by decide
theorem hpExp767147 : ¬ 767147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767161 : Nat.Prime 767161 := by norm_num
theorem hc1767161 : (K28Cubic.c1 : ZMod 767161) ≠ 0 := by decide
theorem hpExp767161 : ¬ 767161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767167 : Nat.Prime 767167 := by norm_num
theorem hc1767167 : (K28Cubic.c1 : ZMod 767167) ≠ 0 := by decide
theorem hpExp767167 : ¬ 767167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767243 : Nat.Prime 767243 := by norm_num
theorem hc1767243 : (K28Cubic.c1 : ZMod 767243) ≠ 0 := by decide
theorem hpExp767243 : ¬ 767243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767279 : Nat.Prime 767279 := by norm_num
theorem hc1767279 : (K28Cubic.c1 : ZMod 767279) ≠ 0 := by decide
theorem hpExp767279 : ¬ 767279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767287 : Nat.Prime 767287 := by norm_num
theorem hc1767287 : (K28Cubic.c1 : ZMod 767287) ≠ 0 := by decide
theorem hpExp767287 : ¬ 767287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767293 : Nat.Prime 767293 := by norm_num
theorem hc1767293 : (K28Cubic.c1 : ZMod 767293) ≠ 0 := by decide
theorem hpExp767293 : ¬ 767293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767317 : Nat.Prime 767317 := by norm_num
theorem hc1767317 : (K28Cubic.c1 : ZMod 767317) ≠ 0 := by decide
theorem hpExp767317 : ¬ 767317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767321 : Nat.Prime 767321 := by norm_num
theorem hc1767321 : (K28Cubic.c1 : ZMod 767321) ≠ 0 := by decide
theorem hpExp767321 : ¬ 767321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767339 : Nat.Prime 767339 := by norm_num
theorem hc1767339 : (K28Cubic.c1 : ZMod 767339) ≠ 0 := by decide
theorem hpExp767339 : ¬ 767339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767357 : Nat.Prime 767357 := by norm_num
theorem hc1767357 : (K28Cubic.c1 : ZMod 767357) ≠ 0 := by decide
theorem hpExp767357 : ¬ 767357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767359 : Nat.Prime 767359 := by norm_num
theorem hc1767359 : (K28Cubic.c1 : ZMod 767359) ≠ 0 := by decide
theorem hpExp767359 : ¬ 767359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767381 : Nat.Prime 767381 := by norm_num
theorem hc1767381 : (K28Cubic.c1 : ZMod 767381) ≠ 0 := by decide
theorem hpExp767381 : ¬ 767381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767399 : Nat.Prime 767399 := by norm_num
theorem hc1767399 : (K28Cubic.c1 : ZMod 767399) ≠ 0 := by decide
theorem hpExp767399 : ¬ 767399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767423 : Nat.Prime 767423 := by norm_num
theorem hc1767423 : (K28Cubic.c1 : ZMod 767423) ≠ 0 := by decide
theorem hpExp767423 : ¬ 767423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767471 : Nat.Prime 767471 := by norm_num
theorem hc1767471 : (K28Cubic.c1 : ZMod 767471) ≠ 0 := by decide
theorem hpExp767471 : ¬ 767471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767489 : Nat.Prime 767489 := by norm_num
theorem hc1767489 : (K28Cubic.c1 : ZMod 767489) ≠ 0 := by decide
theorem hpExp767489 : ¬ 767489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767509 : Nat.Prime 767509 := by norm_num
theorem hc1767509 : (K28Cubic.c1 : ZMod 767509) ≠ 0 := by decide
theorem hpExp767509 : ¬ 767509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767513 : Nat.Prime 767513 := by norm_num
theorem hc1767513 : (K28Cubic.c1 : ZMod 767513) ≠ 0 := by decide
theorem hpExp767513 : ¬ 767513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767521 : Nat.Prime 767521 := by norm_num
theorem hc1767521 : (K28Cubic.c1 : ZMod 767521) ≠ 0 := by decide
theorem hpExp767521 : ¬ 767521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767527 : Nat.Prime 767527 := by norm_num
theorem hc1767527 : (K28Cubic.c1 : ZMod 767527) ≠ 0 := by decide
theorem hpExp767527 : ¬ 767527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767549 : Nat.Prime 767549 := by norm_num
theorem hc1767549 : (K28Cubic.c1 : ZMod 767549) ≠ 0 := by decide
theorem hpExp767549 : ¬ 767549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767551 : Nat.Prime 767551 := by norm_num
theorem hc1767551 : (K28Cubic.c1 : ZMod 767551) ≠ 0 := by decide
theorem hpExp767551 : ¬ 767551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767587 : Nat.Prime 767587 := by norm_num
theorem hc1767587 : (K28Cubic.c1 : ZMod 767587) ≠ 0 := by decide
theorem hpExp767587 : ¬ 767587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767597 : Nat.Prime 767597 := by norm_num
theorem hc1767597 : (K28Cubic.c1 : ZMod 767597) ≠ 0 := by decide
theorem hpExp767597 : ¬ 767597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767603 : Nat.Prime 767603 := by norm_num
theorem hc1767603 : (K28Cubic.c1 : ZMod 767603) ≠ 0 := by decide
theorem hpExp767603 : ¬ 767603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767623 : Nat.Prime 767623 := by norm_num
theorem hc1767623 : (K28Cubic.c1 : ZMod 767623) ≠ 0 := by decide
theorem hpExp767623 : ¬ 767623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767633 : Nat.Prime 767633 := by norm_num
theorem hc1767633 : (K28Cubic.c1 : ZMod 767633) ≠ 0 := by decide
theorem hpExp767633 : ¬ 767633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767677 : Nat.Prime 767677 := by norm_num
theorem hc1767677 : (K28Cubic.c1 : ZMod 767677) ≠ 0 := by decide
theorem hpExp767677 : ¬ 767677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767681 : Nat.Prime 767681 := by norm_num
theorem hc1767681 : (K28Cubic.c1 : ZMod 767681) ≠ 0 := by decide
theorem hpExp767681 : ¬ 767681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767707 : Nat.Prime 767707 := by norm_num
theorem hc1767707 : (K28Cubic.c1 : ZMod 767707) ≠ 0 := by decide
theorem hpExp767707 : ¬ 767707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767747 : Nat.Prime 767747 := by norm_num
theorem hc1767747 : (K28Cubic.c1 : ZMod 767747) ≠ 0 := by decide
theorem hpExp767747 : ¬ 767747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767761 : Nat.Prime 767761 := by norm_num
theorem hc1767761 : (K28Cubic.c1 : ZMod 767761) ≠ 0 := by decide
theorem hpExp767761 : ¬ 767761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767773 : Nat.Prime 767773 := by norm_num
theorem hc1767773 : (K28Cubic.c1 : ZMod 767773) ≠ 0 := by decide
theorem hpExp767773 : ¬ 767773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767831 : Nat.Prime 767831 := by norm_num
theorem hc1767831 : (K28Cubic.c1 : ZMod 767831) ≠ 0 := by decide
theorem hpExp767831 : ¬ 767831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767843 : Nat.Prime 767843 := by norm_num
theorem hc1767843 : (K28Cubic.c1 : ZMod 767843) ≠ 0 := by decide
theorem hpExp767843 : ¬ 767843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767857 : Nat.Prime 767857 := by norm_num
theorem hc1767857 : (K28Cubic.c1 : ZMod 767857) ≠ 0 := by decide
theorem hpExp767857 : ¬ 767857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767863 : Nat.Prime 767863 := by norm_num
theorem hc1767863 : (K28Cubic.c1 : ZMod 767863) ≠ 0 := by decide
theorem hpExp767863 : ¬ 767863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767881 : Nat.Prime 767881 := by norm_num
theorem hc1767881 : (K28Cubic.c1 : ZMod 767881) ≠ 0 := by decide
theorem hpExp767881 : ¬ 767881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp767909 : Nat.Prime 767909 := by norm_num
theorem hc1767909 : (K28Cubic.c1 : ZMod 767909) ≠ 0 := by decide
theorem hpExp767909 : ¬ 767909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 767909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768013 : Nat.Prime 768013 := by norm_num
theorem hc1768013 : (K28Cubic.c1 : ZMod 768013) ≠ 0 := by decide
theorem hpExp768013 : ¬ 768013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768041 : Nat.Prime 768041 := by norm_num
theorem hc1768041 : (K28Cubic.c1 : ZMod 768041) ≠ 0 := by decide
theorem hpExp768041 : ¬ 768041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768049 : Nat.Prime 768049 := by norm_num
theorem hc1768049 : (K28Cubic.c1 : ZMod 768049) ≠ 0 := by decide
theorem hpExp768049 : ¬ 768049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768059 : Nat.Prime 768059 := by norm_num
theorem hc1768059 : (K28Cubic.c1 : ZMod 768059) ≠ 0 := by decide
theorem hpExp768059 : ¬ 768059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768101 : Nat.Prime 768101 := by norm_num
theorem hc1768101 : (K28Cubic.c1 : ZMod 768101) ≠ 0 := by decide
theorem hpExp768101 : ¬ 768101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768127 : Nat.Prime 768127 := by norm_num
theorem hc1768127 : (K28Cubic.c1 : ZMod 768127) ≠ 0 := by decide
theorem hpExp768127 : ¬ 768127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768167 : Nat.Prime 768167 := by norm_num
theorem hc1768167 : (K28Cubic.c1 : ZMod 768167) ≠ 0 := by decide
theorem hpExp768167 : ¬ 768167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768169 : Nat.Prime 768169 := by norm_num
theorem hc1768169 : (K28Cubic.c1 : ZMod 768169) ≠ 0 := by decide
theorem hpExp768169 : ¬ 768169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768191 : Nat.Prime 768191 := by norm_num
theorem hc1768191 : (K28Cubic.c1 : ZMod 768191) ≠ 0 := by decide
theorem hpExp768191 : ¬ 768191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768193 : Nat.Prime 768193 := by norm_num
theorem hc1768193 : (K28Cubic.c1 : ZMod 768193) ≠ 0 := by decide
theorem hpExp768193 : ¬ 768193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768197 : Nat.Prime 768197 := by norm_num
theorem hc1768197 : (K28Cubic.c1 : ZMod 768197) ≠ 0 := by decide
theorem hpExp768197 : ¬ 768197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768199 : Nat.Prime 768199 := by norm_num
theorem hc1768199 : (K28Cubic.c1 : ZMod 768199) ≠ 0 := by decide
theorem hpExp768199 : ¬ 768199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768203 : Nat.Prime 768203 := by norm_num
theorem hc1768203 : (K28Cubic.c1 : ZMod 768203) ≠ 0 := by decide
theorem hpExp768203 : ¬ 768203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768221 : Nat.Prime 768221 := by norm_num
theorem hc1768221 : (K28Cubic.c1 : ZMod 768221) ≠ 0 := by decide
theorem hpExp768221 : ¬ 768221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768241 : Nat.Prime 768241 := by norm_num
theorem hc1768241 : (K28Cubic.c1 : ZMod 768241) ≠ 0 := by decide
theorem hpExp768241 : ¬ 768241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768259 : Nat.Prime 768259 := by norm_num
theorem hc1768259 : (K28Cubic.c1 : ZMod 768259) ≠ 0 := by decide
theorem hpExp768259 : ¬ 768259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768301 : Nat.Prime 768301 := by norm_num
theorem hc1768301 : (K28Cubic.c1 : ZMod 768301) ≠ 0 := by decide
theorem hpExp768301 : ¬ 768301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768329 : Nat.Prime 768329 := by norm_num
theorem hc1768329 : (K28Cubic.c1 : ZMod 768329) ≠ 0 := by decide
theorem hpExp768329 : ¬ 768329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768343 : Nat.Prime 768343 := by norm_num
theorem hc1768343 : (K28Cubic.c1 : ZMod 768343) ≠ 0 := by decide
theorem hpExp768343 : ¬ 768343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768347 : Nat.Prime 768347 := by norm_num
theorem hc1768347 : (K28Cubic.c1 : ZMod 768347) ≠ 0 := by decide
theorem hpExp768347 : ¬ 768347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768359 : Nat.Prime 768359 := by norm_num
theorem hc1768359 : (K28Cubic.c1 : ZMod 768359) ≠ 0 := by decide
theorem hpExp768359 : ¬ 768359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768373 : Nat.Prime 768373 := by norm_num
theorem hc1768373 : (K28Cubic.c1 : ZMod 768373) ≠ 0 := by decide
theorem hpExp768373 : ¬ 768373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768389 : Nat.Prime 768389 := by norm_num
theorem hc1768389 : (K28Cubic.c1 : ZMod 768389) ≠ 0 := by decide
theorem hpExp768389 : ¬ 768389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768401 : Nat.Prime 768401 := by norm_num
theorem hc1768401 : (K28Cubic.c1 : ZMod 768401) ≠ 0 := by decide
theorem hpExp768401 : ¬ 768401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768419 : Nat.Prime 768419 := by norm_num
theorem hc1768419 : (K28Cubic.c1 : ZMod 768419) ≠ 0 := by decide
theorem hpExp768419 : ¬ 768419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768431 : Nat.Prime 768431 := by norm_num
theorem hc1768431 : (K28Cubic.c1 : ZMod 768431) ≠ 0 := by decide
theorem hpExp768431 : ¬ 768431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768457 : Nat.Prime 768457 := by norm_num
theorem hc1768457 : (K28Cubic.c1 : ZMod 768457) ≠ 0 := by decide
theorem hpExp768457 : ¬ 768457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768461 : Nat.Prime 768461 := by norm_num
theorem hc1768461 : (K28Cubic.c1 : ZMod 768461) ≠ 0 := by decide
theorem hpExp768461 : ¬ 768461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768479 : Nat.Prime 768479 := by norm_num
theorem hc1768479 : (K28Cubic.c1 : ZMod 768479) ≠ 0 := by decide
theorem hpExp768479 : ¬ 768479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768503 : Nat.Prime 768503 := by norm_num
theorem hc1768503 : (K28Cubic.c1 : ZMod 768503) ≠ 0 := by decide
theorem hpExp768503 : ¬ 768503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768541 : Nat.Prime 768541 := by norm_num
theorem hc1768541 : (K28Cubic.c1 : ZMod 768541) ≠ 0 := by decide
theorem hpExp768541 : ¬ 768541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768589 : Nat.Prime 768589 := by norm_num
theorem hc1768589 : (K28Cubic.c1 : ZMod 768589) ≠ 0 := by decide
theorem hpExp768589 : ¬ 768589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768613 : Nat.Prime 768613 := by norm_num
theorem hc1768613 : (K28Cubic.c1 : ZMod 768613) ≠ 0 := by decide
theorem hpExp768613 : ¬ 768613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768623 : Nat.Prime 768623 := by norm_num
theorem hc1768623 : (K28Cubic.c1 : ZMod 768623) ≠ 0 := by decide
theorem hpExp768623 : ¬ 768623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768641 : Nat.Prime 768641 := by norm_num
theorem hc1768641 : (K28Cubic.c1 : ZMod 768641) ≠ 0 := by decide
theorem hpExp768641 : ¬ 768641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768751 : Nat.Prime 768751 := by norm_num
theorem hc1768751 : (K28Cubic.c1 : ZMod 768751) ≠ 0 := by decide
theorem hpExp768751 : ¬ 768751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768773 : Nat.Prime 768773 := by norm_num
theorem hc1768773 : (K28Cubic.c1 : ZMod 768773) ≠ 0 := by decide
theorem hpExp768773 : ¬ 768773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768787 : Nat.Prime 768787 := by norm_num
theorem hc1768787 : (K28Cubic.c1 : ZMod 768787) ≠ 0 := by decide
theorem hpExp768787 : ¬ 768787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768793 : Nat.Prime 768793 := by norm_num
theorem hc1768793 : (K28Cubic.c1 : ZMod 768793) ≠ 0 := by decide
theorem hpExp768793 : ¬ 768793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768811 : Nat.Prime 768811 := by norm_num
theorem hc1768811 : (K28Cubic.c1 : ZMod 768811) ≠ 0 := by decide
theorem hpExp768811 : ¬ 768811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768841 : Nat.Prime 768841 := by norm_num
theorem hc1768841 : (K28Cubic.c1 : ZMod 768841) ≠ 0 := by decide
theorem hpExp768841 : ¬ 768841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768851 : Nat.Prime 768851 := by norm_num
theorem hc1768851 : (K28Cubic.c1 : ZMod 768851) ≠ 0 := by decide
theorem hpExp768851 : ¬ 768851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768853 : Nat.Prime 768853 := by norm_num
theorem hc1768853 : (K28Cubic.c1 : ZMod 768853) ≠ 0 := by decide
theorem hpExp768853 : ¬ 768853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768857 : Nat.Prime 768857 := by norm_num
theorem hc1768857 : (K28Cubic.c1 : ZMod 768857) ≠ 0 := by decide
theorem hpExp768857 : ¬ 768857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768923 : Nat.Prime 768923 := by norm_num
theorem hc1768923 : (K28Cubic.c1 : ZMod 768923) ≠ 0 := by decide
theorem hpExp768923 : ¬ 768923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768931 : Nat.Prime 768931 := by norm_num
theorem hc1768931 : (K28Cubic.c1 : ZMod 768931) ≠ 0 := by decide
theorem hpExp768931 : ¬ 768931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768941 : Nat.Prime 768941 := by norm_num
theorem hc1768941 : (K28Cubic.c1 : ZMod 768941) ≠ 0 := by decide
theorem hpExp768941 : ¬ 768941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768979 : Nat.Prime 768979 := by norm_num
theorem hc1768979 : (K28Cubic.c1 : ZMod 768979) ≠ 0 := by decide
theorem hpExp768979 : ¬ 768979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp768983 : Nat.Prime 768983 := by norm_num
theorem hc1768983 : (K28Cubic.c1 : ZMod 768983) ≠ 0 := by decide
theorem hpExp768983 : ¬ 768983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 768983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769003 : Nat.Prime 769003 := by norm_num
theorem hc1769003 : (K28Cubic.c1 : ZMod 769003) ≠ 0 := by decide
theorem hpExp769003 : ¬ 769003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769007 : Nat.Prime 769007 := by norm_num
theorem hc1769007 : (K28Cubic.c1 : ZMod 769007) ≠ 0 := by decide
theorem hpExp769007 : ¬ 769007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769033 : Nat.Prime 769033 := by norm_num
theorem hc1769033 : (K28Cubic.c1 : ZMod 769033) ≠ 0 := by decide
theorem hpExp769033 : ¬ 769033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769039 : Nat.Prime 769039 := by norm_num
theorem hc1769039 : (K28Cubic.c1 : ZMod 769039) ≠ 0 := by decide
theorem hpExp769039 : ¬ 769039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769057 : Nat.Prime 769057 := by norm_num
theorem hc1769057 : (K28Cubic.c1 : ZMod 769057) ≠ 0 := by decide
theorem hpExp769057 : ¬ 769057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769073 : Nat.Prime 769073 := by norm_num
theorem hc1769073 : (K28Cubic.c1 : ZMod 769073) ≠ 0 := by decide
theorem hpExp769073 : ¬ 769073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769081 : Nat.Prime 769081 := by norm_num
theorem hc1769081 : (K28Cubic.c1 : ZMod 769081) ≠ 0 := by decide
theorem hpExp769081 : ¬ 769081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769091 : Nat.Prime 769091 := by norm_num
theorem hc1769091 : (K28Cubic.c1 : ZMod 769091) ≠ 0 := by decide
theorem hpExp769091 : ¬ 769091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769117 : Nat.Prime 769117 := by norm_num
theorem hc1769117 : (K28Cubic.c1 : ZMod 769117) ≠ 0 := by decide
theorem hpExp769117 : ¬ 769117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769123 : Nat.Prime 769123 := by norm_num
theorem hc1769123 : (K28Cubic.c1 : ZMod 769123) ≠ 0 := by decide
theorem hpExp769123 : ¬ 769123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769151 : Nat.Prime 769151 := by norm_num
theorem hc1769151 : (K28Cubic.c1 : ZMod 769151) ≠ 0 := by decide
theorem hpExp769151 : ¬ 769151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769159 : Nat.Prime 769159 := by norm_num
theorem hc1769159 : (K28Cubic.c1 : ZMod 769159) ≠ 0 := by decide
theorem hpExp769159 : ¬ 769159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769169 : Nat.Prime 769169 := by norm_num
theorem hc1769169 : (K28Cubic.c1 : ZMod 769169) ≠ 0 := by decide
theorem hpExp769169 : ¬ 769169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769207 : Nat.Prime 769207 := by norm_num
theorem hc1769207 : (K28Cubic.c1 : ZMod 769207) ≠ 0 := by decide
theorem hpExp769207 : ¬ 769207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769231 : Nat.Prime 769231 := by norm_num
theorem hc1769231 : (K28Cubic.c1 : ZMod 769231) ≠ 0 := by decide
theorem hpExp769231 : ¬ 769231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769243 : Nat.Prime 769243 := by norm_num
theorem hc1769243 : (K28Cubic.c1 : ZMod 769243) ≠ 0 := by decide
theorem hpExp769243 : ¬ 769243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769259 : Nat.Prime 769259 := by norm_num
theorem hc1769259 : (K28Cubic.c1 : ZMod 769259) ≠ 0 := by decide
theorem hpExp769259 : ¬ 769259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769273 : Nat.Prime 769273 := by norm_num
theorem hc1769273 : (K28Cubic.c1 : ZMod 769273) ≠ 0 := by decide
theorem hpExp769273 : ¬ 769273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769297 : Nat.Prime 769297 := by norm_num
theorem hc1769297 : (K28Cubic.c1 : ZMod 769297) ≠ 0 := by decide
theorem hpExp769297 : ¬ 769297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769309 : Nat.Prime 769309 := by norm_num
theorem hc1769309 : (K28Cubic.c1 : ZMod 769309) ≠ 0 := by decide
theorem hpExp769309 : ¬ 769309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769339 : Nat.Prime 769339 := by norm_num
theorem hc1769339 : (K28Cubic.c1 : ZMod 769339) ≠ 0 := by decide
theorem hpExp769339 : ¬ 769339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769357 : Nat.Prime 769357 := by norm_num
theorem hc1769357 : (K28Cubic.c1 : ZMod 769357) ≠ 0 := by decide
theorem hpExp769357 : ¬ 769357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769421 : Nat.Prime 769421 := by norm_num
theorem hc1769421 : (K28Cubic.c1 : ZMod 769421) ≠ 0 := by decide
theorem hpExp769421 : ¬ 769421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769423 : Nat.Prime 769423 := by norm_num
theorem hc1769423 : (K28Cubic.c1 : ZMod 769423) ≠ 0 := by decide
theorem hpExp769423 : ¬ 769423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769429 : Nat.Prime 769429 := by norm_num
theorem hc1769429 : (K28Cubic.c1 : ZMod 769429) ≠ 0 := by decide
theorem hpExp769429 : ¬ 769429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769453 : Nat.Prime 769453 := by norm_num
theorem hc1769453 : (K28Cubic.c1 : ZMod 769453) ≠ 0 := by decide
theorem hpExp769453 : ¬ 769453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769459 : Nat.Prime 769459 := by norm_num
theorem hc1769459 : (K28Cubic.c1 : ZMod 769459) ≠ 0 := by decide
theorem hpExp769459 : ¬ 769459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769463 : Nat.Prime 769463 := by norm_num
theorem hc1769463 : (K28Cubic.c1 : ZMod 769463) ≠ 0 := by decide
theorem hpExp769463 : ¬ 769463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769469 : Nat.Prime 769469 := by norm_num
theorem hc1769469 : (K28Cubic.c1 : ZMod 769469) ≠ 0 := by decide
theorem hpExp769469 : ¬ 769469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769487 : Nat.Prime 769487 := by norm_num
theorem hc1769487 : (K28Cubic.c1 : ZMod 769487) ≠ 0 := by decide
theorem hpExp769487 : ¬ 769487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769541 : Nat.Prime 769541 := by norm_num
theorem hc1769541 : (K28Cubic.c1 : ZMod 769541) ≠ 0 := by decide
theorem hpExp769541 : ¬ 769541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769547 : Nat.Prime 769547 := by norm_num
theorem hc1769547 : (K28Cubic.c1 : ZMod 769547) ≠ 0 := by decide
theorem hpExp769547 : ¬ 769547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769577 : Nat.Prime 769577 := by norm_num
theorem hc1769577 : (K28Cubic.c1 : ZMod 769577) ≠ 0 := by decide
theorem hpExp769577 : ¬ 769577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769579 : Nat.Prime 769579 := by norm_num
theorem hc1769579 : (K28Cubic.c1 : ZMod 769579) ≠ 0 := by decide
theorem hpExp769579 : ¬ 769579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769589 : Nat.Prime 769589 := by norm_num
theorem hc1769589 : (K28Cubic.c1 : ZMod 769589) ≠ 0 := by decide
theorem hpExp769589 : ¬ 769589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769591 : Nat.Prime 769591 := by norm_num
theorem hc1769591 : (K28Cubic.c1 : ZMod 769591) ≠ 0 := by decide
theorem hpExp769591 : ¬ 769591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769597 : Nat.Prime 769597 := by norm_num
theorem hc1769597 : (K28Cubic.c1 : ZMod 769597) ≠ 0 := by decide
theorem hpExp769597 : ¬ 769597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769619 : Nat.Prime 769619 := by norm_num
theorem hc1769619 : (K28Cubic.c1 : ZMod 769619) ≠ 0 := by decide
theorem hpExp769619 : ¬ 769619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769627 : Nat.Prime 769627 := by norm_num
theorem hc1769627 : (K28Cubic.c1 : ZMod 769627) ≠ 0 := by decide
theorem hpExp769627 : ¬ 769627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769661 : Nat.Prime 769661 := by norm_num
theorem hc1769661 : (K28Cubic.c1 : ZMod 769661) ≠ 0 := by decide
theorem hpExp769661 : ¬ 769661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769663 : Nat.Prime 769663 := by norm_num
theorem hc1769663 : (K28Cubic.c1 : ZMod 769663) ≠ 0 := by decide
theorem hpExp769663 : ¬ 769663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769673 : Nat.Prime 769673 := by norm_num
theorem hc1769673 : (K28Cubic.c1 : ZMod 769673) ≠ 0 := by decide
theorem hpExp769673 : ¬ 769673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769723 : Nat.Prime 769723 := by norm_num
theorem hc1769723 : (K28Cubic.c1 : ZMod 769723) ≠ 0 := by decide
theorem hpExp769723 : ¬ 769723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769729 : Nat.Prime 769729 := by norm_num
theorem hc1769729 : (K28Cubic.c1 : ZMod 769729) ≠ 0 := by decide
theorem hpExp769729 : ¬ 769729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769733 : Nat.Prime 769733 := by norm_num
theorem hc1769733 : (K28Cubic.c1 : ZMod 769733) ≠ 0 := by decide
theorem hpExp769733 : ¬ 769733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769739 : Nat.Prime 769739 := by norm_num
theorem hc1769739 : (K28Cubic.c1 : ZMod 769739) ≠ 0 := by decide
theorem hpExp769739 : ¬ 769739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block61184

/-- Raw-root certificates 61184 through 61439; original columns are stored explicitly. -/
def cert61184 : Fin 256 → RootCert := ![
  { original := ⟨61201, by norm_num⟩, p := 766477, hp := Block61184.hp766477, r := 213909, t := 51425, hrt := by decide, hc1 := Block61184.hc1766477, hpExp := Block61184.hpExp766477, ht := by decide },
  { original := ⟨61202, by norm_num⟩, p := 766553, hp := Block61184.hp766553, r := 575303, t := 49930, hrt := by decide, hc1 := Block61184.hc1766553, hpExp := Block61184.hpExp766553, ht := by decide },
  { original := ⟨61203, by norm_num⟩, p := 766559, hp := Block61184.hp766559, r := 237799, t := 23734, hrt := by decide, hc1 := Block61184.hc1766559, hpExp := Block61184.hpExp766559, ht := by decide },
  { original := ⟨61204, by norm_num⟩, p := 766609, hp := Block61184.hp766609, r := 445553, t := 214110, hrt := by decide, hc1 := Block61184.hc1766609, hpExp := Block61184.hpExp766609, ht := by decide },
  { original := ⟨61205, by norm_num⟩, p := 766637, hp := Block61184.hp766637, r := 532276, t := 266772, hrt := by decide, hc1 := Block61184.hc1766637, hpExp := Block61184.hpExp766637, ht := by decide },
  { original := ⟨61206, by norm_num⟩, p := 766651, hp := Block61184.hp766651, r := 72239, t := 596764, hrt := by decide, hc1 := Block61184.hc1766651, hpExp := Block61184.hpExp766651, ht := by decide },
  { original := ⟨61207, by norm_num⟩, p := 766679, hp := Block61184.hp766679, r := 451855, t := 325042, hrt := by decide, hc1 := Block61184.hc1766679, hpExp := Block61184.hpExp766679, ht := by decide },
  { original := ⟨61208, by norm_num⟩, p := 766679, hp := Block61184.hp766679, r := 457801, t := 681947, hrt := by decide, hc1 := Block61184.hc1766679, hpExp := Block61184.hpExp766679, ht := by decide },
  { original := ⟨61209, by norm_num⟩, p := 766679, hp := Block61184.hp766679, r := 564317, t := 526369, hrt := by decide, hc1 := Block61184.hc1766679, hpExp := Block61184.hpExp766679, ht := by decide },
  { original := ⟨61210, by norm_num⟩, p := 766721, hp := Block61184.hp766721, r := 294915, t := 101136, hrt := by decide, hc1 := Block61184.hc1766721, hpExp := Block61184.hpExp766721, ht := by decide },
  { original := ⟨61211, by norm_num⟩, p := 766721, hp := Block61184.hp766721, r := 567025, t := 583269, hrt := by decide, hc1 := Block61184.hc1766721, hpExp := Block61184.hpExp766721, ht := by decide },
  { original := ⟨61212, by norm_num⟩, p := 766721, hp := Block61184.hp766721, r := 605052, t := 82316, hrt := by decide, hc1 := Block61184.hc1766721, hpExp := Block61184.hpExp766721, ht := by decide },
  { original := ⟨61213, by norm_num⟩, p := 766757, hp := Block61184.hp766757, r := 508239, t := 395938, hrt := by decide, hc1 := Block61184.hc1766757, hpExp := Block61184.hpExp766757, ht := by decide },
  { original := ⟨61214, by norm_num⟩, p := 766769, hp := Block61184.hp766769, r := 126117, t := 673399, hrt := by decide, hc1 := Block61184.hc1766769, hpExp := Block61184.hpExp766769, ht := by decide },
  { original := ⟨61215, by norm_num⟩, p := 766769, hp := Block61184.hp766769, r := 618728, t := 26889, hrt := by decide, hc1 := Block61184.hc1766769, hpExp := Block61184.hpExp766769, ht := by decide },
  { original := ⟨61216, by norm_num⟩, p := 766769, hp := Block61184.hp766769, r := 709330, t := 66481, hrt := by decide, hc1 := Block61184.hc1766769, hpExp := Block61184.hpExp766769, ht := by decide },
  { original := ⟨61217, by norm_num⟩, p := 766807, hp := Block61184.hp766807, r := 80449, t := 271367, hrt := by decide, hc1 := Block61184.hc1766807, hpExp := Block61184.hpExp766807, ht := by decide },
  { original := ⟨61218, by norm_num⟩, p := 766813, hp := Block61184.hp766813, r := 506864, t := 312400, hrt := by decide, hc1 := Block61184.hc1766813, hpExp := Block61184.hpExp766813, ht := by decide },
  { original := ⟨61219, by norm_num⟩, p := 766861, hp := Block61184.hp766861, r := 456699, t := 377421, hrt := by decide, hc1 := Block61184.hc1766861, hpExp := Block61184.hpExp766861, ht := by decide },
  { original := ⟨61220, by norm_num⟩, p := 766861, hp := Block61184.hp766861, r := 458368, t := 634809, hrt := by decide, hc1 := Block61184.hc1766861, hpExp := Block61184.hpExp766861, ht := by decide },
  { original := ⟨61221, by norm_num⟩, p := 766861, hp := Block61184.hp766861, r := 671974, t := 521492, hrt := by decide, hc1 := Block61184.hc1766861, hpExp := Block61184.hpExp766861, ht := by decide },
  { original := ⟨61222, by norm_num⟩, p := 766867, hp := Block61184.hp766867, r := 437718, t := 738319, hrt := by decide, hc1 := Block61184.hc1766867, hpExp := Block61184.hpExp766867, ht := by decide },
  { original := ⟨61223, by norm_num⟩, p := 766873, hp := Block61184.hp766873, r := 276964, t := 705528, hrt := by decide, hc1 := Block61184.hc1766873, hpExp := Block61184.hpExp766873, ht := by decide },
  { original := ⟨61224, by norm_num⟩, p := 766873, hp := Block61184.hp766873, r := 692184, t := 498414, hrt := by decide, hc1 := Block61184.hc1766873, hpExp := Block61184.hpExp766873, ht := by decide },
  { original := ⟨61225, by norm_num⟩, p := 766873, hp := Block61184.hp766873, r := 745862, t := 329804, hrt := by decide, hc1 := Block61184.hc1766873, hpExp := Block61184.hpExp766873, ht := by decide },
  { original := ⟨61226, by norm_num⟩, p := 766901, hp := Block61184.hp766901, r := 507972, t := 757313, hrt := by decide, hc1 := Block61184.hc1766901, hpExp := Block61184.hpExp766901, ht := by decide },
  { original := ⟨61227, by norm_num⟩, p := 766907, hp := Block61184.hp766907, r := 507558, t := 99318, hrt := by decide, hc1 := Block61184.hc1766907, hpExp := Block61184.hpExp766907, ht := by decide },
  { original := ⟨61228, by norm_num⟩, p := 766937, hp := Block61184.hp766937, r := 577744, t := 728634, hrt := by decide, hc1 := Block61184.hc1766937, hpExp := Block61184.hpExp766937, ht := by decide },
  { original := ⟨61229, by norm_num⟩, p := 766943, hp := Block61184.hp766943, r := 539420, t := 727374, hrt := by decide, hc1 := Block61184.hc1766943, hpExp := Block61184.hpExp766943, ht := by decide },
  { original := ⟨61230, by norm_num⟩, p := 767017, hp := Block61184.hp767017, r := 7318, t := 356413, hrt := by decide, hc1 := Block61184.hc1767017, hpExp := Block61184.hpExp767017, ht := by decide },
  { original := ⟨61231, by norm_num⟩, p := 767017, hp := Block61184.hp767017, r := 517657, t := 281359, hrt := by decide, hc1 := Block61184.hc1767017, hpExp := Block61184.hpExp767017, ht := by decide },
  { original := ⟨61232, by norm_num⟩, p := 767017, hp := Block61184.hp767017, r := 667229, t := 129245, hrt := by decide, hc1 := Block61184.hc1767017, hpExp := Block61184.hpExp767017, ht := by decide },
  { original := ⟨61233, by norm_num⟩, p := 767051, hp := Block61184.hp767051, r := 29772, t := 62207, hrt := by decide, hc1 := Block61184.hc1767051, hpExp := Block61184.hpExp767051, ht := by decide },
  { original := ⟨61234, by norm_num⟩, p := 767051, hp := Block61184.hp767051, r := 394229, t := 50810, hrt := by decide, hc1 := Block61184.hc1767051, hpExp := Block61184.hpExp767051, ht := by decide },
  { original := ⟨61235, by norm_num⟩, p := 767051, hp := Block61184.hp767051, r := 574321, t := 654034, hrt := by decide, hc1 := Block61184.hc1767051, hpExp := Block61184.hpExp767051, ht := by decide },
  { original := ⟨61236, by norm_num⟩, p := 767071, hp := Block61184.hp767071, r := 109813, t := 557439, hrt := by decide, hc1 := Block61184.hc1767071, hpExp := Block61184.hpExp767071, ht := by decide },
  { original := ⟨61237, by norm_num⟩, p := 767089, hp := Block61184.hp767089, r := 571241, t := 630212, hrt := by decide, hc1 := Block61184.hc1767089, hpExp := Block61184.hpExp767089, ht := by decide },
  { original := ⟨61238, by norm_num⟩, p := 767093, hp := Block61184.hp767093, r := 294668, t := 402317, hrt := by decide, hc1 := Block61184.hc1767093, hpExp := Block61184.hpExp767093, ht := by decide },
  { original := ⟨61239, by norm_num⟩, p := 767093, hp := Block61184.hp767093, r := 582322, t := 244069, hrt := by decide, hc1 := Block61184.hc1767093, hpExp := Block61184.hpExp767093, ht := by decide },
  { original := ⟨61240, by norm_num⟩, p := 767093, hp := Block61184.hp767093, r := 701102, t := 120707, hrt := by decide, hc1 := Block61184.hc1767093, hpExp := Block61184.hpExp767093, ht := by decide },
  { original := ⟨61241, by norm_num⟩, p := 767101, hp := Block61184.hp767101, r := 643054, t := 484512, hrt := by decide, hc1 := Block61184.hc1767101, hpExp := Block61184.hpExp767101, ht := by decide },
  { original := ⟨61242, by norm_num⟩, p := 767111, hp := Block61184.hp767111, r := 715957, t := 564315, hrt := by decide, hc1 := Block61184.hc1767111, hpExp := Block61184.hpExp767111, ht := by decide },
  { original := ⟨61243, by norm_num⟩, p := 767131, hp := Block61184.hp767131, r := 736944, t := 57781, hrt := by decide, hc1 := Block61184.hc1767131, hpExp := Block61184.hpExp767131, ht := by decide },
  { original := ⟨61244, by norm_num⟩, p := 767147, hp := Block61184.hp767147, r := 709819, t := 619524, hrt := by decide, hc1 := Block61184.hc1767147, hpExp := Block61184.hpExp767147, ht := by decide },
  { original := ⟨61245, by norm_num⟩, p := 767161, hp := Block61184.hp767161, r := 265081, t := 178471, hrt := by decide, hc1 := Block61184.hc1767161, hpExp := Block61184.hpExp767161, ht := by decide },
  { original := ⟨61246, by norm_num⟩, p := 767161, hp := Block61184.hp767161, r := 522687, t := 231011, hrt := by decide, hc1 := Block61184.hc1767161, hpExp := Block61184.hpExp767161, ht := by decide },
  { original := ⟨61247, by norm_num⟩, p := 767161, hp := Block61184.hp767161, r := 753770, t := 357679, hrt := by decide, hc1 := Block61184.hc1767161, hpExp := Block61184.hpExp767161, ht := by decide },
  { original := ⟨61248, by norm_num⟩, p := 767167, hp := Block61184.hp767167, r := 478148, t := 699815, hrt := by decide, hc1 := Block61184.hc1767167, hpExp := Block61184.hpExp767167, ht := by decide },
  { original := ⟨61249, by norm_num⟩, p := 767243, hp := Block61184.hp767243, r := 465395, t := 225567, hrt := by decide, hc1 := Block61184.hc1767243, hpExp := Block61184.hpExp767243, ht := by decide },
  { original := ⟨61250, by norm_num⟩, p := 767279, hp := Block61184.hp767279, r := 330227, t := 213875, hrt := by decide, hc1 := Block61184.hc1767279, hpExp := Block61184.hpExp767279, ht := by decide },
  { original := ⟨61251, by norm_num⟩, p := 767287, hp := Block61184.hp767287, r := 266686, t := 368366, hrt := by decide, hc1 := Block61184.hc1767287, hpExp := Block61184.hpExp767287, ht := by decide },
  { original := ⟨61252, by norm_num⟩, p := 767293, hp := Block61184.hp767293, r := 39392, t := 566218, hrt := by decide, hc1 := Block61184.hc1767293, hpExp := Block61184.hpExp767293, ht := by decide },
  { original := ⟨61253, by norm_num⟩, p := 767317, hp := Block61184.hp767317, r := 552917, t := 103361, hrt := by decide, hc1 := Block61184.hc1767317, hpExp := Block61184.hpExp767317, ht := by decide },
  { original := ⟨61254, by norm_num⟩, p := 767321, hp := Block61184.hp767321, r := 714635, t := 174501, hrt := by decide, hc1 := Block61184.hc1767321, hpExp := Block61184.hpExp767321, ht := by decide },
  { original := ⟨61255, by norm_num⟩, p := 767339, hp := Block61184.hp767339, r := 354629, t := 556718, hrt := by decide, hc1 := Block61184.hc1767339, hpExp := Block61184.hpExp767339, ht := by decide },
  { original := ⟨61256, by norm_num⟩, p := 767357, hp := Block61184.hp767357, r := 374037, t := 44337, hrt := by decide, hc1 := Block61184.hc1767357, hpExp := Block61184.hpExp767357, ht := by decide },
  { original := ⟨61257, by norm_num⟩, p := 767357, hp := Block61184.hp767357, r := 427619, t := 689033, hrt := by decide, hc1 := Block61184.hc1767357, hpExp := Block61184.hpExp767357, ht := by decide },
  { original := ⟨61258, by norm_num⟩, p := 767357, hp := Block61184.hp767357, r := 430695, t := 33987, hrt := by decide, hc1 := Block61184.hc1767357, hpExp := Block61184.hpExp767357, ht := by decide },
  { original := ⟨61259, by norm_num⟩, p := 767359, hp := Block61184.hp767359, r := 545905, t := 281356, hrt := by decide, hc1 := Block61184.hc1767359, hpExp := Block61184.hpExp767359, ht := by decide },
  { original := ⟨61260, by norm_num⟩, p := 767381, hp := Block61184.hp767381, r := 47236, t := 98448, hrt := by decide, hc1 := Block61184.hc1767381, hpExp := Block61184.hpExp767381, ht := by decide },
  { original := ⟨61261, by norm_num⟩, p := 767399, hp := Block61184.hp767399, r := 5250, t := 732468, hrt := by decide, hc1 := Block61184.hc1767399, hpExp := Block61184.hpExp767399, ht := by decide },
  { original := ⟨61262, by norm_num⟩, p := 767399, hp := Block61184.hp767399, r := 604459, t := 334954, hrt := by decide, hc1 := Block61184.hc1767399, hpExp := Block61184.hpExp767399, ht := by decide },
  { original := ⟨61263, by norm_num⟩, p := 767399, hp := Block61184.hp767399, r := 608530, t := 467376, hrt := by decide, hc1 := Block61184.hc1767399, hpExp := Block61184.hpExp767399, ht := by decide },
  { original := ⟨61264, by norm_num⟩, p := 767423, hp := Block61184.hp767423, r := 269653, t := 565731, hrt := by decide, hc1 := Block61184.hc1767423, hpExp := Block61184.hpExp767423, ht := by decide },
  { original := ⟨61265, by norm_num⟩, p := 767423, hp := Block61184.hp767423, r := 403126, t := 156504, hrt := by decide, hc1 := Block61184.hc1767423, hpExp := Block61184.hpExp767423, ht := by decide },
  { original := ⟨61266, by norm_num⟩, p := 767423, hp := Block61184.hp767423, r := 735293, t := 45188, hrt := by decide, hc1 := Block61184.hc1767423, hpExp := Block61184.hpExp767423, ht := by decide },
  { original := ⟨61267, by norm_num⟩, p := 767471, hp := Block61184.hp767471, r := 304757, t := 42226, hrt := by decide, hc1 := Block61184.hc1767471, hpExp := Block61184.hpExp767471, ht := by decide },
  { original := ⟨61268, by norm_num⟩, p := 767471, hp := Block61184.hp767471, r := 366945, t := 395546, hrt := by decide, hc1 := Block61184.hc1767471, hpExp := Block61184.hpExp767471, ht := by decide },
  { original := ⟨61269, by norm_num⟩, p := 767471, hp := Block61184.hp767471, r := 483939, t := 329699, hrt := by decide, hc1 := Block61184.hc1767471, hpExp := Block61184.hpExp767471, ht := by decide },
  { original := ⟨61270, by norm_num⟩, p := 767489, hp := Block61184.hp767489, r := 13624, t := 169027, hrt := by decide, hc1 := Block61184.hc1767489, hpExp := Block61184.hpExp767489, ht := by decide },
  { original := ⟨61271, by norm_num⟩, p := 767489, hp := Block61184.hp767489, r := 113110, t := 622932, hrt := by decide, hc1 := Block61184.hc1767489, hpExp := Block61184.hpExp767489, ht := by decide },
  { original := ⟨61272, by norm_num⟩, p := 767489, hp := Block61184.hp767489, r := 393071, t := 743019, hrt := by decide, hc1 := Block61184.hc1767489, hpExp := Block61184.hpExp767489, ht := by decide },
  { original := ⟨61273, by norm_num⟩, p := 767509, hp := Block61184.hp767509, r := 217088, t := 65412, hrt := by decide, hc1 := Block61184.hc1767509, hpExp := Block61184.hpExp767509, ht := by decide },
  { original := ⟨61274, by norm_num⟩, p := 767513, hp := Block61184.hp767513, r := 438996, t := 450809, hrt := by decide, hc1 := Block61184.hc1767513, hpExp := Block61184.hpExp767513, ht := by decide },
  { original := ⟨61275, by norm_num⟩, p := 767513, hp := Block61184.hp767513, r := 548781, t := 433019, hrt := by decide, hc1 := Block61184.hc1767513, hpExp := Block61184.hpExp767513, ht := by decide },
  { original := ⟨61276, by norm_num⟩, p := 767513, hp := Block61184.hp767513, r := 743213, t := 651198, hrt := by decide, hc1 := Block61184.hc1767513, hpExp := Block61184.hpExp767513, ht := by decide },
  { original := ⟨61277, by norm_num⟩, p := 767521, hp := Block61184.hp767521, r := 214295, t := 111705, hrt := by decide, hc1 := Block61184.hc1767521, hpExp := Block61184.hpExp767521, ht := by decide },
  { original := ⟨61278, by norm_num⟩, p := 767527, hp := Block61184.hp767527, r := 156262, t := 748685, hrt := by decide, hc1 := Block61184.hc1767527, hpExp := Block61184.hpExp767527, ht := by decide },
  { original := ⟨61279, by norm_num⟩, p := 767527, hp := Block61184.hp767527, r := 494277, t := 432539, hrt := by decide, hc1 := Block61184.hc1767527, hpExp := Block61184.hpExp767527, ht := by decide },
  { original := ⟨61280, by norm_num⟩, p := 767527, hp := Block61184.hp767527, r := 572082, t := 353830, hrt := by decide, hc1 := Block61184.hc1767527, hpExp := Block61184.hpExp767527, ht := by decide },
  { original := ⟨61281, by norm_num⟩, p := 767549, hp := Block61184.hp767549, r := 513206, t := 6343, hrt := by decide, hc1 := Block61184.hc1767549, hpExp := Block61184.hpExp767549, ht := by decide },
  { original := ⟨61282, by norm_num⟩, p := 767551, hp := Block61184.hp767551, r := 740826, t := 451729, hrt := by decide, hc1 := Block61184.hc1767551, hpExp := Block61184.hpExp767551, ht := by decide },
  { original := ⟨61283, by norm_num⟩, p := 767587, hp := Block61184.hp767587, r := 145815, t := 127450, hrt := by decide, hc1 := Block61184.hc1767587, hpExp := Block61184.hpExp767587, ht := by decide },
  { original := ⟨61284, by norm_num⟩, p := 767587, hp := Block61184.hp767587, r := 155535, t := 660668, hrt := by decide, hc1 := Block61184.hc1767587, hpExp := Block61184.hpExp767587, ht := by decide },
  { original := ⟨61285, by norm_num⟩, p := 767587, hp := Block61184.hp767587, r := 413641, t := 747056, hrt := by decide, hc1 := Block61184.hc1767587, hpExp := Block61184.hpExp767587, ht := by decide },
  { original := ⟨61286, by norm_num⟩, p := 767597, hp := Block61184.hp767597, r := 570622, t := 638207, hrt := by decide, hc1 := Block61184.hc1767597, hpExp := Block61184.hpExp767597, ht := by decide },
  { original := ⟨61287, by norm_num⟩, p := 767603, hp := Block61184.hp767603, r := 23490, t := 434038, hrt := by decide, hc1 := Block61184.hc1767603, hpExp := Block61184.hpExp767603, ht := by decide },
  { original := ⟨61288, by norm_num⟩, p := 767603, hp := Block61184.hp767603, r := 320828, t := 650470, hrt := by decide, hc1 := Block61184.hc1767603, hpExp := Block61184.hpExp767603, ht := by decide },
  { original := ⟨61289, by norm_num⟩, p := 767603, hp := Block61184.hp767603, r := 398969, t := 450698, hrt := by decide, hc1 := Block61184.hc1767603, hpExp := Block61184.hpExp767603, ht := by decide },
  { original := ⟨61290, by norm_num⟩, p := 767623, hp := Block61184.hp767623, r := 349531, t := 373808, hrt := by decide, hc1 := Block61184.hc1767623, hpExp := Block61184.hpExp767623, ht := by decide },
  { original := ⟨61291, by norm_num⟩, p := 767633, hp := Block61184.hp767633, r := 518296, t := 593514, hrt := by decide, hc1 := Block61184.hc1767633, hpExp := Block61184.hpExp767633, ht := by decide },
  { original := ⟨61292, by norm_num⟩, p := 767677, hp := Block61184.hp767677, r := 706391, t := 194373, hrt := by decide, hc1 := Block61184.hc1767677, hpExp := Block61184.hpExp767677, ht := by decide },
  { original := ⟨61293, by norm_num⟩, p := 767681, hp := Block61184.hp767681, r := 744187, t := 338874, hrt := by decide, hc1 := Block61184.hc1767681, hpExp := Block61184.hpExp767681, ht := by decide },
  { original := ⟨61294, by norm_num⟩, p := 767707, hp := Block61184.hp767707, r := 446903, t := 499791, hrt := by decide, hc1 := Block61184.hc1767707, hpExp := Block61184.hpExp767707, ht := by decide },
  { original := ⟨61295, by norm_num⟩, p := 767707, hp := Block61184.hp767707, r := 549283, t := 165489, hrt := by decide, hc1 := Block61184.hc1767707, hpExp := Block61184.hpExp767707, ht := by decide },
  { original := ⟨61296, by norm_num⟩, p := 767707, hp := Block61184.hp767707, r := 555111, t := 102427, hrt := by decide, hc1 := Block61184.hc1767707, hpExp := Block61184.hpExp767707, ht := by decide },
  { original := ⟨61297, by norm_num⟩, p := 767747, hp := Block61184.hp767747, r := 323020, t := 505884, hrt := by decide, hc1 := Block61184.hc1767747, hpExp := Block61184.hpExp767747, ht := by decide },
  { original := ⟨61298, by norm_num⟩, p := 767761, hp := Block61184.hp767761, r := 172777, t := 460998, hrt := by decide, hc1 := Block61184.hc1767761, hpExp := Block61184.hpExp767761, ht := by decide },
  { original := ⟨61299, by norm_num⟩, p := 767773, hp := Block61184.hp767773, r := 204525, t := 145663, hrt := by decide, hc1 := Block61184.hc1767773, hpExp := Block61184.hpExp767773, ht := by decide },
  { original := ⟨61300, by norm_num⟩, p := 767831, hp := Block61184.hp767831, r := 180487, t := 3075, hrt := by decide, hc1 := Block61184.hc1767831, hpExp := Block61184.hpExp767831, ht := by decide },
  { original := ⟨61301, by norm_num⟩, p := 767831, hp := Block61184.hp767831, r := 666679, t := 596340, hrt := by decide, hc1 := Block61184.hc1767831, hpExp := Block61184.hpExp767831, ht := by decide },
  { original := ⟨61302, by norm_num⟩, p := 767831, hp := Block61184.hp767831, r := 765418, t := 168416, hrt := by decide, hc1 := Block61184.hc1767831, hpExp := Block61184.hpExp767831, ht := by decide },
  { original := ⟨61303, by norm_num⟩, p := 767843, hp := Block61184.hp767843, r := 592115, t := 559416, hrt := by decide, hc1 := Block61184.hc1767843, hpExp := Block61184.hpExp767843, ht := by decide },
  { original := ⟨61304, by norm_num⟩, p := 767857, hp := Block61184.hp767857, r := 321833, t := 298388, hrt := by decide, hc1 := Block61184.hc1767857, hpExp := Block61184.hpExp767857, ht := by decide },
  { original := ⟨61305, by norm_num⟩, p := 767863, hp := Block61184.hp767863, r := 284842, t := 719057, hrt := by decide, hc1 := Block61184.hc1767863, hpExp := Block61184.hpExp767863, ht := by decide },
  { original := ⟨61306, by norm_num⟩, p := 767881, hp := Block61184.hp767881, r := 291484, t := 43088, hrt := by decide, hc1 := Block61184.hc1767881, hpExp := Block61184.hpExp767881, ht := by decide },
  { original := ⟨61307, by norm_num⟩, p := 767909, hp := Block61184.hp767909, r := 439, t := 631157, hrt := by decide, hc1 := Block61184.hc1767909, hpExp := Block61184.hpExp767909, ht := by decide },
  { original := ⟨61308, by norm_num⟩, p := 768013, hp := Block61184.hp768013, r := 373216, t := 404614, hrt := by decide, hc1 := Block61184.hc1768013, hpExp := Block61184.hpExp768013, ht := by decide },
  { original := ⟨61309, by norm_num⟩, p := 768041, hp := Block61184.hp768041, r := 351563, t := 305589, hrt := by decide, hc1 := Block61184.hc1768041, hpExp := Block61184.hpExp768041, ht := by decide },
  { original := ⟨61310, by norm_num⟩, p := 768049, hp := Block61184.hp768049, r := 69163, t := 117422, hrt := by decide, hc1 := Block61184.hc1768049, hpExp := Block61184.hpExp768049, ht := by decide },
  { original := ⟨61311, by norm_num⟩, p := 768059, hp := Block61184.hp768059, r := 493185, t := 245866, hrt := by decide, hc1 := Block61184.hc1768059, hpExp := Block61184.hpExp768059, ht := by decide },
  { original := ⟨61312, by norm_num⟩, p := 768101, hp := Block61184.hp768101, r := 164090, t := 380521, hrt := by decide, hc1 := Block61184.hc1768101, hpExp := Block61184.hpExp768101, ht := by decide },
  { original := ⟨61313, by norm_num⟩, p := 768101, hp := Block61184.hp768101, r := 171672, t := 431550, hrt := by decide, hc1 := Block61184.hc1768101, hpExp := Block61184.hpExp768101, ht := by decide },
  { original := ⟨61314, by norm_num⟩, p := 768101, hp := Block61184.hp768101, r := 342396, t := 724131, hrt := by decide, hc1 := Block61184.hc1768101, hpExp := Block61184.hpExp768101, ht := by decide },
  { original := ⟨61315, by norm_num⟩, p := 768127, hp := Block61184.hp768127, r := 330260, t := 503284, hrt := by decide, hc1 := Block61184.hc1768127, hpExp := Block61184.hpExp768127, ht := by decide },
  { original := ⟨61316, by norm_num⟩, p := 768167, hp := Block61184.hp768167, r := 36521, t := 23879, hrt := by decide, hc1 := Block61184.hc1768167, hpExp := Block61184.hpExp768167, ht := by decide },
  { original := ⟨61317, by norm_num⟩, p := 768167, hp := Block61184.hp768167, r := 143454, t := 357853, hrt := by decide, hc1 := Block61184.hc1768167, hpExp := Block61184.hpExp768167, ht := by decide },
  { original := ⟨61318, by norm_num⟩, p := 768167, hp := Block61184.hp768167, r := 264739, t := 386435, hrt := by decide, hc1 := Block61184.hc1768167, hpExp := Block61184.hpExp768167, ht := by decide },
  { original := ⟨61319, by norm_num⟩, p := 768169, hp := Block61184.hp768169, r := 321103, t := 444894, hrt := by decide, hc1 := Block61184.hc1768169, hpExp := Block61184.hpExp768169, ht := by decide },
  { original := ⟨61320, by norm_num⟩, p := 768169, hp := Block61184.hp768169, r := 342481, t := 428102, hrt := by decide, hc1 := Block61184.hc1768169, hpExp := Block61184.hpExp768169, ht := by decide },
  { original := ⟨61321, by norm_num⟩, p := 768169, hp := Block61184.hp768169, r := 746022, t := 663342, hrt := by decide, hc1 := Block61184.hc1768169, hpExp := Block61184.hpExp768169, ht := by decide },
  { original := ⟨61322, by norm_num⟩, p := 768191, hp := Block61184.hp768191, r := 239172, t := 72588, hrt := by decide, hc1 := Block61184.hc1768191, hpExp := Block61184.hpExp768191, ht := by decide },
  { original := ⟨61323, by norm_num⟩, p := 768191, hp := Block61184.hp768191, r := 279004, t := 638397, hrt := by decide, hc1 := Block61184.hc1768191, hpExp := Block61184.hpExp768191, ht := by decide },
  { original := ⟨61324, by norm_num⟩, p := 768191, hp := Block61184.hp768191, r := 398607, t := 57206, hrt := by decide, hc1 := Block61184.hc1768191, hpExp := Block61184.hpExp768191, ht := by decide },
  { original := ⟨61325, by norm_num⟩, p := 768193, hp := Block61184.hp768193, r := 347397, t := 381244, hrt := by decide, hc1 := Block61184.hc1768193, hpExp := Block61184.hpExp768193, ht := by decide },
  { original := ⟨61326, by norm_num⟩, p := 768193, hp := Block61184.hp768193, r := 520822, t := 207837, hrt := by decide, hc1 := Block61184.hc1768193, hpExp := Block61184.hpExp768193, ht := by decide },
  { original := ⟨61327, by norm_num⟩, p := 768193, hp := Block61184.hp768193, r := 681183, t := 179112, hrt := by decide, hc1 := Block61184.hc1768193, hpExp := Block61184.hpExp768193, ht := by decide },
  { original := ⟨61328, by norm_num⟩, p := 768197, hp := Block61184.hp768197, r := 423503, t := 165105, hrt := by decide, hc1 := Block61184.hc1768197, hpExp := Block61184.hpExp768197, ht := by decide },
  { original := ⟨61329, by norm_num⟩, p := 768199, hp := Block61184.hp768199, r := 722385, t := 391721, hrt := by decide, hc1 := Block61184.hc1768199, hpExp := Block61184.hpExp768199, ht := by decide },
  { original := ⟨61330, by norm_num⟩, p := 768203, hp := Block61184.hp768203, r := 583529, t := 722165, hrt := by decide, hc1 := Block61184.hc1768203, hpExp := Block61184.hpExp768203, ht := by decide },
  { original := ⟨61331, by norm_num⟩, p := 768221, hp := Block61184.hp768221, r := 147905, t := 448901, hrt := by decide, hc1 := Block61184.hc1768221, hpExp := Block61184.hpExp768221, ht := by decide },
  { original := ⟨61332, by norm_num⟩, p := 768241, hp := Block61184.hp768241, r := 615402, t := 331623, hrt := by decide, hc1 := Block61184.hc1768241, hpExp := Block61184.hpExp768241, ht := by decide },
  { original := ⟨61333, by norm_num⟩, p := 768259, hp := Block61184.hp768259, r := 415522, t := 223127, hrt := by decide, hc1 := Block61184.hc1768259, hpExp := Block61184.hpExp768259, ht := by decide },
  { original := ⟨61334, by norm_num⟩, p := 768301, hp := Block61184.hp768301, r := 534526, t := 665486, hrt := by decide, hc1 := Block61184.hc1768301, hpExp := Block61184.hpExp768301, ht := by decide },
  { original := ⟨61335, by norm_num⟩, p := 768329, hp := Block61184.hp768329, r := 103492, t := 29518, hrt := by decide, hc1 := Block61184.hc1768329, hpExp := Block61184.hpExp768329, ht := by decide },
  { original := ⟨61336, by norm_num⟩, p := 768329, hp := Block61184.hp768329, r := 152022, t := 106103, hrt := by decide, hc1 := Block61184.hc1768329, hpExp := Block61184.hpExp768329, ht := by decide },
  { original := ⟨61337, by norm_num⟩, p := 768329, hp := Block61184.hp768329, r := 604602, t := 632708, hrt := by decide, hc1 := Block61184.hc1768329, hpExp := Block61184.hpExp768329, ht := by decide },
  { original := ⟨61338, by norm_num⟩, p := 768343, hp := Block61184.hp768343, r := 725118, t := 719698, hrt := by decide, hc1 := Block61184.hc1768343, hpExp := Block61184.hpExp768343, ht := by decide },
  { original := ⟨61339, by norm_num⟩, p := 768347, hp := Block61184.hp768347, r := 227451, t := 21219, hrt := by decide, hc1 := Block61184.hc1768347, hpExp := Block61184.hpExp768347, ht := by decide },
  { original := ⟨61340, by norm_num⟩, p := 768359, hp := Block61184.hp768359, r := 286342, t := 223217, hrt := by decide, hc1 := Block61184.hc1768359, hpExp := Block61184.hpExp768359, ht := by decide },
  { original := ⟨61341, by norm_num⟩, p := 768359, hp := Block61184.hp768359, r := 605650, t := 497339, hrt := by decide, hc1 := Block61184.hc1768359, hpExp := Block61184.hpExp768359, ht := by decide },
  { original := ⟨61342, by norm_num⟩, p := 768359, hp := Block61184.hp768359, r := 756814, t := 47803, hrt := by decide, hc1 := Block61184.hc1768359, hpExp := Block61184.hpExp768359, ht := by decide },
  { original := ⟨61343, by norm_num⟩, p := 768373, hp := Block61184.hp768373, r := 127568, t := 160565, hrt := by decide, hc1 := Block61184.hc1768373, hpExp := Block61184.hpExp768373, ht := by decide },
  { original := ⟨61344, by norm_num⟩, p := 768389, hp := Block61184.hp768389, r := 238439, t := 278268, hrt := by decide, hc1 := Block61184.hc1768389, hpExp := Block61184.hpExp768389, ht := by decide },
  { original := ⟨61345, by norm_num⟩, p := 768401, hp := Block61184.hp768401, r := 109575, t := 439252, hrt := by decide, hc1 := Block61184.hc1768401, hpExp := Block61184.hpExp768401, ht := by decide },
  { original := ⟨61346, by norm_num⟩, p := 768401, hp := Block61184.hp768401, r := 235053, t := 736139, hrt := by decide, hc1 := Block61184.hc1768401, hpExp := Block61184.hpExp768401, ht := by decide },
  { original := ⟨61347, by norm_num⟩, p := 768401, hp := Block61184.hp768401, r := 747753, t := 361411, hrt := by decide, hc1 := Block61184.hc1768401, hpExp := Block61184.hpExp768401, ht := by decide },
  { original := ⟨61348, by norm_num⟩, p := 768419, hp := Block61184.hp768419, r := 265870, t := 660746, hrt := by decide, hc1 := Block61184.hc1768419, hpExp := Block61184.hpExp768419, ht := by decide },
  { original := ⟨61349, by norm_num⟩, p := 768431, hp := Block61184.hp768431, r := 127369, t := 91089, hrt := by decide, hc1 := Block61184.hc1768431, hpExp := Block61184.hpExp768431, ht := by decide },
  { original := ⟨61350, by norm_num⟩, p := 768431, hp := Block61184.hp768431, r := 193824, t := 609288, hrt := by decide, hc1 := Block61184.hc1768431, hpExp := Block61184.hpExp768431, ht := by decide },
  { original := ⟨61351, by norm_num⟩, p := 768431, hp := Block61184.hp768431, r := 603493, t := 68054, hrt := by decide, hc1 := Block61184.hc1768431, hpExp := Block61184.hpExp768431, ht := by decide },
  { original := ⟨61352, by norm_num⟩, p := 768457, hp := Block61184.hp768457, r := 185103, t := 472975, hrt := by decide, hc1 := Block61184.hc1768457, hpExp := Block61184.hpExp768457, ht := by decide },
  { original := ⟨61353, by norm_num⟩, p := 768461, hp := Block61184.hp768461, r := 494269, t := 80974, hrt := by decide, hc1 := Block61184.hc1768461, hpExp := Block61184.hpExp768461, ht := by decide },
  { original := ⟨61354, by norm_num⟩, p := 768479, hp := Block61184.hp768479, r := 122616, t := 414705, hrt := by decide, hc1 := Block61184.hc1768479, hpExp := Block61184.hpExp768479, ht := by decide },
  { original := ⟨61355, by norm_num⟩, p := 768503, hp := Block61184.hp768503, r := 106474, t := 326931, hrt := by decide, hc1 := Block61184.hc1768503, hpExp := Block61184.hpExp768503, ht := by decide },
  { original := ⟨61356, by norm_num⟩, p := 768541, hp := Block61184.hp768541, r := 238389, t := 21157, hrt := by decide, hc1 := Block61184.hc1768541, hpExp := Block61184.hpExp768541, ht := by decide },
  { original := ⟨61357, by norm_num⟩, p := 768589, hp := Block61184.hp768589, r := 121607, t := 25470, hrt := by decide, hc1 := Block61184.hc1768589, hpExp := Block61184.hpExp768589, ht := by decide },
  { original := ⟨61358, by norm_num⟩, p := 768613, hp := Block61184.hp768613, r := 740558, t := 518576, hrt := by decide, hc1 := Block61184.hc1768613, hpExp := Block61184.hpExp768613, ht := by decide },
  { original := ⟨61359, by norm_num⟩, p := 768623, hp := Block61184.hp768623, r := 544933, t := 448666, hrt := by decide, hc1 := Block61184.hc1768623, hpExp := Block61184.hpExp768623, ht := by decide },
  { original := ⟨61360, by norm_num⟩, p := 768641, hp := Block61184.hp768641, r := 51847, t := 337419, hrt := by decide, hc1 := Block61184.hc1768641, hpExp := Block61184.hpExp768641, ht := by decide },
  { original := ⟨61361, by norm_num⟩, p := 768751, hp := Block61184.hp768751, r := 471147, t := 132993, hrt := by decide, hc1 := Block61184.hc1768751, hpExp := Block61184.hpExp768751, ht := by decide },
  { original := ⟨61362, by norm_num⟩, p := 768773, hp := Block61184.hp768773, r := 631364, t := 289400, hrt := by decide, hc1 := Block61184.hc1768773, hpExp := Block61184.hpExp768773, ht := by decide },
  { original := ⟨61363, by norm_num⟩, p := 768787, hp := Block61184.hp768787, r := 15852, t := 93428, hrt := by decide, hc1 := Block61184.hc1768787, hpExp := Block61184.hpExp768787, ht := by decide },
  { original := ⟨61364, by norm_num⟩, p := 768787, hp := Block61184.hp768787, r := 130961, t := 392877, hrt := by decide, hc1 := Block61184.hc1768787, hpExp := Block61184.hpExp768787, ht := by decide },
  { original := ⟨61365, by norm_num⟩, p := 768787, hp := Block61184.hp768787, r := 266177, t := 282482, hrt := by decide, hc1 := Block61184.hc1768787, hpExp := Block61184.hpExp768787, ht := by decide },
  { original := ⟨61366, by norm_num⟩, p := 768793, hp := Block61184.hp768793, r := 315439, t := 581398, hrt := by decide, hc1 := Block61184.hc1768793, hpExp := Block61184.hpExp768793, ht := by decide },
  { original := ⟨61367, by norm_num⟩, p := 768811, hp := Block61184.hp768811, r := 737467, t := 292344, hrt := by decide, hc1 := Block61184.hc1768811, hpExp := Block61184.hpExp768811, ht := by decide },
  { original := ⟨61368, by norm_num⟩, p := 768841, hp := Block61184.hp768841, r := 23676, t := 186429, hrt := by decide, hc1 := Block61184.hc1768841, hpExp := Block61184.hpExp768841, ht := by decide },
  { original := ⟨61369, by norm_num⟩, p := 768851, hp := Block61184.hp768851, r := 414112, t := 86484, hrt := by decide, hc1 := Block61184.hc1768851, hpExp := Block61184.hpExp768851, ht := by decide },
  { original := ⟨61370, by norm_num⟩, p := 768853, hp := Block61184.hp768853, r := 35263, t := 308794, hrt := by decide, hc1 := Block61184.hc1768853, hpExp := Block61184.hpExp768853, ht := by decide },
  { original := ⟨61371, by norm_num⟩, p := 768853, hp := Block61184.hp768853, r := 121346, t := 16424, hrt := by decide, hc1 := Block61184.hc1768853, hpExp := Block61184.hpExp768853, ht := by decide },
  { original := ⟨61372, by norm_num⟩, p := 768853, hp := Block61184.hp768853, r := 726628, t := 443635, hrt := by decide, hc1 := Block61184.hc1768853, hpExp := Block61184.hpExp768853, ht := by decide },
  { original := ⟨61373, by norm_num⟩, p := 768857, hp := Block61184.hp768857, r := 369903, t := 498559, hrt := by decide, hc1 := Block61184.hc1768857, hpExp := Block61184.hpExp768857, ht := by decide },
  { original := ⟨61374, by norm_num⟩, p := 768923, hp := Block61184.hp768923, r := 19854, t := 510370, hrt := by decide, hc1 := Block61184.hc1768923, hpExp := Block61184.hpExp768923, ht := by decide },
  { original := ⟨61375, by norm_num⟩, p := 768931, hp := Block61184.hp768931, r := 186326, t := 65872, hrt := by decide, hc1 := Block61184.hc1768931, hpExp := Block61184.hpExp768931, ht := by decide },
  { original := ⟨61376, by norm_num⟩, p := 768941, hp := Block61184.hp768941, r := 227481, t := 15053, hrt := by decide, hc1 := Block61184.hc1768941, hpExp := Block61184.hpExp768941, ht := by decide },
  { original := ⟨61377, by norm_num⟩, p := 768979, hp := Block61184.hp768979, r := 326754, t := 67744, hrt := by decide, hc1 := Block61184.hc1768979, hpExp := Block61184.hpExp768979, ht := by decide },
  { original := ⟨61378, by norm_num⟩, p := 768983, hp := Block61184.hp768983, r := 305074, t := 461503, hrt := by decide, hc1 := Block61184.hc1768983, hpExp := Block61184.hpExp768983, ht := by decide },
  { original := ⟨61379, by norm_num⟩, p := 768983, hp := Block61184.hp768983, r := 645957, t := 569388, hrt := by decide, hc1 := Block61184.hc1768983, hpExp := Block61184.hpExp768983, ht := by decide },
  { original := ⟨61380, by norm_num⟩, p := 768983, hp := Block61184.hp768983, r := 753731, t := 507075, hrt := by decide, hc1 := Block61184.hc1768983, hpExp := Block61184.hpExp768983, ht := by decide },
  { original := ⟨61381, by norm_num⟩, p := 769003, hp := Block61184.hp769003, r := 380898, t := 420055, hrt := by decide, hc1 := Block61184.hc1769003, hpExp := Block61184.hpExp769003, ht := by decide },
  { original := ⟨61382, by norm_num⟩, p := 769003, hp := Block61184.hp769003, r := 529806, t := 12082, hrt := by decide, hc1 := Block61184.hc1769003, hpExp := Block61184.hpExp769003, ht := by decide },
  { original := ⟨61383, by norm_num⟩, p := 769003, hp := Block61184.hp769003, r := 748339, t := 336866, hrt := by decide, hc1 := Block61184.hc1769003, hpExp := Block61184.hpExp769003, ht := by decide },
  { original := ⟨61384, by norm_num⟩, p := 769007, hp := Block61184.hp769007, r := 520764, t := 492815, hrt := by decide, hc1 := Block61184.hc1769007, hpExp := Block61184.hpExp769007, ht := by decide },
  { original := ⟨61385, by norm_num⟩, p := 769033, hp := Block61184.hp769033, r := 163598, t := 415185, hrt := by decide, hc1 := Block61184.hc1769033, hpExp := Block61184.hpExp769033, ht := by decide },
  { original := ⟨61386, by norm_num⟩, p := 769039, hp := Block61184.hp769039, r := 529193, t := 40998, hrt := by decide, hc1 := Block61184.hc1769039, hpExp := Block61184.hpExp769039, ht := by decide },
  { original := ⟨61387, by norm_num⟩, p := 769057, hp := Block61184.hp769057, r := 347158, t := 56592, hrt := by decide, hc1 := Block61184.hc1769057, hpExp := Block61184.hpExp769057, ht := by decide },
  { original := ⟨61388, by norm_num⟩, p := 769073, hp := Block61184.hp769073, r := 386025, t := 141347, hrt := by decide, hc1 := Block61184.hc1769073, hpExp := Block61184.hpExp769073, ht := by decide },
  { original := ⟨61389, by norm_num⟩, p := 769081, hp := Block61184.hp769081, r := 13042, t := 610037, hrt := by decide, hc1 := Block61184.hc1769081, hpExp := Block61184.hpExp769081, ht := by decide },
  { original := ⟨61390, by norm_num⟩, p := 769091, hp := Block61184.hp769091, r := 155510, t := 755270, hrt := by decide, hc1 := Block61184.hc1769091, hpExp := Block61184.hpExp769091, ht := by decide },
  { original := ⟨61391, by norm_num⟩, p := 769117, hp := Block61184.hp769117, r := 307810, t := 594206, hrt := by decide, hc1 := Block61184.hc1769117, hpExp := Block61184.hpExp769117, ht := by decide },
  { original := ⟨61392, by norm_num⟩, p := 769123, hp := Block61184.hp769123, r := 384608, t := 384871, hrt := by decide, hc1 := Block61184.hc1769123, hpExp := Block61184.hpExp769123, ht := by decide },
  { original := ⟨61393, by norm_num⟩, p := 769123, hp := Block61184.hp769123, r := 705705, t := 391866, hrt := by decide, hc1 := Block61184.hc1769123, hpExp := Block61184.hpExp769123, ht := by decide },
  { original := ⟨61394, by norm_num⟩, p := 769123, hp := Block61184.hp769123, r := 739049, t := 761509, hrt := by decide, hc1 := Block61184.hc1769123, hpExp := Block61184.hpExp769123, ht := by decide },
  { original := ⟨61395, by norm_num⟩, p := 769151, hp := Block61184.hp769151, r := 31629, t := 393756, hrt := by decide, hc1 := Block61184.hc1769151, hpExp := Block61184.hpExp769151, ht := by decide },
  { original := ⟨61396, by norm_num⟩, p := 769159, hp := Block61184.hp769159, r := 708404, t := 345066, hrt := by decide, hc1 := Block61184.hc1769159, hpExp := Block61184.hpExp769159, ht := by decide },
  { original := ⟨61397, by norm_num⟩, p := 769169, hp := Block61184.hp769169, r := 723886, t := 268231, hrt := by decide, hc1 := Block61184.hc1769169, hpExp := Block61184.hpExp769169, ht := by decide },
  { original := ⟨61398, by norm_num⟩, p := 769207, hp := Block61184.hp769207, r := 41945, t := 687501, hrt := by decide, hc1 := Block61184.hc1769207, hpExp := Block61184.hpExp769207, ht := by decide },
  { original := ⟨61399, by norm_num⟩, p := 769207, hp := Block61184.hp769207, r := 602800, t := 596191, hrt := by decide, hc1 := Block61184.hc1769207, hpExp := Block61184.hpExp769207, ht := by decide },
  { original := ⟨61400, by norm_num⟩, p := 769207, hp := Block61184.hp769207, r := 719067, t := 254722, hrt := by decide, hc1 := Block61184.hc1769207, hpExp := Block61184.hpExp769207, ht := by decide },
  { original := ⟨61401, by norm_num⟩, p := 769231, hp := Block61184.hp769231, r := 120314, t := 85841, hrt := by decide, hc1 := Block61184.hc1769231, hpExp := Block61184.hpExp769231, ht := by decide },
  { original := ⟨61402, by norm_num⟩, p := 769243, hp := Block61184.hp769243, r := 669875, t := 223911, hrt := by decide, hc1 := Block61184.hc1769243, hpExp := Block61184.hpExp769243, ht := by decide },
  { original := ⟨61403, by norm_num⟩, p := 769259, hp := Block61184.hp769259, r := 50754, t := 193728, hrt := by decide, hc1 := Block61184.hc1769259, hpExp := Block61184.hpExp769259, ht := by decide },
  { original := ⟨61404, by norm_num⟩, p := 769259, hp := Block61184.hp769259, r := 480761, t := 654998, hrt := by decide, hc1 := Block61184.hc1769259, hpExp := Block61184.hpExp769259, ht := by decide },
  { original := ⟨61405, by norm_num⟩, p := 769259, hp := Block61184.hp769259, r := 543162, t := 689792, hrt := by decide, hc1 := Block61184.hc1769259, hpExp := Block61184.hpExp769259, ht := by decide },
  { original := ⟨61406, by norm_num⟩, p := 769273, hp := Block61184.hp769273, r := 334551, t := 612113, hrt := by decide, hc1 := Block61184.hc1769273, hpExp := Block61184.hpExp769273, ht := by decide },
  { original := ⟨61407, by norm_num⟩, p := 769297, hp := Block61184.hp769297, r := 174014, t := 484647, hrt := by decide, hc1 := Block61184.hc1769297, hpExp := Block61184.hpExp769297, ht := by decide },
  { original := ⟨61408, by norm_num⟩, p := 769297, hp := Block61184.hp769297, r := 244534, t := 760604, hrt := by decide, hc1 := Block61184.hc1769297, hpExp := Block61184.hpExp769297, ht := by decide },
  { original := ⟨61409, by norm_num⟩, p := 769297, hp := Block61184.hp769297, r := 345601, t := 293343, hrt := by decide, hc1 := Block61184.hc1769297, hpExp := Block61184.hpExp769297, ht := by decide },
  { original := ⟨61410, by norm_num⟩, p := 769309, hp := Block61184.hp769309, r := 440687, t := 606209, hrt := by decide, hc1 := Block61184.hc1769309, hpExp := Block61184.hpExp769309, ht := by decide },
  { original := ⟨61411, by norm_num⟩, p := 769309, hp := Block61184.hp769309, r := 556846, t := 296307, hrt := by decide, hc1 := Block61184.hc1769309, hpExp := Block61184.hpExp769309, ht := by decide },
  { original := ⟨61412, by norm_num⟩, p := 769309, hp := Block61184.hp769309, r := 710431, t := 636102, hrt := by decide, hc1 := Block61184.hc1769309, hpExp := Block61184.hpExp769309, ht := by decide },
  { original := ⟨61413, by norm_num⟩, p := 769339, hp := Block61184.hp769339, r := 583286, t := 695481, hrt := by decide, hc1 := Block61184.hc1769339, hpExp := Block61184.hpExp769339, ht := by decide },
  { original := ⟨61414, by norm_num⟩, p := 769357, hp := Block61184.hp769357, r := 4374, t := 674921, hrt := by decide, hc1 := Block61184.hc1769357, hpExp := Block61184.hpExp769357, ht := by decide },
  { original := ⟨61415, by norm_num⟩, p := 769357, hp := Block61184.hp769357, r := 38290, t := 725665, hrt := by decide, hc1 := Block61184.hc1769357, hpExp := Block61184.hpExp769357, ht := by decide },
  { original := ⟨61416, by norm_num⟩, p := 769357, hp := Block61184.hp769357, r := 420471, t := 138128, hrt := by decide, hc1 := Block61184.hc1769357, hpExp := Block61184.hpExp769357, ht := by decide },
  { original := ⟨61417, by norm_num⟩, p := 769421, hp := Block61184.hp769421, r := 318550, t := 529302, hrt := by decide, hc1 := Block61184.hc1769421, hpExp := Block61184.hpExp769421, ht := by decide },
  { original := ⟨61418, by norm_num⟩, p := 769423, hp := Block61184.hp769423, r := 563392, t := 751459, hrt := by decide, hc1 := Block61184.hc1769423, hpExp := Block61184.hpExp769423, ht := by decide },
  { original := ⟨61419, by norm_num⟩, p := 769429, hp := Block61184.hp769429, r := 183718, t := 298230, hrt := by decide, hc1 := Block61184.hc1769429, hpExp := Block61184.hpExp769429, ht := by decide },
  { original := ⟨61420, by norm_num⟩, p := 769429, hp := Block61184.hp769429, r := 378452, t := 119697, hrt := by decide, hc1 := Block61184.hc1769429, hpExp := Block61184.hpExp769429, ht := by decide },
  { original := ⟨61421, by norm_num⟩, p := 769429, hp := Block61184.hp769429, r := 684545, t := 351502, hrt := by decide, hc1 := Block61184.hc1769429, hpExp := Block61184.hpExp769429, ht := by decide },
  { original := ⟨61422, by norm_num⟩, p := 769453, hp := Block61184.hp769453, r := 159711, t := 484491, hrt := by decide, hc1 := Block61184.hc1769453, hpExp := Block61184.hpExp769453, ht := by decide },
  { original := ⟨61423, by norm_num⟩, p := 769459, hp := Block61184.hp769459, r := 252662, t := 747646, hrt := by decide, hc1 := Block61184.hc1769459, hpExp := Block61184.hpExp769459, ht := by decide },
  { original := ⟨61424, by norm_num⟩, p := 769463, hp := Block61184.hp769463, r := 117776, t := 256974, hrt := by decide, hc1 := Block61184.hc1769463, hpExp := Block61184.hpExp769463, ht := by decide },
  { original := ⟨61425, by norm_num⟩, p := 769463, hp := Block61184.hp769463, r := 143028, t := 412454, hrt := by decide, hc1 := Block61184.hc1769463, hpExp := Block61184.hpExp769463, ht := by decide },
  { original := ⟨61426, by norm_num⟩, p := 769463, hp := Block61184.hp769463, r := 518273, t := 100035, hrt := by decide, hc1 := Block61184.hc1769463, hpExp := Block61184.hpExp769463, ht := by decide },
  { original := ⟨61427, by norm_num⟩, p := 769469, hp := Block61184.hp769469, r := 18451, t := 319502, hrt := by decide, hc1 := Block61184.hc1769469, hpExp := Block61184.hpExp769469, ht := by decide },
  { original := ⟨61428, by norm_num⟩, p := 769469, hp := Block61184.hp769469, r := 45877, t := 437836, hrt := by decide, hc1 := Block61184.hc1769469, hpExp := Block61184.hpExp769469, ht := by decide },
  { original := ⟨61429, by norm_num⟩, p := 769469, hp := Block61184.hp769469, r := 59979, t := 12131, hrt := by decide, hc1 := Block61184.hc1769469, hpExp := Block61184.hpExp769469, ht := by decide },
  { original := ⟨61430, by norm_num⟩, p := 769487, hp := Block61184.hp769487, r := 395346, t := 450603, hrt := by decide, hc1 := Block61184.hc1769487, hpExp := Block61184.hpExp769487, ht := by decide },
  { original := ⟨61431, by norm_num⟩, p := 769541, hp := Block61184.hp769541, r := 72083, t := 663889, hrt := by decide, hc1 := Block61184.hc1769541, hpExp := Block61184.hpExp769541, ht := by decide },
  { original := ⟨61432, by norm_num⟩, p := 769547, hp := Block61184.hp769547, r := 308771, t := 656919, hrt := by decide, hc1 := Block61184.hc1769547, hpExp := Block61184.hpExp769547, ht := by decide },
  { original := ⟨61433, by norm_num⟩, p := 769577, hp := Block61184.hp769577, r := 681724, t := 711146, hrt := by decide, hc1 := Block61184.hc1769577, hpExp := Block61184.hpExp769577, ht := by decide },
  { original := ⟨61434, by norm_num⟩, p := 769579, hp := Block61184.hp769579, r := 579801, t := 685220, hrt := by decide, hc1 := Block61184.hc1769579, hpExp := Block61184.hpExp769579, ht := by decide },
  { original := ⟨61435, by norm_num⟩, p := 769589, hp := Block61184.hp769589, r := 230405, t := 533166, hrt := by decide, hc1 := Block61184.hc1769589, hpExp := Block61184.hpExp769589, ht := by decide },
  { original := ⟨61436, by norm_num⟩, p := 769589, hp := Block61184.hp769589, r := 633777, t := 246649, hrt := by decide, hc1 := Block61184.hc1769589, hpExp := Block61184.hpExp769589, ht := by decide },
  { original := ⟨61437, by norm_num⟩, p := 769589, hp := Block61184.hp769589, r := 646378, t := 759363, hrt := by decide, hc1 := Block61184.hc1769589, hpExp := Block61184.hpExp769589, ht := by decide },
  { original := ⟨61438, by norm_num⟩, p := 769591, hp := Block61184.hp769591, r := 576395, t := 189362, hrt := by decide, hc1 := Block61184.hc1769591, hpExp := Block61184.hpExp769591, ht := by decide },
  { original := ⟨61439, by norm_num⟩, p := 769597, hp := Block61184.hp769597, r := 398084, t := 21183, hrt := by decide, hc1 := Block61184.hc1769597, hpExp := Block61184.hpExp769597, ht := by decide },
  { original := ⟨61440, by norm_num⟩, p := 769597, hp := Block61184.hp769597, r := 544527, t := 41409, hrt := by decide, hc1 := Block61184.hc1769597, hpExp := Block61184.hpExp769597, ht := by decide },
  { original := ⟨61441, by norm_num⟩, p := 769597, hp := Block61184.hp769597, r := 611462, t := 707005, hrt := by decide, hc1 := Block61184.hc1769597, hpExp := Block61184.hpExp769597, ht := by decide },
  { original := ⟨61442, by norm_num⟩, p := 769619, hp := Block61184.hp769619, r := 187661, t := 503284, hrt := by decide, hc1 := Block61184.hc1769619, hpExp := Block61184.hpExp769619, ht := by decide },
  { original := ⟨61443, by norm_num⟩, p := 769627, hp := Block61184.hp769627, r := 130960, t := 278108, hrt := by decide, hc1 := Block61184.hc1769627, hpExp := Block61184.hpExp769627, ht := by decide },
  { original := ⟨61444, by norm_num⟩, p := 769627, hp := Block61184.hp769627, r := 316912, t := 727032, hrt := by decide, hc1 := Block61184.hc1769627, hpExp := Block61184.hpExp769627, ht := by decide },
  { original := ⟨61445, by norm_num⟩, p := 769627, hp := Block61184.hp769627, r := 381593, t := 534114, hrt := by decide, hc1 := Block61184.hc1769627, hpExp := Block61184.hpExp769627, ht := by decide },
  { original := ⟨61446, by norm_num⟩, p := 769661, hp := Block61184.hp769661, r := 95270, t := 294420, hrt := by decide, hc1 := Block61184.hc1769661, hpExp := Block61184.hpExp769661, ht := by decide },
  { original := ⟨61447, by norm_num⟩, p := 769663, hp := Block61184.hp769663, r := 150246, t := 532945, hrt := by decide, hc1 := Block61184.hc1769663, hpExp := Block61184.hpExp769663, ht := by decide },
  { original := ⟨61448, by norm_num⟩, p := 769673, hp := Block61184.hp769673, r := 139791, t := 516121, hrt := by decide, hc1 := Block61184.hc1769673, hpExp := Block61184.hpExp769673, ht := by decide },
  { original := ⟨61449, by norm_num⟩, p := 769673, hp := Block61184.hp769673, r := 237952, t := 734105, hrt := by decide, hc1 := Block61184.hc1769673, hpExp := Block61184.hpExp769673, ht := by decide },
  { original := ⟨61450, by norm_num⟩, p := 769673, hp := Block61184.hp769673, r := 307049, t := 289120, hrt := by decide, hc1 := Block61184.hc1769673, hpExp := Block61184.hpExp769673, ht := by decide },
  { original := ⟨61451, by norm_num⟩, p := 769723, hp := Block61184.hp769723, r := 198616, t := 37581, hrt := by decide, hc1 := Block61184.hc1769723, hpExp := Block61184.hpExp769723, ht := by decide },
  { original := ⟨61452, by norm_num⟩, p := 769729, hp := Block61184.hp769729, r := 307370, t := 337134, hrt := by decide, hc1 := Block61184.hc1769729, hpExp := Block61184.hpExp769729, ht := by decide },
  { original := ⟨61453, by norm_num⟩, p := 769729, hp := Block61184.hp769729, r := 425877, t := 460584, hrt := by decide, hc1 := Block61184.hc1769729, hpExp := Block61184.hpExp769729, ht := by decide },
  { original := ⟨61454, by norm_num⟩, p := 769729, hp := Block61184.hp769729, r := 480987, t := 741740, hrt := by decide, hc1 := Block61184.hc1769729, hpExp := Block61184.hpExp769729, ht := by decide },
  { original := ⟨61455, by norm_num⟩, p := 769733, hp := Block61184.hp769733, r := 735235, t := 232953, hrt := by decide, hc1 := Block61184.hc1769733, hpExp := Block61184.hpExp769733, ht := by decide },
  { original := ⟨61456, by norm_num⟩, p := 769739, hp := Block61184.hp769739, r := 65734, t := 689455, hrt := by decide, hc1 := Block61184.hc1769739, hpExp := Block61184.hpExp769739, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime61184 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert61184 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert61184_original : CertSeq 61184 cert61184 := by intro i; fin_cases i <;> rfl

theorem cert61184_rawRoot (i : Fin 256) : rawEval (cert61184 i).p (cert61184 i).r = 0 := by
  exact cert_rawRoot (cert61184 i)

@[simp] theorem prime61184_absNorm (i : Fin 256) :
    (prime61184 i).asIdeal.absNorm = (cert61184 i).p := by
  simp [prime61184]

@[simp] theorem prime61184_inertiaDeg (i : Fin 256) :
    (prime61184 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime61184]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert61184_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert61184_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61184_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61184_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
