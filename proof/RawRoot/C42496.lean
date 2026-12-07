import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block42496
theorem hp514621 : Nat.Prime 514621 := by norm_num
theorem hc1514621 : (K28Cubic.c1 : ZMod 514621) ≠ 0 := by decide
theorem hpExp514621 : ¬ 514621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514637 : Nat.Prime 514637 := by norm_num
theorem hc1514637 : (K28Cubic.c1 : ZMod 514637) ≠ 0 := by decide
theorem hpExp514637 : ¬ 514637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514639 : Nat.Prime 514639 := by norm_num
theorem hc1514639 : (K28Cubic.c1 : ZMod 514639) ≠ 0 := by decide
theorem hpExp514639 : ¬ 514639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514651 : Nat.Prime 514651 := by norm_num
theorem hc1514651 : (K28Cubic.c1 : ZMod 514651) ≠ 0 := by decide
theorem hpExp514651 : ¬ 514651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514669 : Nat.Prime 514669 := by norm_num
theorem hc1514669 : (K28Cubic.c1 : ZMod 514669) ≠ 0 := by decide
theorem hpExp514669 : ¬ 514669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514681 : Nat.Prime 514681 := by norm_num
theorem hc1514681 : (K28Cubic.c1 : ZMod 514681) ≠ 0 := by decide
theorem hpExp514681 : ¬ 514681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514711 : Nat.Prime 514711 := by norm_num
theorem hc1514711 : (K28Cubic.c1 : ZMod 514711) ≠ 0 := by decide
theorem hpExp514711 : ¬ 514711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514733 : Nat.Prime 514733 := by norm_num
theorem hc1514733 : (K28Cubic.c1 : ZMod 514733) ≠ 0 := by decide
theorem hpExp514733 : ¬ 514733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514739 : Nat.Prime 514739 := by norm_num
theorem hc1514739 : (K28Cubic.c1 : ZMod 514739) ≠ 0 := by decide
theorem hpExp514739 : ¬ 514739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514747 : Nat.Prime 514747 := by norm_num
theorem hc1514747 : (K28Cubic.c1 : ZMod 514747) ≠ 0 := by decide
theorem hpExp514747 : ¬ 514747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514751 : Nat.Prime 514751 := by norm_num
theorem hc1514751 : (K28Cubic.c1 : ZMod 514751) ≠ 0 := by decide
theorem hpExp514751 : ¬ 514751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514769 : Nat.Prime 514769 := by norm_num
theorem hc1514769 : (K28Cubic.c1 : ZMod 514769) ≠ 0 := by decide
theorem hpExp514769 : ¬ 514769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514819 : Nat.Prime 514819 := by norm_num
theorem hc1514819 : (K28Cubic.c1 : ZMod 514819) ≠ 0 := by decide
theorem hpExp514819 : ¬ 514819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514823 : Nat.Prime 514823 := by norm_num
theorem hc1514823 : (K28Cubic.c1 : ZMod 514823) ≠ 0 := by decide
theorem hpExp514823 : ¬ 514823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514847 : Nat.Prime 514847 := by norm_num
theorem hc1514847 : (K28Cubic.c1 : ZMod 514847) ≠ 0 := by decide
theorem hpExp514847 : ¬ 514847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514853 : Nat.Prime 514853 := by norm_num
theorem hc1514853 : (K28Cubic.c1 : ZMod 514853) ≠ 0 := by decide
theorem hpExp514853 : ¬ 514853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514867 : Nat.Prime 514867 := by norm_num
theorem hc1514867 : (K28Cubic.c1 : ZMod 514867) ≠ 0 := by decide
theorem hpExp514867 : ¬ 514867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514873 : Nat.Prime 514873 := by norm_num
theorem hc1514873 : (K28Cubic.c1 : ZMod 514873) ≠ 0 := by decide
theorem hpExp514873 : ¬ 514873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514933 : Nat.Prime 514933 := by norm_num
theorem hc1514933 : (K28Cubic.c1 : ZMod 514933) ≠ 0 := by decide
theorem hpExp514933 : ¬ 514933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514939 : Nat.Prime 514939 := by norm_num
theorem hc1514939 : (K28Cubic.c1 : ZMod 514939) ≠ 0 := by decide
theorem hpExp514939 : ¬ 514939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514949 : Nat.Prime 514949 := by norm_num
theorem hc1514949 : (K28Cubic.c1 : ZMod 514949) ≠ 0 := by decide
theorem hpExp514949 : ¬ 514949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514967 : Nat.Prime 514967 := by norm_num
theorem hc1514967 : (K28Cubic.c1 : ZMod 514967) ≠ 0 := by decide
theorem hpExp514967 : ¬ 514967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515089 : Nat.Prime 515089 := by norm_num
theorem hc1515089 : (K28Cubic.c1 : ZMod 515089) ≠ 0 := by decide
theorem hpExp515089 : ¬ 515089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515111 : Nat.Prime 515111 := by norm_num
theorem hc1515111 : (K28Cubic.c1 : ZMod 515111) ≠ 0 := by decide
theorem hpExp515111 : ¬ 515111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515149 : Nat.Prime 515149 := by norm_num
theorem hc1515149 : (K28Cubic.c1 : ZMod 515149) ≠ 0 := by decide
theorem hpExp515149 : ¬ 515149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515153 : Nat.Prime 515153 := by norm_num
theorem hc1515153 : (K28Cubic.c1 : ZMod 515153) ≠ 0 := by decide
theorem hpExp515153 : ¬ 515153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515173 : Nat.Prime 515173 := by norm_num
theorem hc1515173 : (K28Cubic.c1 : ZMod 515173) ≠ 0 := by decide
theorem hpExp515173 : ¬ 515173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515231 : Nat.Prime 515231 := by norm_num
theorem hc1515231 : (K28Cubic.c1 : ZMod 515231) ≠ 0 := by decide
theorem hpExp515231 : ¬ 515231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515233 : Nat.Prime 515233 := by norm_num
theorem hc1515233 : (K28Cubic.c1 : ZMod 515233) ≠ 0 := by decide
theorem hpExp515233 : ¬ 515233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515237 : Nat.Prime 515237 := by norm_num
theorem hc1515237 : (K28Cubic.c1 : ZMod 515237) ≠ 0 := by decide
theorem hpExp515237 : ¬ 515237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515293 : Nat.Prime 515293 := by norm_num
theorem hc1515293 : (K28Cubic.c1 : ZMod 515293) ≠ 0 := by decide
theorem hpExp515293 : ¬ 515293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515311 : Nat.Prime 515311 := by norm_num
theorem hc1515311 : (K28Cubic.c1 : ZMod 515311) ≠ 0 := by decide
theorem hpExp515311 : ¬ 515311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515323 : Nat.Prime 515323 := by norm_num
theorem hc1515323 : (K28Cubic.c1 : ZMod 515323) ≠ 0 := by decide
theorem hpExp515323 : ¬ 515323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515351 : Nat.Prime 515351 := by norm_num
theorem hc1515351 : (K28Cubic.c1 : ZMod 515351) ≠ 0 := by decide
theorem hpExp515351 : ¬ 515351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515357 : Nat.Prime 515357 := by norm_num
theorem hc1515357 : (K28Cubic.c1 : ZMod 515357) ≠ 0 := by decide
theorem hpExp515357 : ¬ 515357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515369 : Nat.Prime 515369 := by norm_num
theorem hc1515369 : (K28Cubic.c1 : ZMod 515369) ≠ 0 := by decide
theorem hpExp515369 : ¬ 515369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515377 : Nat.Prime 515377 := by norm_num
theorem hc1515377 : (K28Cubic.c1 : ZMod 515377) ≠ 0 := by decide
theorem hpExp515377 : ¬ 515377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515381 : Nat.Prime 515381 := by norm_num
theorem hc1515381 : (K28Cubic.c1 : ZMod 515381) ≠ 0 := by decide
theorem hpExp515381 : ¬ 515381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515401 : Nat.Prime 515401 := by norm_num
theorem hc1515401 : (K28Cubic.c1 : ZMod 515401) ≠ 0 := by decide
theorem hpExp515401 : ¬ 515401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515477 : Nat.Prime 515477 := by norm_num
theorem hc1515477 : (K28Cubic.c1 : ZMod 515477) ≠ 0 := by decide
theorem hpExp515477 : ¬ 515477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515539 : Nat.Prime 515539 := by norm_num
theorem hc1515539 : (K28Cubic.c1 : ZMod 515539) ≠ 0 := by decide
theorem hpExp515539 : ¬ 515539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515563 : Nat.Prime 515563 := by norm_num
theorem hc1515563 : (K28Cubic.c1 : ZMod 515563) ≠ 0 := by decide
theorem hpExp515563 : ¬ 515563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515579 : Nat.Prime 515579 := by norm_num
theorem hc1515579 : (K28Cubic.c1 : ZMod 515579) ≠ 0 := by decide
theorem hpExp515579 : ¬ 515579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515597 : Nat.Prime 515597 := by norm_num
theorem hc1515597 : (K28Cubic.c1 : ZMod 515597) ≠ 0 := by decide
theorem hpExp515597 : ¬ 515597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515611 : Nat.Prime 515611 := by norm_num
theorem hc1515611 : (K28Cubic.c1 : ZMod 515611) ≠ 0 := by decide
theorem hpExp515611 : ¬ 515611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515651 : Nat.Prime 515651 := by norm_num
theorem hc1515651 : (K28Cubic.c1 : ZMod 515651) ≠ 0 := by decide
theorem hpExp515651 : ¬ 515651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515663 : Nat.Prime 515663 := by norm_num
theorem hc1515663 : (K28Cubic.c1 : ZMod 515663) ≠ 0 := by decide
theorem hpExp515663 : ¬ 515663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515677 : Nat.Prime 515677 := by norm_num
theorem hc1515677 : (K28Cubic.c1 : ZMod 515677) ≠ 0 := by decide
theorem hpExp515677 : ¬ 515677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515693 : Nat.Prime 515693 := by norm_num
theorem hc1515693 : (K28Cubic.c1 : ZMod 515693) ≠ 0 := by decide
theorem hpExp515693 : ¬ 515693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515701 : Nat.Prime 515701 := by norm_num
theorem hc1515701 : (K28Cubic.c1 : ZMod 515701) ≠ 0 := by decide
theorem hpExp515701 : ¬ 515701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515741 : Nat.Prime 515741 := by norm_num
theorem hc1515741 : (K28Cubic.c1 : ZMod 515741) ≠ 0 := by decide
theorem hpExp515741 : ¬ 515741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515771 : Nat.Prime 515771 := by norm_num
theorem hc1515771 : (K28Cubic.c1 : ZMod 515771) ≠ 0 := by decide
theorem hpExp515771 : ¬ 515771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515773 : Nat.Prime 515773 := by norm_num
theorem hc1515773 : (K28Cubic.c1 : ZMod 515773) ≠ 0 := by decide
theorem hpExp515773 : ¬ 515773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515777 : Nat.Prime 515777 := by norm_num
theorem hc1515777 : (K28Cubic.c1 : ZMod 515777) ≠ 0 := by decide
theorem hpExp515777 : ¬ 515777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515783 : Nat.Prime 515783 := by norm_num
theorem hc1515783 : (K28Cubic.c1 : ZMod 515783) ≠ 0 := by decide
theorem hpExp515783 : ¬ 515783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515839 : Nat.Prime 515839 := by norm_num
theorem hc1515839 : (K28Cubic.c1 : ZMod 515839) ≠ 0 := by decide
theorem hpExp515839 : ¬ 515839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515843 : Nat.Prime 515843 := by norm_num
theorem hc1515843 : (K28Cubic.c1 : ZMod 515843) ≠ 0 := by decide
theorem hpExp515843 : ¬ 515843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515857 : Nat.Prime 515857 := by norm_num
theorem hc1515857 : (K28Cubic.c1 : ZMod 515857) ≠ 0 := by decide
theorem hpExp515857 : ¬ 515857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515861 : Nat.Prime 515861 := by norm_num
theorem hc1515861 : (K28Cubic.c1 : ZMod 515861) ≠ 0 := by decide
theorem hpExp515861 : ¬ 515861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515873 : Nat.Prime 515873 := by norm_num
theorem hc1515873 : (K28Cubic.c1 : ZMod 515873) ≠ 0 := by decide
theorem hpExp515873 : ¬ 515873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515887 : Nat.Prime 515887 := by norm_num
theorem hc1515887 : (K28Cubic.c1 : ZMod 515887) ≠ 0 := by decide
theorem hpExp515887 : ¬ 515887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515923 : Nat.Prime 515923 := by norm_num
theorem hc1515923 : (K28Cubic.c1 : ZMod 515923) ≠ 0 := by decide
theorem hpExp515923 : ¬ 515923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515941 : Nat.Prime 515941 := by norm_num
theorem hc1515941 : (K28Cubic.c1 : ZMod 515941) ≠ 0 := by decide
theorem hpExp515941 : ¬ 515941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515951 : Nat.Prime 515951 := by norm_num
theorem hc1515951 : (K28Cubic.c1 : ZMod 515951) ≠ 0 := by decide
theorem hpExp515951 : ¬ 515951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515969 : Nat.Prime 515969 := by norm_num
theorem hc1515969 : (K28Cubic.c1 : ZMod 515969) ≠ 0 := by decide
theorem hpExp515969 : ¬ 515969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp515993 : Nat.Prime 515993 := by norm_num
theorem hc1515993 : (K28Cubic.c1 : ZMod 515993) ≠ 0 := by decide
theorem hpExp515993 : ¬ 515993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 515993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516017 : Nat.Prime 516017 := by norm_num
theorem hc1516017 : (K28Cubic.c1 : ZMod 516017) ≠ 0 := by decide
theorem hpExp516017 : ¬ 516017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516049 : Nat.Prime 516049 := by norm_num
theorem hc1516049 : (K28Cubic.c1 : ZMod 516049) ≠ 0 := by decide
theorem hpExp516049 : ¬ 516049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516053 : Nat.Prime 516053 := by norm_num
theorem hc1516053 : (K28Cubic.c1 : ZMod 516053) ≠ 0 := by decide
theorem hpExp516053 : ¬ 516053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516091 : Nat.Prime 516091 := by norm_num
theorem hc1516091 : (K28Cubic.c1 : ZMod 516091) ≠ 0 := by decide
theorem hpExp516091 : ¬ 516091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516127 : Nat.Prime 516127 := by norm_num
theorem hc1516127 : (K28Cubic.c1 : ZMod 516127) ≠ 0 := by decide
theorem hpExp516127 : ¬ 516127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516157 : Nat.Prime 516157 := by norm_num
theorem hc1516157 : (K28Cubic.c1 : ZMod 516157) ≠ 0 := by decide
theorem hpExp516157 : ¬ 516157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516163 : Nat.Prime 516163 := by norm_num
theorem hc1516163 : (K28Cubic.c1 : ZMod 516163) ≠ 0 := by decide
theorem hpExp516163 : ¬ 516163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516169 : Nat.Prime 516169 := by norm_num
theorem hc1516169 : (K28Cubic.c1 : ZMod 516169) ≠ 0 := by decide
theorem hpExp516169 : ¬ 516169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516193 : Nat.Prime 516193 := by norm_num
theorem hc1516193 : (K28Cubic.c1 : ZMod 516193) ≠ 0 := by decide
theorem hpExp516193 : ¬ 516193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516199 : Nat.Prime 516199 := by norm_num
theorem hc1516199 : (K28Cubic.c1 : ZMod 516199) ≠ 0 := by decide
theorem hpExp516199 : ¬ 516199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516209 : Nat.Prime 516209 := by norm_num
theorem hc1516209 : (K28Cubic.c1 : ZMod 516209) ≠ 0 := by decide
theorem hpExp516209 : ¬ 516209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516223 : Nat.Prime 516223 := by norm_num
theorem hc1516223 : (K28Cubic.c1 : ZMod 516223) ≠ 0 := by decide
theorem hpExp516223 : ¬ 516223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516227 : Nat.Prime 516227 := by norm_num
theorem hc1516227 : (K28Cubic.c1 : ZMod 516227) ≠ 0 := by decide
theorem hpExp516227 : ¬ 516227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516233 : Nat.Prime 516233 := by norm_num
theorem hc1516233 : (K28Cubic.c1 : ZMod 516233) ≠ 0 := by decide
theorem hpExp516233 : ¬ 516233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516247 : Nat.Prime 516247 := by norm_num
theorem hc1516247 : (K28Cubic.c1 : ZMod 516247) ≠ 0 := by decide
theorem hpExp516247 : ¬ 516247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516253 : Nat.Prime 516253 := by norm_num
theorem hc1516253 : (K28Cubic.c1 : ZMod 516253) ≠ 0 := by decide
theorem hpExp516253 : ¬ 516253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516277 : Nat.Prime 516277 := by norm_num
theorem hc1516277 : (K28Cubic.c1 : ZMod 516277) ≠ 0 := by decide
theorem hpExp516277 : ¬ 516277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516293 : Nat.Prime 516293 := by norm_num
theorem hc1516293 : (K28Cubic.c1 : ZMod 516293) ≠ 0 := by decide
theorem hpExp516293 : ¬ 516293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516319 : Nat.Prime 516319 := by norm_num
theorem hc1516319 : (K28Cubic.c1 : ZMod 516319) ≠ 0 := by decide
theorem hpExp516319 : ¬ 516319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516349 : Nat.Prime 516349 := by norm_num
theorem hc1516349 : (K28Cubic.c1 : ZMod 516349) ≠ 0 := by decide
theorem hpExp516349 : ¬ 516349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516359 : Nat.Prime 516359 := by norm_num
theorem hc1516359 : (K28Cubic.c1 : ZMod 516359) ≠ 0 := by decide
theorem hpExp516359 : ¬ 516359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516361 : Nat.Prime 516361 := by norm_num
theorem hc1516361 : (K28Cubic.c1 : ZMod 516361) ≠ 0 := by decide
theorem hpExp516361 : ¬ 516361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516371 : Nat.Prime 516371 := by norm_num
theorem hc1516371 : (K28Cubic.c1 : ZMod 516371) ≠ 0 := by decide
theorem hpExp516371 : ¬ 516371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516377 : Nat.Prime 516377 := by norm_num
theorem hc1516377 : (K28Cubic.c1 : ZMod 516377) ≠ 0 := by decide
theorem hpExp516377 : ¬ 516377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516391 : Nat.Prime 516391 := by norm_num
theorem hc1516391 : (K28Cubic.c1 : ZMod 516391) ≠ 0 := by decide
theorem hpExp516391 : ¬ 516391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516407 : Nat.Prime 516407 := by norm_num
theorem hc1516407 : (K28Cubic.c1 : ZMod 516407) ≠ 0 := by decide
theorem hpExp516407 : ¬ 516407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516431 : Nat.Prime 516431 := by norm_num
theorem hc1516431 : (K28Cubic.c1 : ZMod 516431) ≠ 0 := by decide
theorem hpExp516431 : ¬ 516431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516433 : Nat.Prime 516433 := by norm_num
theorem hc1516433 : (K28Cubic.c1 : ZMod 516433) ≠ 0 := by decide
theorem hpExp516433 : ¬ 516433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516437 : Nat.Prime 516437 := by norm_num
theorem hc1516437 : (K28Cubic.c1 : ZMod 516437) ≠ 0 := by decide
theorem hpExp516437 : ¬ 516437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516449 : Nat.Prime 516449 := by norm_num
theorem hc1516449 : (K28Cubic.c1 : ZMod 516449) ≠ 0 := by decide
theorem hpExp516449 : ¬ 516449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516457 : Nat.Prime 516457 := by norm_num
theorem hc1516457 : (K28Cubic.c1 : ZMod 516457) ≠ 0 := by decide
theorem hpExp516457 : ¬ 516457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516469 : Nat.Prime 516469 := by norm_num
theorem hc1516469 : (K28Cubic.c1 : ZMod 516469) ≠ 0 := by decide
theorem hpExp516469 : ¬ 516469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516493 : Nat.Prime 516493 := by norm_num
theorem hc1516493 : (K28Cubic.c1 : ZMod 516493) ≠ 0 := by decide
theorem hpExp516493 : ¬ 516493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516517 : Nat.Prime 516517 := by norm_num
theorem hc1516517 : (K28Cubic.c1 : ZMod 516517) ≠ 0 := by decide
theorem hpExp516517 : ¬ 516517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516521 : Nat.Prime 516521 := by norm_num
theorem hc1516521 : (K28Cubic.c1 : ZMod 516521) ≠ 0 := by decide
theorem hpExp516521 : ¬ 516521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516541 : Nat.Prime 516541 := by norm_num
theorem hc1516541 : (K28Cubic.c1 : ZMod 516541) ≠ 0 := by decide
theorem hpExp516541 : ¬ 516541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516563 : Nat.Prime 516563 := by norm_num
theorem hc1516563 : (K28Cubic.c1 : ZMod 516563) ≠ 0 := by decide
theorem hpExp516563 : ¬ 516563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516587 : Nat.Prime 516587 := by norm_num
theorem hc1516587 : (K28Cubic.c1 : ZMod 516587) ≠ 0 := by decide
theorem hpExp516587 : ¬ 516587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516589 : Nat.Prime 516589 := by norm_num
theorem hc1516589 : (K28Cubic.c1 : ZMod 516589) ≠ 0 := by decide
theorem hpExp516589 : ¬ 516589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516599 : Nat.Prime 516599 := by norm_num
theorem hc1516599 : (K28Cubic.c1 : ZMod 516599) ≠ 0 := by decide
theorem hpExp516599 : ¬ 516599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516611 : Nat.Prime 516611 := by norm_num
theorem hc1516611 : (K28Cubic.c1 : ZMod 516611) ≠ 0 := by decide
theorem hpExp516611 : ¬ 516611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516617 : Nat.Prime 516617 := by norm_num
theorem hc1516617 : (K28Cubic.c1 : ZMod 516617) ≠ 0 := by decide
theorem hpExp516617 : ¬ 516617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516619 : Nat.Prime 516619 := by norm_num
theorem hc1516619 : (K28Cubic.c1 : ZMod 516619) ≠ 0 := by decide
theorem hpExp516619 : ¬ 516619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516623 : Nat.Prime 516623 := by norm_num
theorem hc1516623 : (K28Cubic.c1 : ZMod 516623) ≠ 0 := by decide
theorem hpExp516623 : ¬ 516623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516643 : Nat.Prime 516643 := by norm_num
theorem hc1516643 : (K28Cubic.c1 : ZMod 516643) ≠ 0 := by decide
theorem hpExp516643 : ¬ 516643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516689 : Nat.Prime 516689 := by norm_num
theorem hc1516689 : (K28Cubic.c1 : ZMod 516689) ≠ 0 := by decide
theorem hpExp516689 : ¬ 516689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516709 : Nat.Prime 516709 := by norm_num
theorem hc1516709 : (K28Cubic.c1 : ZMod 516709) ≠ 0 := by decide
theorem hpExp516709 : ¬ 516709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516713 : Nat.Prime 516713 := by norm_num
theorem hc1516713 : (K28Cubic.c1 : ZMod 516713) ≠ 0 := by decide
theorem hpExp516713 : ¬ 516713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516821 : Nat.Prime 516821 := by norm_num
theorem hc1516821 : (K28Cubic.c1 : ZMod 516821) ≠ 0 := by decide
theorem hpExp516821 : ¬ 516821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516829 : Nat.Prime 516829 := by norm_num
theorem hc1516829 : (K28Cubic.c1 : ZMod 516829) ≠ 0 := by decide
theorem hpExp516829 : ¬ 516829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516839 : Nat.Prime 516839 := by norm_num
theorem hc1516839 : (K28Cubic.c1 : ZMod 516839) ≠ 0 := by decide
theorem hpExp516839 : ¬ 516839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516877 : Nat.Prime 516877 := by norm_num
theorem hc1516877 : (K28Cubic.c1 : ZMod 516877) ≠ 0 := by decide
theorem hpExp516877 : ¬ 516877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516883 : Nat.Prime 516883 := by norm_num
theorem hc1516883 : (K28Cubic.c1 : ZMod 516883) ≠ 0 := by decide
theorem hpExp516883 : ¬ 516883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516949 : Nat.Prime 516949 := by norm_num
theorem hc1516949 : (K28Cubic.c1 : ZMod 516949) ≠ 0 := by decide
theorem hpExp516949 : ¬ 516949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516959 : Nat.Prime 516959 := by norm_num
theorem hc1516959 : (K28Cubic.c1 : ZMod 516959) ≠ 0 := by decide
theorem hpExp516959 : ¬ 516959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516973 : Nat.Prime 516973 := by norm_num
theorem hc1516973 : (K28Cubic.c1 : ZMod 516973) ≠ 0 := by decide
theorem hpExp516973 : ¬ 516973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516977 : Nat.Prime 516977 := by norm_num
theorem hc1516977 : (K28Cubic.c1 : ZMod 516977) ≠ 0 := by decide
theorem hpExp516977 : ¬ 516977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp516991 : Nat.Prime 516991 := by norm_num
theorem hc1516991 : (K28Cubic.c1 : ZMod 516991) ≠ 0 := by decide
theorem hpExp516991 : ¬ 516991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 516991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517043 : Nat.Prime 517043 := by norm_num
theorem hc1517043 : (K28Cubic.c1 : ZMod 517043) ≠ 0 := by decide
theorem hpExp517043 : ¬ 517043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517061 : Nat.Prime 517061 := by norm_num
theorem hc1517061 : (K28Cubic.c1 : ZMod 517061) ≠ 0 := by decide
theorem hpExp517061 : ¬ 517061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517067 : Nat.Prime 517067 := by norm_num
theorem hc1517067 : (K28Cubic.c1 : ZMod 517067) ≠ 0 := by decide
theorem hpExp517067 : ¬ 517067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517079 : Nat.Prime 517079 := by norm_num
theorem hc1517079 : (K28Cubic.c1 : ZMod 517079) ≠ 0 := by decide
theorem hpExp517079 : ¬ 517079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517087 : Nat.Prime 517087 := by norm_num
theorem hc1517087 : (K28Cubic.c1 : ZMod 517087) ≠ 0 := by decide
theorem hpExp517087 : ¬ 517087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517091 : Nat.Prime 517091 := by norm_num
theorem hc1517091 : (K28Cubic.c1 : ZMod 517091) ≠ 0 := by decide
theorem hpExp517091 : ¬ 517091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517129 : Nat.Prime 517129 := by norm_num
theorem hc1517129 : (K28Cubic.c1 : ZMod 517129) ≠ 0 := by decide
theorem hpExp517129 : ¬ 517129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517151 : Nat.Prime 517151 := by norm_num
theorem hc1517151 : (K28Cubic.c1 : ZMod 517151) ≠ 0 := by decide
theorem hpExp517151 : ¬ 517151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517169 : Nat.Prime 517169 := by norm_num
theorem hc1517169 : (K28Cubic.c1 : ZMod 517169) ≠ 0 := by decide
theorem hpExp517169 : ¬ 517169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517177 : Nat.Prime 517177 := by norm_num
theorem hc1517177 : (K28Cubic.c1 : ZMod 517177) ≠ 0 := by decide
theorem hpExp517177 : ¬ 517177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517183 : Nat.Prime 517183 := by norm_num
theorem hc1517183 : (K28Cubic.c1 : ZMod 517183) ≠ 0 := by decide
theorem hpExp517183 : ¬ 517183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517217 : Nat.Prime 517217 := by norm_num
theorem hc1517217 : (K28Cubic.c1 : ZMod 517217) ≠ 0 := by decide
theorem hpExp517217 : ¬ 517217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517241 : Nat.Prime 517241 := by norm_num
theorem hc1517241 : (K28Cubic.c1 : ZMod 517241) ≠ 0 := by decide
theorem hpExp517241 : ¬ 517241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517243 : Nat.Prime 517243 := by norm_num
theorem hc1517243 : (K28Cubic.c1 : ZMod 517243) ≠ 0 := by decide
theorem hpExp517243 : ¬ 517243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517249 : Nat.Prime 517249 := by norm_num
theorem hc1517249 : (K28Cubic.c1 : ZMod 517249) ≠ 0 := by decide
theorem hpExp517249 : ¬ 517249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517289 : Nat.Prime 517289 := by norm_num
theorem hc1517289 : (K28Cubic.c1 : ZMod 517289) ≠ 0 := by decide
theorem hpExp517289 : ¬ 517289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517303 : Nat.Prime 517303 := by norm_num
theorem hc1517303 : (K28Cubic.c1 : ZMod 517303) ≠ 0 := by decide
theorem hpExp517303 : ¬ 517303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517343 : Nat.Prime 517343 := by norm_num
theorem hc1517343 : (K28Cubic.c1 : ZMod 517343) ≠ 0 := by decide
theorem hpExp517343 : ¬ 517343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517367 : Nat.Prime 517367 := by norm_num
theorem hc1517367 : (K28Cubic.c1 : ZMod 517367) ≠ 0 := by decide
theorem hpExp517367 : ¬ 517367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517373 : Nat.Prime 517373 := by norm_num
theorem hc1517373 : (K28Cubic.c1 : ZMod 517373) ≠ 0 := by decide
theorem hpExp517373 : ¬ 517373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517393 : Nat.Prime 517393 := by norm_num
theorem hc1517393 : (K28Cubic.c1 : ZMod 517393) ≠ 0 := by decide
theorem hpExp517393 : ¬ 517393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517399 : Nat.Prime 517399 := by norm_num
theorem hc1517399 : (K28Cubic.c1 : ZMod 517399) ≠ 0 := by decide
theorem hpExp517399 : ¬ 517399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517403 : Nat.Prime 517403 := by norm_num
theorem hc1517403 : (K28Cubic.c1 : ZMod 517403) ≠ 0 := by decide
theorem hpExp517403 : ¬ 517403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517411 : Nat.Prime 517411 := by norm_num
theorem hc1517411 : (K28Cubic.c1 : ZMod 517411) ≠ 0 := by decide
theorem hpExp517411 : ¬ 517411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517417 : Nat.Prime 517417 := by norm_num
theorem hc1517417 : (K28Cubic.c1 : ZMod 517417) ≠ 0 := by decide
theorem hpExp517417 : ¬ 517417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517457 : Nat.Prime 517457 := by norm_num
theorem hc1517457 : (K28Cubic.c1 : ZMod 517457) ≠ 0 := by decide
theorem hpExp517457 : ¬ 517457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517459 : Nat.Prime 517459 := by norm_num
theorem hc1517459 : (K28Cubic.c1 : ZMod 517459) ≠ 0 := by decide
theorem hpExp517459 : ¬ 517459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517469 : Nat.Prime 517469 := by norm_num
theorem hc1517469 : (K28Cubic.c1 : ZMod 517469) ≠ 0 := by decide
theorem hpExp517469 : ¬ 517469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517471 : Nat.Prime 517471 := by norm_num
theorem hc1517471 : (K28Cubic.c1 : ZMod 517471) ≠ 0 := by decide
theorem hpExp517471 : ¬ 517471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517481 : Nat.Prime 517481 := by norm_num
theorem hc1517481 : (K28Cubic.c1 : ZMod 517481) ≠ 0 := by decide
theorem hpExp517481 : ¬ 517481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517507 : Nat.Prime 517507 := by norm_num
theorem hc1517507 : (K28Cubic.c1 : ZMod 517507) ≠ 0 := by decide
theorem hpExp517507 : ¬ 517507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517511 : Nat.Prime 517511 := by norm_num
theorem hc1517511 : (K28Cubic.c1 : ZMod 517511) ≠ 0 := by decide
theorem hpExp517511 : ¬ 517511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517513 : Nat.Prime 517513 := by norm_num
theorem hc1517513 : (K28Cubic.c1 : ZMod 517513) ≠ 0 := by decide
theorem hpExp517513 : ¬ 517513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517547 : Nat.Prime 517547 := by norm_num
theorem hc1517547 : (K28Cubic.c1 : ZMod 517547) ≠ 0 := by decide
theorem hpExp517547 : ¬ 517547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517549 : Nat.Prime 517549 := by norm_num
theorem hc1517549 : (K28Cubic.c1 : ZMod 517549) ≠ 0 := by decide
theorem hpExp517549 : ¬ 517549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517553 : Nat.Prime 517553 := by norm_num
theorem hc1517553 : (K28Cubic.c1 : ZMod 517553) ≠ 0 := by decide
theorem hpExp517553 : ¬ 517553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517571 : Nat.Prime 517571 := by norm_num
theorem hc1517571 : (K28Cubic.c1 : ZMod 517571) ≠ 0 := by decide
theorem hpExp517571 : ¬ 517571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517577 : Nat.Prime 517577 := by norm_num
theorem hc1517577 : (K28Cubic.c1 : ZMod 517577) ≠ 0 := by decide
theorem hpExp517577 : ¬ 517577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517603 : Nat.Prime 517603 := by norm_num
theorem hc1517603 : (K28Cubic.c1 : ZMod 517603) ≠ 0 := by decide
theorem hpExp517603 : ¬ 517603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517613 : Nat.Prime 517613 := by norm_num
theorem hc1517613 : (K28Cubic.c1 : ZMod 517613) ≠ 0 := by decide
theorem hpExp517613 : ¬ 517613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517619 : Nat.Prime 517619 := by norm_num
theorem hc1517619 : (K28Cubic.c1 : ZMod 517619) ≠ 0 := by decide
theorem hpExp517619 : ¬ 517619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517637 : Nat.Prime 517637 := by norm_num
theorem hc1517637 : (K28Cubic.c1 : ZMod 517637) ≠ 0 := by decide
theorem hpExp517637 : ¬ 517637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517711 : Nat.Prime 517711 := by norm_num
theorem hc1517711 : (K28Cubic.c1 : ZMod 517711) ≠ 0 := by decide
theorem hpExp517711 : ¬ 517711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517717 : Nat.Prime 517717 := by norm_num
theorem hc1517717 : (K28Cubic.c1 : ZMod 517717) ≠ 0 := by decide
theorem hpExp517717 : ¬ 517717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block42496

/-- Raw-root certificates 42496 through 42751; original columns are stored explicitly. -/
def cert42496 : Fin 256 → RootCert := ![
  { original := ⟨42513, by norm_num⟩, p := 514621, hp := Block42496.hp514621, r := 178638, t := 72144, hrt := by decide, hc1 := Block42496.hc1514621, hpExp := Block42496.hpExp514621, ht := by decide },
  { original := ⟨42514, by norm_num⟩, p := 514637, hp := Block42496.hp514637, r := 75416, t := 52723, hrt := by decide, hc1 := Block42496.hc1514637, hpExp := Block42496.hpExp514637, ht := by decide },
  { original := ⟨42515, by norm_num⟩, p := 514637, hp := Block42496.hp514637, r := 88833, t := 154556, hrt := by decide, hc1 := Block42496.hc1514637, hpExp := Block42496.hpExp514637, ht := by decide },
  { original := ⟨42516, by norm_num⟩, p := 514637, hp := Block42496.hp514637, r := 208054, t := 307358, hrt := by decide, hc1 := Block42496.hc1514637, hpExp := Block42496.hpExp514637, ht := by decide },
  { original := ⟨42517, by norm_num⟩, p := 514639, hp := Block42496.hp514639, r := 180994, t := 161041, hrt := by decide, hc1 := Block42496.hc1514639, hpExp := Block42496.hpExp514639, ht := by decide },
  { original := ⟨42518, by norm_num⟩, p := 514651, hp := Block42496.hp514651, r := 72253, t := 201271, hrt := by decide, hc1 := Block42496.hc1514651, hpExp := Block42496.hpExp514651, ht := by decide },
  { original := ⟨42519, by norm_num⟩, p := 514669, hp := Block42496.hp514669, r := 501152, t := 113894, hrt := by decide, hc1 := Block42496.hc1514669, hpExp := Block42496.hpExp514669, ht := by decide },
  { original := ⟨42520, by norm_num⟩, p := 514681, hp := Block42496.hp514681, r := 308197, t := 106405, hrt := by decide, hc1 := Block42496.hc1514681, hpExp := Block42496.hpExp514681, ht := by decide },
  { original := ⟨42521, by norm_num⟩, p := 514711, hp := Block42496.hp514711, r := 140774, t := 297554, hrt := by decide, hc1 := Block42496.hc1514711, hpExp := Block42496.hpExp514711, ht := by decide },
  { original := ⟨42522, by norm_num⟩, p := 514733, hp := Block42496.hp514733, r := 383982, t := 27585, hrt := by decide, hc1 := Block42496.hc1514733, hpExp := Block42496.hpExp514733, ht := by decide },
  { original := ⟨42523, by norm_num⟩, p := 514739, hp := Block42496.hp514739, r := 500351, t := 66704, hrt := by decide, hc1 := Block42496.hc1514739, hpExp := Block42496.hpExp514739, ht := by decide },
  { original := ⟨42524, by norm_num⟩, p := 514747, hp := Block42496.hp514747, r := 41031, t := 105363, hrt := by decide, hc1 := Block42496.hc1514747, hpExp := Block42496.hpExp514747, ht := by decide },
  { original := ⟨42525, by norm_num⟩, p := 514747, hp := Block42496.hp514747, r := 135040, t := 153176, hrt := by decide, hc1 := Block42496.hc1514747, hpExp := Block42496.hpExp514747, ht := by decide },
  { original := ⟨42526, by norm_num⟩, p := 514747, hp := Block42496.hp514747, r := 326380, t := 256208, hrt := by decide, hc1 := Block42496.hc1514747, hpExp := Block42496.hpExp514747, ht := by decide },
  { original := ⟨42527, by norm_num⟩, p := 514751, hp := Block42496.hp514751, r := 20184, t := 254523, hrt := by decide, hc1 := Block42496.hc1514751, hpExp := Block42496.hpExp514751, ht := by decide },
  { original := ⟨42528, by norm_num⟩, p := 514769, hp := Block42496.hp514769, r := 281360, t := 411211, hrt := by decide, hc1 := Block42496.hc1514769, hpExp := Block42496.hpExp514769, ht := by decide },
  { original := ⟨42529, by norm_num⟩, p := 514819, hp := Block42496.hp514819, r := 179698, t := 46548, hrt := by decide, hc1 := Block42496.hc1514819, hpExp := Block42496.hpExp514819, ht := by decide },
  { original := ⟨42530, by norm_num⟩, p := 514823, hp := Block42496.hp514823, r := 407908, t := 116642, hrt := by decide, hc1 := Block42496.hc1514823, hpExp := Block42496.hpExp514823, ht := by decide },
  { original := ⟨42531, by norm_num⟩, p := 514847, hp := Block42496.hp514847, r := 508029, t := 294091, hrt := by decide, hc1 := Block42496.hc1514847, hpExp := Block42496.hpExp514847, ht := by decide },
  { original := ⟨42532, by norm_num⟩, p := 514853, hp := Block42496.hp514853, r := 471940, t := 427660, hrt := by decide, hc1 := Block42496.hc1514853, hpExp := Block42496.hpExp514853, ht := by decide },
  { original := ⟨42533, by norm_num⟩, p := 514867, hp := Block42496.hp514867, r := 401489, t := 352600, hrt := by decide, hc1 := Block42496.hc1514867, hpExp := Block42496.hpExp514867, ht := by decide },
  { original := ⟨42534, by norm_num⟩, p := 514873, hp := Block42496.hp514873, r := 273859, t := 237104, hrt := by decide, hc1 := Block42496.hc1514873, hpExp := Block42496.hpExp514873, ht := by decide },
  { original := ⟨42535, by norm_num⟩, p := 514933, hp := Block42496.hp514933, r := 158075, t := 325350, hrt := by decide, hc1 := Block42496.hc1514933, hpExp := Block42496.hpExp514933, ht := by decide },
  { original := ⟨42536, by norm_num⟩, p := 514933, hp := Block42496.hp514933, r := 374254, t := 161968, hrt := by decide, hc1 := Block42496.hc1514933, hpExp := Block42496.hpExp514933, ht := by decide },
  { original := ⟨42537, by norm_num⟩, p := 514933, hp := Block42496.hp514933, r := 433812, t := 27615, hrt := by decide, hc1 := Block42496.hc1514933, hpExp := Block42496.hpExp514933, ht := by decide },
  { original := ⟨42538, by norm_num⟩, p := 514939, hp := Block42496.hp514939, r := 143841, t := 436534, hrt := by decide, hc1 := Block42496.hc1514939, hpExp := Block42496.hpExp514939, ht := by decide },
  { original := ⟨42539, by norm_num⟩, p := 514939, hp := Block42496.hp514939, r := 353395, t := 324483, hrt := by decide, hc1 := Block42496.hc1514939, hpExp := Block42496.hpExp514939, ht := by decide },
  { original := ⟨42540, by norm_num⟩, p := 514939, hp := Block42496.hp514939, r := 465717, t := 268861, hrt := by decide, hc1 := Block42496.hc1514939, hpExp := Block42496.hpExp514939, ht := by decide },
  { original := ⟨42541, by norm_num⟩, p := 514949, hp := Block42496.hp514949, r := 119618, t := 174500, hrt := by decide, hc1 := Block42496.hc1514949, hpExp := Block42496.hpExp514949, ht := by decide },
  { original := ⟨42542, by norm_num⟩, p := 514967, hp := Block42496.hp514967, r := 49102, t := 242492, hrt := by decide, hc1 := Block42496.hc1514967, hpExp := Block42496.hpExp514967, ht := by decide },
  { original := ⟨42543, by norm_num⟩, p := 514967, hp := Block42496.hp514967, r := 263173, t := 24572, hrt := by decide, hc1 := Block42496.hc1514967, hpExp := Block42496.hpExp514967, ht := by decide },
  { original := ⟨42544, by norm_num⟩, p := 514967, hp := Block42496.hp514967, r := 465749, t := 247903, hrt := by decide, hc1 := Block42496.hc1514967, hpExp := Block42496.hpExp514967, ht := by decide },
  { original := ⟨42545, by norm_num⟩, p := 515089, hp := Block42496.hp515089, r := 231908, t := 114692, hrt := by decide, hc1 := Block42496.hc1515089, hpExp := Block42496.hpExp515089, ht := by decide },
  { original := ⟨42546, by norm_num⟩, p := 515111, hp := Block42496.hp515111, r := 470355, t := 216449, hrt := by decide, hc1 := Block42496.hc1515111, hpExp := Block42496.hpExp515111, ht := by decide },
  { original := ⟨42547, by norm_num⟩, p := 515149, hp := Block42496.hp515149, r := 41890, t := 54724, hrt := by decide, hc1 := Block42496.hc1515149, hpExp := Block42496.hpExp515149, ht := by decide },
  { original := ⟨42548, by norm_num⟩, p := 515153, hp := Block42496.hp515153, r := 97434, t := 384325, hrt := by decide, hc1 := Block42496.hc1515153, hpExp := Block42496.hpExp515153, ht := by decide },
  { original := ⟨42549, by norm_num⟩, p := 515153, hp := Block42496.hp515153, r := 245743, t := 312080, hrt := by decide, hc1 := Block42496.hc1515153, hpExp := Block42496.hpExp515153, ht := by decide },
  { original := ⟨42550, by norm_num⟩, p := 515153, hp := Block42496.hp515153, r := 426511, t := 333901, hrt := by decide, hc1 := Block42496.hc1515153, hpExp := Block42496.hpExp515153, ht := by decide },
  { original := ⟨42551, by norm_num⟩, p := 515173, hp := Block42496.hp515173, r := 279323, t := 402168, hrt := by decide, hc1 := Block42496.hc1515173, hpExp := Block42496.hpExp515173, ht := by decide },
  { original := ⟨42552, by norm_num⟩, p := 515231, hp := Block42496.hp515231, r := 515036, t := 495469, hrt := by decide, hc1 := Block42496.hc1515231, hpExp := Block42496.hpExp515231, ht := by decide },
  { original := ⟨42553, by norm_num⟩, p := 515233, hp := Block42496.hp515233, r := 79119, t := 96233, hrt := by decide, hc1 := Block42496.hc1515233, hpExp := Block42496.hpExp515233, ht := by decide },
  { original := ⟨42554, by norm_num⟩, p := 515233, hp := Block42496.hp515233, r := 189181, t := 337705, hrt := by decide, hc1 := Block42496.hc1515233, hpExp := Block42496.hpExp515233, ht := by decide },
  { original := ⟨42555, by norm_num⟩, p := 515233, hp := Block42496.hp515233, r := 234635, t := 81295, hrt := by decide, hc1 := Block42496.hc1515233, hpExp := Block42496.hpExp515233, ht := by decide },
  { original := ⟨42556, by norm_num⟩, p := 515237, hp := Block42496.hp515237, r := 258196, t := 440581, hrt := by decide, hc1 := Block42496.hc1515237, hpExp := Block42496.hpExp515237, ht := by decide },
  { original := ⟨42557, by norm_num⟩, p := 515293, hp := Block42496.hp515293, r := 450441, t := 454906, hrt := by decide, hc1 := Block42496.hc1515293, hpExp := Block42496.hpExp515293, ht := by decide },
  { original := ⟨42558, by norm_num⟩, p := 515311, hp := Block42496.hp515311, r := 65233, t := 500201, hrt := by decide, hc1 := Block42496.hc1515311, hpExp := Block42496.hpExp515311, ht := by decide },
  { original := ⟨42559, by norm_num⟩, p := 515323, hp := Block42496.hp515323, r := 212950, t := 249504, hrt := by decide, hc1 := Block42496.hc1515323, hpExp := Block42496.hpExp515323, ht := by decide },
  { original := ⟨42560, by norm_num⟩, p := 515351, hp := Block42496.hp515351, r := 494009, t := 314272, hrt := by decide, hc1 := Block42496.hc1515351, hpExp := Block42496.hpExp515351, ht := by decide },
  { original := ⟨42561, by norm_num⟩, p := 515357, hp := Block42496.hp515357, r := 349124, t := 302825, hrt := by decide, hc1 := Block42496.hc1515357, hpExp := Block42496.hpExp515357, ht := by decide },
  { original := ⟨42562, by norm_num⟩, p := 515369, hp := Block42496.hp515369, r := 255810, t := 400854, hrt := by decide, hc1 := Block42496.hc1515369, hpExp := Block42496.hpExp515369, ht := by decide },
  { original := ⟨42563, by norm_num⟩, p := 515377, hp := Block42496.hp515377, r := 180917, t := 103233, hrt := by decide, hc1 := Block42496.hc1515377, hpExp := Block42496.hpExp515377, ht := by decide },
  { original := ⟨42564, by norm_num⟩, p := 515381, hp := Block42496.hp515381, r := 414527, t := 189007, hrt := by decide, hc1 := Block42496.hc1515381, hpExp := Block42496.hpExp515381, ht := by decide },
  { original := ⟨42565, by norm_num⟩, p := 515401, hp := Block42496.hp515401, r := 249357, t := 184776, hrt := by decide, hc1 := Block42496.hc1515401, hpExp := Block42496.hpExp515401, ht := by decide },
  { original := ⟨42566, by norm_num⟩, p := 515477, hp := Block42496.hp515477, r := 348514, t := 258314, hrt := by decide, hc1 := Block42496.hc1515477, hpExp := Block42496.hpExp515477, ht := by decide },
  { original := ⟨42567, by norm_num⟩, p := 515539, hp := Block42496.hp515539, r := 426930, t := 100231, hrt := by decide, hc1 := Block42496.hc1515539, hpExp := Block42496.hpExp515539, ht := by decide },
  { original := ⟨42568, by norm_num⟩, p := 515563, hp := Block42496.hp515563, r := 19898, t := 96230, hrt := by decide, hc1 := Block42496.hc1515563, hpExp := Block42496.hpExp515563, ht := by decide },
  { original := ⟨42569, by norm_num⟩, p := 515579, hp := Block42496.hp515579, r := 428260, t := 387248, hrt := by decide, hc1 := Block42496.hc1515579, hpExp := Block42496.hpExp515579, ht := by decide },
  { original := ⟨42570, by norm_num⟩, p := 515597, hp := Block42496.hp515597, r := 261188, t := 149391, hrt := by decide, hc1 := Block42496.hc1515597, hpExp := Block42496.hpExp515597, ht := by decide },
  { original := ⟨42571, by norm_num⟩, p := 515611, hp := Block42496.hp515611, r := 455387, t := 253853, hrt := by decide, hc1 := Block42496.hc1515611, hpExp := Block42496.hpExp515611, ht := by decide },
  { original := ⟨42572, by norm_num⟩, p := 515651, hp := Block42496.hp515651, r := 110536, t := 119287, hrt := by decide, hc1 := Block42496.hc1515651, hpExp := Block42496.hpExp515651, ht := by decide },
  { original := ⟨42573, by norm_num⟩, p := 515663, hp := Block42496.hp515663, r := 219283, t := 447541, hrt := by decide, hc1 := Block42496.hc1515663, hpExp := Block42496.hpExp515663, ht := by decide },
  { original := ⟨42574, by norm_num⟩, p := 515663, hp := Block42496.hp515663, r := 233376, t := 264711, hrt := by decide, hc1 := Block42496.hc1515663, hpExp := Block42496.hpExp515663, ht := by decide },
  { original := ⟨42575, by norm_num⟩, p := 515663, hp := Block42496.hp515663, r := 312905, t := 319074, hrt := by decide, hc1 := Block42496.hc1515663, hpExp := Block42496.hpExp515663, ht := by decide },
  { original := ⟨42576, by norm_num⟩, p := 515677, hp := Block42496.hp515677, r := 281683, t := 84274, hrt := by decide, hc1 := Block42496.hc1515677, hpExp := Block42496.hpExp515677, ht := by decide },
  { original := ⟨42577, by norm_num⟩, p := 515693, hp := Block42496.hp515693, r := 259243, t := 48650, hrt := by decide, hc1 := Block42496.hc1515693, hpExp := Block42496.hpExp515693, ht := by decide },
  { original := ⟨42578, by norm_num⟩, p := 515701, hp := Block42496.hp515701, r := 271260, t := 447794, hrt := by decide, hc1 := Block42496.hc1515701, hpExp := Block42496.hpExp515701, ht := by decide },
  { original := ⟨42579, by norm_num⟩, p := 515741, hp := Block42496.hp515741, r := 89075, t := 162179, hrt := by decide, hc1 := Block42496.hc1515741, hpExp := Block42496.hpExp515741, ht := by decide },
  { original := ⟨42580, by norm_num⟩, p := 515771, hp := Block42496.hp515771, r := 432703, t := 413111, hrt := by decide, hc1 := Block42496.hc1515771, hpExp := Block42496.hpExp515771, ht := by decide },
  { original := ⟨42581, by norm_num⟩, p := 515773, hp := Block42496.hp515773, r := 71427, t := 362867, hrt := by decide, hc1 := Block42496.hc1515773, hpExp := Block42496.hpExp515773, ht := by decide },
  { original := ⟨42582, by norm_num⟩, p := 515773, hp := Block42496.hp515773, r := 142238, t := 237350, hrt := by decide, hc1 := Block42496.hc1515773, hpExp := Block42496.hpExp515773, ht := by decide },
  { original := ⟨42583, by norm_num⟩, p := 515773, hp := Block42496.hp515773, r := 339037, t := 431329, hrt := by decide, hc1 := Block42496.hc1515773, hpExp := Block42496.hpExp515773, ht := by decide },
  { original := ⟨42584, by norm_num⟩, p := 515777, hp := Block42496.hp515777, r := 270186, t := 129334, hrt := by decide, hc1 := Block42496.hc1515777, hpExp := Block42496.hpExp515777, ht := by decide },
  { original := ⟨42585, by norm_num⟩, p := 515783, hp := Block42496.hp515783, r := 367914, t := 298253, hrt := by decide, hc1 := Block42496.hc1515783, hpExp := Block42496.hpExp515783, ht := by decide },
  { original := ⟨42586, by norm_num⟩, p := 515839, hp := Block42496.hp515839, r := 165138, t := 112179, hrt := by decide, hc1 := Block42496.hc1515839, hpExp := Block42496.hpExp515839, ht := by decide },
  { original := ⟨42587, by norm_num⟩, p := 515843, hp := Block42496.hp515843, r := 70077, t := 168559, hrt := by decide, hc1 := Block42496.hc1515843, hpExp := Block42496.hpExp515843, ht := by decide },
  { original := ⟨42588, by norm_num⟩, p := 515857, hp := Block42496.hp515857, r := 60686, t := 101546, hrt := by decide, hc1 := Block42496.hc1515857, hpExp := Block42496.hpExp515857, ht := by decide },
  { original := ⟨42589, by norm_num⟩, p := 515861, hp := Block42496.hp515861, r := 326327, t := 104920, hrt := by decide, hc1 := Block42496.hc1515861, hpExp := Block42496.hpExp515861, ht := by decide },
  { original := ⟨42590, by norm_num⟩, p := 515873, hp := Block42496.hp515873, r := 450707, t := 107237, hrt := by decide, hc1 := Block42496.hc1515873, hpExp := Block42496.hpExp515873, ht := by decide },
  { original := ⟨42591, by norm_num⟩, p := 515887, hp := Block42496.hp515887, r := 68658, t := 450731, hrt := by decide, hc1 := Block42496.hc1515887, hpExp := Block42496.hpExp515887, ht := by decide },
  { original := ⟨42592, by norm_num⟩, p := 515923, hp := Block42496.hp515923, r := 341439, t := 424433, hrt := by decide, hc1 := Block42496.hc1515923, hpExp := Block42496.hpExp515923, ht := by decide },
  { original := ⟨42593, by norm_num⟩, p := 515941, hp := Block42496.hp515941, r := 318873, t := 153897, hrt := by decide, hc1 := Block42496.hc1515941, hpExp := Block42496.hpExp515941, ht := by decide },
  { original := ⟨42594, by norm_num⟩, p := 515951, hp := Block42496.hp515951, r := 19476, t := 101531, hrt := by decide, hc1 := Block42496.hc1515951, hpExp := Block42496.hpExp515951, ht := by decide },
  { original := ⟨42595, by norm_num⟩, p := 515951, hp := Block42496.hp515951, r := 413698, t := 51079, hrt := by decide, hc1 := Block42496.hc1515951, hpExp := Block42496.hpExp515951, ht := by decide },
  { original := ⟨42596, by norm_num⟩, p := 515951, hp := Block42496.hp515951, r := 493776, t := 363341, hrt := by decide, hc1 := Block42496.hc1515951, hpExp := Block42496.hpExp515951, ht := by decide },
  { original := ⟨42597, by norm_num⟩, p := 515969, hp := Block42496.hp515969, r := 323887, t := 29620, hrt := by decide, hc1 := Block42496.hc1515969, hpExp := Block42496.hpExp515969, ht := by decide },
  { original := ⟨42598, by norm_num⟩, p := 515993, hp := Block42496.hp515993, r := 117105, t := 181029, hrt := by decide, hc1 := Block42496.hc1515993, hpExp := Block42496.hpExp515993, ht := by decide },
  { original := ⟨42599, by norm_num⟩, p := 516017, hp := Block42496.hp516017, r := 170478, t := 309136, hrt := by decide, hc1 := Block42496.hc1516017, hpExp := Block42496.hpExp516017, ht := by decide },
  { original := ⟨42600, by norm_num⟩, p := 516017, hp := Block42496.hp516017, r := 175218, t := 351268, hrt := by decide, hc1 := Block42496.hc1516017, hpExp := Block42496.hpExp516017, ht := by decide },
  { original := ⟨42601, by norm_num⟩, p := 516017, hp := Block42496.hp516017, r := 181624, t := 371630, hrt := by decide, hc1 := Block42496.hc1516017, hpExp := Block42496.hpExp516017, ht := by decide },
  { original := ⟨42602, by norm_num⟩, p := 516049, hp := Block42496.hp516049, r := 54487, t := 305542, hrt := by decide, hc1 := Block42496.hc1516049, hpExp := Block42496.hpExp516049, ht := by decide },
  { original := ⟨42603, by norm_num⟩, p := 516053, hp := Block42496.hp516053, r := 429705, t := 455771, hrt := by decide, hc1 := Block42496.hc1516053, hpExp := Block42496.hpExp516053, ht := by decide },
  { original := ⟨42604, by norm_num⟩, p := 516091, hp := Block42496.hp516091, r := 285256, t := 409840, hrt := by decide, hc1 := Block42496.hc1516091, hpExp := Block42496.hpExp516091, ht := by decide },
  { original := ⟨42605, by norm_num⟩, p := 516127, hp := Block42496.hp516127, r := 332820, t := 33665, hrt := by decide, hc1 := Block42496.hc1516127, hpExp := Block42496.hpExp516127, ht := by decide },
  { original := ⟨42606, by norm_num⟩, p := 516157, hp := Block42496.hp516157, r := 242775, t := 482535, hrt := by decide, hc1 := Block42496.hc1516157, hpExp := Block42496.hpExp516157, ht := by decide },
  { original := ⟨42607, by norm_num⟩, p := 516163, hp := Block42496.hp516163, r := 19154, t := 103452, hrt := by decide, hc1 := Block42496.hc1516163, hpExp := Block42496.hpExp516163, ht := by decide },
  { original := ⟨42608, by norm_num⟩, p := 516163, hp := Block42496.hp516163, r := 101711, t := 474801, hrt := by decide, hc1 := Block42496.hc1516163, hpExp := Block42496.hpExp516163, ht := by decide },
  { original := ⟨42609, by norm_num⟩, p := 516163, hp := Block42496.hp516163, r := 416951, t := 454073, hrt := by decide, hc1 := Block42496.hc1516163, hpExp := Block42496.hpExp516163, ht := by decide },
  { original := ⟨42610, by norm_num⟩, p := 516169, hp := Block42496.hp516169, r := 23080, t := 333226, hrt := by decide, hc1 := Block42496.hc1516169, hpExp := Block42496.hpExp516169, ht := by decide },
  { original := ⟨42611, by norm_num⟩, p := 516193, hp := Block42496.hp516193, r := 138403, t := 337257, hrt := by decide, hc1 := Block42496.hc1516193, hpExp := Block42496.hpExp516193, ht := by decide },
  { original := ⟨42612, by norm_num⟩, p := 516199, hp := Block42496.hp516199, r := 355071, t := 261587, hrt := by decide, hc1 := Block42496.hc1516199, hpExp := Block42496.hpExp516199, ht := by decide },
  { original := ⟨42613, by norm_num⟩, p := 516209, hp := Block42496.hp516209, r := 285713, t := 163502, hrt := by decide, hc1 := Block42496.hc1516209, hpExp := Block42496.hpExp516209, ht := by decide },
  { original := ⟨42614, by norm_num⟩, p := 516223, hp := Block42496.hp516223, r := 181864, t := 177578, hrt := by decide, hc1 := Block42496.hc1516223, hpExp := Block42496.hpExp516223, ht := by decide },
  { original := ⟨42615, by norm_num⟩, p := 516227, hp := Block42496.hp516227, r := 272069, t := 477568, hrt := by decide, hc1 := Block42496.hc1516227, hpExp := Block42496.hpExp516227, ht := by decide },
  { original := ⟨42616, by norm_num⟩, p := 516227, hp := Block42496.hp516227, r := 277252, t := 98277, hrt := by decide, hc1 := Block42496.hc1516227, hpExp := Block42496.hpExp516227, ht := by decide },
  { original := ⟨42617, by norm_num⟩, p := 516227, hp := Block42496.hp516227, r := 280214, t := 456609, hrt := by decide, hc1 := Block42496.hc1516227, hpExp := Block42496.hpExp516227, ht := by decide },
  { original := ⟨42618, by norm_num⟩, p := 516233, hp := Block42496.hp516233, r := 325737, t := 254984, hrt := by decide, hc1 := Block42496.hc1516233, hpExp := Block42496.hpExp516233, ht := by decide },
  { original := ⟨42619, by norm_num⟩, p := 516247, hp := Block42496.hp516247, r := 27812, t := 409061, hrt := by decide, hc1 := Block42496.hc1516247, hpExp := Block42496.hpExp516247, ht := by decide },
  { original := ⟨42620, by norm_num⟩, p := 516253, hp := Block42496.hp516253, r := 11881, t := 240780, hrt := by decide, hc1 := Block42496.hc1516253, hpExp := Block42496.hpExp516253, ht := by decide },
  { original := ⟨42621, by norm_num⟩, p := 516277, hp := Block42496.hp516277, r := 301105, t := 263269, hrt := by decide, hc1 := Block42496.hc1516277, hpExp := Block42496.hpExp516277, ht := by decide },
  { original := ⟨42622, by norm_num⟩, p := 516293, hp := Block42496.hp516293, r := 156221, t := 339837, hrt := by decide, hc1 := Block42496.hc1516293, hpExp := Block42496.hpExp516293, ht := by decide },
  { original := ⟨42623, by norm_num⟩, p := 516293, hp := Block42496.hp516293, r := 403792, t := 84774, hrt := by decide, hc1 := Block42496.hc1516293, hpExp := Block42496.hpExp516293, ht := by decide },
  { original := ⟨42624, by norm_num⟩, p := 516293, hp := Block42496.hp516293, r := 404378, t := 91682, hrt := by decide, hc1 := Block42496.hc1516293, hpExp := Block42496.hpExp516293, ht := by decide },
  { original := ⟨42625, by norm_num⟩, p := 516319, hp := Block42496.hp516319, r := 247922, t := 477785, hrt := by decide, hc1 := Block42496.hc1516319, hpExp := Block42496.hpExp516319, ht := by decide },
  { original := ⟨42626, by norm_num⟩, p := 516319, hp := Block42496.hp516319, r := 261718, t := 354540, hrt := by decide, hc1 := Block42496.hc1516319, hpExp := Block42496.hpExp516319, ht := by decide },
  { original := ⟨42627, by norm_num⟩, p := 516319, hp := Block42496.hp516319, r := 361165, t := 200313, hrt := by decide, hc1 := Block42496.hc1516319, hpExp := Block42496.hpExp516319, ht := by decide },
  { original := ⟨42628, by norm_num⟩, p := 516349, hp := Block42496.hp516349, r := 26597, t := 168071, hrt := by decide, hc1 := Block42496.hc1516349, hpExp := Block42496.hpExp516349, ht := by decide },
  { original := ⟨42629, by norm_num⟩, p := 516359, hp := Block42496.hp516359, r := 45447, t := 24463, hrt := by decide, hc1 := Block42496.hc1516359, hpExp := Block42496.hpExp516359, ht := by decide },
  { original := ⟨42630, by norm_num⟩, p := 516361, hp := Block42496.hp516361, r := 242897, t := 105766, hrt := by decide, hc1 := Block42496.hc1516361, hpExp := Block42496.hpExp516361, ht := by decide },
  { original := ⟨42631, by norm_num⟩, p := 516361, hp := Block42496.hp516361, r := 287218, t := 441292, hrt := by decide, hc1 := Block42496.hc1516361, hpExp := Block42496.hpExp516361, ht := by decide },
  { original := ⟨42632, by norm_num⟩, p := 516361, hp := Block42496.hp516361, r := 512735, t := 485664, hrt := by decide, hc1 := Block42496.hc1516361, hpExp := Block42496.hpExp516361, ht := by decide },
  { original := ⟨42633, by norm_num⟩, p := 516371, hp := Block42496.hp516371, r := 445619, t := 185746, hrt := by decide, hc1 := Block42496.hc1516371, hpExp := Block42496.hpExp516371, ht := by decide },
  { original := ⟨42634, by norm_num⟩, p := 516377, hp := Block42496.hp516377, r := 317389, t := 248205, hrt := by decide, hc1 := Block42496.hc1516377, hpExp := Block42496.hpExp516377, ht := by decide },
  { original := ⟨42635, by norm_num⟩, p := 516391, hp := Block42496.hp516391, r := 39122, t := 507932, hrt := by decide, hc1 := Block42496.hc1516391, hpExp := Block42496.hpExp516391, ht := by decide },
  { original := ⟨42636, by norm_num⟩, p := 516407, hp := Block42496.hp516407, r := 150813, t := 511329, hrt := by decide, hc1 := Block42496.hc1516407, hpExp := Block42496.hpExp516407, ht := by decide },
  { original := ⟨42637, by norm_num⟩, p := 516407, hp := Block42496.hp516407, r := 180119, t := 144362, hrt := by decide, hc1 := Block42496.hc1516407, hpExp := Block42496.hpExp516407, ht := by decide },
  { original := ⟨42638, by norm_num⟩, p := 516407, hp := Block42496.hp516407, r := 222316, t := 377123, hrt := by decide, hc1 := Block42496.hc1516407, hpExp := Block42496.hpExp516407, ht := by decide },
  { original := ⟨42639, by norm_num⟩, p := 516431, hp := Block42496.hp516431, r := 34094, t := 473381, hrt := by decide, hc1 := Block42496.hc1516431, hpExp := Block42496.hpExp516431, ht := by decide },
  { original := ⟨42640, by norm_num⟩, p := 516431, hp := Block42496.hp516431, r := 38648, t := 495447, hrt := by decide, hc1 := Block42496.hc1516431, hpExp := Block42496.hpExp516431, ht := by decide },
  { original := ⟨42641, by norm_num⟩, p := 516431, hp := Block42496.hp516431, r := 500541, t := 64034, hrt := by decide, hc1 := Block42496.hc1516431, hpExp := Block42496.hpExp516431, ht := by decide },
  { original := ⟨42642, by norm_num⟩, p := 516433, hp := Block42496.hp516433, r := 371052, t := 129274, hrt := by decide, hc1 := Block42496.hc1516433, hpExp := Block42496.hpExp516433, ht := by decide },
  { original := ⟨42643, by norm_num⟩, p := 516437, hp := Block42496.hp516437, r := 72661, t := 207201, hrt := by decide, hc1 := Block42496.hc1516437, hpExp := Block42496.hpExp516437, ht := by decide },
  { original := ⟨42644, by norm_num⟩, p := 516449, hp := Block42496.hp516449, r := 347378, t := 167549, hrt := by decide, hc1 := Block42496.hc1516449, hpExp := Block42496.hpExp516449, ht := by decide },
  { original := ⟨42645, by norm_num⟩, p := 516457, hp := Block42496.hp516457, r := 306596, t := 150857, hrt := by decide, hc1 := Block42496.hc1516457, hpExp := Block42496.hpExp516457, ht := by decide },
  { original := ⟨42646, by norm_num⟩, p := 516469, hp := Block42496.hp516469, r := 102376, t := 349577, hrt := by decide, hc1 := Block42496.hc1516469, hpExp := Block42496.hpExp516469, ht := by decide },
  { original := ⟨42647, by norm_num⟩, p := 516469, hp := Block42496.hp516469, r := 448634, t := 219410, hrt := by decide, hc1 := Block42496.hc1516469, hpExp := Block42496.hpExp516469, ht := by decide },
  { original := ⟨42648, by norm_num⟩, p := 516469, hp := Block42496.hp516469, r := 471919, t := 463951, hrt := by decide, hc1 := Block42496.hc1516469, hpExp := Block42496.hpExp516469, ht := by decide },
  { original := ⟨42649, by norm_num⟩, p := 516493, hp := Block42496.hp516493, r := 23606, t := 271941, hrt := by decide, hc1 := Block42496.hc1516493, hpExp := Block42496.hpExp516493, ht := by decide },
  { original := ⟨42650, by norm_num⟩, p := 516493, hp := Block42496.hp516493, r := 442157, t := 78171, hrt := by decide, hc1 := Block42496.hc1516493, hpExp := Block42496.hpExp516493, ht := by decide },
  { original := ⟨42651, by norm_num⟩, p := 516493, hp := Block42496.hp516493, r := 458329, t := 166381, hrt := by decide, hc1 := Block42496.hc1516493, hpExp := Block42496.hpExp516493, ht := by decide },
  { original := ⟨42652, by norm_num⟩, p := 516517, hp := Block42496.hp516517, r := 440236, t := 492431, hrt := by decide, hc1 := Block42496.hc1516517, hpExp := Block42496.hpExp516517, ht := by decide },
  { original := ⟨42653, by norm_num⟩, p := 516521, hp := Block42496.hp516521, r := 439856, t := 29140, hrt := by decide, hc1 := Block42496.hc1516521, hpExp := Block42496.hpExp516521, ht := by decide },
  { original := ⟨42654, by norm_num⟩, p := 516541, hp := Block42496.hp516541, r := 214639, t := 466383, hrt := by decide, hc1 := Block42496.hc1516541, hpExp := Block42496.hpExp516541, ht := by decide },
  { original := ⟨42655, by norm_num⟩, p := 516563, hp := Block42496.hp516563, r := 230047, t := 384838, hrt := by decide, hc1 := Block42496.hc1516563, hpExp := Block42496.hpExp516563, ht := by decide },
  { original := ⟨42656, by norm_num⟩, p := 516587, hp := Block42496.hp516587, r := 12240, t := 43830, hrt := by decide, hc1 := Block42496.hc1516587, hpExp := Block42496.hpExp516587, ht := by decide },
  { original := ⟨42657, by norm_num⟩, p := 516587, hp := Block42496.hp516587, r := 256363, t := 504848, hrt := by decide, hc1 := Block42496.hc1516587, hpExp := Block42496.hpExp516587, ht := by decide },
  { original := ⟨42658, by norm_num⟩, p := 516587, hp := Block42496.hp516587, r := 415188, t := 484496, hrt := by decide, hc1 := Block42496.hc1516587, hpExp := Block42496.hpExp516587, ht := by decide },
  { original := ⟨42659, by norm_num⟩, p := 516589, hp := Block42496.hp516589, r := 510961, t := 436591, hrt := by decide, hc1 := Block42496.hc1516589, hpExp := Block42496.hpExp516589, ht := by decide },
  { original := ⟨42660, by norm_num⟩, p := 516599, hp := Block42496.hp516599, r := 344241, t := 291574, hrt := by decide, hc1 := Block42496.hc1516599, hpExp := Block42496.hpExp516599, ht := by decide },
  { original := ⟨42661, by norm_num⟩, p := 516611, hp := Block42496.hp516611, r := 162247, t := 365001, hrt := by decide, hc1 := Block42496.hc1516611, hpExp := Block42496.hpExp516611, ht := by decide },
  { original := ⟨42662, by norm_num⟩, p := 516617, hp := Block42496.hp516617, r := 436810, t := 163047, hrt := by decide, hc1 := Block42496.hc1516617, hpExp := Block42496.hpExp516617, ht := by decide },
  { original := ⟨42663, by norm_num⟩, p := 516619, hp := Block42496.hp516619, r := 346955, t := 225672, hrt := by decide, hc1 := Block42496.hc1516619, hpExp := Block42496.hpExp516619, ht := by decide },
  { original := ⟨42664, by norm_num⟩, p := 516623, hp := Block42496.hp516623, r := 213914, t := 481462, hrt := by decide, hc1 := Block42496.hc1516623, hpExp := Block42496.hpExp516623, ht := by decide },
  { original := ⟨42665, by norm_num⟩, p := 516623, hp := Block42496.hp516623, r := 343425, t := 103063, hrt := by decide, hc1 := Block42496.hc1516623, hpExp := Block42496.hpExp516623, ht := by decide },
  { original := ⟨42666, by norm_num⟩, p := 516623, hp := Block42496.hp516623, r := 459328, t := 448721, hrt := by decide, hc1 := Block42496.hc1516623, hpExp := Block42496.hpExp516623, ht := by decide },
  { original := ⟨42667, by norm_num⟩, p := 516643, hp := Block42496.hp516643, r := 15728, t := 330980, hrt := by decide, hc1 := Block42496.hc1516643, hpExp := Block42496.hpExp516643, ht := by decide },
  { original := ⟨42668, by norm_num⟩, p := 516643, hp := Block42496.hp516643, r := 104574, t := 153085, hrt := by decide, hc1 := Block42496.hc1516643, hpExp := Block42496.hpExp516643, ht := by decide },
  { original := ⟨42669, by norm_num⟩, p := 516643, hp := Block42496.hp516643, r := 468425, t := 32578, hrt := by decide, hc1 := Block42496.hc1516643, hpExp := Block42496.hpExp516643, ht := by decide },
  { original := ⟨42670, by norm_num⟩, p := 516689, hp := Block42496.hp516689, r := 15610, t := 144658, hrt := by decide, hc1 := Block42496.hc1516689, hpExp := Block42496.hpExp516689, ht := by decide },
  { original := ⟨42671, by norm_num⟩, p := 516689, hp := Block42496.hp516689, r := 422424, t := 164535, hrt := by decide, hc1 := Block42496.hc1516689, hpExp := Block42496.hpExp516689, ht := by decide },
  { original := ⟨42672, by norm_num⟩, p := 516689, hp := Block42496.hp516689, r := 489106, t := 207496, hrt := by decide, hc1 := Block42496.hc1516689, hpExp := Block42496.hpExp516689, ht := by decide },
  { original := ⟨42673, by norm_num⟩, p := 516709, hp := Block42496.hp516709, r := 282376, t := 479526, hrt := by decide, hc1 := Block42496.hc1516709, hpExp := Block42496.hpExp516709, ht := by decide },
  { original := ⟨42674, by norm_num⟩, p := 516713, hp := Block42496.hp516713, r := 238536, t := 504252, hrt := by decide, hc1 := Block42496.hc1516713, hpExp := Block42496.hpExp516713, ht := by decide },
  { original := ⟨42675, by norm_num⟩, p := 516821, hp := Block42496.hp516821, r := 186305, t := 61679, hrt := by decide, hc1 := Block42496.hc1516821, hpExp := Block42496.hpExp516821, ht := by decide },
  { original := ⟨42676, by norm_num⟩, p := 516829, hp := Block42496.hp516829, r := 195718, t := 451212, hrt := by decide, hc1 := Block42496.hc1516829, hpExp := Block42496.hpExp516829, ht := by decide },
  { original := ⟨42677, by norm_num⟩, p := 516839, hp := Block42496.hp516839, r := 404320, t := 348544, hrt := by decide, hc1 := Block42496.hc1516839, hpExp := Block42496.hpExp516839, ht := by decide },
  { original := ⟨42678, by norm_num⟩, p := 516839, hp := Block42496.hp516839, r := 442778, t := 481350, hrt := by decide, hc1 := Block42496.hc1516839, hpExp := Block42496.hpExp516839, ht := by decide },
  { original := ⟨42679, by norm_num⟩, p := 516839, hp := Block42496.hp516839, r := 483494, t := 203784, hrt := by decide, hc1 := Block42496.hc1516839, hpExp := Block42496.hpExp516839, ht := by decide },
  { original := ⟨42680, by norm_num⟩, p := 516877, hp := Block42496.hp516877, r := 225242, t := 50606, hrt := by decide, hc1 := Block42496.hc1516877, hpExp := Block42496.hpExp516877, ht := by decide },
  { original := ⟨42681, by norm_num⟩, p := 516877, hp := Block42496.hp516877, r := 427832, t := 1778, hrt := by decide, hc1 := Block42496.hc1516877, hpExp := Block42496.hpExp516877, ht := by decide },
  { original := ⟨42682, by norm_num⟩, p := 516877, hp := Block42496.hp516877, r := 461884, t := 464493, hrt := by decide, hc1 := Block42496.hc1516877, hpExp := Block42496.hpExp516877, ht := by decide },
  { original := ⟨42683, by norm_num⟩, p := 516883, hp := Block42496.hp516883, r := 33075, t := 490271, hrt := by decide, hc1 := Block42496.hc1516883, hpExp := Block42496.hpExp516883, ht := by decide },
  { original := ⟨42684, by norm_num⟩, p := 516949, hp := Block42496.hp516949, r := 48841, t := 183440, hrt := by decide, hc1 := Block42496.hc1516949, hpExp := Block42496.hpExp516949, ht := by decide },
  { original := ⟨42685, by norm_num⟩, p := 516949, hp := Block42496.hp516949, r := 289187, t := 345421, hrt := by decide, hc1 := Block42496.hc1516949, hpExp := Block42496.hpExp516949, ht := by decide },
  { original := ⟨42686, by norm_num⟩, p := 516949, hp := Block42496.hp516949, r := 477993, t := 505037, hrt := by decide, hc1 := Block42496.hc1516949, hpExp := Block42496.hpExp516949, ht := by decide },
  { original := ⟨42687, by norm_num⟩, p := 516959, hp := Block42496.hp516959, r := 15324, t := 458786, hrt := by decide, hc1 := Block42496.hc1516959, hpExp := Block42496.hpExp516959, ht := by decide },
  { original := ⟨42688, by norm_num⟩, p := 516959, hp := Block42496.hp516959, r := 311786, t := 73785, hrt := by decide, hc1 := Block42496.hc1516959, hpExp := Block42496.hpExp516959, ht := by decide },
  { original := ⟨42689, by norm_num⟩, p := 516959, hp := Block42496.hp516959, r := 455418, t := 501347, hrt := by decide, hc1 := Block42496.hc1516959, hpExp := Block42496.hpExp516959, ht := by decide },
  { original := ⟨42690, by norm_num⟩, p := 516973, hp := Block42496.hp516973, r := 115171, t := 325513, hrt := by decide, hc1 := Block42496.hc1516973, hpExp := Block42496.hpExp516973, ht := by decide },
  { original := ⟨42691, by norm_num⟩, p := 516973, hp := Block42496.hp516973, r := 172723, t := 162570, hrt := by decide, hc1 := Block42496.hc1516973, hpExp := Block42496.hpExp516973, ht := by decide },
  { original := ⟨42692, by norm_num⟩, p := 516973, hp := Block42496.hp516973, r := 450942, t := 28890, hrt := by decide, hc1 := Block42496.hc1516973, hpExp := Block42496.hpExp516973, ht := by decide },
  { original := ⟨42693, by norm_num⟩, p := 516977, hp := Block42496.hp516977, r := 36954, t := 268988, hrt := by decide, hc1 := Block42496.hc1516977, hpExp := Block42496.hpExp516977, ht := by decide },
  { original := ⟨42694, by norm_num⟩, p := 516991, hp := Block42496.hp516991, r := 276231, t := 131909, hrt := by decide, hc1 := Block42496.hc1516991, hpExp := Block42496.hpExp516991, ht := by decide },
  { original := ⟨42695, by norm_num⟩, p := 517043, hp := Block42496.hp517043, r := 164629, t := 225718, hrt := by decide, hc1 := Block42496.hc1517043, hpExp := Block42496.hpExp517043, ht := by decide },
  { original := ⟨42696, by norm_num⟩, p := 517061, hp := Block42496.hp517061, r := 336204, t := 299929, hrt := by decide, hc1 := Block42496.hc1517061, hpExp := Block42496.hpExp517061, ht := by decide },
  { original := ⟨42697, by norm_num⟩, p := 517067, hp := Block42496.hp517067, r := 24778, t := 408124, hrt := by decide, hc1 := Block42496.hc1517067, hpExp := Block42496.hpExp517067, ht := by decide },
  { original := ⟨42698, by norm_num⟩, p := 517067, hp := Block42496.hp517067, r := 258658, t := 196189, hrt := by decide, hc1 := Block42496.hc1517067, hpExp := Block42496.hpExp517067, ht := by decide },
  { original := ⟨42699, by norm_num⟩, p := 517067, hp := Block42496.hp517067, r := 338873, t := 429821, hrt := by decide, hc1 := Block42496.hc1517067, hpExp := Block42496.hpExp517067, ht := by decide },
  { original := ⟨42700, by norm_num⟩, p := 517079, hp := Block42496.hp517079, r := 96336, t := 200420, hrt := by decide, hc1 := Block42496.hc1517079, hpExp := Block42496.hpExp517079, ht := by decide },
  { original := ⟨42701, by norm_num⟩, p := 517079, hp := Block42496.hp517079, r := 149727, t := 347226, hrt := by decide, hc1 := Block42496.hc1517079, hpExp := Block42496.hpExp517079, ht := by decide },
  { original := ⟨42702, by norm_num⟩, p := 517079, hp := Block42496.hp517079, r := 224968, t := 486512, hrt := by decide, hc1 := Block42496.hc1517079, hpExp := Block42496.hpExp517079, ht := by decide },
  { original := ⟨42703, by norm_num⟩, p := 517087, hp := Block42496.hp517087, r := 296474, t := 346422, hrt := by decide, hc1 := Block42496.hc1517087, hpExp := Block42496.hpExp517087, ht := by decide },
  { original := ⟨42704, by norm_num⟩, p := 517091, hp := Block42496.hp517091, r := 245936, t := 397993, hrt := by decide, hc1 := Block42496.hc1517091, hpExp := Block42496.hpExp517091, ht := by decide },
  { original := ⟨42705, by norm_num⟩, p := 517091, hp := Block42496.hp517091, r := 257970, t := 86555, hrt := by decide, hc1 := Block42496.hc1517091, hpExp := Block42496.hpExp517091, ht := by decide },
  { original := ⟨42706, by norm_num⟩, p := 517091, hp := Block42496.hp517091, r := 379528, t := 32543, hrt := by decide, hc1 := Block42496.hc1517091, hpExp := Block42496.hpExp517091, ht := by decide },
  { original := ⟨42707, by norm_num⟩, p := 517129, hp := Block42496.hp517129, r := 138093, t := 392411, hrt := by decide, hc1 := Block42496.hc1517129, hpExp := Block42496.hpExp517129, ht := by decide },
  { original := ⟨42708, by norm_num⟩, p := 517151, hp := Block42496.hp517151, r := 15718, t := 509064, hrt := by decide, hc1 := Block42496.hc1517151, hpExp := Block42496.hpExp517151, ht := by decide },
  { original := ⟨42709, by norm_num⟩, p := 517169, hp := Block42496.hp517169, r := 467349, t := 108080, hrt := by decide, hc1 := Block42496.hc1517169, hpExp := Block42496.hpExp517169, ht := by decide },
  { original := ⟨42710, by norm_num⟩, p := 517177, hp := Block42496.hp517177, r := 128756, t := 29453, hrt := by decide, hc1 := Block42496.hc1517177, hpExp := Block42496.hpExp517177, ht := by decide },
  { original := ⟨42711, by norm_num⟩, p := 517183, hp := Block42496.hp517183, r := 233120, t := 89036, hrt := by decide, hc1 := Block42496.hc1517183, hpExp := Block42496.hpExp517183, ht := by decide },
  { original := ⟨42712, by norm_num⟩, p := 517217, hp := Block42496.hp517217, r := 423611, t := 108509, hrt := by decide, hc1 := Block42496.hc1517217, hpExp := Block42496.hpExp517217, ht := by decide },
  { original := ⟨42713, by norm_num⟩, p := 517241, hp := Block42496.hp517241, r := 114569, t := 402940, hrt := by decide, hc1 := Block42496.hc1517241, hpExp := Block42496.hpExp517241, ht := by decide },
  { original := ⟨42714, by norm_num⟩, p := 517241, hp := Block42496.hp517241, r := 182982, t := 492284, hrt := by decide, hc1 := Block42496.hc1517241, hpExp := Block42496.hpExp517241, ht := by decide },
  { original := ⟨42715, by norm_num⟩, p := 517241, hp := Block42496.hp517241, r := 333255, t := 139258, hrt := by decide, hc1 := Block42496.hc1517241, hpExp := Block42496.hpExp517241, ht := by decide },
  { original := ⟨42716, by norm_num⟩, p := 517243, hp := Block42496.hp517243, r := 322863, t := 187724, hrt := by decide, hc1 := Block42496.hc1517243, hpExp := Block42496.hpExp517243, ht := by decide },
  { original := ⟨42717, by norm_num⟩, p := 517243, hp := Block42496.hp517243, r := 402287, t := 4095, hrt := by decide, hc1 := Block42496.hc1517243, hpExp := Block42496.hpExp517243, ht := by decide },
  { original := ⟨42718, by norm_num⟩, p := 517243, hp := Block42496.hp517243, r := 418419, t := 325424, hrt := by decide, hc1 := Block42496.hc1517243, hpExp := Block42496.hpExp517243, ht := by decide },
  { original := ⟨42719, by norm_num⟩, p := 517249, hp := Block42496.hp517249, r := 107973, t := 441611, hrt := by decide, hc1 := Block42496.hc1517249, hpExp := Block42496.hpExp517249, ht := by decide },
  { original := ⟨42720, by norm_num⟩, p := 517249, hp := Block42496.hp517249, r := 307930, t := 450558, hrt := by decide, hc1 := Block42496.hc1517249, hpExp := Block42496.hpExp517249, ht := by decide },
  { original := ⟨42721, by norm_num⟩, p := 517249, hp := Block42496.hp517249, r := 355423, t := 142329, hrt := by decide, hc1 := Block42496.hc1517249, hpExp := Block42496.hpExp517249, ht := by decide },
  { original := ⟨42722, by norm_num⟩, p := 517289, hp := Block42496.hp517289, r := 72157, t := 161289, hrt := by decide, hc1 := Block42496.hc1517289, hpExp := Block42496.hpExp517289, ht := by decide },
  { original := ⟨42723, by norm_num⟩, p := 517289, hp := Block42496.hp517289, r := 196915, t := 490448, hrt := by decide, hc1 := Block42496.hc1517289, hpExp := Block42496.hpExp517289, ht := by decide },
  { original := ⟨42724, by norm_num⟩, p := 517289, hp := Block42496.hp517289, r := 248246, t := 382841, hrt := by decide, hc1 := Block42496.hc1517289, hpExp := Block42496.hpExp517289, ht := by decide },
  { original := ⟨42725, by norm_num⟩, p := 517303, hp := Block42496.hp517303, r := 267640, t := 463426, hrt := by decide, hc1 := Block42496.hc1517303, hpExp := Block42496.hpExp517303, ht := by decide },
  { original := ⟨42726, by norm_num⟩, p := 517303, hp := Block42496.hp517303, r := 330228, t := 218979, hrt := by decide, hc1 := Block42496.hc1517303, hpExp := Block42496.hpExp517303, ht := by decide },
  { original := ⟨42727, by norm_num⟩, p := 517303, hp := Block42496.hp517303, r := 401495, t := 352201, hrt := by decide, hc1 := Block42496.hc1517303, hpExp := Block42496.hpExp517303, ht := by decide },
  { original := ⟨42728, by norm_num⟩, p := 517343, hp := Block42496.hp517343, r := 374636, t := 449432, hrt := by decide, hc1 := Block42496.hc1517343, hpExp := Block42496.hpExp517343, ht := by decide },
  { original := ⟨42729, by norm_num⟩, p := 517367, hp := Block42496.hp517367, r := 194751, t := 434176, hrt := by decide, hc1 := Block42496.hc1517367, hpExp := Block42496.hpExp517367, ht := by decide },
  { original := ⟨42730, by norm_num⟩, p := 517373, hp := Block42496.hp517373, r := 137695, t := 248289, hrt := by decide, hc1 := Block42496.hc1517373, hpExp := Block42496.hpExp517373, ht := by decide },
  { original := ⟨42731, by norm_num⟩, p := 517393, hp := Block42496.hp517393, r := 454524, t := 331326, hrt := by decide, hc1 := Block42496.hc1517393, hpExp := Block42496.hpExp517393, ht := by decide },
  { original := ⟨42732, by norm_num⟩, p := 517399, hp := Block42496.hp517399, r := 405066, t := 132947, hrt := by decide, hc1 := Block42496.hc1517399, hpExp := Block42496.hpExp517399, ht := by decide },
  { original := ⟨42733, by norm_num⟩, p := 517403, hp := Block42496.hp517403, r := 144730, t := 31513, hrt := by decide, hc1 := Block42496.hc1517403, hpExp := Block42496.hpExp517403, ht := by decide },
  { original := ⟨42734, by norm_num⟩, p := 517411, hp := Block42496.hp517411, r := 68769, t := 291664, hrt := by decide, hc1 := Block42496.hc1517411, hpExp := Block42496.hpExp517411, ht := by decide },
  { original := ⟨42735, by norm_num⟩, p := 517417, hp := Block42496.hp517417, r := 384109, t := 264145, hrt := by decide, hc1 := Block42496.hc1517417, hpExp := Block42496.hpExp517417, ht := by decide },
  { original := ⟨42736, by norm_num⟩, p := 517457, hp := Block42496.hp517457, r := 183201, t := 182526, hrt := by decide, hc1 := Block42496.hc1517457, hpExp := Block42496.hpExp517457, ht := by decide },
  { original := ⟨42737, by norm_num⟩, p := 517457, hp := Block42496.hp517457, r := 279034, t := 105116, hrt := by decide, hc1 := Block42496.hc1517457, hpExp := Block42496.hpExp517457, ht := by decide },
  { original := ⟨42738, by norm_num⟩, p := 517457, hp := Block42496.hp517457, r := 368720, t := 229815, hrt := by decide, hc1 := Block42496.hc1517457, hpExp := Block42496.hpExp517457, ht := by decide },
  { original := ⟨42739, by norm_num⟩, p := 517459, hp := Block42496.hp517459, r := 395798, t := 185019, hrt := by decide, hc1 := Block42496.hc1517459, hpExp := Block42496.hpExp517459, ht := by decide },
  { original := ⟨42740, by norm_num⟩, p := 517469, hp := Block42496.hp517469, r := 4892, t := 78712, hrt := by decide, hc1 := Block42496.hc1517469, hpExp := Block42496.hpExp517469, ht := by decide },
  { original := ⟨42741, by norm_num⟩, p := 517471, hp := Block42496.hp517471, r := 77397, t := 177703, hrt := by decide, hc1 := Block42496.hc1517471, hpExp := Block42496.hpExp517471, ht := by decide },
  { original := ⟨42742, by norm_num⟩, p := 517471, hp := Block42496.hp517471, r := 191809, t := 148790, hrt := by decide, hc1 := Block42496.hc1517471, hpExp := Block42496.hpExp517471, ht := by decide },
  { original := ⟨42743, by norm_num⟩, p := 517471, hp := Block42496.hp517471, r := 303656, t := 190978, hrt := by decide, hc1 := Block42496.hc1517471, hpExp := Block42496.hpExp517471, ht := by decide },
  { original := ⟨42744, by norm_num⟩, p := 517481, hp := Block42496.hp517481, r := 320653, t := 355468, hrt := by decide, hc1 := Block42496.hc1517481, hpExp := Block42496.hpExp517481, ht := by decide },
  { original := ⟨42745, by norm_num⟩, p := 517481, hp := Block42496.hp517481, r := 346755, t := 476470, hrt := by decide, hc1 := Block42496.hc1517481, hpExp := Block42496.hpExp517481, ht := by decide },
  { original := ⟨42746, by norm_num⟩, p := 517481, hp := Block42496.hp517481, r := 438400, t := 203024, hrt := by decide, hc1 := Block42496.hc1517481, hpExp := Block42496.hpExp517481, ht := by decide },
  { original := ⟨42747, by norm_num⟩, p := 517507, hp := Block42496.hp517507, r := 390492, t := 240452, hrt := by decide, hc1 := Block42496.hc1517507, hpExp := Block42496.hpExp517507, ht := by decide },
  { original := ⟨42748, by norm_num⟩, p := 517507, hp := Block42496.hp517507, r := 466820, t := 45556, hrt := by decide, hc1 := Block42496.hc1517507, hpExp := Block42496.hpExp517507, ht := by decide },
  { original := ⟨42749, by norm_num⟩, p := 517507, hp := Block42496.hp517507, r := 494581, t := 231499, hrt := by decide, hc1 := Block42496.hc1517507, hpExp := Block42496.hpExp517507, ht := by decide },
  { original := ⟨42750, by norm_num⟩, p := 517511, hp := Block42496.hp517511, r := 109968, t := 113588, hrt := by decide, hc1 := Block42496.hc1517511, hpExp := Block42496.hpExp517511, ht := by decide },
  { original := ⟨42751, by norm_num⟩, p := 517513, hp := Block42496.hp517513, r := 434536, t := 4665, hrt := by decide, hc1 := Block42496.hc1517513, hpExp := Block42496.hpExp517513, ht := by decide },
  { original := ⟨42752, by norm_num⟩, p := 517547, hp := Block42496.hp517547, r := 100649, t := 70914, hrt := by decide, hc1 := Block42496.hc1517547, hpExp := Block42496.hpExp517547, ht := by decide },
  { original := ⟨42753, by norm_num⟩, p := 517547, hp := Block42496.hp517547, r := 215548, t := 372340, hrt := by decide, hc1 := Block42496.hc1517547, hpExp := Block42496.hpExp517547, ht := by decide },
  { original := ⟨42754, by norm_num⟩, p := 517547, hp := Block42496.hp517547, r := 269308, t := 74293, hrt := by decide, hc1 := Block42496.hc1517547, hpExp := Block42496.hpExp517547, ht := by decide },
  { original := ⟨42755, by norm_num⟩, p := 517549, hp := Block42496.hp517549, r := 355769, t := 399045, hrt := by decide, hc1 := Block42496.hc1517549, hpExp := Block42496.hpExp517549, ht := by decide },
  { original := ⟨42756, by norm_num⟩, p := 517553, hp := Block42496.hp517553, r := 153480, t := 409301, hrt := by decide, hc1 := Block42496.hc1517553, hpExp := Block42496.hpExp517553, ht := by decide },
  { original := ⟨42757, by norm_num⟩, p := 517571, hp := Block42496.hp517571, r := 323293, t := 20769, hrt := by decide, hc1 := Block42496.hc1517571, hpExp := Block42496.hpExp517571, ht := by decide },
  { original := ⟨42758, by norm_num⟩, p := 517577, hp := Block42496.hp517577, r := 424544, t := 368050, hrt := by decide, hc1 := Block42496.hc1517577, hpExp := Block42496.hpExp517577, ht := by decide },
  { original := ⟨42759, by norm_num⟩, p := 517603, hp := Block42496.hp517603, r := 110707, t := 426817, hrt := by decide, hc1 := Block42496.hc1517603, hpExp := Block42496.hpExp517603, ht := by decide },
  { original := ⟨42760, by norm_num⟩, p := 517613, hp := Block42496.hp517613, r := 103505, t := 492590, hrt := by decide, hc1 := Block42496.hc1517613, hpExp := Block42496.hpExp517613, ht := by decide },
  { original := ⟨42761, by norm_num⟩, p := 517613, hp := Block42496.hp517613, r := 114695, t := 171793, hrt := by decide, hc1 := Block42496.hc1517613, hpExp := Block42496.hpExp517613, ht := by decide },
  { original := ⟨42762, by norm_num⟩, p := 517613, hp := Block42496.hp517613, r := 156656, t := 370843, hrt := by decide, hc1 := Block42496.hc1517613, hpExp := Block42496.hpExp517613, ht := by decide },
  { original := ⟨42763, by norm_num⟩, p := 517619, hp := Block42496.hp517619, r := 70086, t := 357316, hrt := by decide, hc1 := Block42496.hc1517619, hpExp := Block42496.hpExp517619, ht := by decide },
  { original := ⟨42764, by norm_num⟩, p := 517619, hp := Block42496.hp517619, r := 290807, t := 297063, hrt := by decide, hc1 := Block42496.hc1517619, hpExp := Block42496.hpExp517619, ht := by decide },
  { original := ⟨42765, by norm_num⟩, p := 517619, hp := Block42496.hp517619, r := 468198, t := 380859, hrt := by decide, hc1 := Block42496.hc1517619, hpExp := Block42496.hpExp517619, ht := by decide },
  { original := ⟨42766, by norm_num⟩, p := 517637, hp := Block42496.hp517637, r := 311762, t := 308363, hrt := by decide, hc1 := Block42496.hc1517637, hpExp := Block42496.hpExp517637, ht := by decide },
  { original := ⟨42767, by norm_num⟩, p := 517711, hp := Block42496.hp517711, r := 77640, t := 390104, hrt := by decide, hc1 := Block42496.hc1517711, hpExp := Block42496.hpExp517711, ht := by decide },
  { original := ⟨42768, by norm_num⟩, p := 517717, hp := Block42496.hp517717, r := 305152, t := 258634, hrt := by decide, hc1 := Block42496.hc1517717, hpExp := Block42496.hpExp517717, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime42496 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert42496 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert42496_original : CertSeq 42496 cert42496 := by intro i; fin_cases i <;> rfl

theorem cert42496_rawRoot (i : Fin 256) : rawEval (cert42496 i).p (cert42496 i).r = 0 := by
  exact cert_rawRoot (cert42496 i)

@[simp] theorem prime42496_absNorm (i : Fin 256) :
    (prime42496 i).asIdeal.absNorm = (cert42496 i).p := by
  simp [prime42496]

@[simp] theorem prime42496_inertiaDeg (i : Fin 256) :
    (prime42496 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime42496]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert42496_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert42496_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime42496_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime42496_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
