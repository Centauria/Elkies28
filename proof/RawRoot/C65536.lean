import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block65536
theorem hp824029 : Nat.Prime 824029 := by norm_num
theorem hc1824029 : (K28Cubic.c1 : ZMod 824029) ≠ 0 := by decide
theorem hpExp824029 : ¬ 824029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824063 : Nat.Prime 824063 := by norm_num
theorem hc1824063 : (K28Cubic.c1 : ZMod 824063) ≠ 0 := by decide
theorem hpExp824063 : ¬ 824063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824081 : Nat.Prime 824081 := by norm_num
theorem hc1824081 : (K28Cubic.c1 : ZMod 824081) ≠ 0 := by decide
theorem hpExp824081 : ¬ 824081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824099 : Nat.Prime 824099 := by norm_num
theorem hc1824099 : (K28Cubic.c1 : ZMod 824099) ≠ 0 := by decide
theorem hpExp824099 : ¬ 824099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824123 : Nat.Prime 824123 := by norm_num
theorem hc1824123 : (K28Cubic.c1 : ZMod 824123) ≠ 0 := by decide
theorem hpExp824123 : ¬ 824123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824179 : Nat.Prime 824179 := by norm_num
theorem hc1824179 : (K28Cubic.c1 : ZMod 824179) ≠ 0 := by decide
theorem hpExp824179 : ¬ 824179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824189 : Nat.Prime 824189 := by norm_num
theorem hc1824189 : (K28Cubic.c1 : ZMod 824189) ≠ 0 := by decide
theorem hpExp824189 : ¬ 824189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824191 : Nat.Prime 824191 := by norm_num
theorem hc1824191 : (K28Cubic.c1 : ZMod 824191) ≠ 0 := by decide
theorem hpExp824191 : ¬ 824191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824227 : Nat.Prime 824227 := by norm_num
theorem hc1824227 : (K28Cubic.c1 : ZMod 824227) ≠ 0 := by decide
theorem hpExp824227 : ¬ 824227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824231 : Nat.Prime 824231 := by norm_num
theorem hc1824231 : (K28Cubic.c1 : ZMod 824231) ≠ 0 := by decide
theorem hpExp824231 : ¬ 824231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824233 : Nat.Prime 824233 := by norm_num
theorem hc1824233 : (K28Cubic.c1 : ZMod 824233) ≠ 0 := by decide
theorem hpExp824233 : ¬ 824233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824269 : Nat.Prime 824269 := by norm_num
theorem hc1824269 : (K28Cubic.c1 : ZMod 824269) ≠ 0 := by decide
theorem hpExp824269 : ¬ 824269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824287 : Nat.Prime 824287 := by norm_num
theorem hc1824287 : (K28Cubic.c1 : ZMod 824287) ≠ 0 := by decide
theorem hpExp824287 : ¬ 824287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824339 : Nat.Prime 824339 := by norm_num
theorem hc1824339 : (K28Cubic.c1 : ZMod 824339) ≠ 0 := by decide
theorem hpExp824339 : ¬ 824339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824399 : Nat.Prime 824399 := by norm_num
theorem hc1824399 : (K28Cubic.c1 : ZMod 824399) ≠ 0 := by decide
theorem hpExp824399 : ¬ 824399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824401 : Nat.Prime 824401 := by norm_num
theorem hc1824401 : (K28Cubic.c1 : ZMod 824401) ≠ 0 := by decide
theorem hpExp824401 : ¬ 824401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824419 : Nat.Prime 824419 := by norm_num
theorem hc1824419 : (K28Cubic.c1 : ZMod 824419) ≠ 0 := by decide
theorem hpExp824419 : ¬ 824419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824437 : Nat.Prime 824437 := by norm_num
theorem hc1824437 : (K28Cubic.c1 : ZMod 824437) ≠ 0 := by decide
theorem hpExp824437 : ¬ 824437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824443 : Nat.Prime 824443 := by norm_num
theorem hc1824443 : (K28Cubic.c1 : ZMod 824443) ≠ 0 := by decide
theorem hpExp824443 : ¬ 824443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824459 : Nat.Prime 824459 := by norm_num
theorem hc1824459 : (K28Cubic.c1 : ZMod 824459) ≠ 0 := by decide
theorem hpExp824459 : ¬ 824459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824477 : Nat.Prime 824477 := by norm_num
theorem hc1824477 : (K28Cubic.c1 : ZMod 824477) ≠ 0 := by decide
theorem hpExp824477 : ¬ 824477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824489 : Nat.Prime 824489 := by norm_num
theorem hc1824489 : (K28Cubic.c1 : ZMod 824489) ≠ 0 := by decide
theorem hpExp824489 : ¬ 824489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824513 : Nat.Prime 824513 := by norm_num
theorem hc1824513 : (K28Cubic.c1 : ZMod 824513) ≠ 0 := by decide
theorem hpExp824513 : ¬ 824513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824563 : Nat.Prime 824563 := by norm_num
theorem hc1824563 : (K28Cubic.c1 : ZMod 824563) ≠ 0 := by decide
theorem hpExp824563 : ¬ 824563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824609 : Nat.Prime 824609 := by norm_num
theorem hc1824609 : (K28Cubic.c1 : ZMod 824609) ≠ 0 := by decide
theorem hpExp824609 : ¬ 824609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824641 : Nat.Prime 824641 := by norm_num
theorem hc1824641 : (K28Cubic.c1 : ZMod 824641) ≠ 0 := by decide
theorem hpExp824641 : ¬ 824641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824647 : Nat.Prime 824647 := by norm_num
theorem hc1824647 : (K28Cubic.c1 : ZMod 824647) ≠ 0 := by decide
theorem hpExp824647 : ¬ 824647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824651 : Nat.Prime 824651 := by norm_num
theorem hc1824651 : (K28Cubic.c1 : ZMod 824651) ≠ 0 := by decide
theorem hpExp824651 : ¬ 824651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824669 : Nat.Prime 824669 := by norm_num
theorem hc1824669 : (K28Cubic.c1 : ZMod 824669) ≠ 0 := by decide
theorem hpExp824669 : ¬ 824669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824683 : Nat.Prime 824683 := by norm_num
theorem hc1824683 : (K28Cubic.c1 : ZMod 824683) ≠ 0 := by decide
theorem hpExp824683 : ¬ 824683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824699 : Nat.Prime 824699 := by norm_num
theorem hc1824699 : (K28Cubic.c1 : ZMod 824699) ≠ 0 := by decide
theorem hpExp824699 : ¬ 824699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824723 : Nat.Prime 824723 := by norm_num
theorem hc1824723 : (K28Cubic.c1 : ZMod 824723) ≠ 0 := by decide
theorem hpExp824723 : ¬ 824723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824741 : Nat.Prime 824741 := by norm_num
theorem hc1824741 : (K28Cubic.c1 : ZMod 824741) ≠ 0 := by decide
theorem hpExp824741 : ¬ 824741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824749 : Nat.Prime 824749 := by norm_num
theorem hc1824749 : (K28Cubic.c1 : ZMod 824749) ≠ 0 := by decide
theorem hpExp824749 : ¬ 824749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824773 : Nat.Prime 824773 := by norm_num
theorem hc1824773 : (K28Cubic.c1 : ZMod 824773) ≠ 0 := by decide
theorem hpExp824773 : ¬ 824773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824777 : Nat.Prime 824777 := by norm_num
theorem hc1824777 : (K28Cubic.c1 : ZMod 824777) ≠ 0 := by decide
theorem hpExp824777 : ¬ 824777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824801 : Nat.Prime 824801 := by norm_num
theorem hc1824801 : (K28Cubic.c1 : ZMod 824801) ≠ 0 := by decide
theorem hpExp824801 : ¬ 824801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824833 : Nat.Prime 824833 := by norm_num
theorem hc1824833 : (K28Cubic.c1 : ZMod 824833) ≠ 0 := by decide
theorem hpExp824833 : ¬ 824833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824843 : Nat.Prime 824843 := by norm_num
theorem hc1824843 : (K28Cubic.c1 : ZMod 824843) ≠ 0 := by decide
theorem hpExp824843 : ¬ 824843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824861 : Nat.Prime 824861 := by norm_num
theorem hc1824861 : (K28Cubic.c1 : ZMod 824861) ≠ 0 := by decide
theorem hpExp824861 : ¬ 824861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824899 : Nat.Prime 824899 := by norm_num
theorem hc1824899 : (K28Cubic.c1 : ZMod 824899) ≠ 0 := by decide
theorem hpExp824899 : ¬ 824899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824911 : Nat.Prime 824911 := by norm_num
theorem hc1824911 : (K28Cubic.c1 : ZMod 824911) ≠ 0 := by decide
theorem hpExp824911 : ¬ 824911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824921 : Nat.Prime 824921 := by norm_num
theorem hc1824921 : (K28Cubic.c1 : ZMod 824921) ≠ 0 := by decide
theorem hpExp824921 : ¬ 824921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824933 : Nat.Prime 824933 := by norm_num
theorem hc1824933 : (K28Cubic.c1 : ZMod 824933) ≠ 0 := by decide
theorem hpExp824933 : ¬ 824933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824939 : Nat.Prime 824939 := by norm_num
theorem hc1824939 : (K28Cubic.c1 : ZMod 824939) ≠ 0 := by decide
theorem hpExp824939 : ¬ 824939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824951 : Nat.Prime 824951 := by norm_num
theorem hc1824951 : (K28Cubic.c1 : ZMod 824951) ≠ 0 := by decide
theorem hpExp824951 : ¬ 824951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824977 : Nat.Prime 824977 := by norm_num
theorem hc1824977 : (K28Cubic.c1 : ZMod 824977) ≠ 0 := by decide
theorem hpExp824977 : ¬ 824977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824981 : Nat.Prime 824981 := by norm_num
theorem hc1824981 : (K28Cubic.c1 : ZMod 824981) ≠ 0 := by decide
theorem hpExp824981 : ¬ 824981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp824983 : Nat.Prime 824983 := by norm_num
theorem hc1824983 : (K28Cubic.c1 : ZMod 824983) ≠ 0 := by decide
theorem hpExp824983 : ¬ 824983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 824983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825007 : Nat.Prime 825007 := by norm_num
theorem hc1825007 : (K28Cubic.c1 : ZMod 825007) ≠ 0 := by decide
theorem hpExp825007 : ¬ 825007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825017 : Nat.Prime 825017 := by norm_num
theorem hc1825017 : (K28Cubic.c1 : ZMod 825017) ≠ 0 := by decide
theorem hpExp825017 : ¬ 825017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825029 : Nat.Prime 825029 := by norm_num
theorem hc1825029 : (K28Cubic.c1 : ZMod 825029) ≠ 0 := by decide
theorem hpExp825029 : ¬ 825029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825047 : Nat.Prime 825047 := by norm_num
theorem hc1825047 : (K28Cubic.c1 : ZMod 825047) ≠ 0 := by decide
theorem hpExp825047 : ¬ 825047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825049 : Nat.Prime 825049 := by norm_num
theorem hc1825049 : (K28Cubic.c1 : ZMod 825049) ≠ 0 := by decide
theorem hpExp825049 : ¬ 825049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825059 : Nat.Prime 825059 := by norm_num
theorem hc1825059 : (K28Cubic.c1 : ZMod 825059) ≠ 0 := by decide
theorem hpExp825059 : ¬ 825059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825067 : Nat.Prime 825067 := by norm_num
theorem hc1825067 : (K28Cubic.c1 : ZMod 825067) ≠ 0 := by decide
theorem hpExp825067 : ¬ 825067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825073 : Nat.Prime 825073 := by norm_num
theorem hc1825073 : (K28Cubic.c1 : ZMod 825073) ≠ 0 := by decide
theorem hpExp825073 : ¬ 825073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825101 : Nat.Prime 825101 := by norm_num
theorem hc1825101 : (K28Cubic.c1 : ZMod 825101) ≠ 0 := by decide
theorem hpExp825101 : ¬ 825101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825109 : Nat.Prime 825109 := by norm_num
theorem hc1825109 : (K28Cubic.c1 : ZMod 825109) ≠ 0 := by decide
theorem hpExp825109 : ¬ 825109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825131 : Nat.Prime 825131 := by norm_num
theorem hc1825131 : (K28Cubic.c1 : ZMod 825131) ≠ 0 := by decide
theorem hpExp825131 : ¬ 825131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825191 : Nat.Prime 825191 := by norm_num
theorem hc1825191 : (K28Cubic.c1 : ZMod 825191) ≠ 0 := by decide
theorem hpExp825191 : ¬ 825191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825193 : Nat.Prime 825193 := by norm_num
theorem hc1825193 : (K28Cubic.c1 : ZMod 825193) ≠ 0 := by decide
theorem hpExp825193 : ¬ 825193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825199 : Nat.Prime 825199 := by norm_num
theorem hc1825199 : (K28Cubic.c1 : ZMod 825199) ≠ 0 := by decide
theorem hpExp825199 : ¬ 825199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825203 : Nat.Prime 825203 := by norm_num
theorem hc1825203 : (K28Cubic.c1 : ZMod 825203) ≠ 0 := by decide
theorem hpExp825203 : ¬ 825203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825229 : Nat.Prime 825229 := by norm_num
theorem hc1825229 : (K28Cubic.c1 : ZMod 825229) ≠ 0 := by decide
theorem hpExp825229 : ¬ 825229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825241 : Nat.Prime 825241 := by norm_num
theorem hc1825241 : (K28Cubic.c1 : ZMod 825241) ≠ 0 := by decide
theorem hpExp825241 : ¬ 825241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825247 : Nat.Prime 825247 := by norm_num
theorem hc1825247 : (K28Cubic.c1 : ZMod 825247) ≠ 0 := by decide
theorem hpExp825247 : ¬ 825247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825281 : Nat.Prime 825281 := by norm_num
theorem hc1825281 : (K28Cubic.c1 : ZMod 825281) ≠ 0 := by decide
theorem hpExp825281 : ¬ 825281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825287 : Nat.Prime 825287 := by norm_num
theorem hc1825287 : (K28Cubic.c1 : ZMod 825287) ≠ 0 := by decide
theorem hpExp825287 : ¬ 825287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825329 : Nat.Prime 825329 := by norm_num
theorem hc1825329 : (K28Cubic.c1 : ZMod 825329) ≠ 0 := by decide
theorem hpExp825329 : ¬ 825329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825337 : Nat.Prime 825337 := by norm_num
theorem hc1825337 : (K28Cubic.c1 : ZMod 825337) ≠ 0 := by decide
theorem hpExp825337 : ¬ 825337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825389 : Nat.Prime 825389 := by norm_num
theorem hc1825389 : (K28Cubic.c1 : ZMod 825389) ≠ 0 := by decide
theorem hpExp825389 : ¬ 825389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825397 : Nat.Prime 825397 := by norm_num
theorem hc1825397 : (K28Cubic.c1 : ZMod 825397) ≠ 0 := by decide
theorem hpExp825397 : ¬ 825397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825413 : Nat.Prime 825413 := by norm_num
theorem hc1825413 : (K28Cubic.c1 : ZMod 825413) ≠ 0 := by decide
theorem hpExp825413 : ¬ 825413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825421 : Nat.Prime 825421 := by norm_num
theorem hc1825421 : (K28Cubic.c1 : ZMod 825421) ≠ 0 := by decide
theorem hpExp825421 : ¬ 825421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825439 : Nat.Prime 825439 := by norm_num
theorem hc1825439 : (K28Cubic.c1 : ZMod 825439) ≠ 0 := by decide
theorem hpExp825439 : ¬ 825439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825467 : Nat.Prime 825467 := by norm_num
theorem hc1825467 : (K28Cubic.c1 : ZMod 825467) ≠ 0 := by decide
theorem hpExp825467 : ¬ 825467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825479 : Nat.Prime 825479 := by norm_num
theorem hc1825479 : (K28Cubic.c1 : ZMod 825479) ≠ 0 := by decide
theorem hpExp825479 : ¬ 825479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825491 : Nat.Prime 825491 := by norm_num
theorem hc1825491 : (K28Cubic.c1 : ZMod 825491) ≠ 0 := by decide
theorem hpExp825491 : ¬ 825491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825551 : Nat.Prime 825551 := by norm_num
theorem hc1825551 : (K28Cubic.c1 : ZMod 825551) ≠ 0 := by decide
theorem hpExp825551 : ¬ 825551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825577 : Nat.Prime 825577 := by norm_num
theorem hc1825577 : (K28Cubic.c1 : ZMod 825577) ≠ 0 := by decide
theorem hpExp825577 : ¬ 825577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825593 : Nat.Prime 825593 := by norm_num
theorem hc1825593 : (K28Cubic.c1 : ZMod 825593) ≠ 0 := by decide
theorem hpExp825593 : ¬ 825593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825611 : Nat.Prime 825611 := by norm_num
theorem hc1825611 : (K28Cubic.c1 : ZMod 825611) ≠ 0 := by decide
theorem hpExp825611 : ¬ 825611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825637 : Nat.Prime 825637 := by norm_num
theorem hc1825637 : (K28Cubic.c1 : ZMod 825637) ≠ 0 := by decide
theorem hpExp825637 : ¬ 825637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825647 : Nat.Prime 825647 := by norm_num
theorem hc1825647 : (K28Cubic.c1 : ZMod 825647) ≠ 0 := by decide
theorem hpExp825647 : ¬ 825647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825689 : Nat.Prime 825689 := by norm_num
theorem hc1825689 : (K28Cubic.c1 : ZMod 825689) ≠ 0 := by decide
theorem hpExp825689 : ¬ 825689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825697 : Nat.Prime 825697 := by norm_num
theorem hc1825697 : (K28Cubic.c1 : ZMod 825697) ≠ 0 := by decide
theorem hpExp825697 : ¬ 825697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825709 : Nat.Prime 825709 := by norm_num
theorem hc1825709 : (K28Cubic.c1 : ZMod 825709) ≠ 0 := by decide
theorem hpExp825709 : ¬ 825709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825739 : Nat.Prime 825739 := by norm_num
theorem hc1825739 : (K28Cubic.c1 : ZMod 825739) ≠ 0 := by decide
theorem hpExp825739 : ¬ 825739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825763 : Nat.Prime 825763 := by norm_num
theorem hc1825763 : (K28Cubic.c1 : ZMod 825763) ≠ 0 := by decide
theorem hpExp825763 : ¬ 825763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825779 : Nat.Prime 825779 := by norm_num
theorem hc1825779 : (K28Cubic.c1 : ZMod 825779) ≠ 0 := by decide
theorem hpExp825779 : ¬ 825779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825791 : Nat.Prime 825791 := by norm_num
theorem hc1825791 : (K28Cubic.c1 : ZMod 825791) ≠ 0 := by decide
theorem hpExp825791 : ¬ 825791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825827 : Nat.Prime 825827 := by norm_num
theorem hc1825827 : (K28Cubic.c1 : ZMod 825827) ≠ 0 := by decide
theorem hpExp825827 : ¬ 825827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825829 : Nat.Prime 825829 := by norm_num
theorem hc1825829 : (K28Cubic.c1 : ZMod 825829) ≠ 0 := by decide
theorem hpExp825829 : ¬ 825829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825857 : Nat.Prime 825857 := by norm_num
theorem hc1825857 : (K28Cubic.c1 : ZMod 825857) ≠ 0 := by decide
theorem hpExp825857 : ¬ 825857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825883 : Nat.Prime 825883 := by norm_num
theorem hc1825883 : (K28Cubic.c1 : ZMod 825883) ≠ 0 := by decide
theorem hpExp825883 : ¬ 825883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825919 : Nat.Prime 825919 := by norm_num
theorem hc1825919 : (K28Cubic.c1 : ZMod 825919) ≠ 0 := by decide
theorem hpExp825919 : ¬ 825919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825947 : Nat.Prime 825947 := by norm_num
theorem hc1825947 : (K28Cubic.c1 : ZMod 825947) ≠ 0 := by decide
theorem hpExp825947 : ¬ 825947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825961 : Nat.Prime 825961 := by norm_num
theorem hc1825961 : (K28Cubic.c1 : ZMod 825961) ≠ 0 := by decide
theorem hpExp825961 : ¬ 825961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825971 : Nat.Prime 825971 := by norm_num
theorem hc1825971 : (K28Cubic.c1 : ZMod 825971) ≠ 0 := by decide
theorem hpExp825971 : ¬ 825971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp825983 : Nat.Prime 825983 := by norm_num
theorem hc1825983 : (K28Cubic.c1 : ZMod 825983) ≠ 0 := by decide
theorem hpExp825983 : ¬ 825983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 825983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826019 : Nat.Prime 826019 := by norm_num
theorem hc1826019 : (K28Cubic.c1 : ZMod 826019) ≠ 0 := by decide
theorem hpExp826019 : ¬ 826019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826037 : Nat.Prime 826037 := by norm_num
theorem hc1826037 : (K28Cubic.c1 : ZMod 826037) ≠ 0 := by decide
theorem hpExp826037 : ¬ 826037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826039 : Nat.Prime 826039 := by norm_num
theorem hc1826039 : (K28Cubic.c1 : ZMod 826039) ≠ 0 := by decide
theorem hpExp826039 : ¬ 826039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826051 : Nat.Prime 826051 := by norm_num
theorem hc1826051 : (K28Cubic.c1 : ZMod 826051) ≠ 0 := by decide
theorem hpExp826051 : ¬ 826051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826069 : Nat.Prime 826069 := by norm_num
theorem hc1826069 : (K28Cubic.c1 : ZMod 826069) ≠ 0 := by decide
theorem hpExp826069 : ¬ 826069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826093 : Nat.Prime 826093 := by norm_num
theorem hc1826093 : (K28Cubic.c1 : ZMod 826093) ≠ 0 := by decide
theorem hpExp826093 : ¬ 826093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826097 : Nat.Prime 826097 := by norm_num
theorem hc1826097 : (K28Cubic.c1 : ZMod 826097) ≠ 0 := by decide
theorem hpExp826097 : ¬ 826097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826153 : Nat.Prime 826153 := by norm_num
theorem hc1826153 : (K28Cubic.c1 : ZMod 826153) ≠ 0 := by decide
theorem hpExp826153 : ¬ 826153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826169 : Nat.Prime 826169 := by norm_num
theorem hc1826169 : (K28Cubic.c1 : ZMod 826169) ≠ 0 := by decide
theorem hpExp826169 : ¬ 826169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826171 : Nat.Prime 826171 := by norm_num
theorem hc1826171 : (K28Cubic.c1 : ZMod 826171) ≠ 0 := by decide
theorem hpExp826171 : ¬ 826171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826201 : Nat.Prime 826201 := by norm_num
theorem hc1826201 : (K28Cubic.c1 : ZMod 826201) ≠ 0 := by decide
theorem hpExp826201 : ¬ 826201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826211 : Nat.Prime 826211 := by norm_num
theorem hc1826211 : (K28Cubic.c1 : ZMod 826211) ≠ 0 := by decide
theorem hpExp826211 : ¬ 826211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826283 : Nat.Prime 826283 := by norm_num
theorem hc1826283 : (K28Cubic.c1 : ZMod 826283) ≠ 0 := by decide
theorem hpExp826283 : ¬ 826283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826289 : Nat.Prime 826289 := by norm_num
theorem hc1826289 : (K28Cubic.c1 : ZMod 826289) ≠ 0 := by decide
theorem hpExp826289 : ¬ 826289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826303 : Nat.Prime 826303 := by norm_num
theorem hc1826303 : (K28Cubic.c1 : ZMod 826303) ≠ 0 := by decide
theorem hpExp826303 : ¬ 826303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826313 : Nat.Prime 826313 := by norm_num
theorem hc1826313 : (K28Cubic.c1 : ZMod 826313) ≠ 0 := by decide
theorem hpExp826313 : ¬ 826313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826349 : Nat.Prime 826349 := by norm_num
theorem hc1826349 : (K28Cubic.c1 : ZMod 826349) ≠ 0 := by decide
theorem hpExp826349 : ¬ 826349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826351 : Nat.Prime 826351 := by norm_num
theorem hc1826351 : (K28Cubic.c1 : ZMod 826351) ≠ 0 := by decide
theorem hpExp826351 : ¬ 826351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826379 : Nat.Prime 826379 := by norm_num
theorem hc1826379 : (K28Cubic.c1 : ZMod 826379) ≠ 0 := by decide
theorem hpExp826379 : ¬ 826379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826381 : Nat.Prime 826381 := by norm_num
theorem hc1826381 : (K28Cubic.c1 : ZMod 826381) ≠ 0 := by decide
theorem hpExp826381 : ¬ 826381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826391 : Nat.Prime 826391 := by norm_num
theorem hc1826391 : (K28Cubic.c1 : ZMod 826391) ≠ 0 := by decide
theorem hpExp826391 : ¬ 826391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826393 : Nat.Prime 826393 := by norm_num
theorem hc1826393 : (K28Cubic.c1 : ZMod 826393) ≠ 0 := by decide
theorem hpExp826393 : ¬ 826393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826403 : Nat.Prime 826403 := by norm_num
theorem hc1826403 : (K28Cubic.c1 : ZMod 826403) ≠ 0 := by decide
theorem hpExp826403 : ¬ 826403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826411 : Nat.Prime 826411 := by norm_num
theorem hc1826411 : (K28Cubic.c1 : ZMod 826411) ≠ 0 := by decide
theorem hpExp826411 : ¬ 826411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826453 : Nat.Prime 826453 := by norm_num
theorem hc1826453 : (K28Cubic.c1 : ZMod 826453) ≠ 0 := by decide
theorem hpExp826453 : ¬ 826453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826477 : Nat.Prime 826477 := by norm_num
theorem hc1826477 : (K28Cubic.c1 : ZMod 826477) ≠ 0 := by decide
theorem hpExp826477 : ¬ 826477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826493 : Nat.Prime 826493 := by norm_num
theorem hc1826493 : (K28Cubic.c1 : ZMod 826493) ≠ 0 := by decide
theorem hpExp826493 : ¬ 826493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826541 : Nat.Prime 826541 := by norm_num
theorem hc1826541 : (K28Cubic.c1 : ZMod 826541) ≠ 0 := by decide
theorem hpExp826541 : ¬ 826541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826549 : Nat.Prime 826549 := by norm_num
theorem hc1826549 : (K28Cubic.c1 : ZMod 826549) ≠ 0 := by decide
theorem hpExp826549 : ¬ 826549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826571 : Nat.Prime 826571 := by norm_num
theorem hc1826571 : (K28Cubic.c1 : ZMod 826571) ≠ 0 := by decide
theorem hpExp826571 : ¬ 826571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826583 : Nat.Prime 826583 := by norm_num
theorem hc1826583 : (K28Cubic.c1 : ZMod 826583) ≠ 0 := by decide
theorem hpExp826583 : ¬ 826583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826603 : Nat.Prime 826603 := by norm_num
theorem hc1826603 : (K28Cubic.c1 : ZMod 826603) ≠ 0 := by decide
theorem hpExp826603 : ¬ 826603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826621 : Nat.Prime 826621 := by norm_num
theorem hc1826621 : (K28Cubic.c1 : ZMod 826621) ≠ 0 := by decide
theorem hpExp826621 : ¬ 826621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826663 : Nat.Prime 826663 := by norm_num
theorem hc1826663 : (K28Cubic.c1 : ZMod 826663) ≠ 0 := by decide
theorem hpExp826663 : ¬ 826663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826667 : Nat.Prime 826667 := by norm_num
theorem hc1826667 : (K28Cubic.c1 : ZMod 826667) ≠ 0 := by decide
theorem hpExp826667 : ¬ 826667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826673 : Nat.Prime 826673 := by norm_num
theorem hc1826673 : (K28Cubic.c1 : ZMod 826673) ≠ 0 := by decide
theorem hpExp826673 : ¬ 826673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826681 : Nat.Prime 826681 := by norm_num
theorem hc1826681 : (K28Cubic.c1 : ZMod 826681) ≠ 0 := by decide
theorem hpExp826681 : ¬ 826681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826697 : Nat.Prime 826697 := by norm_num
theorem hc1826697 : (K28Cubic.c1 : ZMod 826697) ≠ 0 := by decide
theorem hpExp826697 : ¬ 826697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826699 : Nat.Prime 826699 := by norm_num
theorem hc1826699 : (K28Cubic.c1 : ZMod 826699) ≠ 0 := by decide
theorem hpExp826699 : ¬ 826699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826711 : Nat.Prime 826711 := by norm_num
theorem hc1826711 : (K28Cubic.c1 : ZMod 826711) ≠ 0 := by decide
theorem hpExp826711 : ¬ 826711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826723 : Nat.Prime 826723 := by norm_num
theorem hc1826723 : (K28Cubic.c1 : ZMod 826723) ≠ 0 := by decide
theorem hpExp826723 : ¬ 826723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826729 : Nat.Prime 826729 := by norm_num
theorem hc1826729 : (K28Cubic.c1 : ZMod 826729) ≠ 0 := by decide
theorem hpExp826729 : ¬ 826729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826753 : Nat.Prime 826753 := by norm_num
theorem hc1826753 : (K28Cubic.c1 : ZMod 826753) ≠ 0 := by decide
theorem hpExp826753 : ¬ 826753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826759 : Nat.Prime 826759 := by norm_num
theorem hc1826759 : (K28Cubic.c1 : ZMod 826759) ≠ 0 := by decide
theorem hpExp826759 : ¬ 826759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826799 : Nat.Prime 826799 := by norm_num
theorem hc1826799 : (K28Cubic.c1 : ZMod 826799) ≠ 0 := by decide
theorem hpExp826799 : ¬ 826799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826807 : Nat.Prime 826807 := by norm_num
theorem hc1826807 : (K28Cubic.c1 : ZMod 826807) ≠ 0 := by decide
theorem hpExp826807 : ¬ 826807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826811 : Nat.Prime 826811 := by norm_num
theorem hc1826811 : (K28Cubic.c1 : ZMod 826811) ≠ 0 := by decide
theorem hpExp826811 : ¬ 826811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826831 : Nat.Prime 826831 := by norm_num
theorem hc1826831 : (K28Cubic.c1 : ZMod 826831) ≠ 0 := by decide
theorem hpExp826831 : ¬ 826831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826867 : Nat.Prime 826867 := by norm_num
theorem hc1826867 : (K28Cubic.c1 : ZMod 826867) ≠ 0 := by decide
theorem hpExp826867 : ¬ 826867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826879 : Nat.Prime 826879 := by norm_num
theorem hc1826879 : (K28Cubic.c1 : ZMod 826879) ≠ 0 := by decide
theorem hpExp826879 : ¬ 826879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826883 : Nat.Prime 826883 := by norm_num
theorem hc1826883 : (K28Cubic.c1 : ZMod 826883) ≠ 0 := by decide
theorem hpExp826883 : ¬ 826883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826907 : Nat.Prime 826907 := by norm_num
theorem hc1826907 : (K28Cubic.c1 : ZMod 826907) ≠ 0 := by decide
theorem hpExp826907 : ¬ 826907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826921 : Nat.Prime 826921 := by norm_num
theorem hc1826921 : (K28Cubic.c1 : ZMod 826921) ≠ 0 := by decide
theorem hpExp826921 : ¬ 826921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826927 : Nat.Prime 826927 := by norm_num
theorem hc1826927 : (K28Cubic.c1 : ZMod 826927) ≠ 0 := by decide
theorem hpExp826927 : ¬ 826927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826939 : Nat.Prime 826939 := by norm_num
theorem hc1826939 : (K28Cubic.c1 : ZMod 826939) ≠ 0 := by decide
theorem hpExp826939 : ¬ 826939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826957 : Nat.Prime 826957 := by norm_num
theorem hc1826957 : (K28Cubic.c1 : ZMod 826957) ≠ 0 := by decide
theorem hpExp826957 : ¬ 826957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826963 : Nat.Prime 826963 := by norm_num
theorem hc1826963 : (K28Cubic.c1 : ZMod 826963) ≠ 0 := by decide
theorem hpExp826963 : ¬ 826963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826967 : Nat.Prime 826967 := by norm_num
theorem hc1826967 : (K28Cubic.c1 : ZMod 826967) ≠ 0 := by decide
theorem hpExp826967 : ¬ 826967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826979 : Nat.Prime 826979 := by norm_num
theorem hc1826979 : (K28Cubic.c1 : ZMod 826979) ≠ 0 := by decide
theorem hpExp826979 : ¬ 826979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp826997 : Nat.Prime 826997 := by norm_num
theorem hc1826997 : (K28Cubic.c1 : ZMod 826997) ≠ 0 := by decide
theorem hpExp826997 : ¬ 826997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 826997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827009 : Nat.Prime 827009 := by norm_num
theorem hc1827009 : (K28Cubic.c1 : ZMod 827009) ≠ 0 := by decide
theorem hpExp827009 : ¬ 827009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827041 : Nat.Prime 827041 := by norm_num
theorem hc1827041 : (K28Cubic.c1 : ZMod 827041) ≠ 0 := by decide
theorem hpExp827041 : ¬ 827041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827063 : Nat.Prime 827063 := by norm_num
theorem hc1827063 : (K28Cubic.c1 : ZMod 827063) ≠ 0 := by decide
theorem hpExp827063 : ¬ 827063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827087 : Nat.Prime 827087 := by norm_num
theorem hc1827087 : (K28Cubic.c1 : ZMod 827087) ≠ 0 := by decide
theorem hpExp827087 : ¬ 827087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827129 : Nat.Prime 827129 := by norm_num
theorem hc1827129 : (K28Cubic.c1 : ZMod 827129) ≠ 0 := by decide
theorem hpExp827129 : ¬ 827129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827131 : Nat.Prime 827131 := by norm_num
theorem hc1827131 : (K28Cubic.c1 : ZMod 827131) ≠ 0 := by decide
theorem hpExp827131 : ¬ 827131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827143 : Nat.Prime 827143 := by norm_num
theorem hc1827143 : (K28Cubic.c1 : ZMod 827143) ≠ 0 := by decide
theorem hpExp827143 : ¬ 827143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827161 : Nat.Prime 827161 := by norm_num
theorem hc1827161 : (K28Cubic.c1 : ZMod 827161) ≠ 0 := by decide
theorem hpExp827161 : ¬ 827161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827213 : Nat.Prime 827213 := by norm_num
theorem hc1827213 : (K28Cubic.c1 : ZMod 827213) ≠ 0 := by decide
theorem hpExp827213 : ¬ 827213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827227 : Nat.Prime 827227 := by norm_num
theorem hc1827227 : (K28Cubic.c1 : ZMod 827227) ≠ 0 := by decide
theorem hpExp827227 : ¬ 827227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827293 : Nat.Prime 827293 := by norm_num
theorem hc1827293 : (K28Cubic.c1 : ZMod 827293) ≠ 0 := by decide
theorem hpExp827293 : ¬ 827293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827303 : Nat.Prime 827303 := by norm_num
theorem hc1827303 : (K28Cubic.c1 : ZMod 827303) ≠ 0 := by decide
theorem hpExp827303 : ¬ 827303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827311 : Nat.Prime 827311 := by norm_num
theorem hc1827311 : (K28Cubic.c1 : ZMod 827311) ≠ 0 := by decide
theorem hpExp827311 : ¬ 827311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp827327 : Nat.Prime 827327 := by norm_num
theorem hc1827327 : (K28Cubic.c1 : ZMod 827327) ≠ 0 := by decide
theorem hpExp827327 : ¬ 827327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block65536

/-- Raw-root certificates 65536 through 65791; original columns are stored explicitly. -/
def cert65536 : Fin 256 → RootCert := ![
  { original := ⟨65553, by norm_num⟩, p := 824029, hp := Block65536.hp824029, r := 341427, t := 792118, hrt := by decide, hc1 := Block65536.hc1824029, hpExp := Block65536.hpExp824029, ht := by decide },
  { original := ⟨65554, by norm_num⟩, p := 824029, hp := Block65536.hp824029, r := 363771, t := 538419, hrt := by decide, hc1 := Block65536.hc1824029, hpExp := Block65536.hpExp824029, ht := by decide },
  { original := ⟨65555, by norm_num⟩, p := 824063, hp := Block65536.hp824063, r := 168931, t := 228307, hrt := by decide, hc1 := Block65536.hc1824063, hpExp := Block65536.hpExp824063, ht := by decide },
  { original := ⟨65556, by norm_num⟩, p := 824081, hp := Block65536.hp824081, r := 58615, t := 385474, hrt := by decide, hc1 := Block65536.hc1824081, hpExp := Block65536.hpExp824081, ht := by decide },
  { original := ⟨65557, by norm_num⟩, p := 824099, hp := Block65536.hp824099, r := 791892, t := 617076, hrt := by decide, hc1 := Block65536.hc1824099, hpExp := Block65536.hpExp824099, ht := by decide },
  { original := ⟨65558, by norm_num⟩, p := 824123, hp := Block65536.hp824123, r := 571481, t := 78921, hrt := by decide, hc1 := Block65536.hc1824123, hpExp := Block65536.hpExp824123, ht := by decide },
  { original := ⟨65559, by norm_num⟩, p := 824179, hp := Block65536.hp824179, r := 258287, t := 383975, hrt := by decide, hc1 := Block65536.hc1824179, hpExp := Block65536.hpExp824179, ht := by decide },
  { original := ⟨65560, by norm_num⟩, p := 824189, hp := Block65536.hp824189, r := 446678, t := 334826, hrt := by decide, hc1 := Block65536.hc1824189, hpExp := Block65536.hpExp824189, ht := by decide },
  { original := ⟨65561, by norm_num⟩, p := 824191, hp := Block65536.hp824191, r := 264559, t := 439921, hrt := by decide, hc1 := Block65536.hc1824191, hpExp := Block65536.hpExp824191, ht := by decide },
  { original := ⟨65562, by norm_num⟩, p := 824227, hp := Block65536.hp824227, r := 273048, t := 407363, hrt := by decide, hc1 := Block65536.hc1824227, hpExp := Block65536.hpExp824227, ht := by decide },
  { original := ⟨65563, by norm_num⟩, p := 824231, hp := Block65536.hp824231, r := 186285, t := 364951, hrt := by decide, hc1 := Block65536.hc1824231, hpExp := Block65536.hpExp824231, ht := by decide },
  { original := ⟨65564, by norm_num⟩, p := 824231, hp := Block65536.hp824231, r := 401286, t := 435458, hrt := by decide, hc1 := Block65536.hc1824231, hpExp := Block65536.hpExp824231, ht := by decide },
  { original := ⟨65565, by norm_num⟩, p := 824231, hp := Block65536.hp824231, r := 507193, t := 23822, hrt := by decide, hc1 := Block65536.hc1824231, hpExp := Block65536.hpExp824231, ht := by decide },
  { original := ⟨65566, by norm_num⟩, p := 824233, hp := Block65536.hp824233, r := 4223, t := 524534, hrt := by decide, hc1 := Block65536.hc1824233, hpExp := Block65536.hpExp824233, ht := by decide },
  { original := ⟨65567, by norm_num⟩, p := 824233, hp := Block65536.hp824233, r := 470626, t := 675360, hrt := by decide, hc1 := Block65536.hc1824233, hpExp := Block65536.hpExp824233, ht := by decide },
  { original := ⟨65568, by norm_num⟩, p := 824233, hp := Block65536.hp824233, r := 686972, t := 448572, hrt := by decide, hc1 := Block65536.hc1824233, hpExp := Block65536.hpExp824233, ht := by decide },
  { original := ⟨65569, by norm_num⟩, p := 824269, hp := Block65536.hp824269, r := 353163, t := 84020, hrt := by decide, hc1 := Block65536.hc1824269, hpExp := Block65536.hpExp824269, ht := by decide },
  { original := ⟨65570, by norm_num⟩, p := 824287, hp := Block65536.hp824287, r := 204638, t := 777453, hrt := by decide, hc1 := Block65536.hc1824287, hpExp := Block65536.hpExp824287, ht := by decide },
  { original := ⟨65571, by norm_num⟩, p := 824339, hp := Block65536.hp824339, r := 207398, t := 621737, hrt := by decide, hc1 := Block65536.hc1824339, hpExp := Block65536.hpExp824339, ht := by decide },
  { original := ⟨65572, by norm_num⟩, p := 824339, hp := Block65536.hp824339, r := 387197, t := 120000, hrt := by decide, hc1 := Block65536.hc1824339, hpExp := Block65536.hpExp824339, ht := by decide },
  { original := ⟨65573, by norm_num⟩, p := 824339, hp := Block65536.hp824339, r := 763889, t := 82602, hrt := by decide, hc1 := Block65536.hc1824339, hpExp := Block65536.hpExp824339, ht := by decide },
  { original := ⟨65574, by norm_num⟩, p := 824399, hp := Block65536.hp824399, r := 77573, t := 587112, hrt := by decide, hc1 := Block65536.hc1824399, hpExp := Block65536.hpExp824399, ht := by decide },
  { original := ⟨65575, by norm_num⟩, p := 824401, hp := Block65536.hp824401, r := 250208, t := 211440, hrt := by decide, hc1 := Block65536.hc1824401, hpExp := Block65536.hpExp824401, ht := by decide },
  { original := ⟨65576, by norm_num⟩, p := 824401, hp := Block65536.hp824401, r := 258932, t := 254839, hrt := by decide, hc1 := Block65536.hc1824401, hpExp := Block65536.hpExp824401, ht := by decide },
  { original := ⟨65577, by norm_num⟩, p := 824401, hp := Block65536.hp824401, r := 617649, t := 358122, hrt := by decide, hc1 := Block65536.hc1824401, hpExp := Block65536.hpExp824401, ht := by decide },
  { original := ⟨65578, by norm_num⟩, p := 824419, hp := Block65536.hp824419, r := 99079, t := 739633, hrt := by decide, hc1 := Block65536.hc1824419, hpExp := Block65536.hpExp824419, ht := by decide },
  { original := ⟨65579, by norm_num⟩, p := 824419, hp := Block65536.hp824419, r := 629755, t := 749616, hrt := by decide, hc1 := Block65536.hc1824419, hpExp := Block65536.hpExp824419, ht := by decide },
  { original := ⟨65580, by norm_num⟩, p := 824419, hp := Block65536.hp824419, r := 675540, t := 159589, hrt := by decide, hc1 := Block65536.hc1824419, hpExp := Block65536.hpExp824419, ht := by decide },
  { original := ⟨65581, by norm_num⟩, p := 824437, hp := Block65536.hp824437, r := 557927, t := 628839, hrt := by decide, hc1 := Block65536.hc1824437, hpExp := Block65536.hpExp824437, ht := by decide },
  { original := ⟨65582, by norm_num⟩, p := 824443, hp := Block65536.hp824443, r := 23046, t := 334124, hrt := by decide, hc1 := Block65536.hc1824443, hpExp := Block65536.hpExp824443, ht := by decide },
  { original := ⟨65583, by norm_num⟩, p := 824443, hp := Block65536.hp824443, r := 278718, t := 36588, hrt := by decide, hc1 := Block65536.hc1824443, hpExp := Block65536.hpExp824443, ht := by decide },
  { original := ⟨65584, by norm_num⟩, p := 824443, hp := Block65536.hp824443, r := 481963, t := 453731, hrt := by decide, hc1 := Block65536.hc1824443, hpExp := Block65536.hpExp824443, ht := by decide },
  { original := ⟨65585, by norm_num⟩, p := 824459, hp := Block65536.hp824459, r := 28013, t := 202565, hrt := by decide, hc1 := Block65536.hc1824459, hpExp := Block65536.hpExp824459, ht := by decide },
  { original := ⟨65586, by norm_num⟩, p := 824477, hp := Block65536.hp824477, r := 8562, t := 212495, hrt := by decide, hc1 := Block65536.hc1824477, hpExp := Block65536.hpExp824477, ht := by decide },
  { original := ⟨65587, by norm_num⟩, p := 824489, hp := Block65536.hp824489, r := 649812, t := 741802, hrt := by decide, hc1 := Block65536.hc1824489, hpExp := Block65536.hpExp824489, ht := by decide },
  { original := ⟨65588, by norm_num⟩, p := 824513, hp := Block65536.hp824513, r := 677602, t := 336212, hrt := by decide, hc1 := Block65536.hc1824513, hpExp := Block65536.hpExp824513, ht := by decide },
  { original := ⟨65589, by norm_num⟩, p := 824563, hp := Block65536.hp824563, r := 49198, t := 178652, hrt := by decide, hc1 := Block65536.hc1824563, hpExp := Block65536.hpExp824563, ht := by decide },
  { original := ⟨65590, by norm_num⟩, p := 824563, hp := Block65536.hp824563, r := 201178, t := 238301, hrt := by decide, hc1 := Block65536.hc1824563, hpExp := Block65536.hpExp824563, ht := by decide },
  { original := ⟨65591, by norm_num⟩, p := 824563, hp := Block65536.hp824563, r := 515987, t := 407610, hrt := by decide, hc1 := Block65536.hc1824563, hpExp := Block65536.hpExp824563, ht := by decide },
  { original := ⟨65592, by norm_num⟩, p := 824609, hp := Block65536.hp824609, r := 811307, t := 734582, hrt := by decide, hc1 := Block65536.hc1824609, hpExp := Block65536.hpExp824609, ht := by decide },
  { original := ⟨65593, by norm_num⟩, p := 824641, hp := Block65536.hp824641, r := 60032, t := 185274, hrt := by decide, hc1 := Block65536.hc1824641, hpExp := Block65536.hpExp824641, ht := by decide },
  { original := ⟨65594, by norm_num⟩, p := 824641, hp := Block65536.hp824641, r := 779783, t := 292078, hrt := by decide, hc1 := Block65536.hc1824641, hpExp := Block65536.hpExp824641, ht := by decide },
  { original := ⟨65595, by norm_num⟩, p := 824641, hp := Block65536.hp824641, r := 813875, t := 347289, hrt := by decide, hc1 := Block65536.hc1824641, hpExp := Block65536.hpExp824641, ht := by decide },
  { original := ⟨65596, by norm_num⟩, p := 824647, hp := Block65536.hp824647, r := 675639, t := 807568, hrt := by decide, hc1 := Block65536.hc1824647, hpExp := Block65536.hpExp824647, ht := by decide },
  { original := ⟨65597, by norm_num⟩, p := 824651, hp := Block65536.hp824651, r := 99172, t := 170432, hrt := by decide, hc1 := Block65536.hc1824651, hpExp := Block65536.hpExp824651, ht := by decide },
  { original := ⟨65598, by norm_num⟩, p := 824669, hp := Block65536.hp824669, r := 38111, t := 711861, hrt := by decide, hc1 := Block65536.hc1824669, hpExp := Block65536.hpExp824669, ht := by decide },
  { original := ⟨65599, by norm_num⟩, p := 824669, hp := Block65536.hp824669, r := 89472, t := 638084, hrt := by decide, hc1 := Block65536.hc1824669, hpExp := Block65536.hpExp824669, ht := by decide },
  { original := ⟨65600, by norm_num⟩, p := 824669, hp := Block65536.hp824669, r := 207610, t := 299393, hrt := by decide, hc1 := Block65536.hc1824669, hpExp := Block65536.hpExp824669, ht := by decide },
  { original := ⟨65601, by norm_num⟩, p := 824683, hp := Block65536.hp824683, r := 43840, t := 456913, hrt := by decide, hc1 := Block65536.hc1824683, hpExp := Block65536.hpExp824683, ht := by decide },
  { original := ⟨65602, by norm_num⟩, p := 824699, hp := Block65536.hp824699, r := 178330, t := 578990, hrt := by decide, hc1 := Block65536.hc1824699, hpExp := Block65536.hpExp824699, ht := by decide },
  { original := ⟨65603, by norm_num⟩, p := 824723, hp := Block65536.hp824723, r := 4958, t := 71922, hrt := by decide, hc1 := Block65536.hc1824723, hpExp := Block65536.hpExp824723, ht := by decide },
  { original := ⟨65604, by norm_num⟩, p := 824741, hp := Block65536.hp824741, r := 220275, t := 465360, hrt := by decide, hc1 := Block65536.hc1824741, hpExp := Block65536.hpExp824741, ht := by decide },
  { original := ⟨65605, by norm_num⟩, p := 824741, hp := Block65536.hp824741, r := 289707, t := 5341, hrt := by decide, hc1 := Block65536.hc1824741, hpExp := Block65536.hpExp824741, ht := by decide },
  { original := ⟨65606, by norm_num⟩, p := 824741, hp := Block65536.hp824741, r := 742823, t := 354040, hrt := by decide, hc1 := Block65536.hc1824741, hpExp := Block65536.hpExp824741, ht := by decide },
  { original := ⟨65607, by norm_num⟩, p := 824749, hp := Block65536.hp824749, r := 71857, t := 243967, hrt := by decide, hc1 := Block65536.hc1824749, hpExp := Block65536.hpExp824749, ht := by decide },
  { original := ⟨65608, by norm_num⟩, p := 824749, hp := Block65536.hp824749, r := 212960, t := 372082, hrt := by decide, hc1 := Block65536.hc1824749, hpExp := Block65536.hpExp824749, ht := by decide },
  { original := ⟨65609, by norm_num⟩, p := 824749, hp := Block65536.hp824749, r := 772202, t := 208700, hrt := by decide, hc1 := Block65536.hc1824749, hpExp := Block65536.hpExp824749, ht := by decide },
  { original := ⟨65610, by norm_num⟩, p := 824773, hp := Block65536.hp824773, r := 247652, t := 570449, hrt := by decide, hc1 := Block65536.hc1824773, hpExp := Block65536.hpExp824773, ht := by decide },
  { original := ⟨65611, by norm_num⟩, p := 824777, hp := Block65536.hp824777, r := 635522, t := 562392, hrt := by decide, hc1 := Block65536.hc1824777, hpExp := Block65536.hpExp824777, ht := by decide },
  { original := ⟨65612, by norm_num⟩, p := 824801, hp := Block65536.hp824801, r := 212245, t := 259761, hrt := by decide, hc1 := Block65536.hc1824801, hpExp := Block65536.hpExp824801, ht := by decide },
  { original := ⟨65613, by norm_num⟩, p := 824801, hp := Block65536.hp824801, r := 214862, t := 621294, hrt := by decide, hc1 := Block65536.hc1824801, hpExp := Block65536.hpExp824801, ht := by decide },
  { original := ⟨65614, by norm_num⟩, p := 824801, hp := Block65536.hp824801, r := 579227, t := 768547, hrt := by decide, hc1 := Block65536.hc1824801, hpExp := Block65536.hpExp824801, ht := by decide },
  { original := ⟨65615, by norm_num⟩, p := 824833, hp := Block65536.hp824833, r := 386000, t := 220534, hrt := by decide, hc1 := Block65536.hc1824833, hpExp := Block65536.hpExp824833, ht := by decide },
  { original := ⟨65616, by norm_num⟩, p := 824843, hp := Block65536.hp824843, r := 201286, t := 279631, hrt := by decide, hc1 := Block65536.hc1824843, hpExp := Block65536.hpExp824843, ht := by decide },
  { original := ⟨65617, by norm_num⟩, p := 824861, hp := Block65536.hp824861, r := 448836, t := 792279, hrt := by decide, hc1 := Block65536.hc1824861, hpExp := Block65536.hpExp824861, ht := by decide },
  { original := ⟨65618, by norm_num⟩, p := 824899, hp := Block65536.hp824899, r := 318690, t := 369982, hrt := by decide, hc1 := Block65536.hc1824899, hpExp := Block65536.hpExp824899, ht := by decide },
  { original := ⟨65619, by norm_num⟩, p := 824911, hp := Block65536.hp824911, r := 181132, t := 515551, hrt := by decide, hc1 := Block65536.hc1824911, hpExp := Block65536.hpExp824911, ht := by decide },
  { original := ⟨65620, by norm_num⟩, p := 824921, hp := Block65536.hp824921, r := 640505, t := 739026, hrt := by decide, hc1 := Block65536.hc1824921, hpExp := Block65536.hpExp824921, ht := by decide },
  { original := ⟨65621, by norm_num⟩, p := 824921, hp := Block65536.hp824921, r := 704735, t := 790038, hrt := by decide, hc1 := Block65536.hc1824921, hpExp := Block65536.hpExp824921, ht := by decide },
  { original := ⟨65622, by norm_num⟩, p := 824921, hp := Block65536.hp824921, r := 729284, t := 120778, hrt := by decide, hc1 := Block65536.hc1824921, hpExp := Block65536.hpExp824921, ht := by decide },
  { original := ⟨65623, by norm_num⟩, p := 824933, hp := Block65536.hp824933, r := 754995, t := 789586, hrt := by decide, hc1 := Block65536.hc1824933, hpExp := Block65536.hpExp824933, ht := by decide },
  { original := ⟨65624, by norm_num⟩, p := 824939, hp := Block65536.hp824939, r := 324594, t := 600998, hrt := by decide, hc1 := Block65536.hc1824939, hpExp := Block65536.hpExp824939, ht := by decide },
  { original := ⟨65625, by norm_num⟩, p := 824951, hp := Block65536.hp824951, r := 51426, t := 633570, hrt := by decide, hc1 := Block65536.hc1824951, hpExp := Block65536.hpExp824951, ht := by decide },
  { original := ⟨65626, by norm_num⟩, p := 824977, hp := Block65536.hp824977, r := 62106, t := 544776, hrt := by decide, hc1 := Block65536.hc1824977, hpExp := Block65536.hpExp824977, ht := by decide },
  { original := ⟨65627, by norm_num⟩, p := 824981, hp := Block65536.hp824981, r := 177960, t := 665574, hrt := by decide, hc1 := Block65536.hc1824981, hpExp := Block65536.hpExp824981, ht := by decide },
  { original := ⟨65628, by norm_num⟩, p := 824983, hp := Block65536.hp824983, r := 100420, t := 498575, hrt := by decide, hc1 := Block65536.hc1824983, hpExp := Block65536.hpExp824983, ht := by decide },
  { original := ⟨65629, by norm_num⟩, p := 825007, hp := Block65536.hp825007, r := 478989, t := 142467, hrt := by decide, hc1 := Block65536.hc1825007, hpExp := Block65536.hpExp825007, ht := by decide },
  { original := ⟨65630, by norm_num⟩, p := 825017, hp := Block65536.hp825017, r := 377207, t := 616038, hrt := by decide, hc1 := Block65536.hc1825017, hpExp := Block65536.hpExp825017, ht := by decide },
  { original := ⟨65631, by norm_num⟩, p := 825029, hp := Block65536.hp825029, r := 411423, t := 713598, hrt := by decide, hc1 := Block65536.hc1825029, hpExp := Block65536.hpExp825029, ht := by decide },
  { original := ⟨65632, by norm_num⟩, p := 825047, hp := Block65536.hp825047, r := 728894, t := 374333, hrt := by decide, hc1 := Block65536.hc1825047, hpExp := Block65536.hpExp825047, ht := by decide },
  { original := ⟨65633, by norm_num⟩, p := 825049, hp := Block65536.hp825049, r := 311427, t := 133472, hrt := by decide, hc1 := Block65536.hc1825049, hpExp := Block65536.hpExp825049, ht := by decide },
  { original := ⟨65634, by norm_num⟩, p := 825059, hp := Block65536.hp825059, r := 279144, t := 764695, hrt := by decide, hc1 := Block65536.hc1825059, hpExp := Block65536.hpExp825059, ht := by decide },
  { original := ⟨65635, by norm_num⟩, p := 825067, hp := Block65536.hp825067, r := 139832, t := 287576, hrt := by decide, hc1 := Block65536.hc1825067, hpExp := Block65536.hpExp825067, ht := by decide },
  { original := ⟨65636, by norm_num⟩, p := 825067, hp := Block65536.hp825067, r := 262162, t := 246828, hrt := by decide, hc1 := Block65536.hc1825067, hpExp := Block65536.hpExp825067, ht := by decide },
  { original := ⟨65637, by norm_num⟩, p := 825067, hp := Block65536.hp825067, r := 388241, t := 290663, hrt := by decide, hc1 := Block65536.hc1825067, hpExp := Block65536.hpExp825067, ht := by decide },
  { original := ⟨65638, by norm_num⟩, p := 825073, hp := Block65536.hp825073, r := 494191, t := 56911, hrt := by decide, hc1 := Block65536.hc1825073, hpExp := Block65536.hpExp825073, ht := by decide },
  { original := ⟨65639, by norm_num⟩, p := 825101, hp := Block65536.hp825101, r := 267914, t := 78539, hrt := by decide, hc1 := Block65536.hc1825101, hpExp := Block65536.hpExp825101, ht := by decide },
  { original := ⟨65640, by norm_num⟩, p := 825109, hp := Block65536.hp825109, r := 553028, t := 778985, hrt := by decide, hc1 := Block65536.hc1825109, hpExp := Block65536.hpExp825109, ht := by decide },
  { original := ⟨65641, by norm_num⟩, p := 825131, hp := Block65536.hp825131, r := 40565, t := 276092, hrt := by decide, hc1 := Block65536.hc1825131, hpExp := Block65536.hpExp825131, ht := by decide },
  { original := ⟨65642, by norm_num⟩, p := 825131, hp := Block65536.hp825131, r := 236525, t := 29407, hrt := by decide, hc1 := Block65536.hc1825131, hpExp := Block65536.hpExp825131, ht := by decide },
  { original := ⟨65643, by norm_num⟩, p := 825131, hp := Block65536.hp825131, r := 670311, t := 519632, hrt := by decide, hc1 := Block65536.hc1825131, hpExp := Block65536.hpExp825131, ht := by decide },
  { original := ⟨65644, by norm_num⟩, p := 825191, hp := Block65536.hp825191, r := 729651, t := 196703, hrt := by decide, hc1 := Block65536.hc1825191, hpExp := Block65536.hpExp825191, ht := by decide },
  { original := ⟨65645, by norm_num⟩, p := 825193, hp := Block65536.hp825193, r := 417697, t := 314545, hrt := by decide, hc1 := Block65536.hc1825193, hpExp := Block65536.hpExp825193, ht := by decide },
  { original := ⟨65646, by norm_num⟩, p := 825199, hp := Block65536.hp825199, r := 164954, t := 85631, hrt := by decide, hc1 := Block65536.hc1825199, hpExp := Block65536.hpExp825199, ht := by decide },
  { original := ⟨65647, by norm_num⟩, p := 825203, hp := Block65536.hp825203, r := 773486, t := 218016, hrt := by decide, hc1 := Block65536.hc1825203, hpExp := Block65536.hpExp825203, ht := by decide },
  { original := ⟨65648, by norm_num⟩, p := 825229, hp := Block65536.hp825229, r := 595446, t := 482894, hrt := by decide, hc1 := Block65536.hc1825229, hpExp := Block65536.hpExp825229, ht := by decide },
  { original := ⟨65649, by norm_num⟩, p := 825241, hp := Block65536.hp825241, r := 170723, t := 103049, hrt := by decide, hc1 := Block65536.hc1825241, hpExp := Block65536.hpExp825241, ht := by decide },
  { original := ⟨65650, by norm_num⟩, p := 825241, hp := Block65536.hp825241, r := 190867, t := 640951, hrt := by decide, hc1 := Block65536.hc1825241, hpExp := Block65536.hpExp825241, ht := by decide },
  { original := ⟨65651, by norm_num⟩, p := 825241, hp := Block65536.hp825241, r := 430776, t := 81241, hrt := by decide, hc1 := Block65536.hc1825241, hpExp := Block65536.hpExp825241, ht := by decide },
  { original := ⟨65652, by norm_num⟩, p := 825247, hp := Block65536.hp825247, r := 241518, t := 699830, hrt := by decide, hc1 := Block65536.hc1825247, hpExp := Block65536.hpExp825247, ht := by decide },
  { original := ⟨65653, by norm_num⟩, p := 825281, hp := Block65536.hp825281, r := 242181, t := 536433, hrt := by decide, hc1 := Block65536.hc1825281, hpExp := Block65536.hpExp825281, ht := by decide },
  { original := ⟨65654, by norm_num⟩, p := 825281, hp := Block65536.hp825281, r := 672280, t := 149276, hrt := by decide, hc1 := Block65536.hc1825281, hpExp := Block65536.hpExp825281, ht := by decide },
  { original := ⟨65655, by norm_num⟩, p := 825281, hp := Block65536.hp825281, r := 798491, t := 139572, hrt := by decide, hc1 := Block65536.hc1825281, hpExp := Block65536.hpExp825281, ht := by decide },
  { original := ⟨65656, by norm_num⟩, p := 825287, hp := Block65536.hp825287, r := 393768, t := 251810, hrt := by decide, hc1 := Block65536.hc1825287, hpExp := Block65536.hpExp825287, ht := by decide },
  { original := ⟨65657, by norm_num⟩, p := 825329, hp := Block65536.hp825329, r := 646893, t := 789703, hrt := by decide, hc1 := Block65536.hc1825329, hpExp := Block65536.hpExp825329, ht := by decide },
  { original := ⟨65658, by norm_num⟩, p := 825337, hp := Block65536.hp825337, r := 62906, t := 146137, hrt := by decide, hc1 := Block65536.hc1825337, hpExp := Block65536.hpExp825337, ht := by decide },
  { original := ⟨65659, by norm_num⟩, p := 825389, hp := Block65536.hp825389, r := 221852, t := 745537, hrt := by decide, hc1 := Block65536.hc1825389, hpExp := Block65536.hpExp825389, ht := by decide },
  { original := ⟨65660, by norm_num⟩, p := 825397, hp := Block65536.hp825397, r := 797775, t := 121365, hrt := by decide, hc1 := Block65536.hc1825397, hpExp := Block65536.hpExp825397, ht := by decide },
  { original := ⟨65661, by norm_num⟩, p := 825413, hp := Block65536.hp825413, r := 312153, t := 810821, hrt := by decide, hc1 := Block65536.hc1825413, hpExp := Block65536.hpExp825413, ht := by decide },
  { original := ⟨65662, by norm_num⟩, p := 825421, hp := Block65536.hp825421, r := 749282, t := 825160, hrt := by decide, hc1 := Block65536.hc1825421, hpExp := Block65536.hpExp825421, ht := by decide },
  { original := ⟨65663, by norm_num⟩, p := 825439, hp := Block65536.hp825439, r := 375638, t := 405673, hrt := by decide, hc1 := Block65536.hc1825439, hpExp := Block65536.hpExp825439, ht := by decide },
  { original := ⟨65664, by norm_num⟩, p := 825467, hp := Block65536.hp825467, r := 83662, t := 538075, hrt := by decide, hc1 := Block65536.hc1825467, hpExp := Block65536.hpExp825467, ht := by decide },
  { original := ⟨65665, by norm_num⟩, p := 825467, hp := Block65536.hp825467, r := 216904, t := 212899, hrt := by decide, hc1 := Block65536.hc1825467, hpExp := Block65536.hpExp825467, ht := by decide },
  { original := ⟨65666, by norm_num⟩, p := 825467, hp := Block65536.hp825467, r := 532759, t := 74493, hrt := by decide, hc1 := Block65536.hc1825467, hpExp := Block65536.hpExp825467, ht := by decide },
  { original := ⟨65667, by norm_num⟩, p := 825479, hp := Block65536.hp825479, r := 162952, t := 448204, hrt := by decide, hc1 := Block65536.hc1825479, hpExp := Block65536.hpExp825479, ht := by decide },
  { original := ⟨65668, by norm_num⟩, p := 825491, hp := Block65536.hp825491, r := 752196, t := 699583, hrt := by decide, hc1 := Block65536.hc1825491, hpExp := Block65536.hpExp825491, ht := by decide },
  { original := ⟨65669, by norm_num⟩, p := 825551, hp := Block65536.hp825551, r := 200281, t := 311798, hrt := by decide, hc1 := Block65536.hc1825551, hpExp := Block65536.hpExp825551, ht := by decide },
  { original := ⟨65670, by norm_num⟩, p := 825551, hp := Block65536.hp825551, r := 227930, t := 657868, hrt := by decide, hc1 := Block65536.hc1825551, hpExp := Block65536.hpExp825551, ht := by decide },
  { original := ⟨65671, by norm_num⟩, p := 825551, hp := Block65536.hp825551, r := 407552, t := 681436, hrt := by decide, hc1 := Block65536.hc1825551, hpExp := Block65536.hpExp825551, ht := by decide },
  { original := ⟨65672, by norm_num⟩, p := 825577, hp := Block65536.hp825577, r := 142389, t := 443274, hrt := by decide, hc1 := Block65536.hc1825577, hpExp := Block65536.hpExp825577, ht := by decide },
  { original := ⟨65673, by norm_num⟩, p := 825577, hp := Block65536.hp825577, r := 488715, t := 309677, hrt := by decide, hc1 := Block65536.hc1825577, hpExp := Block65536.hpExp825577, ht := by decide },
  { original := ⟨65674, by norm_num⟩, p := 825577, hp := Block65536.hp825577, r := 686783, t := 72626, hrt := by decide, hc1 := Block65536.hc1825577, hpExp := Block65536.hpExp825577, ht := by decide },
  { original := ⟨65675, by norm_num⟩, p := 825593, hp := Block65536.hp825593, r := 668768, t := 120583, hrt := by decide, hc1 := Block65536.hc1825593, hpExp := Block65536.hpExp825593, ht := by decide },
  { original := ⟨65676, by norm_num⟩, p := 825611, hp := Block65536.hp825611, r := 199271, t := 473883, hrt := by decide, hc1 := Block65536.hc1825611, hpExp := Block65536.hpExp825611, ht := by decide },
  { original := ⟨65677, by norm_num⟩, p := 825611, hp := Block65536.hp825611, r := 654564, t := 360923, hrt := by decide, hc1 := Block65536.hc1825611, hpExp := Block65536.hpExp825611, ht := by decide },
  { original := ⟨65678, by norm_num⟩, p := 825611, hp := Block65536.hp825611, r := 775248, t := 816416, hrt := by decide, hc1 := Block65536.hc1825611, hpExp := Block65536.hpExp825611, ht := by decide },
  { original := ⟨65679, by norm_num⟩, p := 825637, hp := Block65536.hp825637, r := 309202, t := 668611, hrt := by decide, hc1 := Block65536.hc1825637, hpExp := Block65536.hpExp825637, ht := by decide },
  { original := ⟨65680, by norm_num⟩, p := 825647, hp := Block65536.hp825647, r := 148830, t := 444931, hrt := by decide, hc1 := Block65536.hc1825647, hpExp := Block65536.hpExp825647, ht := by decide },
  { original := ⟨65681, by norm_num⟩, p := 825647, hp := Block65536.hp825647, r := 503564, t := 761244, hrt := by decide, hc1 := Block65536.hc1825647, hpExp := Block65536.hpExp825647, ht := by decide },
  { original := ⟨65682, by norm_num⟩, p := 825647, hp := Block65536.hp825647, r := 815433, t := 445119, hrt := by decide, hc1 := Block65536.hc1825647, hpExp := Block65536.hpExp825647, ht := by decide },
  { original := ⟨65683, by norm_num⟩, p := 825689, hp := Block65536.hp825689, r := 69224, t := 816242, hrt := by decide, hc1 := Block65536.hc1825689, hpExp := Block65536.hpExp825689, ht := by decide },
  { original := ⟨65684, by norm_num⟩, p := 825697, hp := Block65536.hp825697, r := 643487, t := 424464, hrt := by decide, hc1 := Block65536.hc1825697, hpExp := Block65536.hpExp825697, ht := by decide },
  { original := ⟨65685, by norm_num⟩, p := 825709, hp := Block65536.hp825709, r := 514419, t := 368729, hrt := by decide, hc1 := Block65536.hc1825709, hpExp := Block65536.hpExp825709, ht := by decide },
  { original := ⟨65686, by norm_num⟩, p := 825739, hp := Block65536.hp825739, r := 27408, t := 412630, hrt := by decide, hc1 := Block65536.hc1825739, hpExp := Block65536.hpExp825739, ht := by decide },
  { original := ⟨65687, by norm_num⟩, p := 825739, hp := Block65536.hp825739, r := 151140, t := 664150, hrt := by decide, hc1 := Block65536.hc1825739, hpExp := Block65536.hpExp825739, ht := by decide },
  { original := ⟨65688, by norm_num⟩, p := 825739, hp := Block65536.hp825739, r := 461226, t := 574698, hrt := by decide, hc1 := Block65536.hc1825739, hpExp := Block65536.hpExp825739, ht := by decide },
  { original := ⟨65689, by norm_num⟩, p := 825763, hp := Block65536.hp825763, r := 34362, t := 525079, hrt := by decide, hc1 := Block65536.hc1825763, hpExp := Block65536.hpExp825763, ht := by decide },
  { original := ⟨65690, by norm_num⟩, p := 825779, hp := Block65536.hp825779, r := 428783, t := 741803, hrt := by decide, hc1 := Block65536.hc1825779, hpExp := Block65536.hpExp825779, ht := by decide },
  { original := ⟨65691, by norm_num⟩, p := 825791, hp := Block65536.hp825791, r := 810429, t := 720894, hrt := by decide, hc1 := Block65536.hc1825791, hpExp := Block65536.hpExp825791, ht := by decide },
  { original := ⟨65692, by norm_num⟩, p := 825827, hp := Block65536.hp825827, r := 379172, t := 504248, hrt := by decide, hc1 := Block65536.hc1825827, hpExp := Block65536.hpExp825827, ht := by decide },
  { original := ⟨65693, by norm_num⟩, p := 825829, hp := Block65536.hp825829, r := 72163, t := 773347, hrt := by decide, hc1 := Block65536.hc1825829, hpExp := Block65536.hpExp825829, ht := by decide },
  { original := ⟨65694, by norm_num⟩, p := 825857, hp := Block65536.hp825857, r := 713872, t := 236360, hrt := by decide, hc1 := Block65536.hc1825857, hpExp := Block65536.hpExp825857, ht := by decide },
  { original := ⟨65695, by norm_num⟩, p := 825883, hp := Block65536.hp825883, r := 171345, t := 733635, hrt := by decide, hc1 := Block65536.hc1825883, hpExp := Block65536.hpExp825883, ht := by decide },
  { original := ⟨65696, by norm_num⟩, p := 825883, hp := Block65536.hp825883, r := 528736, t := 224361, hrt := by decide, hc1 := Block65536.hc1825883, hpExp := Block65536.hpExp825883, ht := by decide },
  { original := ⟨65697, by norm_num⟩, p := 825883, hp := Block65536.hp825883, r := 652957, t := 693770, hrt := by decide, hc1 := Block65536.hc1825883, hpExp := Block65536.hpExp825883, ht := by decide },
  { original := ⟨65698, by norm_num⟩, p := 825919, hp := Block65536.hp825919, r := 341000, t := 593966, hrt := by decide, hc1 := Block65536.hc1825919, hpExp := Block65536.hpExp825919, ht := by decide },
  { original := ⟨65699, by norm_num⟩, p := 825919, hp := Block65536.hp825919, r := 613246, t := 709513, hrt := by decide, hc1 := Block65536.hc1825919, hpExp := Block65536.hpExp825919, ht := by decide },
  { original := ⟨65700, by norm_num⟩, p := 825919, hp := Block65536.hp825919, r := 704257, t := 348359, hrt := by decide, hc1 := Block65536.hc1825919, hpExp := Block65536.hpExp825919, ht := by decide },
  { original := ⟨65701, by norm_num⟩, p := 825947, hp := Block65536.hp825947, r := 244101, t := 379864, hrt := by decide, hc1 := Block65536.hc1825947, hpExp := Block65536.hpExp825947, ht := by decide },
  { original := ⟨65702, by norm_num⟩, p := 825961, hp := Block65536.hp825961, r := 227939, t := 728899, hrt := by decide, hc1 := Block65536.hc1825961, hpExp := Block65536.hpExp825961, ht := by decide },
  { original := ⟨65703, by norm_num⟩, p := 825971, hp := Block65536.hp825971, r := 81449, t := 297845, hrt := by decide, hc1 := Block65536.hc1825971, hpExp := Block65536.hpExp825971, ht := by decide },
  { original := ⟨65704, by norm_num⟩, p := 825971, hp := Block65536.hp825971, r := 113029, t := 691021, hrt := by decide, hc1 := Block65536.hc1825971, hpExp := Block65536.hpExp825971, ht := by decide },
  { original := ⟨65705, by norm_num⟩, p := 825971, hp := Block65536.hp825971, r := 589129, t := 663076, hrt := by decide, hc1 := Block65536.hc1825971, hpExp := Block65536.hpExp825971, ht := by decide },
  { original := ⟨65706, by norm_num⟩, p := 825983, hp := Block65536.hp825983, r := 77671, t := 465481, hrt := by decide, hc1 := Block65536.hc1825983, hpExp := Block65536.hpExp825983, ht := by decide },
  { original := ⟨65707, by norm_num⟩, p := 826019, hp := Block65536.hp826019, r := 25282, t := 320571, hrt := by decide, hc1 := Block65536.hc1826019, hpExp := Block65536.hpExp826019, ht := by decide },
  { original := ⟨65708, by norm_num⟩, p := 826037, hp := Block65536.hp826037, r := 129166, t := 632617, hrt := by decide, hc1 := Block65536.hc1826037, hpExp := Block65536.hpExp826037, ht := by decide },
  { original := ⟨65709, by norm_num⟩, p := 826039, hp := Block65536.hp826039, r := 280829, t := 582294, hrt := by decide, hc1 := Block65536.hc1826039, hpExp := Block65536.hpExp826039, ht := by decide },
  { original := ⟨65710, by norm_num⟩, p := 826051, hp := Block65536.hp826051, r := 792643, t := 407248, hrt := by decide, hc1 := Block65536.hc1826051, hpExp := Block65536.hpExp826051, ht := by decide },
  { original := ⟨65711, by norm_num⟩, p := 826069, hp := Block65536.hp826069, r := 422552, t := 271695, hrt := by decide, hc1 := Block65536.hc1826069, hpExp := Block65536.hpExp826069, ht := by decide },
  { original := ⟨65712, by norm_num⟩, p := 826093, hp := Block65536.hp826093, r := 60423, t := 196278, hrt := by decide, hc1 := Block65536.hc1826093, hpExp := Block65536.hpExp826093, ht := by decide },
  { original := ⟨65713, by norm_num⟩, p := 826097, hp := Block65536.hp826097, r := 143032, t := 659889, hrt := by decide, hc1 := Block65536.hc1826097, hpExp := Block65536.hpExp826097, ht := by decide },
  { original := ⟨65714, by norm_num⟩, p := 826153, hp := Block65536.hp826153, r := 111542, t := 750979, hrt := by decide, hc1 := Block65536.hc1826153, hpExp := Block65536.hpExp826153, ht := by decide },
  { original := ⟨65715, by norm_num⟩, p := 826169, hp := Block65536.hp826169, r := 738721, t := 463249, hrt := by decide, hc1 := Block65536.hc1826169, hpExp := Block65536.hpExp826169, ht := by decide },
  { original := ⟨65716, by norm_num⟩, p := 826171, hp := Block65536.hp826171, r := 507447, t := 306005, hrt := by decide, hc1 := Block65536.hc1826171, hpExp := Block65536.hpExp826171, ht := by decide },
  { original := ⟨65717, by norm_num⟩, p := 826201, hp := Block65536.hp826201, r := 68744, t := 608193, hrt := by decide, hc1 := Block65536.hc1826201, hpExp := Block65536.hpExp826201, ht := by decide },
  { original := ⟨65718, by norm_num⟩, p := 826211, hp := Block65536.hp826211, r := 387080, t := 749622, hrt := by decide, hc1 := Block65536.hc1826211, hpExp := Block65536.hpExp826211, ht := by decide },
  { original := ⟨65719, by norm_num⟩, p := 826211, hp := Block65536.hp826211, r := 481268, t := 257001, hrt := by decide, hc1 := Block65536.hc1826211, hpExp := Block65536.hpExp826211, ht := by decide },
  { original := ⟨65720, by norm_num⟩, p := 826211, hp := Block65536.hp826211, r := 644655, t := 645799, hrt := by decide, hc1 := Block65536.hc1826211, hpExp := Block65536.hpExp826211, ht := by decide },
  { original := ⟨65721, by norm_num⟩, p := 826283, hp := Block65536.hp826283, r := 344624, t := 381875, hrt := by decide, hc1 := Block65536.hc1826283, hpExp := Block65536.hpExp826283, ht := by decide },
  { original := ⟨65722, by norm_num⟩, p := 826289, hp := Block65536.hp826289, r := 139869, t := 149126, hrt := by decide, hc1 := Block65536.hc1826289, hpExp := Block65536.hpExp826289, ht := by decide },
  { original := ⟨65723, by norm_num⟩, p := 826303, hp := Block65536.hp826303, r := 385403, t := 38950, hrt := by decide, hc1 := Block65536.hc1826303, hpExp := Block65536.hpExp826303, ht := by decide },
  { original := ⟨65724, by norm_num⟩, p := 826313, hp := Block65536.hp826313, r := 585353, t := 241935, hrt := by decide, hc1 := Block65536.hc1826313, hpExp := Block65536.hpExp826313, ht := by decide },
  { original := ⟨65725, by norm_num⟩, p := 826349, hp := Block65536.hp826349, r := 142154, t := 673758, hrt := by decide, hc1 := Block65536.hc1826349, hpExp := Block65536.hpExp826349, ht := by decide },
  { original := ⟨65726, by norm_num⟩, p := 826351, hp := Block65536.hp826351, r := 456038, t := 153012, hrt := by decide, hc1 := Block65536.hc1826351, hpExp := Block65536.hpExp826351, ht := by decide },
  { original := ⟨65727, by norm_num⟩, p := 826379, hp := Block65536.hp826379, r := 173658, t := 629232, hrt := by decide, hc1 := Block65536.hc1826379, hpExp := Block65536.hpExp826379, ht := by decide },
  { original := ⟨65728, by norm_num⟩, p := 826381, hp := Block65536.hp826381, r := 53213, t := 767396, hrt := by decide, hc1 := Block65536.hc1826381, hpExp := Block65536.hpExp826381, ht := by decide },
  { original := ⟨65729, by norm_num⟩, p := 826391, hp := Block65536.hp826391, r := 541828, t := 481517, hrt := by decide, hc1 := Block65536.hc1826391, hpExp := Block65536.hpExp826391, ht := by decide },
  { original := ⟨65730, by norm_num⟩, p := 826391, hp := Block65536.hp826391, r := 779052, t := 783739, hrt := by decide, hc1 := Block65536.hc1826391, hpExp := Block65536.hpExp826391, ht := by decide },
  { original := ⟨65731, by norm_num⟩, p := 826391, hp := Block65536.hp826391, r := 811840, t := 387526, hrt := by decide, hc1 := Block65536.hc1826391, hpExp := Block65536.hpExp826391, ht := by decide },
  { original := ⟨65732, by norm_num⟩, p := 826393, hp := Block65536.hp826393, r := 214606, t := 731227, hrt := by decide, hc1 := Block65536.hc1826393, hpExp := Block65536.hpExp826393, ht := by decide },
  { original := ⟨65733, by norm_num⟩, p := 826403, hp := Block65536.hp826403, r := 398485, t := 126442, hrt := by decide, hc1 := Block65536.hc1826403, hpExp := Block65536.hpExp826403, ht := by decide },
  { original := ⟨65734, by norm_num⟩, p := 826411, hp := Block65536.hp826411, r := 259179, t := 136843, hrt := by decide, hc1 := Block65536.hc1826411, hpExp := Block65536.hpExp826411, ht := by decide },
  { original := ⟨65735, by norm_num⟩, p := 826453, hp := Block65536.hp826453, r := 244065, t := 687203, hrt := by decide, hc1 := Block65536.hc1826453, hpExp := Block65536.hpExp826453, ht := by decide },
  { original := ⟨65736, by norm_num⟩, p := 826453, hp := Block65536.hp826453, r := 593017, t := 469752, hrt := by decide, hc1 := Block65536.hc1826453, hpExp := Block65536.hpExp826453, ht := by decide },
  { original := ⟨65737, by norm_num⟩, p := 826453, hp := Block65536.hp826453, r := 661079, t := 495951, hrt := by decide, hc1 := Block65536.hc1826453, hpExp := Block65536.hpExp826453, ht := by decide },
  { original := ⟨65738, by norm_num⟩, p := 826477, hp := Block65536.hp826477, r := 113572, t := 756530, hrt := by decide, hc1 := Block65536.hc1826477, hpExp := Block65536.hpExp826477, ht := by decide },
  { original := ⟨65739, by norm_num⟩, p := 826493, hp := Block65536.hp826493, r := 559389, t := 3349, hrt := by decide, hc1 := Block65536.hc1826493, hpExp := Block65536.hpExp826493, ht := by decide },
  { original := ⟨65740, by norm_num⟩, p := 826541, hp := Block65536.hp826541, r := 262467, t := 125536, hrt := by decide, hc1 := Block65536.hc1826541, hpExp := Block65536.hpExp826541, ht := by decide },
  { original := ⟨65741, by norm_num⟩, p := 826549, hp := Block65536.hp826549, r := 351022, t := 90081, hrt := by decide, hc1 := Block65536.hc1826549, hpExp := Block65536.hpExp826549, ht := by decide },
  { original := ⟨65742, by norm_num⟩, p := 826571, hp := Block65536.hp826571, r := 339917, t := 100867, hrt := by decide, hc1 := Block65536.hc1826571, hpExp := Block65536.hpExp826571, ht := by decide },
  { original := ⟨65743, by norm_num⟩, p := 826583, hp := Block65536.hp826583, r := 327180, t := 760772, hrt := by decide, hc1 := Block65536.hc1826583, hpExp := Block65536.hpExp826583, ht := by decide },
  { original := ⟨65744, by norm_num⟩, p := 826583, hp := Block65536.hp826583, r := 576464, t := 772837, hrt := by decide, hc1 := Block65536.hc1826583, hpExp := Block65536.hpExp826583, ht := by decide },
  { original := ⟨65745, by norm_num⟩, p := 826583, hp := Block65536.hp826583, r := 777637, t := 119557, hrt := by decide, hc1 := Block65536.hc1826583, hpExp := Block65536.hpExp826583, ht := by decide },
  { original := ⟨65746, by norm_num⟩, p := 826603, hp := Block65536.hp826603, r := 299613, t := 440622, hrt := by decide, hc1 := Block65536.hc1826603, hpExp := Block65536.hpExp826603, ht := by decide },
  { original := ⟨65747, by norm_num⟩, p := 826603, hp := Block65536.hp826603, r := 458975, t := 393351, hrt := by decide, hc1 := Block65536.hc1826603, hpExp := Block65536.hpExp826603, ht := by decide },
  { original := ⟨65748, by norm_num⟩, p := 826603, hp := Block65536.hp826603, r := 802507, t := 819233, hrt := by decide, hc1 := Block65536.hc1826603, hpExp := Block65536.hpExp826603, ht := by decide },
  { original := ⟨65749, by norm_num⟩, p := 826621, hp := Block65536.hp826621, r := 362498, t := 42335, hrt := by decide, hc1 := Block65536.hc1826621, hpExp := Block65536.hpExp826621, ht := by decide },
  { original := ⟨65750, by norm_num⟩, p := 826663, hp := Block65536.hp826663, r := 196419, t := 714618, hrt := by decide, hc1 := Block65536.hc1826663, hpExp := Block65536.hpExp826663, ht := by decide },
  { original := ⟨65751, by norm_num⟩, p := 826667, hp := Block65536.hp826667, r := 421642, t := 448826, hrt := by decide, hc1 := Block65536.hc1826667, hpExp := Block65536.hpExp826667, ht := by decide },
  { original := ⟨65752, by norm_num⟩, p := 826673, hp := Block65536.hp826673, r := 229954, t := 748913, hrt := by decide, hc1 := Block65536.hc1826673, hpExp := Block65536.hpExp826673, ht := by decide },
  { original := ⟨65753, by norm_num⟩, p := 826681, hp := Block65536.hp826681, r := 303454, t := 814079, hrt := by decide, hc1 := Block65536.hc1826681, hpExp := Block65536.hpExp826681, ht := by decide },
  { original := ⟨65754, by norm_num⟩, p := 826697, hp := Block65536.hp826697, r := 396001, t := 562774, hrt := by decide, hc1 := Block65536.hc1826697, hpExp := Block65536.hpExp826697, ht := by decide },
  { original := ⟨65755, by norm_num⟩, p := 826699, hp := Block65536.hp826699, r := 426674, t := 150151, hrt := by decide, hc1 := Block65536.hc1826699, hpExp := Block65536.hpExp826699, ht := by decide },
  { original := ⟨65756, by norm_num⟩, p := 826711, hp := Block65536.hp826711, r := 215198, t := 368741, hrt := by decide, hc1 := Block65536.hc1826711, hpExp := Block65536.hpExp826711, ht := by decide },
  { original := ⟨65757, by norm_num⟩, p := 826723, hp := Block65536.hp826723, r := 448051, t := 676401, hrt := by decide, hc1 := Block65536.hc1826723, hpExp := Block65536.hpExp826723, ht := by decide },
  { original := ⟨65758, by norm_num⟩, p := 826729, hp := Block65536.hp826729, r := 745845, t := 505562, hrt := by decide, hc1 := Block65536.hc1826729, hpExp := Block65536.hpExp826729, ht := by decide },
  { original := ⟨65759, by norm_num⟩, p := 826753, hp := Block65536.hp826753, r := 417797, t := 681215, hrt := by decide, hc1 := Block65536.hc1826753, hpExp := Block65536.hpExp826753, ht := by decide },
  { original := ⟨65760, by norm_num⟩, p := 826759, hp := Block65536.hp826759, r := 143435, t := 440908, hrt := by decide, hc1 := Block65536.hc1826759, hpExp := Block65536.hpExp826759, ht := by decide },
  { original := ⟨65761, by norm_num⟩, p := 826759, hp := Block65536.hp826759, r := 294432, t := 363015, hrt := by decide, hc1 := Block65536.hc1826759, hpExp := Block65536.hpExp826759, ht := by decide },
  { original := ⟨65762, by norm_num⟩, p := 826759, hp := Block65536.hp826759, r := 489681, t := 22836, hrt := by decide, hc1 := Block65536.hc1826759, hpExp := Block65536.hpExp826759, ht := by decide },
  { original := ⟨65763, by norm_num⟩, p := 826799, hp := Block65536.hp826799, r := 189113, t := 611267, hrt := by decide, hc1 := Block65536.hc1826799, hpExp := Block65536.hpExp826799, ht := by decide },
  { original := ⟨65764, by norm_num⟩, p := 826807, hp := Block65536.hp826807, r := 105665, t := 719007, hrt := by decide, hc1 := Block65536.hc1826807, hpExp := Block65536.hpExp826807, ht := by decide },
  { original := ⟨65765, by norm_num⟩, p := 826811, hp := Block65536.hp826811, r := 33766, t := 612144, hrt := by decide, hc1 := Block65536.hc1826811, hpExp := Block65536.hpExp826811, ht := by decide },
  { original := ⟨65766, by norm_num⟩, p := 826811, hp := Block65536.hp826811, r := 468881, t := 397120, hrt := by decide, hc1 := Block65536.hc1826811, hpExp := Block65536.hpExp826811, ht := by decide },
  { original := ⟨65767, by norm_num⟩, p := 826811, hp := Block65536.hp826811, r := 816700, t := 644358, hrt := by decide, hc1 := Block65536.hc1826811, hpExp := Block65536.hpExp826811, ht := by decide },
  { original := ⟨65768, by norm_num⟩, p := 826831, hp := Block65536.hp826831, r := 146566, t := 693647, hrt := by decide, hc1 := Block65536.hc1826831, hpExp := Block65536.hpExp826831, ht := by decide },
  { original := ⟨65769, by norm_num⟩, p := 826831, hp := Block65536.hp826831, r := 692180, t := 439393, hrt := by decide, hc1 := Block65536.hc1826831, hpExp := Block65536.hpExp826831, ht := by decide },
  { original := ⟨65770, by norm_num⟩, p := 826831, hp := Block65536.hp826831, r := 738053, t := 520622, hrt := by decide, hc1 := Block65536.hc1826831, hpExp := Block65536.hpExp826831, ht := by decide },
  { original := ⟨65771, by norm_num⟩, p := 826867, hp := Block65536.hp826867, r := 81790, t := 402736, hrt := by decide, hc1 := Block65536.hc1826867, hpExp := Block65536.hpExp826867, ht := by decide },
  { original := ⟨65772, by norm_num⟩, p := 826879, hp := Block65536.hp826879, r := 516218, t := 628864, hrt := by decide, hc1 := Block65536.hc1826879, hpExp := Block65536.hpExp826879, ht := by decide },
  { original := ⟨65773, by norm_num⟩, p := 826883, hp := Block65536.hp826883, r := 52852, t := 781608, hrt := by decide, hc1 := Block65536.hc1826883, hpExp := Block65536.hpExp826883, ht := by decide },
  { original := ⟨65774, by norm_num⟩, p := 826883, hp := Block65536.hp826883, r := 682829, t := 594817, hrt := by decide, hc1 := Block65536.hc1826883, hpExp := Block65536.hpExp826883, ht := by decide },
  { original := ⟨65775, by norm_num⟩, p := 826883, hp := Block65536.hp826883, r := 771335, t := 277341, hrt := by decide, hc1 := Block65536.hc1826883, hpExp := Block65536.hpExp826883, ht := by decide },
  { original := ⟨65776, by norm_num⟩, p := 826907, hp := Block65536.hp826907, r := 655601, t := 68036, hrt := by decide, hc1 := Block65536.hc1826907, hpExp := Block65536.hpExp826907, ht := by decide },
  { original := ⟨65777, by norm_num⟩, p := 826907, hp := Block65536.hp826907, r := 702996, t := 667407, hrt := by decide, hc1 := Block65536.hc1826907, hpExp := Block65536.hpExp826907, ht := by decide },
  { original := ⟨65778, by norm_num⟩, p := 826907, hp := Block65536.hp826907, r := 724931, t := 91464, hrt := by decide, hc1 := Block65536.hc1826907, hpExp := Block65536.hpExp826907, ht := by decide },
  { original := ⟨65779, by norm_num⟩, p := 826921, hp := Block65536.hp826921, r := 581644, t := 709538, hrt := by decide, hc1 := Block65536.hc1826921, hpExp := Block65536.hpExp826921, ht := by decide },
  { original := ⟨65780, by norm_num⟩, p := 826927, hp := Block65536.hp826927, r := 231827, t := 486890, hrt := by decide, hc1 := Block65536.hc1826927, hpExp := Block65536.hpExp826927, ht := by decide },
  { original := ⟨65781, by norm_num⟩, p := 826927, hp := Block65536.hp826927, r := 474314, t := 700629, hrt := by decide, hc1 := Block65536.hc1826927, hpExp := Block65536.hpExp826927, ht := by decide },
  { original := ⟨65782, by norm_num⟩, p := 826927, hp := Block65536.hp826927, r := 770069, t := 466335, hrt := by decide, hc1 := Block65536.hc1826927, hpExp := Block65536.hpExp826927, ht := by decide },
  { original := ⟨65783, by norm_num⟩, p := 826939, hp := Block65536.hp826939, r := 155031, t := 650475, hrt := by decide, hc1 := Block65536.hc1826939, hpExp := Block65536.hpExp826939, ht := by decide },
  { original := ⟨65784, by norm_num⟩, p := 826957, hp := Block65536.hp826957, r := 27181, t := 200852, hrt := by decide, hc1 := Block65536.hc1826957, hpExp := Block65536.hpExp826957, ht := by decide },
  { original := ⟨65785, by norm_num⟩, p := 826963, hp := Block65536.hp826963, r := 453187, t := 402402, hrt := by decide, hc1 := Block65536.hc1826963, hpExp := Block65536.hpExp826963, ht := by decide },
  { original := ⟨65786, by norm_num⟩, p := 826967, hp := Block65536.hp826967, r := 123277, t := 186405, hrt := by decide, hc1 := Block65536.hc1826967, hpExp := Block65536.hpExp826967, ht := by decide },
  { original := ⟨65787, by norm_num⟩, p := 826979, hp := Block65536.hp826979, r := 77255, t := 263976, hrt := by decide, hc1 := Block65536.hc1826979, hpExp := Block65536.hpExp826979, ht := by decide },
  { original := ⟨65788, by norm_num⟩, p := 826997, hp := Block65536.hp826997, r := 245952, t := 783781, hrt := by decide, hc1 := Block65536.hc1826997, hpExp := Block65536.hpExp826997, ht := by decide },
  { original := ⟨65789, by norm_num⟩, p := 827009, hp := Block65536.hp827009, r := 183038, t := 155050, hrt := by decide, hc1 := Block65536.hc1827009, hpExp := Block65536.hpExp827009, ht := by decide },
  { original := ⟨65790, by norm_num⟩, p := 827009, hp := Block65536.hp827009, r := 318960, t := 462809, hrt := by decide, hc1 := Block65536.hc1827009, hpExp := Block65536.hpExp827009, ht := by decide },
  { original := ⟨65791, by norm_num⟩, p := 827009, hp := Block65536.hp827009, r := 811212, t := 209150, hrt := by decide, hc1 := Block65536.hc1827009, hpExp := Block65536.hpExp827009, ht := by decide },
  { original := ⟨65792, by norm_num⟩, p := 827041, hp := Block65536.hp827041, r := 743649, t := 575023, hrt := by decide, hc1 := Block65536.hc1827041, hpExp := Block65536.hpExp827041, ht := by decide },
  { original := ⟨65793, by norm_num⟩, p := 827063, hp := Block65536.hp827063, r := 307500, t := 264519, hrt := by decide, hc1 := Block65536.hc1827063, hpExp := Block65536.hpExp827063, ht := by decide },
  { original := ⟨65794, by norm_num⟩, p := 827087, hp := Block65536.hp827087, r := 814464, t := 666172, hrt := by decide, hc1 := Block65536.hc1827087, hpExp := Block65536.hpExp827087, ht := by decide },
  { original := ⟨65795, by norm_num⟩, p := 827129, hp := Block65536.hp827129, r := 770565, t := 358573, hrt := by decide, hc1 := Block65536.hc1827129, hpExp := Block65536.hpExp827129, ht := by decide },
  { original := ⟨65796, by norm_num⟩, p := 827131, hp := Block65536.hp827131, r := 350413, t := 532879, hrt := by decide, hc1 := Block65536.hc1827131, hpExp := Block65536.hpExp827131, ht := by decide },
  { original := ⟨65797, by norm_num⟩, p := 827143, hp := Block65536.hp827143, r := 271020, t := 325055, hrt := by decide, hc1 := Block65536.hc1827143, hpExp := Block65536.hpExp827143, ht := by decide },
  { original := ⟨65798, by norm_num⟩, p := 827143, hp := Block65536.hp827143, r := 460325, t := 718086, hrt := by decide, hc1 := Block65536.hc1827143, hpExp := Block65536.hpExp827143, ht := by decide },
  { original := ⟨65799, by norm_num⟩, p := 827143, hp := Block65536.hp827143, r := 661334, t := 611145, hrt := by decide, hc1 := Block65536.hc1827143, hpExp := Block65536.hpExp827143, ht := by decide },
  { original := ⟨65800, by norm_num⟩, p := 827161, hp := Block65536.hp827161, r := 642953, t := 655104, hrt := by decide, hc1 := Block65536.hc1827161, hpExp := Block65536.hpExp827161, ht := by decide },
  { original := ⟨65801, by norm_num⟩, p := 827213, hp := Block65536.hp827213, r := 445144, t := 779919, hrt := by decide, hc1 := Block65536.hc1827213, hpExp := Block65536.hpExp827213, ht := by decide },
  { original := ⟨65802, by norm_num⟩, p := 827227, hp := Block65536.hp827227, r := 478248, t := 744286, hrt := by decide, hc1 := Block65536.hc1827227, hpExp := Block65536.hpExp827227, ht := by decide },
  { original := ⟨65803, by norm_num⟩, p := 827227, hp := Block65536.hp827227, r := 560466, t := 782711, hrt := by decide, hc1 := Block65536.hc1827227, hpExp := Block65536.hpExp827227, ht := by decide },
  { original := ⟨65804, by norm_num⟩, p := 827227, hp := Block65536.hp827227, r := 742604, t := 127457, hrt := by decide, hc1 := Block65536.hc1827227, hpExp := Block65536.hpExp827227, ht := by decide },
  { original := ⟨65805, by norm_num⟩, p := 827293, hp := Block65536.hp827293, r := 402587, t := 610280, hrt := by decide, hc1 := Block65536.hc1827293, hpExp := Block65536.hpExp827293, ht := by decide },
  { original := ⟨65806, by norm_num⟩, p := 827303, hp := Block65536.hp827303, r := 256677, t := 473826, hrt := by decide, hc1 := Block65536.hc1827303, hpExp := Block65536.hpExp827303, ht := by decide },
  { original := ⟨65807, by norm_num⟩, p := 827311, hp := Block65536.hp827311, r := 482523, t := 571066, hrt := by decide, hc1 := Block65536.hc1827311, hpExp := Block65536.hpExp827311, ht := by decide },
  { original := ⟨65808, by norm_num⟩, p := 827327, hp := Block65536.hp827327, r := 127311, t := 208423, hrt := by decide, hc1 := Block65536.hc1827327, hpExp := Block65536.hpExp827327, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime65536 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert65536 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert65536_original : CertSeq 65536 cert65536 := by intro i; fin_cases i <;> rfl

theorem cert65536_rawRoot (i : Fin 256) : rawEval (cert65536 i).p (cert65536 i).r = 0 := by
  exact cert_rawRoot (cert65536 i)

@[simp] theorem prime65536_absNorm (i : Fin 256) :
    (prime65536 i).asIdeal.absNorm = (cert65536 i).p := by
  simp [prime65536]

@[simp] theorem prime65536_inertiaDeg (i : Fin 256) :
    (prime65536 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime65536]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert65536_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert65536_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65536_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime65536_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
