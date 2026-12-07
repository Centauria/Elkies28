import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block64768
theorem hp814687 : Nat.Prime 814687 := by norm_num
theorem hc1814687 : (K28Cubic.c1 : ZMod 814687) ≠ 0 := by decide
theorem hpExp814687 : ¬ 814687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814699 : Nat.Prime 814699 := by norm_num
theorem hc1814699 : (K28Cubic.c1 : ZMod 814699) ≠ 0 := by decide
theorem hpExp814699 : ¬ 814699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814717 : Nat.Prime 814717 := by norm_num
theorem hc1814717 : (K28Cubic.c1 : ZMod 814717) ≠ 0 := by decide
theorem hpExp814717 : ¬ 814717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814741 : Nat.Prime 814741 := by norm_num
theorem hc1814741 : (K28Cubic.c1 : ZMod 814741) ≠ 0 := by decide
theorem hpExp814741 : ¬ 814741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814747 : Nat.Prime 814747 := by norm_num
theorem hc1814747 : (K28Cubic.c1 : ZMod 814747) ≠ 0 := by decide
theorem hpExp814747 : ¬ 814747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814763 : Nat.Prime 814763 := by norm_num
theorem hc1814763 : (K28Cubic.c1 : ZMod 814763) ≠ 0 := by decide
theorem hpExp814763 : ¬ 814763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814771 : Nat.Prime 814771 := by norm_num
theorem hc1814771 : (K28Cubic.c1 : ZMod 814771) ≠ 0 := by decide
theorem hpExp814771 : ¬ 814771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814799 : Nat.Prime 814799 := by norm_num
theorem hc1814799 : (K28Cubic.c1 : ZMod 814799) ≠ 0 := by decide
theorem hpExp814799 : ¬ 814799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814829 : Nat.Prime 814829 := by norm_num
theorem hc1814829 : (K28Cubic.c1 : ZMod 814829) ≠ 0 := by decide
theorem hpExp814829 : ¬ 814829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814841 : Nat.Prime 814841 := by norm_num
theorem hc1814841 : (K28Cubic.c1 : ZMod 814841) ≠ 0 := by decide
theorem hpExp814841 : ¬ 814841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814859 : Nat.Prime 814859 := by norm_num
theorem hc1814859 : (K28Cubic.c1 : ZMod 814859) ≠ 0 := by decide
theorem hpExp814859 : ¬ 814859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814883 : Nat.Prime 814883 := by norm_num
theorem hc1814883 : (K28Cubic.c1 : ZMod 814883) ≠ 0 := by decide
theorem hpExp814883 : ¬ 814883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814901 : Nat.Prime 814901 := by norm_num
theorem hc1814901 : (K28Cubic.c1 : ZMod 814901) ≠ 0 := by decide
theorem hpExp814901 : ¬ 814901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814903 : Nat.Prime 814903 := by norm_num
theorem hc1814903 : (K28Cubic.c1 : ZMod 814903) ≠ 0 := by decide
theorem hpExp814903 : ¬ 814903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814927 : Nat.Prime 814927 := by norm_num
theorem hc1814927 : (K28Cubic.c1 : ZMod 814927) ≠ 0 := by decide
theorem hpExp814927 : ¬ 814927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814939 : Nat.Prime 814939 := by norm_num
theorem hc1814939 : (K28Cubic.c1 : ZMod 814939) ≠ 0 := by decide
theorem hpExp814939 : ¬ 814939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814943 : Nat.Prime 814943 := by norm_num
theorem hc1814943 : (K28Cubic.c1 : ZMod 814943) ≠ 0 := by decide
theorem hpExp814943 : ¬ 814943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814949 : Nat.Prime 814949 := by norm_num
theorem hc1814949 : (K28Cubic.c1 : ZMod 814949) ≠ 0 := by decide
theorem hpExp814949 : ¬ 814949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814991 : Nat.Prime 814991 := by norm_num
theorem hc1814991 : (K28Cubic.c1 : ZMod 814991) ≠ 0 := by decide
theorem hpExp814991 : ¬ 814991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815033 : Nat.Prime 815033 := by norm_num
theorem hc1815033 : (K28Cubic.c1 : ZMod 815033) ≠ 0 := by decide
theorem hpExp815033 : ¬ 815033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815047 : Nat.Prime 815047 := by norm_num
theorem hc1815047 : (K28Cubic.c1 : ZMod 815047) ≠ 0 := by decide
theorem hpExp815047 : ¬ 815047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815123 : Nat.Prime 815123 := by norm_num
theorem hc1815123 : (K28Cubic.c1 : ZMod 815123) ≠ 0 := by decide
theorem hpExp815123 : ¬ 815123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815149 : Nat.Prime 815149 := by norm_num
theorem hc1815149 : (K28Cubic.c1 : ZMod 815149) ≠ 0 := by decide
theorem hpExp815149 : ¬ 815149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815159 : Nat.Prime 815159 := by norm_num
theorem hc1815159 : (K28Cubic.c1 : ZMod 815159) ≠ 0 := by decide
theorem hpExp815159 : ¬ 815159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815173 : Nat.Prime 815173 := by norm_num
theorem hc1815173 : (K28Cubic.c1 : ZMod 815173) ≠ 0 := by decide
theorem hpExp815173 : ¬ 815173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815197 : Nat.Prime 815197 := by norm_num
theorem hc1815197 : (K28Cubic.c1 : ZMod 815197) ≠ 0 := by decide
theorem hpExp815197 : ¬ 815197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815209 : Nat.Prime 815209 := by norm_num
theorem hc1815209 : (K28Cubic.c1 : ZMod 815209) ≠ 0 := by decide
theorem hpExp815209 : ¬ 815209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815251 : Nat.Prime 815251 := by norm_num
theorem hc1815251 : (K28Cubic.c1 : ZMod 815251) ≠ 0 := by decide
theorem hpExp815251 : ¬ 815251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815279 : Nat.Prime 815279 := by norm_num
theorem hc1815279 : (K28Cubic.c1 : ZMod 815279) ≠ 0 := by decide
theorem hpExp815279 : ¬ 815279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815291 : Nat.Prime 815291 := by norm_num
theorem hc1815291 : (K28Cubic.c1 : ZMod 815291) ≠ 0 := by decide
theorem hpExp815291 : ¬ 815291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815317 : Nat.Prime 815317 := by norm_num
theorem hc1815317 : (K28Cubic.c1 : ZMod 815317) ≠ 0 := by decide
theorem hpExp815317 : ¬ 815317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815341 : Nat.Prime 815341 := by norm_num
theorem hc1815341 : (K28Cubic.c1 : ZMod 815341) ≠ 0 := by decide
theorem hpExp815341 : ¬ 815341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815351 : Nat.Prime 815351 := by norm_num
theorem hc1815351 : (K28Cubic.c1 : ZMod 815351) ≠ 0 := by decide
theorem hpExp815351 : ¬ 815351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815389 : Nat.Prime 815389 := by norm_num
theorem hc1815389 : (K28Cubic.c1 : ZMod 815389) ≠ 0 := by decide
theorem hpExp815389 : ¬ 815389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815401 : Nat.Prime 815401 := by norm_num
theorem hc1815401 : (K28Cubic.c1 : ZMod 815401) ≠ 0 := by decide
theorem hpExp815401 : ¬ 815401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815413 : Nat.Prime 815413 := by norm_num
theorem hc1815413 : (K28Cubic.c1 : ZMod 815413) ≠ 0 := by decide
theorem hpExp815413 : ¬ 815413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815459 : Nat.Prime 815459 := by norm_num
theorem hc1815459 : (K28Cubic.c1 : ZMod 815459) ≠ 0 := by decide
theorem hpExp815459 : ¬ 815459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815471 : Nat.Prime 815471 := by norm_num
theorem hc1815471 : (K28Cubic.c1 : ZMod 815471) ≠ 0 := by decide
theorem hpExp815471 : ¬ 815471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815491 : Nat.Prime 815491 := by norm_num
theorem hc1815491 : (K28Cubic.c1 : ZMod 815491) ≠ 0 := by decide
theorem hpExp815491 : ¬ 815491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815501 : Nat.Prime 815501 := by norm_num
theorem hc1815501 : (K28Cubic.c1 : ZMod 815501) ≠ 0 := by decide
theorem hpExp815501 : ¬ 815501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815527 : Nat.Prime 815527 := by norm_num
theorem hc1815527 : (K28Cubic.c1 : ZMod 815527) ≠ 0 := by decide
theorem hpExp815527 : ¬ 815527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815543 : Nat.Prime 815543 := by norm_num
theorem hc1815543 : (K28Cubic.c1 : ZMod 815543) ≠ 0 := by decide
theorem hpExp815543 : ¬ 815543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815569 : Nat.Prime 815569 := by norm_num
theorem hc1815569 : (K28Cubic.c1 : ZMod 815569) ≠ 0 := by decide
theorem hpExp815569 : ¬ 815569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815621 : Nat.Prime 815621 := by norm_num
theorem hc1815621 : (K28Cubic.c1 : ZMod 815621) ≠ 0 := by decide
theorem hpExp815621 : ¬ 815621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815623 : Nat.Prime 815623 := by norm_num
theorem hc1815623 : (K28Cubic.c1 : ZMod 815623) ≠ 0 := by decide
theorem hpExp815623 : ¬ 815623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815627 : Nat.Prime 815627 := by norm_num
theorem hc1815627 : (K28Cubic.c1 : ZMod 815627) ≠ 0 := by decide
theorem hpExp815627 : ¬ 815627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815653 : Nat.Prime 815653 := by norm_num
theorem hc1815653 : (K28Cubic.c1 : ZMod 815653) ≠ 0 := by decide
theorem hpExp815653 : ¬ 815653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815669 : Nat.Prime 815669 := by norm_num
theorem hc1815669 : (K28Cubic.c1 : ZMod 815669) ≠ 0 := by decide
theorem hpExp815669 : ¬ 815669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815693 : Nat.Prime 815693 := by norm_num
theorem hc1815693 : (K28Cubic.c1 : ZMod 815693) ≠ 0 := by decide
theorem hpExp815693 : ¬ 815693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815729 : Nat.Prime 815729 := by norm_num
theorem hc1815729 : (K28Cubic.c1 : ZMod 815729) ≠ 0 := by decide
theorem hpExp815729 : ¬ 815729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815809 : Nat.Prime 815809 := by norm_num
theorem hc1815809 : (K28Cubic.c1 : ZMod 815809) ≠ 0 := by decide
theorem hpExp815809 : ¬ 815809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815819 : Nat.Prime 815819 := by norm_num
theorem hc1815819 : (K28Cubic.c1 : ZMod 815819) ≠ 0 := by decide
theorem hpExp815819 : ¬ 815819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815821 : Nat.Prime 815821 := by norm_num
theorem hc1815821 : (K28Cubic.c1 : ZMod 815821) ≠ 0 := by decide
theorem hpExp815821 : ¬ 815821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815831 : Nat.Prime 815831 := by norm_num
theorem hc1815831 : (K28Cubic.c1 : ZMod 815831) ≠ 0 := by decide
theorem hpExp815831 : ¬ 815831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815869 : Nat.Prime 815869 := by norm_num
theorem hc1815869 : (K28Cubic.c1 : ZMod 815869) ≠ 0 := by decide
theorem hpExp815869 : ¬ 815869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815891 : Nat.Prime 815891 := by norm_num
theorem hc1815891 : (K28Cubic.c1 : ZMod 815891) ≠ 0 := by decide
theorem hpExp815891 : ¬ 815891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815897 : Nat.Prime 815897 := by norm_num
theorem hc1815897 : (K28Cubic.c1 : ZMod 815897) ≠ 0 := by decide
theorem hpExp815897 : ¬ 815897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815933 : Nat.Prime 815933 := by norm_num
theorem hc1815933 : (K28Cubic.c1 : ZMod 815933) ≠ 0 := by decide
theorem hpExp815933 : ¬ 815933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815953 : Nat.Prime 815953 := by norm_num
theorem hc1815953 : (K28Cubic.c1 : ZMod 815953) ≠ 0 := by decide
theorem hpExp815953 : ¬ 815953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815963 : Nat.Prime 815963 := by norm_num
theorem hc1815963 : (K28Cubic.c1 : ZMod 815963) ≠ 0 := by decide
theorem hpExp815963 : ¬ 815963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815977 : Nat.Prime 815977 := by norm_num
theorem hc1815977 : (K28Cubic.c1 : ZMod 815977) ≠ 0 := by decide
theorem hpExp815977 : ¬ 815977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp815989 : Nat.Prime 815989 := by norm_num
theorem hc1815989 : (K28Cubic.c1 : ZMod 815989) ≠ 0 := by decide
theorem hpExp815989 : ¬ 815989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 815989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816019 : Nat.Prime 816019 := by norm_num
theorem hc1816019 : (K28Cubic.c1 : ZMod 816019) ≠ 0 := by decide
theorem hpExp816019 : ¬ 816019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816037 : Nat.Prime 816037 := by norm_num
theorem hc1816037 : (K28Cubic.c1 : ZMod 816037) ≠ 0 := by decide
theorem hpExp816037 : ¬ 816037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816047 : Nat.Prime 816047 := by norm_num
theorem hc1816047 : (K28Cubic.c1 : ZMod 816047) ≠ 0 := by decide
theorem hpExp816047 : ¬ 816047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816077 : Nat.Prime 816077 := by norm_num
theorem hc1816077 : (K28Cubic.c1 : ZMod 816077) ≠ 0 := by decide
theorem hpExp816077 : ¬ 816077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816091 : Nat.Prime 816091 := by norm_num
theorem hc1816091 : (K28Cubic.c1 : ZMod 816091) ≠ 0 := by decide
theorem hpExp816091 : ¬ 816091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816121 : Nat.Prime 816121 := by norm_num
theorem hc1816121 : (K28Cubic.c1 : ZMod 816121) ≠ 0 := by decide
theorem hpExp816121 : ¬ 816121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816131 : Nat.Prime 816131 := by norm_num
theorem hc1816131 : (K28Cubic.c1 : ZMod 816131) ≠ 0 := by decide
theorem hpExp816131 : ¬ 816131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816157 : Nat.Prime 816157 := by norm_num
theorem hc1816157 : (K28Cubic.c1 : ZMod 816157) ≠ 0 := by decide
theorem hpExp816157 : ¬ 816157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816161 : Nat.Prime 816161 := by norm_num
theorem hc1816161 : (K28Cubic.c1 : ZMod 816161) ≠ 0 := by decide
theorem hpExp816161 : ¬ 816161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816163 : Nat.Prime 816163 := by norm_num
theorem hc1816163 : (K28Cubic.c1 : ZMod 816163) ≠ 0 := by decide
theorem hpExp816163 : ¬ 816163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816169 : Nat.Prime 816169 := by norm_num
theorem hc1816169 : (K28Cubic.c1 : ZMod 816169) ≠ 0 := by decide
theorem hpExp816169 : ¬ 816169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816191 : Nat.Prime 816191 := by norm_num
theorem hc1816191 : (K28Cubic.c1 : ZMod 816191) ≠ 0 := by decide
theorem hpExp816191 : ¬ 816191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816203 : Nat.Prime 816203 := by norm_num
theorem hc1816203 : (K28Cubic.c1 : ZMod 816203) ≠ 0 := by decide
theorem hpExp816203 : ¬ 816203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816209 : Nat.Prime 816209 := by norm_num
theorem hc1816209 : (K28Cubic.c1 : ZMod 816209) ≠ 0 := by decide
theorem hpExp816209 : ¬ 816209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816227 : Nat.Prime 816227 := by norm_num
theorem hc1816227 : (K28Cubic.c1 : ZMod 816227) ≠ 0 := by decide
theorem hpExp816227 : ¬ 816227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816239 : Nat.Prime 816239 := by norm_num
theorem hc1816239 : (K28Cubic.c1 : ZMod 816239) ≠ 0 := by decide
theorem hpExp816239 : ¬ 816239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816251 : Nat.Prime 816251 := by norm_num
theorem hc1816251 : (K28Cubic.c1 : ZMod 816251) ≠ 0 := by decide
theorem hpExp816251 : ¬ 816251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816271 : Nat.Prime 816271 := by norm_num
theorem hc1816271 : (K28Cubic.c1 : ZMod 816271) ≠ 0 := by decide
theorem hpExp816271 : ¬ 816271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816317 : Nat.Prime 816317 := by norm_num
theorem hc1816317 : (K28Cubic.c1 : ZMod 816317) ≠ 0 := by decide
theorem hpExp816317 : ¬ 816317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816329 : Nat.Prime 816329 := by norm_num
theorem hc1816329 : (K28Cubic.c1 : ZMod 816329) ≠ 0 := by decide
theorem hpExp816329 : ¬ 816329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816341 : Nat.Prime 816341 := by norm_num
theorem hc1816341 : (K28Cubic.c1 : ZMod 816341) ≠ 0 := by decide
theorem hpExp816341 : ¬ 816341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816353 : Nat.Prime 816353 := by norm_num
theorem hc1816353 : (K28Cubic.c1 : ZMod 816353) ≠ 0 := by decide
theorem hpExp816353 : ¬ 816353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816367 : Nat.Prime 816367 := by norm_num
theorem hc1816367 : (K28Cubic.c1 : ZMod 816367) ≠ 0 := by decide
theorem hpExp816367 : ¬ 816367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816377 : Nat.Prime 816377 := by norm_num
theorem hc1816377 : (K28Cubic.c1 : ZMod 816377) ≠ 0 := by decide
theorem hpExp816377 : ¬ 816377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816401 : Nat.Prime 816401 := by norm_num
theorem hc1816401 : (K28Cubic.c1 : ZMod 816401) ≠ 0 := by decide
theorem hpExp816401 : ¬ 816401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816451 : Nat.Prime 816451 := by norm_num
theorem hc1816451 : (K28Cubic.c1 : ZMod 816451) ≠ 0 := by decide
theorem hpExp816451 : ¬ 816451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816469 : Nat.Prime 816469 := by norm_num
theorem hc1816469 : (K28Cubic.c1 : ZMod 816469) ≠ 0 := by decide
theorem hpExp816469 : ¬ 816469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816499 : Nat.Prime 816499 := by norm_num
theorem hc1816499 : (K28Cubic.c1 : ZMod 816499) ≠ 0 := by decide
theorem hpExp816499 : ¬ 816499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816539 : Nat.Prime 816539 := by norm_num
theorem hc1816539 : (K28Cubic.c1 : ZMod 816539) ≠ 0 := by decide
theorem hpExp816539 : ¬ 816539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816547 : Nat.Prime 816547 := by norm_num
theorem hc1816547 : (K28Cubic.c1 : ZMod 816547) ≠ 0 := by decide
theorem hpExp816547 : ¬ 816547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816559 : Nat.Prime 816559 := by norm_num
theorem hc1816559 : (K28Cubic.c1 : ZMod 816559) ≠ 0 := by decide
theorem hpExp816559 : ¬ 816559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816587 : Nat.Prime 816587 := by norm_num
theorem hc1816587 : (K28Cubic.c1 : ZMod 816587) ≠ 0 := by decide
theorem hpExp816587 : ¬ 816587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816593 : Nat.Prime 816593 := by norm_num
theorem hc1816593 : (K28Cubic.c1 : ZMod 816593) ≠ 0 := by decide
theorem hpExp816593 : ¬ 816593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816689 : Nat.Prime 816689 := by norm_num
theorem hc1816689 : (K28Cubic.c1 : ZMod 816689) ≠ 0 := by decide
theorem hpExp816689 : ¬ 816689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816691 : Nat.Prime 816691 := by norm_num
theorem hc1816691 : (K28Cubic.c1 : ZMod 816691) ≠ 0 := by decide
theorem hpExp816691 : ¬ 816691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816743 : Nat.Prime 816743 := by norm_num
theorem hc1816743 : (K28Cubic.c1 : ZMod 816743) ≠ 0 := by decide
theorem hpExp816743 : ¬ 816743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816763 : Nat.Prime 816763 := by norm_num
theorem hc1816763 : (K28Cubic.c1 : ZMod 816763) ≠ 0 := by decide
theorem hpExp816763 : ¬ 816763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816769 : Nat.Prime 816769 := by norm_num
theorem hc1816769 : (K28Cubic.c1 : ZMod 816769) ≠ 0 := by decide
theorem hpExp816769 : ¬ 816769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816779 : Nat.Prime 816779 := by norm_num
theorem hc1816779 : (K28Cubic.c1 : ZMod 816779) ≠ 0 := by decide
theorem hpExp816779 : ¬ 816779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816821 : Nat.Prime 816821 := by norm_num
theorem hc1816821 : (K28Cubic.c1 : ZMod 816821) ≠ 0 := by decide
theorem hpExp816821 : ¬ 816821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816839 : Nat.Prime 816839 := by norm_num
theorem hc1816839 : (K28Cubic.c1 : ZMod 816839) ≠ 0 := by decide
theorem hpExp816839 : ¬ 816839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816841 : Nat.Prime 816841 := by norm_num
theorem hc1816841 : (K28Cubic.c1 : ZMod 816841) ≠ 0 := by decide
theorem hpExp816841 : ¬ 816841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816847 : Nat.Prime 816847 := by norm_num
theorem hc1816847 : (K28Cubic.c1 : ZMod 816847) ≠ 0 := by decide
theorem hpExp816847 : ¬ 816847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816869 : Nat.Prime 816869 := by norm_num
theorem hc1816869 : (K28Cubic.c1 : ZMod 816869) ≠ 0 := by decide
theorem hpExp816869 : ¬ 816869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816887 : Nat.Prime 816887 := by norm_num
theorem hc1816887 : (K28Cubic.c1 : ZMod 816887) ≠ 0 := by decide
theorem hpExp816887 : ¬ 816887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816899 : Nat.Prime 816899 := by norm_num
theorem hc1816899 : (K28Cubic.c1 : ZMod 816899) ≠ 0 := by decide
theorem hpExp816899 : ¬ 816899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816911 : Nat.Prime 816911 := by norm_num
theorem hc1816911 : (K28Cubic.c1 : ZMod 816911) ≠ 0 := by decide
theorem hpExp816911 : ¬ 816911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816917 : Nat.Prime 816917 := by norm_num
theorem hc1816917 : (K28Cubic.c1 : ZMod 816917) ≠ 0 := by decide
theorem hpExp816917 : ¬ 816917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816919 : Nat.Prime 816919 := by norm_num
theorem hc1816919 : (K28Cubic.c1 : ZMod 816919) ≠ 0 := by decide
theorem hpExp816919 : ¬ 816919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816929 : Nat.Prime 816929 := by norm_num
theorem hc1816929 : (K28Cubic.c1 : ZMod 816929) ≠ 0 := by decide
theorem hpExp816929 : ¬ 816929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816947 : Nat.Prime 816947 := by norm_num
theorem hc1816947 : (K28Cubic.c1 : ZMod 816947) ≠ 0 := by decide
theorem hpExp816947 : ¬ 816947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp816961 : Nat.Prime 816961 := by norm_num
theorem hc1816961 : (K28Cubic.c1 : ZMod 816961) ≠ 0 := by decide
theorem hpExp816961 : ¬ 816961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 816961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817013 : Nat.Prime 817013 := by norm_num
theorem hc1817013 : (K28Cubic.c1 : ZMod 817013) ≠ 0 := by decide
theorem hpExp817013 : ¬ 817013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817039 : Nat.Prime 817039 := by norm_num
theorem hc1817039 : (K28Cubic.c1 : ZMod 817039) ≠ 0 := by decide
theorem hpExp817039 : ¬ 817039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817049 : Nat.Prime 817049 := by norm_num
theorem hc1817049 : (K28Cubic.c1 : ZMod 817049) ≠ 0 := by decide
theorem hpExp817049 : ¬ 817049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817051 : Nat.Prime 817051 := by norm_num
theorem hc1817051 : (K28Cubic.c1 : ZMod 817051) ≠ 0 := by decide
theorem hpExp817051 : ¬ 817051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817073 : Nat.Prime 817073 := by norm_num
theorem hc1817073 : (K28Cubic.c1 : ZMod 817073) ≠ 0 := by decide
theorem hpExp817073 : ¬ 817073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817087 : Nat.Prime 817087 := by norm_num
theorem hc1817087 : (K28Cubic.c1 : ZMod 817087) ≠ 0 := by decide
theorem hpExp817087 : ¬ 817087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817093 : Nat.Prime 817093 := by norm_num
theorem hc1817093 : (K28Cubic.c1 : ZMod 817093) ≠ 0 := by decide
theorem hpExp817093 : ¬ 817093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817111 : Nat.Prime 817111 := by norm_num
theorem hc1817111 : (K28Cubic.c1 : ZMod 817111) ≠ 0 := by decide
theorem hpExp817111 : ¬ 817111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817123 : Nat.Prime 817123 := by norm_num
theorem hc1817123 : (K28Cubic.c1 : ZMod 817123) ≠ 0 := by decide
theorem hpExp817123 : ¬ 817123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817127 : Nat.Prime 817127 := by norm_num
theorem hc1817127 : (K28Cubic.c1 : ZMod 817127) ≠ 0 := by decide
theorem hpExp817127 : ¬ 817127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817147 : Nat.Prime 817147 := by norm_num
theorem hc1817147 : (K28Cubic.c1 : ZMod 817147) ≠ 0 := by decide
theorem hpExp817147 : ¬ 817147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817151 : Nat.Prime 817151 := by norm_num
theorem hc1817151 : (K28Cubic.c1 : ZMod 817151) ≠ 0 := by decide
theorem hpExp817151 : ¬ 817151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817153 : Nat.Prime 817153 := by norm_num
theorem hc1817153 : (K28Cubic.c1 : ZMod 817153) ≠ 0 := by decide
theorem hpExp817153 : ¬ 817153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817163 : Nat.Prime 817163 := by norm_num
theorem hc1817163 : (K28Cubic.c1 : ZMod 817163) ≠ 0 := by decide
theorem hpExp817163 : ¬ 817163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817169 : Nat.Prime 817169 := by norm_num
theorem hc1817169 : (K28Cubic.c1 : ZMod 817169) ≠ 0 := by decide
theorem hpExp817169 : ¬ 817169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817183 : Nat.Prime 817183 := by norm_num
theorem hc1817183 : (K28Cubic.c1 : ZMod 817183) ≠ 0 := by decide
theorem hpExp817183 : ¬ 817183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817273 : Nat.Prime 817273 := by norm_num
theorem hc1817273 : (K28Cubic.c1 : ZMod 817273) ≠ 0 := by decide
theorem hpExp817273 : ¬ 817273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817277 : Nat.Prime 817277 := by norm_num
theorem hc1817277 : (K28Cubic.c1 : ZMod 817277) ≠ 0 := by decide
theorem hpExp817277 : ¬ 817277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817303 : Nat.Prime 817303 := by norm_num
theorem hc1817303 : (K28Cubic.c1 : ZMod 817303) ≠ 0 := by decide
theorem hpExp817303 : ¬ 817303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817319 : Nat.Prime 817319 := by norm_num
theorem hc1817319 : (K28Cubic.c1 : ZMod 817319) ≠ 0 := by decide
theorem hpExp817319 : ¬ 817319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817321 : Nat.Prime 817321 := by norm_num
theorem hc1817321 : (K28Cubic.c1 : ZMod 817321) ≠ 0 := by decide
theorem hpExp817321 : ¬ 817321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817331 : Nat.Prime 817331 := by norm_num
theorem hc1817331 : (K28Cubic.c1 : ZMod 817331) ≠ 0 := by decide
theorem hpExp817331 : ¬ 817331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817337 : Nat.Prime 817337 := by norm_num
theorem hc1817337 : (K28Cubic.c1 : ZMod 817337) ≠ 0 := by decide
theorem hpExp817337 : ¬ 817337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817403 : Nat.Prime 817403 := by norm_num
theorem hc1817403 : (K28Cubic.c1 : ZMod 817403) ≠ 0 := by decide
theorem hpExp817403 : ¬ 817403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817409 : Nat.Prime 817409 := by norm_num
theorem hc1817409 : (K28Cubic.c1 : ZMod 817409) ≠ 0 := by decide
theorem hpExp817409 : ¬ 817409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817457 : Nat.Prime 817457 := by norm_num
theorem hc1817457 : (K28Cubic.c1 : ZMod 817457) ≠ 0 := by decide
theorem hpExp817457 : ¬ 817457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817463 : Nat.Prime 817463 := by norm_num
theorem hc1817463 : (K28Cubic.c1 : ZMod 817463) ≠ 0 := by decide
theorem hpExp817463 : ¬ 817463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817483 : Nat.Prime 817483 := by norm_num
theorem hc1817483 : (K28Cubic.c1 : ZMod 817483) ≠ 0 := by decide
theorem hpExp817483 : ¬ 817483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817529 : Nat.Prime 817529 := by norm_num
theorem hc1817529 : (K28Cubic.c1 : ZMod 817529) ≠ 0 := by decide
theorem hpExp817529 : ¬ 817529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817561 : Nat.Prime 817561 := by norm_num
theorem hc1817561 : (K28Cubic.c1 : ZMod 817561) ≠ 0 := by decide
theorem hpExp817561 : ¬ 817561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817567 : Nat.Prime 817567 := by norm_num
theorem hc1817567 : (K28Cubic.c1 : ZMod 817567) ≠ 0 := by decide
theorem hpExp817567 : ¬ 817567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817603 : Nat.Prime 817603 := by norm_num
theorem hc1817603 : (K28Cubic.c1 : ZMod 817603) ≠ 0 := by decide
theorem hpExp817603 : ¬ 817603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817637 : Nat.Prime 817637 := by norm_num
theorem hc1817637 : (K28Cubic.c1 : ZMod 817637) ≠ 0 := by decide
theorem hpExp817637 : ¬ 817637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817651 : Nat.Prime 817651 := by norm_num
theorem hc1817651 : (K28Cubic.c1 : ZMod 817651) ≠ 0 := by decide
theorem hpExp817651 : ¬ 817651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817669 : Nat.Prime 817669 := by norm_num
theorem hc1817669 : (K28Cubic.c1 : ZMod 817669) ≠ 0 := by decide
theorem hpExp817669 : ¬ 817669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817679 : Nat.Prime 817679 := by norm_num
theorem hc1817679 : (K28Cubic.c1 : ZMod 817679) ≠ 0 := by decide
theorem hpExp817679 : ¬ 817679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817697 : Nat.Prime 817697 := by norm_num
theorem hc1817697 : (K28Cubic.c1 : ZMod 817697) ≠ 0 := by decide
theorem hpExp817697 : ¬ 817697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817709 : Nat.Prime 817709 := by norm_num
theorem hc1817709 : (K28Cubic.c1 : ZMod 817709) ≠ 0 := by decide
theorem hpExp817709 : ¬ 817709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817711 : Nat.Prime 817711 := by norm_num
theorem hc1817711 : (K28Cubic.c1 : ZMod 817711) ≠ 0 := by decide
theorem hpExp817711 : ¬ 817711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817721 : Nat.Prime 817721 := by norm_num
theorem hc1817721 : (K28Cubic.c1 : ZMod 817721) ≠ 0 := by decide
theorem hpExp817721 : ¬ 817721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817723 : Nat.Prime 817723 := by norm_num
theorem hc1817723 : (K28Cubic.c1 : ZMod 817723) ≠ 0 := by decide
theorem hpExp817723 : ¬ 817723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817727 : Nat.Prime 817727 := by norm_num
theorem hc1817727 : (K28Cubic.c1 : ZMod 817727) ≠ 0 := by decide
theorem hpExp817727 : ¬ 817727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817757 : Nat.Prime 817757 := by norm_num
theorem hc1817757 : (K28Cubic.c1 : ZMod 817757) ≠ 0 := by decide
theorem hpExp817757 : ¬ 817757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817783 : Nat.Prime 817783 := by norm_num
theorem hc1817783 : (K28Cubic.c1 : ZMod 817783) ≠ 0 := by decide
theorem hpExp817783 : ¬ 817783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817787 : Nat.Prime 817787 := by norm_num
theorem hc1817787 : (K28Cubic.c1 : ZMod 817787) ≠ 0 := by decide
theorem hpExp817787 : ¬ 817787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817793 : Nat.Prime 817793 := by norm_num
theorem hc1817793 : (K28Cubic.c1 : ZMod 817793) ≠ 0 := by decide
theorem hpExp817793 : ¬ 817793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817837 : Nat.Prime 817837 := by norm_num
theorem hc1817837 : (K28Cubic.c1 : ZMod 817837) ≠ 0 := by decide
theorem hpExp817837 : ¬ 817837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817877 : Nat.Prime 817877 := by norm_num
theorem hc1817877 : (K28Cubic.c1 : ZMod 817877) ≠ 0 := by decide
theorem hpExp817877 : ¬ 817877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817889 : Nat.Prime 817889 := by norm_num
theorem hc1817889 : (K28Cubic.c1 : ZMod 817889) ≠ 0 := by decide
theorem hpExp817889 : ¬ 817889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp817907 : Nat.Prime 817907 := by norm_num
theorem hc1817907 : (K28Cubic.c1 : ZMod 817907) ≠ 0 := by decide
theorem hpExp817907 : ¬ 817907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 817907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block64768

/-- Raw-root certificates 64768 through 65023; original columns are stored explicitly. -/
def cert64768 : Fin 256 → RootCert := ![
  { original := ⟨64785, by norm_num⟩, p := 814687, hp := Block64768.hp814687, r := 595435, t := 481191, hrt := by decide, hc1 := Block64768.hc1814687, hpExp := Block64768.hpExp814687, ht := by decide },
  { original := ⟨64786, by norm_num⟩, p := 814699, hp := Block64768.hp814699, r := 637018, t := 809421, hrt := by decide, hc1 := Block64768.hc1814699, hpExp := Block64768.hpExp814699, ht := by decide },
  { original := ⟨64787, by norm_num⟩, p := 814717, hp := Block64768.hp814717, r := 482280, t := 220427, hrt := by decide, hc1 := Block64768.hc1814717, hpExp := Block64768.hpExp814717, ht := by decide },
  { original := ⟨64788, by norm_num⟩, p := 814741, hp := Block64768.hp814741, r := 39614, t := 227345, hrt := by decide, hc1 := Block64768.hc1814741, hpExp := Block64768.hpExp814741, ht := by decide },
  { original := ⟨64789, by norm_num⟩, p := 814741, hp := Block64768.hp814741, r := 59106, t := 298214, hrt := by decide, hc1 := Block64768.hc1814741, hpExp := Block64768.hpExp814741, ht := by decide },
  { original := ⟨64790, by norm_num⟩, p := 814741, hp := Block64768.hp814741, r := 143144, t := 289182, hrt := by decide, hc1 := Block64768.hc1814741, hpExp := Block64768.hpExp814741, ht := by decide },
  { original := ⟨64791, by norm_num⟩, p := 814747, hp := Block64768.hp814747, r := 415990, t := 429156, hrt := by decide, hc1 := Block64768.hc1814747, hpExp := Block64768.hpExp814747, ht := by decide },
  { original := ⟨64792, by norm_num⟩, p := 814747, hp := Block64768.hp814747, r := 541121, t := 156931, hrt := by decide, hc1 := Block64768.hc1814747, hpExp := Block64768.hpExp814747, ht := by decide },
  { original := ⟨64793, by norm_num⟩, p := 814747, hp := Block64768.hp814747, r := 683960, t := 228660, hrt := by decide, hc1 := Block64768.hc1814747, hpExp := Block64768.hpExp814747, ht := by decide },
  { original := ⟨64794, by norm_num⟩, p := 814763, hp := Block64768.hp814763, r := 306500, t := 376878, hrt := by decide, hc1 := Block64768.hc1814763, hpExp := Block64768.hpExp814763, ht := by decide },
  { original := ⟨64795, by norm_num⟩, p := 814771, hp := Block64768.hp814771, r := 319896, t := 325256, hrt := by decide, hc1 := Block64768.hc1814771, hpExp := Block64768.hpExp814771, ht := by decide },
  { original := ⟨64796, by norm_num⟩, p := 814771, hp := Block64768.hp814771, r := 659950, t := 210841, hrt := by decide, hc1 := Block64768.hc1814771, hpExp := Block64768.hpExp814771, ht := by decide },
  { original := ⟨64797, by norm_num⟩, p := 814771, hp := Block64768.hp814771, r := 794050, t := 278674, hrt := by decide, hc1 := Block64768.hc1814771, hpExp := Block64768.hpExp814771, ht := by decide },
  { original := ⟨64798, by norm_num⟩, p := 814799, hp := Block64768.hp814799, r := 599338, t := 237228, hrt := by decide, hc1 := Block64768.hc1814799, hpExp := Block64768.hpExp814799, ht := by decide },
  { original := ⟨64799, by norm_num⟩, p := 814829, hp := Block64768.hp814829, r := 44007, t := 534171, hrt := by decide, hc1 := Block64768.hc1814829, hpExp := Block64768.hpExp814829, ht := by decide },
  { original := ⟨64800, by norm_num⟩, p := 814841, hp := Block64768.hp814841, r := 199571, t := 365812, hrt := by decide, hc1 := Block64768.hc1814841, hpExp := Block64768.hpExp814841, ht := by decide },
  { original := ⟨64801, by norm_num⟩, p := 814841, hp := Block64768.hp814841, r := 682563, t := 14648, hrt := by decide, hc1 := Block64768.hc1814841, hpExp := Block64768.hpExp814841, ht := by decide },
  { original := ⟨64802, by norm_num⟩, p := 814841, hp := Block64768.hp814841, r := 796963, t := 434381, hrt := by decide, hc1 := Block64768.hc1814841, hpExp := Block64768.hpExp814841, ht := by decide },
  { original := ⟨64803, by norm_num⟩, p := 814859, hp := Block64768.hp814859, r := 37808, t := 246857, hrt := by decide, hc1 := Block64768.hc1814859, hpExp := Block64768.hpExp814859, ht := by decide },
  { original := ⟨64804, by norm_num⟩, p := 814883, hp := Block64768.hp814883, r := 194067, t := 244721, hrt := by decide, hc1 := Block64768.hc1814883, hpExp := Block64768.hpExp814883, ht := by decide },
  { original := ⟨64805, by norm_num⟩, p := 814901, hp := Block64768.hp814901, r := 101466, t := 269578, hrt := by decide, hc1 := Block64768.hc1814901, hpExp := Block64768.hpExp814901, ht := by decide },
  { original := ⟨64806, by norm_num⟩, p := 814901, hp := Block64768.hp814901, r := 215840, t := 358730, hrt := by decide, hc1 := Block64768.hc1814901, hpExp := Block64768.hpExp814901, ht := by decide },
  { original := ⟨64807, by norm_num⟩, p := 814901, hp := Block64768.hp814901, r := 387226, t := 186593, hrt := by decide, hc1 := Block64768.hc1814901, hpExp := Block64768.hpExp814901, ht := by decide },
  { original := ⟨64808, by norm_num⟩, p := 814903, hp := Block64768.hp814903, r := 728958, t := 219330, hrt := by decide, hc1 := Block64768.hc1814903, hpExp := Block64768.hpExp814903, ht := by decide },
  { original := ⟨64809, by norm_num⟩, p := 814927, hp := Block64768.hp814927, r := 483512, t := 193781, hrt := by decide, hc1 := Block64768.hc1814927, hpExp := Block64768.hpExp814927, ht := by decide },
  { original := ⟨64810, by norm_num⟩, p := 814939, hp := Block64768.hp814939, r := 320959, t := 102208, hrt := by decide, hc1 := Block64768.hc1814939, hpExp := Block64768.hpExp814939, ht := by decide },
  { original := ⟨64811, by norm_num⟩, p := 814943, hp := Block64768.hp814943, r := 34102, t := 550185, hrt := by decide, hc1 := Block64768.hc1814943, hpExp := Block64768.hpExp814943, ht := by decide },
  { original := ⟨64812, by norm_num⟩, p := 814943, hp := Block64768.hp814943, r := 594385, t := 318660, hrt := by decide, hc1 := Block64768.hc1814943, hpExp := Block64768.hpExp814943, ht := by decide },
  { original := ⟨64813, by norm_num⟩, p := 814943, hp := Block64768.hp814943, r := 796141, t := 761041, hrt := by decide, hc1 := Block64768.hc1814943, hpExp := Block64768.hpExp814943, ht := by decide },
  { original := ⟨64814, by norm_num⟩, p := 814949, hp := Block64768.hp814949, r := 459098, t := 390357, hrt := by decide, hc1 := Block64768.hc1814949, hpExp := Block64768.hpExp814949, ht := by decide },
  { original := ⟨64815, by norm_num⟩, p := 814949, hp := Block64768.hp814949, r := 624219, t := 158161, hrt := by decide, hc1 := Block64768.hc1814949, hpExp := Block64768.hpExp814949, ht := by decide },
  { original := ⟨64816, by norm_num⟩, p := 814949, hp := Block64768.hp814949, r := 739454, t := 266431, hrt := by decide, hc1 := Block64768.hc1814949, hpExp := Block64768.hpExp814949, ht := by decide },
  { original := ⟨64817, by norm_num⟩, p := 814991, hp := Block64768.hp814991, r := 662597, t := 192964, hrt := by decide, hc1 := Block64768.hc1814991, hpExp := Block64768.hpExp814991, ht := by decide },
  { original := ⟨64818, by norm_num⟩, p := 815033, hp := Block64768.hp815033, r := 483090, t := 243202, hrt := by decide, hc1 := Block64768.hc1815033, hpExp := Block64768.hpExp815033, ht := by decide },
  { original := ⟨64819, by norm_num⟩, p := 815047, hp := Block64768.hp815047, r := 18475, t := 224321, hrt := by decide, hc1 := Block64768.hc1815047, hpExp := Block64768.hpExp815047, ht := by decide },
  { original := ⟨64820, by norm_num⟩, p := 815123, hp := Block64768.hp815123, r := 411115, t := 381543, hrt := by decide, hc1 := Block64768.hc1815123, hpExp := Block64768.hpExp815123, ht := by decide },
  { original := ⟨64821, by norm_num⟩, p := 815149, hp := Block64768.hp815149, r := 265952, t := 790047, hrt := by decide, hc1 := Block64768.hc1815149, hpExp := Block64768.hpExp815149, ht := by decide },
  { original := ⟨64822, by norm_num⟩, p := 815159, hp := Block64768.hp815159, r := 791335, t := 102857, hrt := by decide, hc1 := Block64768.hc1815159, hpExp := Block64768.hpExp815159, ht := by decide },
  { original := ⟨64823, by norm_num⟩, p := 815173, hp := Block64768.hp815173, r := 173731, t := 553808, hrt := by decide, hc1 := Block64768.hc1815173, hpExp := Block64768.hpExp815173, ht := by decide },
  { original := ⟨64824, by norm_num⟩, p := 815197, hp := Block64768.hp815197, r := 712891, t := 613, hrt := by decide, hc1 := Block64768.hc1815197, hpExp := Block64768.hpExp815197, ht := by decide },
  { original := ⟨64825, by norm_num⟩, p := 815209, hp := Block64768.hp815209, r := 153291, t := 230524, hrt := by decide, hc1 := Block64768.hc1815209, hpExp := Block64768.hpExp815209, ht := by decide },
  { original := ⟨64826, by norm_num⟩, p := 815251, hp := Block64768.hp815251, r := 429326, t := 233529, hrt := by decide, hc1 := Block64768.hc1815251, hpExp := Block64768.hpExp815251, ht := by decide },
  { original := ⟨64827, by norm_num⟩, p := 815279, hp := Block64768.hp815279, r := 147688, t := 314445, hrt := by decide, hc1 := Block64768.hc1815279, hpExp := Block64768.hpExp815279, ht := by decide },
  { original := ⟨64828, by norm_num⟩, p := 815291, hp := Block64768.hp815291, r := 572018, t := 466364, hrt := by decide, hc1 := Block64768.hc1815291, hpExp := Block64768.hpExp815291, ht := by decide },
  { original := ⟨64829, by norm_num⟩, p := 815317, hp := Block64768.hp815317, r := 668695, t := 645567, hrt := by decide, hc1 := Block64768.hc1815317, hpExp := Block64768.hpExp815317, ht := by decide },
  { original := ⟨64830, by norm_num⟩, p := 815341, hp := Block64768.hp815341, r := 679375, t := 384881, hrt := by decide, hc1 := Block64768.hc1815341, hpExp := Block64768.hpExp815341, ht := by decide },
  { original := ⟨64831, by norm_num⟩, p := 815351, hp := Block64768.hp815351, r := 199665, t := 81767, hrt := by decide, hc1 := Block64768.hc1815351, hpExp := Block64768.hpExp815351, ht := by decide },
  { original := ⟨64832, by norm_num⟩, p := 815389, hp := Block64768.hp815389, r := 205099, t := 75425, hrt := by decide, hc1 := Block64768.hc1815389, hpExp := Block64768.hpExp815389, ht := by decide },
  { original := ⟨64833, by norm_num⟩, p := 815401, hp := Block64768.hp815401, r := 273412, t := 296405, hrt := by decide, hc1 := Block64768.hc1815401, hpExp := Block64768.hpExp815401, ht := by decide },
  { original := ⟨64834, by norm_num⟩, p := 815401, hp := Block64768.hp815401, r := 720113, t := 576143, hrt := by decide, hc1 := Block64768.hc1815401, hpExp := Block64768.hpExp815401, ht := by decide },
  { original := ⟨64835, by norm_num⟩, p := 815401, hp := Block64768.hp815401, r := 748757, t := 758254, hrt := by decide, hc1 := Block64768.hc1815401, hpExp := Block64768.hpExp815401, ht := by decide },
  { original := ⟨64836, by norm_num⟩, p := 815413, hp := Block64768.hp815413, r := 745683, t := 395219, hrt := by decide, hc1 := Block64768.hc1815413, hpExp := Block64768.hpExp815413, ht := by decide },
  { original := ⟨64837, by norm_num⟩, p := 815459, hp := Block64768.hp815459, r := 629633, t := 458060, hrt := by decide, hc1 := Block64768.hc1815459, hpExp := Block64768.hpExp815459, ht := by decide },
  { original := ⟨64838, by norm_num⟩, p := 815471, hp := Block64768.hp815471, r := 433398, t := 636253, hrt := by decide, hc1 := Block64768.hc1815471, hpExp := Block64768.hpExp815471, ht := by decide },
  { original := ⟨64839, by norm_num⟩, p := 815491, hp := Block64768.hp815491, r := 603001, t := 121435, hrt := by decide, hc1 := Block64768.hc1815491, hpExp := Block64768.hpExp815491, ht := by decide },
  { original := ⟨64840, by norm_num⟩, p := 815501, hp := Block64768.hp815501, r := 117655, t := 246727, hrt := by decide, hc1 := Block64768.hc1815501, hpExp := Block64768.hpExp815501, ht := by decide },
  { original := ⟨64841, by norm_num⟩, p := 815527, hp := Block64768.hp815527, r := 655822, t := 412983, hrt := by decide, hc1 := Block64768.hc1815527, hpExp := Block64768.hpExp815527, ht := by decide },
  { original := ⟨64842, by norm_num⟩, p := 815543, hp := Block64768.hp815543, r := 292132, t := 455904, hrt := by decide, hc1 := Block64768.hc1815543, hpExp := Block64768.hpExp815543, ht := by decide },
  { original := ⟨64843, by norm_num⟩, p := 815569, hp := Block64768.hp815569, r := 139349, t := 89171, hrt := by decide, hc1 := Block64768.hc1815569, hpExp := Block64768.hpExp815569, ht := by decide },
  { original := ⟨64844, by norm_num⟩, p := 815569, hp := Block64768.hp815569, r := 186886, t := 166408, hrt := by decide, hc1 := Block64768.hc1815569, hpExp := Block64768.hpExp815569, ht := by decide },
  { original := ⟨64845, by norm_num⟩, p := 815569, hp := Block64768.hp815569, r := 448954, t := 559990, hrt := by decide, hc1 := Block64768.hc1815569, hpExp := Block64768.hpExp815569, ht := by decide },
  { original := ⟨64846, by norm_num⟩, p := 815621, hp := Block64768.hp815621, r := 698844, t := 534421, hrt := by decide, hc1 := Block64768.hc1815621, hpExp := Block64768.hpExp815621, ht := by decide },
  { original := ⟨64847, by norm_num⟩, p := 815623, hp := Block64768.hp815623, r := 684858, t := 433939, hrt := by decide, hc1 := Block64768.hc1815623, hpExp := Block64768.hpExp815623, ht := by decide },
  { original := ⟨64848, by norm_num⟩, p := 815627, hp := Block64768.hp815627, r := 92659, t := 530276, hrt := by decide, hc1 := Block64768.hc1815627, hpExp := Block64768.hpExp815627, ht := by decide },
  { original := ⟨64849, by norm_num⟩, p := 815653, hp := Block64768.hp815653, r := 298970, t := 293423, hrt := by decide, hc1 := Block64768.hc1815653, hpExp := Block64768.hpExp815653, ht := by decide },
  { original := ⟨64850, by norm_num⟩, p := 815653, hp := Block64768.hp815653, r := 757351, t := 464495, hrt := by decide, hc1 := Block64768.hc1815653, hpExp := Block64768.hpExp815653, ht := by decide },
  { original := ⟨64851, by norm_num⟩, p := 815653, hp := Block64768.hp815653, r := 767997, t := 57735, hrt := by decide, hc1 := Block64768.hc1815653, hpExp := Block64768.hpExp815653, ht := by decide },
  { original := ⟨64852, by norm_num⟩, p := 815669, hp := Block64768.hp815669, r := 189727, t := 384136, hrt := by decide, hc1 := Block64768.hc1815669, hpExp := Block64768.hpExp815669, ht := by decide },
  { original := ⟨64853, by norm_num⟩, p := 815693, hp := Block64768.hp815693, r := 465466, t := 423430, hrt := by decide, hc1 := Block64768.hc1815693, hpExp := Block64768.hpExp815693, ht := by decide },
  { original := ⟨64854, by norm_num⟩, p := 815693, hp := Block64768.hp815693, r := 504879, t := 438341, hrt := by decide, hc1 := Block64768.hc1815693, hpExp := Block64768.hpExp815693, ht := by decide },
  { original := ⟨64855, by norm_num⟩, p := 815693, hp := Block64768.hp815693, r := 815305, t := 769615, hrt := by decide, hc1 := Block64768.hc1815693, hpExp := Block64768.hpExp815693, ht := by decide },
  { original := ⟨64856, by norm_num⟩, p := 815729, hp := Block64768.hp815729, r := 448246, t := 386358, hrt := by decide, hc1 := Block64768.hc1815729, hpExp := Block64768.hpExp815729, ht := by decide },
  { original := ⟨64857, by norm_num⟩, p := 815809, hp := Block64768.hp815809, r := 266648, t := 156819, hrt := by decide, hc1 := Block64768.hc1815809, hpExp := Block64768.hpExp815809, ht := by decide },
  { original := ⟨64858, by norm_num⟩, p := 815809, hp := Block64768.hp815809, r := 671437, t := 479634, hrt := by decide, hc1 := Block64768.hc1815809, hpExp := Block64768.hpExp815809, ht := by decide },
  { original := ⟨64859, by norm_num⟩, p := 815809, hp := Block64768.hp815809, r := 797709, t := 179356, hrt := by decide, hc1 := Block64768.hc1815809, hpExp := Block64768.hpExp815809, ht := by decide },
  { original := ⟨64860, by norm_num⟩, p := 815819, hp := Block64768.hp815819, r := 313344, t := 208919, hrt := by decide, hc1 := Block64768.hc1815819, hpExp := Block64768.hpExp815819, ht := by decide },
  { original := ⟨64861, by norm_num⟩, p := 815821, hp := Block64768.hp815821, r := 36276, t := 399460, hrt := by decide, hc1 := Block64768.hc1815821, hpExp := Block64768.hpExp815821, ht := by decide },
  { original := ⟨64862, by norm_num⟩, p := 815821, hp := Block64768.hp815821, r := 161885, t := 509766, hrt := by decide, hc1 := Block64768.hc1815821, hpExp := Block64768.hpExp815821, ht := by decide },
  { original := ⟨64863, by norm_num⟩, p := 815821, hp := Block64768.hp815821, r := 469195, t := 722416, hrt := by decide, hc1 := Block64768.hc1815821, hpExp := Block64768.hpExp815821, ht := by decide },
  { original := ⟨64864, by norm_num⟩, p := 815831, hp := Block64768.hp815831, r := 199426, t := 414220, hrt := by decide, hc1 := Block64768.hc1815831, hpExp := Block64768.hpExp815831, ht := by decide },
  { original := ⟨64865, by norm_num⟩, p := 815869, hp := Block64768.hp815869, r := 126209, t := 532184, hrt := by decide, hc1 := Block64768.hc1815869, hpExp := Block64768.hpExp815869, ht := by decide },
  { original := ⟨64866, by norm_num⟩, p := 815891, hp := Block64768.hp815891, r := 287549, t := 800069, hrt := by decide, hc1 := Block64768.hc1815891, hpExp := Block64768.hpExp815891, ht := by decide },
  { original := ⟨64867, by norm_num⟩, p := 815897, hp := Block64768.hp815897, r := 648425, t := 131908, hrt := by decide, hc1 := Block64768.hc1815897, hpExp := Block64768.hpExp815897, ht := by decide },
  { original := ⟨64868, by norm_num⟩, p := 815933, hp := Block64768.hp815933, r := 332184, t := 391337, hrt := by decide, hc1 := Block64768.hc1815933, hpExp := Block64768.hpExp815933, ht := by decide },
  { original := ⟨64869, by norm_num⟩, p := 815953, hp := Block64768.hp815953, r := 765374, t := 451352, hrt := by decide, hc1 := Block64768.hc1815953, hpExp := Block64768.hpExp815953, ht := by decide },
  { original := ⟨64870, by norm_num⟩, p := 815963, hp := Block64768.hp815963, r := 91770, t := 226758, hrt := by decide, hc1 := Block64768.hc1815963, hpExp := Block64768.hpExp815963, ht := by decide },
  { original := ⟨64871, by norm_num⟩, p := 815963, hp := Block64768.hp815963, r := 141211, t := 801002, hrt := by decide, hc1 := Block64768.hc1815963, hpExp := Block64768.hpExp815963, ht := by decide },
  { original := ⟨64872, by norm_num⟩, p := 815963, hp := Block64768.hp815963, r := 394878, t := 604166, hrt := by decide, hc1 := Block64768.hc1815963, hpExp := Block64768.hpExp815963, ht := by decide },
  { original := ⟨64873, by norm_num⟩, p := 815977, hp := Block64768.hp815977, r := 663340, t := 247624, hrt := by decide, hc1 := Block64768.hc1815977, hpExp := Block64768.hpExp815977, ht := by decide },
  { original := ⟨64874, by norm_num⟩, p := 815989, hp := Block64768.hp815989, r := 434523, t := 646522, hrt := by decide, hc1 := Block64768.hc1815989, hpExp := Block64768.hpExp815989, ht := by decide },
  { original := ⟨64875, by norm_num⟩, p := 816019, hp := Block64768.hp816019, r := 130031, t := 304676, hrt := by decide, hc1 := Block64768.hc1816019, hpExp := Block64768.hpExp816019, ht := by decide },
  { original := ⟨64876, by norm_num⟩, p := 816019, hp := Block64768.hp816019, r := 180145, t := 246874, hrt := by decide, hc1 := Block64768.hc1816019, hpExp := Block64768.hpExp816019, ht := by decide },
  { original := ⟨64877, by norm_num⟩, p := 816019, hp := Block64768.hp816019, r := 710757, t := 264469, hrt := by decide, hc1 := Block64768.hc1816019, hpExp := Block64768.hpExp816019, ht := by decide },
  { original := ⟨64878, by norm_num⟩, p := 816037, hp := Block64768.hp816037, r := 11152, t := 275755, hrt := by decide, hc1 := Block64768.hc1816037, hpExp := Block64768.hpExp816037, ht := by decide },
  { original := ⟨64879, by norm_num⟩, p := 816047, hp := Block64768.hp816047, r := 272779, t := 616864, hrt := by decide, hc1 := Block64768.hc1816047, hpExp := Block64768.hpExp816047, ht := by decide },
  { original := ⟨64880, by norm_num⟩, p := 816077, hp := Block64768.hp816077, r := 104455, t := 788038, hrt := by decide, hc1 := Block64768.hc1816077, hpExp := Block64768.hpExp816077, ht := by decide },
  { original := ⟨64881, by norm_num⟩, p := 816077, hp := Block64768.hp816077, r := 173304, t := 143163, hrt := by decide, hc1 := Block64768.hc1816077, hpExp := Block64768.hpExp816077, ht := by decide },
  { original := ⟨64882, by norm_num⟩, p := 816077, hp := Block64768.hp816077, r := 253721, t := 700953, hrt := by decide, hc1 := Block64768.hc1816077, hpExp := Block64768.hpExp816077, ht := by decide },
  { original := ⟨64883, by norm_num⟩, p := 816091, hp := Block64768.hp816091, r := 283883, t := 69289, hrt := by decide, hc1 := Block64768.hc1816091, hpExp := Block64768.hpExp816091, ht := by decide },
  { original := ⟨64884, by norm_num⟩, p := 816091, hp := Block64768.hp816091, r := 310295, t := 743827, hrt := by decide, hc1 := Block64768.hc1816091, hpExp := Block64768.hpExp816091, ht := by decide },
  { original := ⟨64885, by norm_num⟩, p := 816091, hp := Block64768.hp816091, r := 428944, t := 2975, hrt := by decide, hc1 := Block64768.hc1816091, hpExp := Block64768.hpExp816091, ht := by decide },
  { original := ⟨64886, by norm_num⟩, p := 816121, hp := Block64768.hp816121, r := 236085, t := 82570, hrt := by decide, hc1 := Block64768.hc1816121, hpExp := Block64768.hpExp816121, ht := by decide },
  { original := ⟨64887, by norm_num⟩, p := 816131, hp := Block64768.hp816131, r := 196694, t := 568863, hrt := by decide, hc1 := Block64768.hc1816131, hpExp := Block64768.hpExp816131, ht := by decide },
  { original := ⟨64888, by norm_num⟩, p := 816131, hp := Block64768.hp816131, r := 239098, t := 768009, hrt := by decide, hc1 := Block64768.hc1816131, hpExp := Block64768.hpExp816131, ht := by decide },
  { original := ⟨64889, by norm_num⟩, p := 816131, hp := Block64768.hp816131, r := 476840, t := 295390, hrt := by decide, hc1 := Block64768.hc1816131, hpExp := Block64768.hpExp816131, ht := by decide },
  { original := ⟨64890, by norm_num⟩, p := 816157, hp := Block64768.hp816157, r := 518804, t := 506462, hrt := by decide, hc1 := Block64768.hc1816157, hpExp := Block64768.hpExp816157, ht := by decide },
  { original := ⟨64891, by norm_num⟩, p := 816161, hp := Block64768.hp816161, r := 183579, t := 561914, hrt := by decide, hc1 := Block64768.hc1816161, hpExp := Block64768.hpExp816161, ht := by decide },
  { original := ⟨64892, by norm_num⟩, p := 816161, hp := Block64768.hp816161, r := 331705, t := 350966, hrt := by decide, hc1 := Block64768.hc1816161, hpExp := Block64768.hpExp816161, ht := by decide },
  { original := ⟨64893, by norm_num⟩, p := 816161, hp := Block64768.hp816161, r := 724986, t := 719442, hrt := by decide, hc1 := Block64768.hc1816161, hpExp := Block64768.hpExp816161, ht := by decide },
  { original := ⟨64894, by norm_num⟩, p := 816163, hp := Block64768.hp816163, r := 322741, t := 95300, hrt := by decide, hc1 := Block64768.hc1816163, hpExp := Block64768.hpExp816163, ht := by decide },
  { original := ⟨64895, by norm_num⟩, p := 816169, hp := Block64768.hp816169, r := 340105, t := 231740, hrt := by decide, hc1 := Block64768.hc1816169, hpExp := Block64768.hpExp816169, ht := by decide },
  { original := ⟨64896, by norm_num⟩, p := 816169, hp := Block64768.hp816169, r := 473335, t := 592583, hrt := by decide, hc1 := Block64768.hc1816169, hpExp := Block64768.hpExp816169, ht := by decide },
  { original := ⟨64897, by norm_num⟩, p := 816169, hp := Block64768.hp816169, r := 814499, t := 808015, hrt := by decide, hc1 := Block64768.hc1816169, hpExp := Block64768.hpExp816169, ht := by decide },
  { original := ⟨64898, by norm_num⟩, p := 816191, hp := Block64768.hp816191, r := 231336, t := 383297, hrt := by decide, hc1 := Block64768.hc1816191, hpExp := Block64768.hpExp816191, ht := by decide },
  { original := ⟨64899, by norm_num⟩, p := 816203, hp := Block64768.hp816203, r := 373821, t := 365572, hrt := by decide, hc1 := Block64768.hc1816203, hpExp := Block64768.hpExp816203, ht := by decide },
  { original := ⟨64900, by norm_num⟩, p := 816203, hp := Block64768.hp816203, r := 694303, t := 749460, hrt := by decide, hc1 := Block64768.hc1816203, hpExp := Block64768.hpExp816203, ht := by decide },
  { original := ⟨64901, by norm_num⟩, p := 816203, hp := Block64768.hp816203, r := 699192, t := 517374, hrt := by decide, hc1 := Block64768.hc1816203, hpExp := Block64768.hpExp816203, ht := by decide },
  { original := ⟨64902, by norm_num⟩, p := 816209, hp := Block64768.hp816209, r := 227371, t := 511135, hrt := by decide, hc1 := Block64768.hc1816209, hpExp := Block64768.hpExp816209, ht := by decide },
  { original := ⟨64903, by norm_num⟩, p := 816209, hp := Block64768.hp816209, r := 450195, t := 266964, hrt := by decide, hc1 := Block64768.hc1816209, hpExp := Block64768.hpExp816209, ht := by decide },
  { original := ⟨64904, by norm_num⟩, p := 816209, hp := Block64768.hp816209, r := 680124, t := 38110, hrt := by decide, hc1 := Block64768.hc1816209, hpExp := Block64768.hpExp816209, ht := by decide },
  { original := ⟨64905, by norm_num⟩, p := 816227, hp := Block64768.hp816227, r := 71034, t := 139108, hrt := by decide, hc1 := Block64768.hc1816227, hpExp := Block64768.hpExp816227, ht := by decide },
  { original := ⟨64906, by norm_num⟩, p := 816227, hp := Block64768.hp816227, r := 132065, t := 201251, hrt := by decide, hc1 := Block64768.hc1816227, hpExp := Block64768.hpExp816227, ht := by decide },
  { original := ⟨64907, by norm_num⟩, p := 816227, hp := Block64768.hp816227, r := 582225, t := 475868, hrt := by decide, hc1 := Block64768.hc1816227, hpExp := Block64768.hpExp816227, ht := by decide },
  { original := ⟨64908, by norm_num⟩, p := 816239, hp := Block64768.hp816239, r := 589207, t := 276697, hrt := by decide, hc1 := Block64768.hc1816239, hpExp := Block64768.hpExp816239, ht := by decide },
  { original := ⟨64909, by norm_num⟩, p := 816251, hp := Block64768.hp816251, r := 487242, t := 417673, hrt := by decide, hc1 := Block64768.hc1816251, hpExp := Block64768.hpExp816251, ht := by decide },
  { original := ⟨64910, by norm_num⟩, p := 816271, hp := Block64768.hp816271, r := 744180, t := 691870, hrt := by decide, hc1 := Block64768.hc1816271, hpExp := Block64768.hpExp816271, ht := by decide },
  { original := ⟨64911, by norm_num⟩, p := 816317, hp := Block64768.hp816317, r := 298071, t := 678371, hrt := by decide, hc1 := Block64768.hc1816317, hpExp := Block64768.hpExp816317, ht := by decide },
  { original := ⟨64912, by norm_num⟩, p := 816317, hp := Block64768.hp816317, r := 685043, t := 495938, hrt := by decide, hc1 := Block64768.hc1816317, hpExp := Block64768.hpExp816317, ht := by decide },
  { original := ⟨64913, by norm_num⟩, p := 816317, hp := Block64768.hp816317, r := 813506, t := 458325, hrt := by decide, hc1 := Block64768.hc1816317, hpExp := Block64768.hpExp816317, ht := by decide },
  { original := ⟨64914, by norm_num⟩, p := 816329, hp := Block64768.hp816329, r := 18946, t := 422830, hrt := by decide, hc1 := Block64768.hc1816329, hpExp := Block64768.hpExp816329, ht := by decide },
  { original := ⟨64915, by norm_num⟩, p := 816329, hp := Block64768.hp816329, r := 348971, t := 403812, hrt := by decide, hc1 := Block64768.hc1816329, hpExp := Block64768.hpExp816329, ht := by decide },
  { original := ⟨64916, by norm_num⟩, p := 816329, hp := Block64768.hp816329, r := 665287, t := 806016, hrt := by decide, hc1 := Block64768.hc1816329, hpExp := Block64768.hpExp816329, ht := by decide },
  { original := ⟨64917, by norm_num⟩, p := 816341, hp := Block64768.hp816341, r := 11000, t := 415061, hrt := by decide, hc1 := Block64768.hc1816341, hpExp := Block64768.hpExp816341, ht := by decide },
  { original := ⟨64918, by norm_num⟩, p := 816341, hp := Block64768.hp816341, r := 203937, t := 721152, hrt := by decide, hc1 := Block64768.hc1816341, hpExp := Block64768.hpExp816341, ht := by decide },
  { original := ⟨64919, by norm_num⟩, p := 816341, hp := Block64768.hp816341, r := 732973, t := 496469, hrt := by decide, hc1 := Block64768.hc1816341, hpExp := Block64768.hpExp816341, ht := by decide },
  { original := ⟨64920, by norm_num⟩, p := 816353, hp := Block64768.hp816353, r := 240421, t := 712019, hrt := by decide, hc1 := Block64768.hc1816353, hpExp := Block64768.hpExp816353, ht := by decide },
  { original := ⟨64921, by norm_num⟩, p := 816353, hp := Block64768.hp816353, r := 285299, t := 111548, hrt := by decide, hc1 := Block64768.hc1816353, hpExp := Block64768.hpExp816353, ht := by decide },
  { original := ⟨64922, by norm_num⟩, p := 816353, hp := Block64768.hp816353, r := 765642, t := 809139, hrt := by decide, hc1 := Block64768.hc1816353, hpExp := Block64768.hpExp816353, ht := by decide },
  { original := ⟨64923, by norm_num⟩, p := 816367, hp := Block64768.hp816367, r := 294429, t := 351073, hrt := by decide, hc1 := Block64768.hc1816367, hpExp := Block64768.hpExp816367, ht := by decide },
  { original := ⟨64924, by norm_num⟩, p := 816377, hp := Block64768.hp816377, r := 165219, t := 323993, hrt := by decide, hc1 := Block64768.hc1816377, hpExp := Block64768.hpExp816377, ht := by decide },
  { original := ⟨64925, by norm_num⟩, p := 816377, hp := Block64768.hp816377, r := 708522, t := 441911, hrt := by decide, hc1 := Block64768.hc1816377, hpExp := Block64768.hpExp816377, ht := by decide },
  { original := ⟨64926, by norm_num⟩, p := 816377, hp := Block64768.hp816377, r := 741117, t := 50473, hrt := by decide, hc1 := Block64768.hc1816377, hpExp := Block64768.hpExp816377, ht := by decide },
  { original := ⟨64927, by norm_num⟩, p := 816401, hp := Block64768.hp816401, r := 539372, t := 731710, hrt := by decide, hc1 := Block64768.hc1816401, hpExp := Block64768.hpExp816401, ht := by decide },
  { original := ⟨64928, by norm_num⟩, p := 816451, hp := Block64768.hp816451, r := 215950, t := 576627, hrt := by decide, hc1 := Block64768.hc1816451, hpExp := Block64768.hpExp816451, ht := by decide },
  { original := ⟨64929, by norm_num⟩, p := 816469, hp := Block64768.hp816469, r := 398575, t := 717058, hrt := by decide, hc1 := Block64768.hc1816469, hpExp := Block64768.hpExp816469, ht := by decide },
  { original := ⟨64930, by norm_num⟩, p := 816499, hp := Block64768.hp816499, r := 769495, t := 19840, hrt := by decide, hc1 := Block64768.hc1816499, hpExp := Block64768.hpExp816499, ht := by decide },
  { original := ⟨64931, by norm_num⟩, p := 816539, hp := Block64768.hp816539, r := 7242, t := 191294, hrt := by decide, hc1 := Block64768.hc1816539, hpExp := Block64768.hpExp816539, ht := by decide },
  { original := ⟨64932, by norm_num⟩, p := 816539, hp := Block64768.hp816539, r := 317379, t := 439715, hrt := by decide, hc1 := Block64768.hc1816539, hpExp := Block64768.hpExp816539, ht := by decide },
  { original := ⟨64933, by norm_num⟩, p := 816539, hp := Block64768.hp816539, r := 572709, t := 185530, hrt := by decide, hc1 := Block64768.hc1816539, hpExp := Block64768.hpExp816539, ht := by decide },
  { original := ⟨64934, by norm_num⟩, p := 816547, hp := Block64768.hp816547, r := 461025, t := 331564, hrt := by decide, hc1 := Block64768.hc1816547, hpExp := Block64768.hpExp816547, ht := by decide },
  { original := ⟨64935, by norm_num⟩, p := 816547, hp := Block64768.hp816547, r := 550502, t := 750734, hrt := by decide, hc1 := Block64768.hc1816547, hpExp := Block64768.hpExp816547, ht := by decide },
  { original := ⟨64936, by norm_num⟩, p := 816547, hp := Block64768.hp816547, r := 764060, t := 550796, hrt := by decide, hc1 := Block64768.hc1816547, hpExp := Block64768.hpExp816547, ht := by decide },
  { original := ⟨64937, by norm_num⟩, p := 816559, hp := Block64768.hp816559, r := 43135, t := 306175, hrt := by decide, hc1 := Block64768.hc1816559, hpExp := Block64768.hpExp816559, ht := by decide },
  { original := ⟨64938, by norm_num⟩, p := 816587, hp := Block64768.hp816587, r := 183536, t := 78779, hrt := by decide, hc1 := Block64768.hc1816587, hpExp := Block64768.hpExp816587, ht := by decide },
  { original := ⟨64939, by norm_num⟩, p := 816587, hp := Block64768.hp816587, r := 498874, t := 731838, hrt := by decide, hc1 := Block64768.hc1816587, hpExp := Block64768.hpExp816587, ht := by decide },
  { original := ⟨64940, by norm_num⟩, p := 816587, hp := Block64768.hp816587, r := 758746, t := 5970, hrt := by decide, hc1 := Block64768.hc1816587, hpExp := Block64768.hpExp816587, ht := by decide },
  { original := ⟨64941, by norm_num⟩, p := 816593, hp := Block64768.hp816593, r := 731072, t := 759769, hrt := by decide, hc1 := Block64768.hc1816593, hpExp := Block64768.hpExp816593, ht := by decide },
  { original := ⟨64942, by norm_num⟩, p := 816689, hp := Block64768.hp816689, r := 304380, t := 680273, hrt := by decide, hc1 := Block64768.hc1816689, hpExp := Block64768.hpExp816689, ht := by decide },
  { original := ⟨64943, by norm_num⟩, p := 816691, hp := Block64768.hp816691, r := 142633, t := 816535, hrt := by decide, hc1 := Block64768.hc1816691, hpExp := Block64768.hpExp816691, ht := by decide },
  { original := ⟨64944, by norm_num⟩, p := 816691, hp := Block64768.hp816691, r := 343226, t := 442872, hrt := by decide, hc1 := Block64768.hc1816691, hpExp := Block64768.hpExp816691, ht := by decide },
  { original := ⟨64945, by norm_num⟩, p := 816691, hp := Block64768.hp816691, r := 669861, t := 373975, hrt := by decide, hc1 := Block64768.hc1816691, hpExp := Block64768.hpExp816691, ht := by decide },
  { original := ⟨64946, by norm_num⟩, p := 816743, hp := Block64768.hp816743, r := 280334, t := 441451, hrt := by decide, hc1 := Block64768.hc1816743, hpExp := Block64768.hpExp816743, ht := by decide },
  { original := ⟨64947, by norm_num⟩, p := 816743, hp := Block64768.hp816743, r := 313112, t := 443975, hrt := by decide, hc1 := Block64768.hc1816743, hpExp := Block64768.hpExp816743, ht := by decide },
  { original := ⟨64948, by norm_num⟩, p := 816743, hp := Block64768.hp816743, r := 414627, t := 748060, hrt := by decide, hc1 := Block64768.hc1816743, hpExp := Block64768.hpExp816743, ht := by decide },
  { original := ⟨64949, by norm_num⟩, p := 816763, hp := Block64768.hp816763, r := 682442, t := 3788, hrt := by decide, hc1 := Block64768.hc1816763, hpExp := Block64768.hpExp816763, ht := by decide },
  { original := ⟨64950, by norm_num⟩, p := 816769, hp := Block64768.hp816769, r := 70808, t := 697337, hrt := by decide, hc1 := Block64768.hc1816769, hpExp := Block64768.hpExp816769, ht := by decide },
  { original := ⟨64951, by norm_num⟩, p := 816769, hp := Block64768.hp816769, r := 153578, t := 67366, hrt := by decide, hc1 := Block64768.hc1816769, hpExp := Block64768.hpExp816769, ht := by decide },
  { original := ⟨64952, by norm_num⟩, p := 816769, hp := Block64768.hp816769, r := 196671, t := 52066, hrt := by decide, hc1 := Block64768.hc1816769, hpExp := Block64768.hpExp816769, ht := by decide },
  { original := ⟨64953, by norm_num⟩, p := 816779, hp := Block64768.hp816779, r := 151092, t := 653850, hrt := by decide, hc1 := Block64768.hc1816779, hpExp := Block64768.hpExp816779, ht := by decide },
  { original := ⟨64954, by norm_num⟩, p := 816821, hp := Block64768.hp816821, r := 520555, t := 660991, hrt := by decide, hc1 := Block64768.hc1816821, hpExp := Block64768.hpExp816821, ht := by decide },
  { original := ⟨64955, by norm_num⟩, p := 816839, hp := Block64768.hp816839, r := 180362, t := 260884, hrt := by decide, hc1 := Block64768.hc1816839, hpExp := Block64768.hpExp816839, ht := by decide },
  { original := ⟨64956, by norm_num⟩, p := 816841, hp := Block64768.hp816841, r := 386474, t := 809031, hrt := by decide, hc1 := Block64768.hc1816841, hpExp := Block64768.hpExp816841, ht := by decide },
  { original := ⟨64957, by norm_num⟩, p := 816847, hp := Block64768.hp816847, r := 586341, t := 736138, hrt := by decide, hc1 := Block64768.hc1816847, hpExp := Block64768.hpExp816847, ht := by decide },
  { original := ⟨64958, by norm_num⟩, p := 816869, hp := Block64768.hp816869, r := 147190, t := 433471, hrt := by decide, hc1 := Block64768.hc1816869, hpExp := Block64768.hpExp816869, ht := by decide },
  { original := ⟨64959, by norm_num⟩, p := 816887, hp := Block64768.hp816887, r := 37774, t := 580119, hrt := by decide, hc1 := Block64768.hc1816887, hpExp := Block64768.hpExp816887, ht := by decide },
  { original := ⟨64960, by norm_num⟩, p := 816899, hp := Block64768.hp816899, r := 345983, t := 364936, hrt := by decide, hc1 := Block64768.hc1816899, hpExp := Block64768.hpExp816899, ht := by decide },
  { original := ⟨64961, by norm_num⟩, p := 816911, hp := Block64768.hp816911, r := 330950, t := 786917, hrt := by decide, hc1 := Block64768.hc1816911, hpExp := Block64768.hpExp816911, ht := by decide },
  { original := ⟨64962, by norm_num⟩, p := 816917, hp := Block64768.hp816917, r := 427392, t := 435641, hrt := by decide, hc1 := Block64768.hc1816917, hpExp := Block64768.hpExp816917, ht := by decide },
  { original := ⟨64963, by norm_num⟩, p := 816919, hp := Block64768.hp816919, r := 753398, t := 357892, hrt := by decide, hc1 := Block64768.hc1816919, hpExp := Block64768.hpExp816919, ht := by decide },
  { original := ⟨64964, by norm_num⟩, p := 816929, hp := Block64768.hp816929, r := 703501, t := 370573, hrt := by decide, hc1 := Block64768.hc1816929, hpExp := Block64768.hpExp816929, ht := by decide },
  { original := ⟨64965, by norm_num⟩, p := 816947, hp := Block64768.hp816947, r := 476658, t := 425077, hrt := by decide, hc1 := Block64768.hc1816947, hpExp := Block64768.hpExp816947, ht := by decide },
  { original := ⟨64966, by norm_num⟩, p := 816961, hp := Block64768.hp816961, r := 253659, t := 622855, hrt := by decide, hc1 := Block64768.hc1816961, hpExp := Block64768.hpExp816961, ht := by decide },
  { original := ⟨64967, by norm_num⟩, p := 817013, hp := Block64768.hp817013, r := 16283, t := 416244, hrt := by decide, hc1 := Block64768.hc1817013, hpExp := Block64768.hpExp817013, ht := by decide },
  { original := ⟨64968, by norm_num⟩, p := 817013, hp := Block64768.hp817013, r := 18102, t := 272519, hrt := by decide, hc1 := Block64768.hc1817013, hpExp := Block64768.hpExp817013, ht := by decide },
  { original := ⟨64969, by norm_num⟩, p := 817013, hp := Block64768.hp817013, r := 397968, t := 128250, hrt := by decide, hc1 := Block64768.hc1817013, hpExp := Block64768.hpExp817013, ht := by decide },
  { original := ⟨64970, by norm_num⟩, p := 817039, hp := Block64768.hp817039, r := 442844, t := 637397, hrt := by decide, hc1 := Block64768.hc1817039, hpExp := Block64768.hpExp817039, ht := by decide },
  { original := ⟨64971, by norm_num⟩, p := 817049, hp := Block64768.hp817049, r := 295765, t := 356783, hrt := by decide, hc1 := Block64768.hc1817049, hpExp := Block64768.hpExp817049, ht := by decide },
  { original := ⟨64972, by norm_num⟩, p := 817051, hp := Block64768.hp817051, r := 121583, t := 243796, hrt := by decide, hc1 := Block64768.hc1817051, hpExp := Block64768.hpExp817051, ht := by decide },
  { original := ⟨64973, by norm_num⟩, p := 817051, hp := Block64768.hp817051, r := 401373, t := 292781, hrt := by decide, hc1 := Block64768.hc1817051, hpExp := Block64768.hpExp817051, ht := by decide },
  { original := ⟨64974, by norm_num⟩, p := 817051, hp := Block64768.hp817051, r := 414143, t := 280474, hrt := by decide, hc1 := Block64768.hc1817051, hpExp := Block64768.hpExp817051, ht := by decide },
  { original := ⟨64975, by norm_num⟩, p := 817073, hp := Block64768.hp817073, r := 305884, t := 285815, hrt := by decide, hc1 := Block64768.hc1817073, hpExp := Block64768.hpExp817073, ht := by decide },
  { original := ⟨64976, by norm_num⟩, p := 817087, hp := Block64768.hp817087, r := 705198, t := 803988, hrt := by decide, hc1 := Block64768.hc1817087, hpExp := Block64768.hpExp817087, ht := by decide },
  { original := ⟨64977, by norm_num⟩, p := 817093, hp := Block64768.hp817093, r := 466285, t := 25442, hrt := by decide, hc1 := Block64768.hc1817093, hpExp := Block64768.hpExp817093, ht := by decide },
  { original := ⟨64978, by norm_num⟩, p := 817111, hp := Block64768.hp817111, r := 548449, t := 805974, hrt := by decide, hc1 := Block64768.hc1817111, hpExp := Block64768.hpExp817111, ht := by decide },
  { original := ⟨64979, by norm_num⟩, p := 817123, hp := Block64768.hp817123, r := 131822, t := 87974, hrt := by decide, hc1 := Block64768.hc1817123, hpExp := Block64768.hpExp817123, ht := by decide },
  { original := ⟨64980, by norm_num⟩, p := 817127, hp := Block64768.hp817127, r := 82028, t := 42801, hrt := by decide, hc1 := Block64768.hc1817127, hpExp := Block64768.hpExp817127, ht := by decide },
  { original := ⟨64981, by norm_num⟩, p := 817127, hp := Block64768.hp817127, r := 282207, t := 60233, hrt := by decide, hc1 := Block64768.hc1817127, hpExp := Block64768.hpExp817127, ht := by decide },
  { original := ⟨64982, by norm_num⟩, p := 817127, hp := Block64768.hp817127, r := 294676, t := 714093, hrt := by decide, hc1 := Block64768.hc1817127, hpExp := Block64768.hpExp817127, ht := by decide },
  { original := ⟨64983, by norm_num⟩, p := 817147, hp := Block64768.hp817147, r := 9082, t := 103515, hrt := by decide, hc1 := Block64768.hc1817147, hpExp := Block64768.hpExp817147, ht := by decide },
  { original := ⟨64984, by norm_num⟩, p := 817151, hp := Block64768.hp817151, r := 266429, t := 280977, hrt := by decide, hc1 := Block64768.hc1817151, hpExp := Block64768.hpExp817151, ht := by decide },
  { original := ⟨64985, by norm_num⟩, p := 817151, hp := Block64768.hp817151, r := 538047, t := 299024, hrt := by decide, hc1 := Block64768.hc1817151, hpExp := Block64768.hpExp817151, ht := by decide },
  { original := ⟨64986, by norm_num⟩, p := 817151, hp := Block64768.hp817151, r := 568081, t := 237150, hrt := by decide, hc1 := Block64768.hc1817151, hpExp := Block64768.hpExp817151, ht := by decide },
  { original := ⟨64987, by norm_num⟩, p := 817153, hp := Block64768.hp817153, r := 629952, t := 398271, hrt := by decide, hc1 := Block64768.hc1817153, hpExp := Block64768.hpExp817153, ht := by decide },
  { original := ⟨64988, by norm_num⟩, p := 817163, hp := Block64768.hp817163, r := 625336, t := 567638, hrt := by decide, hc1 := Block64768.hc1817163, hpExp := Block64768.hpExp817163, ht := by decide },
  { original := ⟨64989, by norm_num⟩, p := 817169, hp := Block64768.hp817169, r := 56021, t := 342454, hrt := by decide, hc1 := Block64768.hc1817169, hpExp := Block64768.hpExp817169, ht := by decide },
  { original := ⟨64990, by norm_num⟩, p := 817183, hp := Block64768.hp817183, r := 511185, t := 714977, hrt := by decide, hc1 := Block64768.hc1817183, hpExp := Block64768.hpExp817183, ht := by decide },
  { original := ⟨64991, by norm_num⟩, p := 817273, hp := Block64768.hp817273, r := 479677, t := 84886, hrt := by decide, hc1 := Block64768.hc1817273, hpExp := Block64768.hpExp817273, ht := by decide },
  { original := ⟨64992, by norm_num⟩, p := 817277, hp := Block64768.hp817277, r := 239152, t := 341780, hrt := by decide, hc1 := Block64768.hc1817277, hpExp := Block64768.hpExp817277, ht := by decide },
  { original := ⟨64993, by norm_num⟩, p := 817277, hp := Block64768.hp817277, r := 767179, t := 147677, hrt := by decide, hc1 := Block64768.hc1817277, hpExp := Block64768.hpExp817277, ht := by decide },
  { original := ⟨64994, by norm_num⟩, p := 817277, hp := Block64768.hp817277, r := 805293, t := 327820, hrt := by decide, hc1 := Block64768.hc1817277, hpExp := Block64768.hpExp817277, ht := by decide },
  { original := ⟨64995, by norm_num⟩, p := 817303, hp := Block64768.hp817303, r := 339490, t := 505294, hrt := by decide, hc1 := Block64768.hc1817303, hpExp := Block64768.hpExp817303, ht := by decide },
  { original := ⟨64996, by norm_num⟩, p := 817319, hp := Block64768.hp817319, r := 702725, t := 137045, hrt := by decide, hc1 := Block64768.hc1817319, hpExp := Block64768.hpExp817319, ht := by decide },
  { original := ⟨64997, by norm_num⟩, p := 817321, hp := Block64768.hp817321, r := 412254, t := 695022, hrt := by decide, hc1 := Block64768.hc1817321, hpExp := Block64768.hpExp817321, ht := by decide },
  { original := ⟨64998, by norm_num⟩, p := 817331, hp := Block64768.hp817331, r := 443622, t := 692886, hrt := by decide, hc1 := Block64768.hc1817331, hpExp := Block64768.hpExp817331, ht := by decide },
  { original := ⟨64999, by norm_num⟩, p := 817337, hp := Block64768.hp817337, r := 685789, t := 515320, hrt := by decide, hc1 := Block64768.hc1817337, hpExp := Block64768.hpExp817337, ht := by decide },
  { original := ⟨65000, by norm_num⟩, p := 817403, hp := Block64768.hp817403, r := 728501, t := 48486, hrt := by decide, hc1 := Block64768.hc1817403, hpExp := Block64768.hpExp817403, ht := by decide },
  { original := ⟨65001, by norm_num⟩, p := 817409, hp := Block64768.hp817409, r := 196491, t := 108083, hrt := by decide, hc1 := Block64768.hc1817409, hpExp := Block64768.hpExp817409, ht := by decide },
  { original := ⟨65002, by norm_num⟩, p := 817409, hp := Block64768.hp817409, r := 468254, t := 210829, hrt := by decide, hc1 := Block64768.hc1817409, hpExp := Block64768.hpExp817409, ht := by decide },
  { original := ⟨65003, by norm_num⟩, p := 817409, hp := Block64768.hp817409, r := 728790, t := 498497, hrt := by decide, hc1 := Block64768.hc1817409, hpExp := Block64768.hpExp817409, ht := by decide },
  { original := ⟨65004, by norm_num⟩, p := 817457, hp := Block64768.hp817457, r := 551799, t := 714032, hrt := by decide, hc1 := Block64768.hc1817457, hpExp := Block64768.hpExp817457, ht := by decide },
  { original := ⟨65005, by norm_num⟩, p := 817463, hp := Block64768.hp817463, r := 17036, t := 217799, hrt := by decide, hc1 := Block64768.hc1817463, hpExp := Block64768.hpExp817463, ht := by decide },
  { original := ⟨65006, by norm_num⟩, p := 817483, hp := Block64768.hp817483, r := 173165, t := 764739, hrt := by decide, hc1 := Block64768.hc1817483, hpExp := Block64768.hpExp817483, ht := by decide },
  { original := ⟨65007, by norm_num⟩, p := 817529, hp := Block64768.hp817529, r := 441894, t := 3483, hrt := by decide, hc1 := Block64768.hc1817529, hpExp := Block64768.hpExp817529, ht := by decide },
  { original := ⟨65008, by norm_num⟩, p := 817561, hp := Block64768.hp817561, r := 504307, t := 458686, hrt := by decide, hc1 := Block64768.hc1817561, hpExp := Block64768.hpExp817561, ht := by decide },
  { original := ⟨65009, by norm_num⟩, p := 817567, hp := Block64768.hp817567, r := 114773, t := 116067, hrt := by decide, hc1 := Block64768.hc1817567, hpExp := Block64768.hpExp817567, ht := by decide },
  { original := ⟨65010, by norm_num⟩, p := 817567, hp := Block64768.hp817567, r := 155098, t := 613134, hrt := by decide, hc1 := Block64768.hc1817567, hpExp := Block64768.hpExp817567, ht := by decide },
  { original := ⟨65011, by norm_num⟩, p := 817567, hp := Block64768.hp817567, r := 708858, t := 88366, hrt := by decide, hc1 := Block64768.hc1817567, hpExp := Block64768.hpExp817567, ht := by decide },
  { original := ⟨65012, by norm_num⟩, p := 817603, hp := Block64768.hp817603, r := 542418, t := 79304, hrt := by decide, hc1 := Block64768.hc1817603, hpExp := Block64768.hpExp817603, ht := by decide },
  { original := ⟨65013, by norm_num⟩, p := 817637, hp := Block64768.hp817637, r := 46642, t := 742630, hrt := by decide, hc1 := Block64768.hc1817637, hpExp := Block64768.hpExp817637, ht := by decide },
  { original := ⟨65014, by norm_num⟩, p := 817651, hp := Block64768.hp817651, r := 702060, t := 37075, hrt := by decide, hc1 := Block64768.hc1817651, hpExp := Block64768.hpExp817651, ht := by decide },
  { original := ⟨65015, by norm_num⟩, p := 817669, hp := Block64768.hp817669, r := 213156, t := 300553, hrt := by decide, hc1 := Block64768.hc1817669, hpExp := Block64768.hpExp817669, ht := by decide },
  { original := ⟨65016, by norm_num⟩, p := 817679, hp := Block64768.hp817679, r := 181767, t := 713520, hrt := by decide, hc1 := Block64768.hc1817679, hpExp := Block64768.hpExp817679, ht := by decide },
  { original := ⟨65017, by norm_num⟩, p := 817697, hp := Block64768.hp817697, r := 473870, t := 726565, hrt := by decide, hc1 := Block64768.hc1817697, hpExp := Block64768.hpExp817697, ht := by decide },
  { original := ⟨65018, by norm_num⟩, p := 817709, hp := Block64768.hp817709, r := 135752, t := 667890, hrt := by decide, hc1 := Block64768.hc1817709, hpExp := Block64768.hpExp817709, ht := by decide },
  { original := ⟨65019, by norm_num⟩, p := 817709, hp := Block64768.hp817709, r := 747860, t := 486922, hrt := by decide, hc1 := Block64768.hc1817709, hpExp := Block64768.hpExp817709, ht := by decide },
  { original := ⟨65020, by norm_num⟩, p := 817709, hp := Block64768.hp817709, r := 748908, t := 480606, hrt := by decide, hc1 := Block64768.hc1817709, hpExp := Block64768.hpExp817709, ht := by decide },
  { original := ⟨65021, by norm_num⟩, p := 817711, hp := Block64768.hp817711, r := 568875, t := 88220, hrt := by decide, hc1 := Block64768.hc1817711, hpExp := Block64768.hpExp817711, ht := by decide },
  { original := ⟨65022, by norm_num⟩, p := 817721, hp := Block64768.hp817721, r := 126441, t := 332910, hrt := by decide, hc1 := Block64768.hc1817721, hpExp := Block64768.hpExp817721, ht := by decide },
  { original := ⟨65023, by norm_num⟩, p := 817721, hp := Block64768.hp817721, r := 466851, t := 113762, hrt := by decide, hc1 := Block64768.hc1817721, hpExp := Block64768.hpExp817721, ht := by decide },
  { original := ⟨65024, by norm_num⟩, p := 817721, hp := Block64768.hp817721, r := 722717, t := 371049, hrt := by decide, hc1 := Block64768.hc1817721, hpExp := Block64768.hpExp817721, ht := by decide },
  { original := ⟨65025, by norm_num⟩, p := 817723, hp := Block64768.hp817723, r := 48655, t := 440050, hrt := by decide, hc1 := Block64768.hc1817723, hpExp := Block64768.hpExp817723, ht := by decide },
  { original := ⟨65026, by norm_num⟩, p := 817723, hp := Block64768.hp817723, r := 374415, t := 118111, hrt := by decide, hc1 := Block64768.hc1817723, hpExp := Block64768.hpExp817723, ht := by decide },
  { original := ⟨65027, by norm_num⟩, p := 817723, hp := Block64768.hp817723, r := 604174, t := 259562, hrt := by decide, hc1 := Block64768.hc1817723, hpExp := Block64768.hpExp817723, ht := by decide },
  { original := ⟨65028, by norm_num⟩, p := 817727, hp := Block64768.hp817727, r := 84520, t := 119514, hrt := by decide, hc1 := Block64768.hc1817727, hpExp := Block64768.hpExp817727, ht := by decide },
  { original := ⟨65029, by norm_num⟩, p := 817727, hp := Block64768.hp817727, r := 153312, t := 112703, hrt := by decide, hc1 := Block64768.hc1817727, hpExp := Block64768.hpExp817727, ht := by decide },
  { original := ⟨65030, by norm_num⟩, p := 817727, hp := Block64768.hp817727, r := 768822, t := 585510, hrt := by decide, hc1 := Block64768.hc1817727, hpExp := Block64768.hpExp817727, ht := by decide },
  { original := ⟨65031, by norm_num⟩, p := 817757, hp := Block64768.hp817757, r := 45621, t := 306981, hrt := by decide, hc1 := Block64768.hc1817757, hpExp := Block64768.hpExp817757, ht := by decide },
  { original := ⟨65032, by norm_num⟩, p := 817783, hp := Block64768.hp817783, r := 231134, t := 120933, hrt := by decide, hc1 := Block64768.hc1817783, hpExp := Block64768.hpExp817783, ht := by decide },
  { original := ⟨65033, by norm_num⟩, p := 817787, hp := Block64768.hp817787, r := 230312, t := 788553, hrt := by decide, hc1 := Block64768.hc1817787, hpExp := Block64768.hpExp817787, ht := by decide },
  { original := ⟨65034, by norm_num⟩, p := 817787, hp := Block64768.hp817787, r := 649142, t := 412441, hrt := by decide, hc1 := Block64768.hc1817787, hpExp := Block64768.hpExp817787, ht := by decide },
  { original := ⟨65035, by norm_num⟩, p := 817787, hp := Block64768.hp817787, r := 670858, t := 434580, hrt := by decide, hc1 := Block64768.hc1817787, hpExp := Block64768.hpExp817787, ht := by decide },
  { original := ⟨65036, by norm_num⟩, p := 817793, hp := Block64768.hp817793, r := 250690, t := 673790, hrt := by decide, hc1 := Block64768.hc1817793, hpExp := Block64768.hpExp817793, ht := by decide },
  { original := ⟨65037, by norm_num⟩, p := 817837, hp := Block64768.hp817837, r := 469280, t := 267270, hrt := by decide, hc1 := Block64768.hc1817837, hpExp := Block64768.hpExp817837, ht := by decide },
  { original := ⟨65038, by norm_num⟩, p := 817877, hp := Block64768.hp817877, r := 538318, t := 667862, hrt := by decide, hc1 := Block64768.hc1817877, hpExp := Block64768.hpExp817877, ht := by decide },
  { original := ⟨65039, by norm_num⟩, p := 817889, hp := Block64768.hp817889, r := 251651, t := 215906, hrt := by decide, hc1 := Block64768.hc1817889, hpExp := Block64768.hpExp817889, ht := by decide },
  { original := ⟨65040, by norm_num⟩, p := 817907, hp := Block64768.hp817907, r := 421902, t := 58036, hrt := by decide, hc1 := Block64768.hc1817907, hpExp := Block64768.hpExp817907, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime64768 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert64768 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert64768_original : CertSeq 64768 cert64768 := by intro i; fin_cases i <;> rfl

theorem cert64768_rawRoot (i : Fin 256) : rawEval (cert64768 i).p (cert64768 i).r = 0 := by
  exact cert_rawRoot (cert64768 i)

@[simp] theorem prime64768_absNorm (i : Fin 256) :
    (prime64768 i).asIdeal.absNorm = (cert64768 i).p := by
  simp [prime64768]

@[simp] theorem prime64768_inertiaDeg (i : Fin 256) :
    (prime64768 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime64768]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert64768_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert64768_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64768_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64768_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
