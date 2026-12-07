import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block81152
theorem hp1037627 : Nat.Prime 1037627 := by norm_num
theorem hc11037627 : (K28Cubic.c1 : ZMod 1037627) ≠ 0 := by decide
theorem hpExp1037627 : ¬ 1037627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037653 : Nat.Prime 1037653 := by norm_num
theorem hc11037653 : (K28Cubic.c1 : ZMod 1037653) ≠ 0 := by decide
theorem hpExp1037653 : ¬ 1037653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037657 : Nat.Prime 1037657 := by norm_num
theorem hc11037657 : (K28Cubic.c1 : ZMod 1037657) ≠ 0 := by decide
theorem hpExp1037657 : ¬ 1037657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037681 : Nat.Prime 1037681 := by norm_num
theorem hc11037681 : (K28Cubic.c1 : ZMod 1037681) ≠ 0 := by decide
theorem hpExp1037681 : ¬ 1037681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037747 : Nat.Prime 1037747 := by norm_num
theorem hc11037747 : (K28Cubic.c1 : ZMod 1037747) ≠ 0 := by decide
theorem hpExp1037747 : ¬ 1037747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037759 : Nat.Prime 1037759 := by norm_num
theorem hc11037759 : (K28Cubic.c1 : ZMod 1037759) ≠ 0 := by decide
theorem hpExp1037759 : ¬ 1037759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037791 : Nat.Prime 1037791 := by norm_num
theorem hc11037791 : (K28Cubic.c1 : ZMod 1037791) ≠ 0 := by decide
theorem hpExp1037791 : ¬ 1037791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037831 : Nat.Prime 1037831 := by norm_num
theorem hc11037831 : (K28Cubic.c1 : ZMod 1037831) ≠ 0 := by decide
theorem hpExp1037831 : ¬ 1037831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037857 : Nat.Prime 1037857 := by norm_num
theorem hc11037857 : (K28Cubic.c1 : ZMod 1037857) ≠ 0 := by decide
theorem hpExp1037857 : ¬ 1037857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037873 : Nat.Prime 1037873 := by norm_num
theorem hc11037873 : (K28Cubic.c1 : ZMod 1037873) ≠ 0 := by decide
theorem hpExp1037873 : ¬ 1037873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037879 : Nat.Prime 1037879 := by norm_num
theorem hc11037879 : (K28Cubic.c1 : ZMod 1037879) ≠ 0 := by decide
theorem hpExp1037879 : ¬ 1037879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037903 : Nat.Prime 1037903 := by norm_num
theorem hc11037903 : (K28Cubic.c1 : ZMod 1037903) ≠ 0 := by decide
theorem hpExp1037903 : ¬ 1037903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037917 : Nat.Prime 1037917 := by norm_num
theorem hc11037917 : (K28Cubic.c1 : ZMod 1037917) ≠ 0 := by decide
theorem hpExp1037917 : ¬ 1037917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037929 : Nat.Prime 1037929 := by norm_num
theorem hc11037929 : (K28Cubic.c1 : ZMod 1037929) ≠ 0 := by decide
theorem hpExp1037929 : ¬ 1037929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037941 : Nat.Prime 1037941 := by norm_num
theorem hc11037941 : (K28Cubic.c1 : ZMod 1037941) ≠ 0 := by decide
theorem hpExp1037941 : ¬ 1037941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037957 : Nat.Prime 1037957 := by norm_num
theorem hc11037957 : (K28Cubic.c1 : ZMod 1037957) ≠ 0 := by decide
theorem hpExp1037957 : ¬ 1037957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037963 : Nat.Prime 1037963 := by norm_num
theorem hc11037963 : (K28Cubic.c1 : ZMod 1037963) ≠ 0 := by decide
theorem hpExp1037963 : ¬ 1037963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037983 : Nat.Prime 1037983 := by norm_num
theorem hc11037983 : (K28Cubic.c1 : ZMod 1037983) ≠ 0 := by decide
theorem hpExp1037983 : ¬ 1037983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038029 : Nat.Prime 1038029 := by norm_num
theorem hc11038029 : (K28Cubic.c1 : ZMod 1038029) ≠ 0 := by decide
theorem hpExp1038029 : ¬ 1038029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038047 : Nat.Prime 1038047 := by norm_num
theorem hc11038047 : (K28Cubic.c1 : ZMod 1038047) ≠ 0 := by decide
theorem hpExp1038047 : ¬ 1038047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038119 : Nat.Prime 1038119 := by norm_num
theorem hc11038119 : (K28Cubic.c1 : ZMod 1038119) ≠ 0 := by decide
theorem hpExp1038119 : ¬ 1038119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038127 : Nat.Prime 1038127 := by norm_num
theorem hc11038127 : (K28Cubic.c1 : ZMod 1038127) ≠ 0 := by decide
theorem hpExp1038127 : ¬ 1038127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038143 : Nat.Prime 1038143 := by norm_num
theorem hc11038143 : (K28Cubic.c1 : ZMod 1038143) ≠ 0 := by decide
theorem hpExp1038143 : ¬ 1038143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038157 : Nat.Prime 1038157 := by norm_num
theorem hc11038157 : (K28Cubic.c1 : ZMod 1038157) ≠ 0 := by decide
theorem hpExp1038157 : ¬ 1038157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038187 : Nat.Prime 1038187 := by norm_num
theorem hc11038187 : (K28Cubic.c1 : ZMod 1038187) ≠ 0 := by decide
theorem hpExp1038187 : ¬ 1038187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038199 : Nat.Prime 1038199 := by norm_num
theorem hc11038199 : (K28Cubic.c1 : ZMod 1038199) ≠ 0 := by decide
theorem hpExp1038199 : ¬ 1038199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038211 : Nat.Prime 1038211 := by norm_num
theorem hc11038211 : (K28Cubic.c1 : ZMod 1038211) ≠ 0 := by decide
theorem hpExp1038211 : ¬ 1038211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038227 : Nat.Prime 1038227 := by norm_num
theorem hc11038227 : (K28Cubic.c1 : ZMod 1038227) ≠ 0 := by decide
theorem hpExp1038227 : ¬ 1038227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038253 : Nat.Prime 1038253 := by norm_num
theorem hc11038253 : (K28Cubic.c1 : ZMod 1038253) ≠ 0 := by decide
theorem hpExp1038253 : ¬ 1038253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038307 : Nat.Prime 1038307 := by norm_num
theorem hc11038307 : (K28Cubic.c1 : ZMod 1038307) ≠ 0 := by decide
theorem hpExp1038307 : ¬ 1038307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038319 : Nat.Prime 1038319 := by norm_num
theorem hc11038319 : (K28Cubic.c1 : ZMod 1038319) ≠ 0 := by decide
theorem hpExp1038319 : ¬ 1038319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038337 : Nat.Prime 1038337 := by norm_num
theorem hc11038337 : (K28Cubic.c1 : ZMod 1038337) ≠ 0 := by decide
theorem hpExp1038337 : ¬ 1038337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038383 : Nat.Prime 1038383 := by norm_num
theorem hc11038383 : (K28Cubic.c1 : ZMod 1038383) ≠ 0 := by decide
theorem hpExp1038383 : ¬ 1038383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038409 : Nat.Prime 1038409 := by norm_num
theorem hc11038409 : (K28Cubic.c1 : ZMod 1038409) ≠ 0 := by decide
theorem hpExp1038409 : ¬ 1038409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038421 : Nat.Prime 1038421 := by norm_num
theorem hc11038421 : (K28Cubic.c1 : ZMod 1038421) ≠ 0 := by decide
theorem hpExp1038421 : ¬ 1038421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038449 : Nat.Prime 1038449 := by norm_num
theorem hc11038449 : (K28Cubic.c1 : ZMod 1038449) ≠ 0 := by decide
theorem hpExp1038449 : ¬ 1038449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038463 : Nat.Prime 1038463 := by norm_num
theorem hc11038463 : (K28Cubic.c1 : ZMod 1038463) ≠ 0 := by decide
theorem hpExp1038463 : ¬ 1038463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038487 : Nat.Prime 1038487 := by norm_num
theorem hc11038487 : (K28Cubic.c1 : ZMod 1038487) ≠ 0 := by decide
theorem hpExp1038487 : ¬ 1038487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038497 : Nat.Prime 1038497 := by norm_num
theorem hc11038497 : (K28Cubic.c1 : ZMod 1038497) ≠ 0 := by decide
theorem hpExp1038497 : ¬ 1038497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038529 : Nat.Prime 1038529 := by norm_num
theorem hc11038529 : (K28Cubic.c1 : ZMod 1038529) ≠ 0 := by decide
theorem hpExp1038529 : ¬ 1038529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038539 : Nat.Prime 1038539 := by norm_num
theorem hc11038539 : (K28Cubic.c1 : ZMod 1038539) ≠ 0 := by decide
theorem hpExp1038539 : ¬ 1038539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038563 : Nat.Prime 1038563 := by norm_num
theorem hc11038563 : (K28Cubic.c1 : ZMod 1038563) ≠ 0 := by decide
theorem hpExp1038563 : ¬ 1038563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038617 : Nat.Prime 1038617 := by norm_num
theorem hc11038617 : (K28Cubic.c1 : ZMod 1038617) ≠ 0 := by decide
theorem hpExp1038617 : ¬ 1038617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038619 : Nat.Prime 1038619 := by norm_num
theorem hc11038619 : (K28Cubic.c1 : ZMod 1038619) ≠ 0 := by decide
theorem hpExp1038619 : ¬ 1038619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038623 : Nat.Prime 1038623 := by norm_num
theorem hc11038623 : (K28Cubic.c1 : ZMod 1038623) ≠ 0 := by decide
theorem hpExp1038623 : ¬ 1038623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038629 : Nat.Prime 1038629 := by norm_num
theorem hc11038629 : (K28Cubic.c1 : ZMod 1038629) ≠ 0 := by decide
theorem hpExp1038629 : ¬ 1038629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038637 : Nat.Prime 1038637 := by norm_num
theorem hc11038637 : (K28Cubic.c1 : ZMod 1038637) ≠ 0 := by decide
theorem hpExp1038637 : ¬ 1038637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038643 : Nat.Prime 1038643 := by norm_num
theorem hc11038643 : (K28Cubic.c1 : ZMod 1038643) ≠ 0 := by decide
theorem hpExp1038643 : ¬ 1038643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038671 : Nat.Prime 1038671 := by norm_num
theorem hc11038671 : (K28Cubic.c1 : ZMod 1038671) ≠ 0 := by decide
theorem hpExp1038671 : ¬ 1038671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038721 : Nat.Prime 1038721 := by norm_num
theorem hc11038721 : (K28Cubic.c1 : ZMod 1038721) ≠ 0 := by decide
theorem hpExp1038721 : ¬ 1038721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038727 : Nat.Prime 1038727 := by norm_num
theorem hc11038727 : (K28Cubic.c1 : ZMod 1038727) ≠ 0 := by decide
theorem hpExp1038727 : ¬ 1038727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038731 : Nat.Prime 1038731 := by norm_num
theorem hc11038731 : (K28Cubic.c1 : ZMod 1038731) ≠ 0 := by decide
theorem hpExp1038731 : ¬ 1038731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038757 : Nat.Prime 1038757 := by norm_num
theorem hc11038757 : (K28Cubic.c1 : ZMod 1038757) ≠ 0 := by decide
theorem hpExp1038757 : ¬ 1038757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038797 : Nat.Prime 1038797 := by norm_num
theorem hc11038797 : (K28Cubic.c1 : ZMod 1038797) ≠ 0 := by decide
theorem hpExp1038797 : ¬ 1038797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038811 : Nat.Prime 1038811 := by norm_num
theorem hc11038811 : (K28Cubic.c1 : ZMod 1038811) ≠ 0 := by decide
theorem hpExp1038811 : ¬ 1038811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038823 : Nat.Prime 1038823 := by norm_num
theorem hc11038823 : (K28Cubic.c1 : ZMod 1038823) ≠ 0 := by decide
theorem hpExp1038823 : ¬ 1038823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038827 : Nat.Prime 1038827 := by norm_num
theorem hc11038827 : (K28Cubic.c1 : ZMod 1038827) ≠ 0 := by decide
theorem hpExp1038827 : ¬ 1038827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038833 : Nat.Prime 1038833 := by norm_num
theorem hc11038833 : (K28Cubic.c1 : ZMod 1038833) ≠ 0 := by decide
theorem hpExp1038833 : ¬ 1038833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038937 : Nat.Prime 1038937 := by norm_num
theorem hc11038937 : (K28Cubic.c1 : ZMod 1038937) ≠ 0 := by decide
theorem hpExp1038937 : ¬ 1038937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038941 : Nat.Prime 1038941 := by norm_num
theorem hc11038941 : (K28Cubic.c1 : ZMod 1038941) ≠ 0 := by decide
theorem hpExp1038941 : ¬ 1038941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1038953 : Nat.Prime 1038953 := by norm_num
theorem hc11038953 : (K28Cubic.c1 : ZMod 1038953) ≠ 0 := by decide
theorem hpExp1038953 : ¬ 1038953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1038953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039001 : Nat.Prime 1039001 := by norm_num
theorem hc11039001 : (K28Cubic.c1 : ZMod 1039001) ≠ 0 := by decide
theorem hpExp1039001 : ¬ 1039001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039007 : Nat.Prime 1039007 := by norm_num
theorem hc11039007 : (K28Cubic.c1 : ZMod 1039007) ≠ 0 := by decide
theorem hpExp1039007 : ¬ 1039007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039021 : Nat.Prime 1039021 := by norm_num
theorem hc11039021 : (K28Cubic.c1 : ZMod 1039021) ≠ 0 := by decide
theorem hpExp1039021 : ¬ 1039021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039033 : Nat.Prime 1039033 := by norm_num
theorem hc11039033 : (K28Cubic.c1 : ZMod 1039033) ≠ 0 := by decide
theorem hpExp1039033 : ¬ 1039033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039037 : Nat.Prime 1039037 := by norm_num
theorem hc11039037 : (K28Cubic.c1 : ZMod 1039037) ≠ 0 := by decide
theorem hpExp1039037 : ¬ 1039037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039039 : Nat.Prime 1039039 := by norm_num
theorem hc11039039 : (K28Cubic.c1 : ZMod 1039039) ≠ 0 := by decide
theorem hpExp1039039 : ¬ 1039039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039067 : Nat.Prime 1039067 := by norm_num
theorem hc11039067 : (K28Cubic.c1 : ZMod 1039067) ≠ 0 := by decide
theorem hpExp1039067 : ¬ 1039067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039081 : Nat.Prime 1039081 := by norm_num
theorem hc11039081 : (K28Cubic.c1 : ZMod 1039081) ≠ 0 := by decide
theorem hpExp1039081 : ¬ 1039081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039109 : Nat.Prime 1039109 := by norm_num
theorem hc11039109 : (K28Cubic.c1 : ZMod 1039109) ≠ 0 := by decide
theorem hpExp1039109 : ¬ 1039109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039139 : Nat.Prime 1039139 := by norm_num
theorem hc11039139 : (K28Cubic.c1 : ZMod 1039139) ≠ 0 := by decide
theorem hpExp1039139 : ¬ 1039139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039153 : Nat.Prime 1039153 := by norm_num
theorem hc11039153 : (K28Cubic.c1 : ZMod 1039153) ≠ 0 := by decide
theorem hpExp1039153 : ¬ 1039153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039169 : Nat.Prime 1039169 := by norm_num
theorem hc11039169 : (K28Cubic.c1 : ZMod 1039169) ≠ 0 := by decide
theorem hpExp1039169 : ¬ 1039169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039187 : Nat.Prime 1039187 := by norm_num
theorem hc11039187 : (K28Cubic.c1 : ZMod 1039187) ≠ 0 := by decide
theorem hpExp1039187 : ¬ 1039187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039229 : Nat.Prime 1039229 := by norm_num
theorem hc11039229 : (K28Cubic.c1 : ZMod 1039229) ≠ 0 := by decide
theorem hpExp1039229 : ¬ 1039229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039249 : Nat.Prime 1039249 := by norm_num
theorem hc11039249 : (K28Cubic.c1 : ZMod 1039249) ≠ 0 := by decide
theorem hpExp1039249 : ¬ 1039249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039279 : Nat.Prime 1039279 := by norm_num
theorem hc11039279 : (K28Cubic.c1 : ZMod 1039279) ≠ 0 := by decide
theorem hpExp1039279 : ¬ 1039279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039321 : Nat.Prime 1039321 := by norm_num
theorem hc11039321 : (K28Cubic.c1 : ZMod 1039321) ≠ 0 := by decide
theorem hpExp1039321 : ¬ 1039321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039343 : Nat.Prime 1039343 := by norm_num
theorem hc11039343 : (K28Cubic.c1 : ZMod 1039343) ≠ 0 := by decide
theorem hpExp1039343 : ¬ 1039343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039349 : Nat.Prime 1039349 := by norm_num
theorem hc11039349 : (K28Cubic.c1 : ZMod 1039349) ≠ 0 := by decide
theorem hpExp1039349 : ¬ 1039349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039351 : Nat.Prime 1039351 := by norm_num
theorem hc11039351 : (K28Cubic.c1 : ZMod 1039351) ≠ 0 := by decide
theorem hpExp1039351 : ¬ 1039351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039387 : Nat.Prime 1039387 := by norm_num
theorem hc11039387 : (K28Cubic.c1 : ZMod 1039387) ≠ 0 := by decide
theorem hpExp1039387 : ¬ 1039387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039421 : Nat.Prime 1039421 := by norm_num
theorem hc11039421 : (K28Cubic.c1 : ZMod 1039421) ≠ 0 := by decide
theorem hpExp1039421 : ¬ 1039421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039427 : Nat.Prime 1039427 := by norm_num
theorem hc11039427 : (K28Cubic.c1 : ZMod 1039427) ≠ 0 := by decide
theorem hpExp1039427 : ¬ 1039427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039469 : Nat.Prime 1039469 := by norm_num
theorem hc11039469 : (K28Cubic.c1 : ZMod 1039469) ≠ 0 := by decide
theorem hpExp1039469 : ¬ 1039469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039481 : Nat.Prime 1039481 := by norm_num
theorem hc11039481 : (K28Cubic.c1 : ZMod 1039481) ≠ 0 := by decide
theorem hpExp1039481 : ¬ 1039481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039513 : Nat.Prime 1039513 := by norm_num
theorem hc11039513 : (K28Cubic.c1 : ZMod 1039513) ≠ 0 := by decide
theorem hpExp1039513 : ¬ 1039513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039543 : Nat.Prime 1039543 := by norm_num
theorem hc11039543 : (K28Cubic.c1 : ZMod 1039543) ≠ 0 := by decide
theorem hpExp1039543 : ¬ 1039543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039607 : Nat.Prime 1039607 := by norm_num
theorem hc11039607 : (K28Cubic.c1 : ZMod 1039607) ≠ 0 := by decide
theorem hpExp1039607 : ¬ 1039607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039631 : Nat.Prime 1039631 := by norm_num
theorem hc11039631 : (K28Cubic.c1 : ZMod 1039631) ≠ 0 := by decide
theorem hpExp1039631 : ¬ 1039631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039763 : Nat.Prime 1039763 := by norm_num
theorem hc11039763 : (K28Cubic.c1 : ZMod 1039763) ≠ 0 := by decide
theorem hpExp1039763 : ¬ 1039763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039769 : Nat.Prime 1039769 := by norm_num
theorem hc11039769 : (K28Cubic.c1 : ZMod 1039769) ≠ 0 := by decide
theorem hpExp1039769 : ¬ 1039769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039799 : Nat.Prime 1039799 := by norm_num
theorem hc11039799 : (K28Cubic.c1 : ZMod 1039799) ≠ 0 := by decide
theorem hpExp1039799 : ¬ 1039799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039817 : Nat.Prime 1039817 := by norm_num
theorem hc11039817 : (K28Cubic.c1 : ZMod 1039817) ≠ 0 := by decide
theorem hpExp1039817 : ¬ 1039817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039837 : Nat.Prime 1039837 := by norm_num
theorem hc11039837 : (K28Cubic.c1 : ZMod 1039837) ≠ 0 := by decide
theorem hpExp1039837 : ¬ 1039837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039897 : Nat.Prime 1039897 := by norm_num
theorem hc11039897 : (K28Cubic.c1 : ZMod 1039897) ≠ 0 := by decide
theorem hpExp1039897 : ¬ 1039897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039901 : Nat.Prime 1039901 := by norm_num
theorem hc11039901 : (K28Cubic.c1 : ZMod 1039901) ≠ 0 := by decide
theorem hpExp1039901 : ¬ 1039901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039943 : Nat.Prime 1039943 := by norm_num
theorem hc11039943 : (K28Cubic.c1 : ZMod 1039943) ≠ 0 := by decide
theorem hpExp1039943 : ¬ 1039943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1039979 : Nat.Prime 1039979 := by norm_num
theorem hc11039979 : (K28Cubic.c1 : ZMod 1039979) ≠ 0 := by decide
theorem hpExp1039979 : ¬ 1039979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040021 : Nat.Prime 1040021 := by norm_num
theorem hc11040021 : (K28Cubic.c1 : ZMod 1040021) ≠ 0 := by decide
theorem hpExp1040021 : ¬ 1040021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040029 : Nat.Prime 1040029 := by norm_num
theorem hc11040029 : (K28Cubic.c1 : ZMod 1040029) ≠ 0 := by decide
theorem hpExp1040029 : ¬ 1040029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040051 : Nat.Prime 1040051 := by norm_num
theorem hc11040051 : (K28Cubic.c1 : ZMod 1040051) ≠ 0 := by decide
theorem hpExp1040051 : ¬ 1040051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040057 : Nat.Prime 1040057 := by norm_num
theorem hc11040057 : (K28Cubic.c1 : ZMod 1040057) ≠ 0 := by decide
theorem hpExp1040057 : ¬ 1040057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040059 : Nat.Prime 1040059 := by norm_num
theorem hc11040059 : (K28Cubic.c1 : ZMod 1040059) ≠ 0 := by decide
theorem hpExp1040059 : ¬ 1040059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040071 : Nat.Prime 1040071 := by norm_num
theorem hc11040071 : (K28Cubic.c1 : ZMod 1040071) ≠ 0 := by decide
theorem hpExp1040071 : ¬ 1040071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040089 : Nat.Prime 1040089 := by norm_num
theorem hc11040089 : (K28Cubic.c1 : ZMod 1040089) ≠ 0 := by decide
theorem hpExp1040089 : ¬ 1040089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040093 : Nat.Prime 1040093 := by norm_num
theorem hc11040093 : (K28Cubic.c1 : ZMod 1040093) ≠ 0 := by decide
theorem hpExp1040093 : ¬ 1040093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040101 : Nat.Prime 1040101 := by norm_num
theorem hc11040101 : (K28Cubic.c1 : ZMod 1040101) ≠ 0 := by decide
theorem hpExp1040101 : ¬ 1040101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040113 : Nat.Prime 1040113 := by norm_num
theorem hc11040113 : (K28Cubic.c1 : ZMod 1040113) ≠ 0 := by decide
theorem hpExp1040113 : ¬ 1040113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040141 : Nat.Prime 1040141 := by norm_num
theorem hc11040141 : (K28Cubic.c1 : ZMod 1040141) ≠ 0 := by decide
theorem hpExp1040141 : ¬ 1040141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040161 : Nat.Prime 1040161 := by norm_num
theorem hc11040161 : (K28Cubic.c1 : ZMod 1040161) ≠ 0 := by decide
theorem hpExp1040161 : ¬ 1040161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040183 : Nat.Prime 1040183 := by norm_num
theorem hc11040183 : (K28Cubic.c1 : ZMod 1040183) ≠ 0 := by decide
theorem hpExp1040183 : ¬ 1040183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040189 : Nat.Prime 1040189 := by norm_num
theorem hc11040189 : (K28Cubic.c1 : ZMod 1040189) ≠ 0 := by decide
theorem hpExp1040189 : ¬ 1040189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040191 : Nat.Prime 1040191 := by norm_num
theorem hc11040191 : (K28Cubic.c1 : ZMod 1040191) ≠ 0 := by decide
theorem hpExp1040191 : ¬ 1040191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040203 : Nat.Prime 1040203 := by norm_num
theorem hc11040203 : (K28Cubic.c1 : ZMod 1040203) ≠ 0 := by decide
theorem hpExp1040203 : ¬ 1040203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040311 : Nat.Prime 1040311 := by norm_num
theorem hc11040311 : (K28Cubic.c1 : ZMod 1040311) ≠ 0 := by decide
theorem hpExp1040311 : ¬ 1040311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040339 : Nat.Prime 1040339 := by norm_num
theorem hc11040339 : (K28Cubic.c1 : ZMod 1040339) ≠ 0 := by decide
theorem hpExp1040339 : ¬ 1040339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040371 : Nat.Prime 1040371 := by norm_num
theorem hc11040371 : (K28Cubic.c1 : ZMod 1040371) ≠ 0 := by decide
theorem hpExp1040371 : ¬ 1040371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040381 : Nat.Prime 1040381 := by norm_num
theorem hc11040381 : (K28Cubic.c1 : ZMod 1040381) ≠ 0 := by decide
theorem hpExp1040381 : ¬ 1040381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040387 : Nat.Prime 1040387 := by norm_num
theorem hc11040387 : (K28Cubic.c1 : ZMod 1040387) ≠ 0 := by decide
theorem hpExp1040387 : ¬ 1040387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040407 : Nat.Prime 1040407 := by norm_num
theorem hc11040407 : (K28Cubic.c1 : ZMod 1040407) ≠ 0 := by decide
theorem hpExp1040407 : ¬ 1040407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040411 : Nat.Prime 1040411 := by norm_num
theorem hc11040411 : (K28Cubic.c1 : ZMod 1040411) ≠ 0 := by decide
theorem hpExp1040411 : ¬ 1040411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040419 : Nat.Prime 1040419 := by norm_num
theorem hc11040419 : (K28Cubic.c1 : ZMod 1040419) ≠ 0 := by decide
theorem hpExp1040419 : ¬ 1040419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040447 : Nat.Prime 1040447 := by norm_num
theorem hc11040447 : (K28Cubic.c1 : ZMod 1040447) ≠ 0 := by decide
theorem hpExp1040447 : ¬ 1040447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040483 : Nat.Prime 1040483 := by norm_num
theorem hc11040483 : (K28Cubic.c1 : ZMod 1040483) ≠ 0 := by decide
theorem hpExp1040483 : ¬ 1040483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040489 : Nat.Prime 1040489 := by norm_num
theorem hc11040489 : (K28Cubic.c1 : ZMod 1040489) ≠ 0 := by decide
theorem hpExp1040489 : ¬ 1040489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040503 : Nat.Prime 1040503 := by norm_num
theorem hc11040503 : (K28Cubic.c1 : ZMod 1040503) ≠ 0 := by decide
theorem hpExp1040503 : ¬ 1040503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040531 : Nat.Prime 1040531 := by norm_num
theorem hc11040531 : (K28Cubic.c1 : ZMod 1040531) ≠ 0 := by decide
theorem hpExp1040531 : ¬ 1040531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040563 : Nat.Prime 1040563 := by norm_num
theorem hc11040563 : (K28Cubic.c1 : ZMod 1040563) ≠ 0 := by decide
theorem hpExp1040563 : ¬ 1040563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040579 : Nat.Prime 1040579 := by norm_num
theorem hc11040579 : (K28Cubic.c1 : ZMod 1040579) ≠ 0 := by decide
theorem hpExp1040579 : ¬ 1040579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040581 : Nat.Prime 1040581 := by norm_num
theorem hc11040581 : (K28Cubic.c1 : ZMod 1040581) ≠ 0 := by decide
theorem hpExp1040581 : ¬ 1040581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040597 : Nat.Prime 1040597 := by norm_num
theorem hc11040597 : (K28Cubic.c1 : ZMod 1040597) ≠ 0 := by decide
theorem hpExp1040597 : ¬ 1040597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040659 : Nat.Prime 1040659 := by norm_num
theorem hc11040659 : (K28Cubic.c1 : ZMod 1040659) ≠ 0 := by decide
theorem hpExp1040659 : ¬ 1040659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040671 : Nat.Prime 1040671 := by norm_num
theorem hc11040671 : (K28Cubic.c1 : ZMod 1040671) ≠ 0 := by decide
theorem hpExp1040671 : ¬ 1040671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040717 : Nat.Prime 1040717 := by norm_num
theorem hc11040717 : (K28Cubic.c1 : ZMod 1040717) ≠ 0 := by decide
theorem hpExp1040717 : ¬ 1040717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040731 : Nat.Prime 1040731 := by norm_num
theorem hc11040731 : (K28Cubic.c1 : ZMod 1040731) ≠ 0 := by decide
theorem hpExp1040731 : ¬ 1040731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040749 : Nat.Prime 1040749 := by norm_num
theorem hc11040749 : (K28Cubic.c1 : ZMod 1040749) ≠ 0 := by decide
theorem hpExp1040749 : ¬ 1040749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040777 : Nat.Prime 1040777 := by norm_num
theorem hc11040777 : (K28Cubic.c1 : ZMod 1040777) ≠ 0 := by decide
theorem hpExp1040777 : ¬ 1040777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040779 : Nat.Prime 1040779 := by norm_num
theorem hc11040779 : (K28Cubic.c1 : ZMod 1040779) ≠ 0 := by decide
theorem hpExp1040779 : ¬ 1040779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040783 : Nat.Prime 1040783 := by norm_num
theorem hc11040783 : (K28Cubic.c1 : ZMod 1040783) ≠ 0 := by decide
theorem hpExp1040783 : ¬ 1040783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040807 : Nat.Prime 1040807 := by norm_num
theorem hc11040807 : (K28Cubic.c1 : ZMod 1040807) ≠ 0 := by decide
theorem hpExp1040807 : ¬ 1040807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040813 : Nat.Prime 1040813 := by norm_num
theorem hc11040813 : (K28Cubic.c1 : ZMod 1040813) ≠ 0 := by decide
theorem hpExp1040813 : ¬ 1040813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040821 : Nat.Prime 1040821 := by norm_num
theorem hc11040821 : (K28Cubic.c1 : ZMod 1040821) ≠ 0 := by decide
theorem hpExp1040821 : ¬ 1040821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040827 : Nat.Prime 1040827 := by norm_num
theorem hc11040827 : (K28Cubic.c1 : ZMod 1040827) ≠ 0 := by decide
theorem hpExp1040827 : ¬ 1040827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040833 : Nat.Prime 1040833 := by norm_num
theorem hc11040833 : (K28Cubic.c1 : ZMod 1040833) ≠ 0 := by decide
theorem hpExp1040833 : ¬ 1040833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040857 : Nat.Prime 1040857 := by norm_num
theorem hc11040857 : (K28Cubic.c1 : ZMod 1040857) ≠ 0 := by decide
theorem hpExp1040857 : ¬ 1040857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040873 : Nat.Prime 1040873 := by norm_num
theorem hc11040873 : (K28Cubic.c1 : ZMod 1040873) ≠ 0 := by decide
theorem hpExp1040873 : ¬ 1040873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040891 : Nat.Prime 1040891 := by norm_num
theorem hc11040891 : (K28Cubic.c1 : ZMod 1040891) ≠ 0 := by decide
theorem hpExp1040891 : ¬ 1040891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040899 : Nat.Prime 1040899 := by norm_num
theorem hc11040899 : (K28Cubic.c1 : ZMod 1040899) ≠ 0 := by decide
theorem hpExp1040899 : ¬ 1040899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040929 : Nat.Prime 1040929 := by norm_num
theorem hc11040929 : (K28Cubic.c1 : ZMod 1040929) ≠ 0 := by decide
theorem hpExp1040929 : ¬ 1040929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040959 : Nat.Prime 1040959 := by norm_num
theorem hc11040959 : (K28Cubic.c1 : ZMod 1040959) ≠ 0 := by decide
theorem hpExp1040959 : ¬ 1040959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1040989 : Nat.Prime 1040989 := by norm_num
theorem hc11040989 : (K28Cubic.c1 : ZMod 1040989) ≠ 0 := by decide
theorem hpExp1040989 : ¬ 1040989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1040989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041041 : Nat.Prime 1041041 := by norm_num
theorem hc11041041 : (K28Cubic.c1 : ZMod 1041041) ≠ 0 := by decide
theorem hpExp1041041 : ¬ 1041041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041083 : Nat.Prime 1041083 := by norm_num
theorem hc11041083 : (K28Cubic.c1 : ZMod 1041083) ≠ 0 := by decide
theorem hpExp1041083 : ¬ 1041083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041109 : Nat.Prime 1041109 := by norm_num
theorem hc11041109 : (K28Cubic.c1 : ZMod 1041109) ≠ 0 := by decide
theorem hpExp1041109 : ¬ 1041109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041119 : Nat.Prime 1041119 := by norm_num
theorem hc11041119 : (K28Cubic.c1 : ZMod 1041119) ≠ 0 := by decide
theorem hpExp1041119 : ¬ 1041119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041121 : Nat.Prime 1041121 := by norm_num
theorem hc11041121 : (K28Cubic.c1 : ZMod 1041121) ≠ 0 := by decide
theorem hpExp1041121 : ¬ 1041121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041127 : Nat.Prime 1041127 := by norm_num
theorem hc11041127 : (K28Cubic.c1 : ZMod 1041127) ≠ 0 := by decide
theorem hpExp1041127 : ¬ 1041127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041137 : Nat.Prime 1041137 := by norm_num
theorem hc11041137 : (K28Cubic.c1 : ZMod 1041137) ≠ 0 := by decide
theorem hpExp1041137 : ¬ 1041137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041149 : Nat.Prime 1041149 := by norm_num
theorem hc11041149 : (K28Cubic.c1 : ZMod 1041149) ≠ 0 := by decide
theorem hpExp1041149 : ¬ 1041149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041163 : Nat.Prime 1041163 := by norm_num
theorem hc11041163 : (K28Cubic.c1 : ZMod 1041163) ≠ 0 := by decide
theorem hpExp1041163 : ¬ 1041163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041167 : Nat.Prime 1041167 := by norm_num
theorem hc11041167 : (K28Cubic.c1 : ZMod 1041167) ≠ 0 := by decide
theorem hpExp1041167 : ¬ 1041167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041223 : Nat.Prime 1041223 := by norm_num
theorem hc11041223 : (K28Cubic.c1 : ZMod 1041223) ≠ 0 := by decide
theorem hpExp1041223 : ¬ 1041223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041253 : Nat.Prime 1041253 := by norm_num
theorem hc11041253 : (K28Cubic.c1 : ZMod 1041253) ≠ 0 := by decide
theorem hpExp1041253 : ¬ 1041253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041283 : Nat.Prime 1041283 := by norm_num
theorem hc11041283 : (K28Cubic.c1 : ZMod 1041283) ≠ 0 := by decide
theorem hpExp1041283 : ¬ 1041283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041307 : Nat.Prime 1041307 := by norm_num
theorem hc11041307 : (K28Cubic.c1 : ZMod 1041307) ≠ 0 := by decide
theorem hpExp1041307 : ¬ 1041307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041311 : Nat.Prime 1041311 := by norm_num
theorem hc11041311 : (K28Cubic.c1 : ZMod 1041311) ≠ 0 := by decide
theorem hpExp1041311 : ¬ 1041311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041317 : Nat.Prime 1041317 := by norm_num
theorem hc11041317 : (K28Cubic.c1 : ZMod 1041317) ≠ 0 := by decide
theorem hpExp1041317 : ¬ 1041317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block81152

/-- Raw-root certificates 81152 through 81407; original columns are stored explicitly. -/
def cert81152 : Fin 256 → RootCert := ![
  { original := ⟨81169, by norm_num⟩, p := 1037627, hp := Block81152.hp1037627, r := 33632, t := 52091, hrt := by decide, hc1 := Block81152.hc11037627, hpExp := Block81152.hpExp1037627, ht := by decide },
  { original := ⟨81170, by norm_num⟩, p := 1037627, hp := Block81152.hp1037627, r := 81023, t := 805536, hrt := by decide, hc1 := Block81152.hc11037627, hpExp := Block81152.hpExp1037627, ht := by decide },
  { original := ⟨81171, by norm_num⟩, p := 1037627, hp := Block81152.hp1037627, r := 986473, t := 180000, hrt := by decide, hc1 := Block81152.hc11037627, hpExp := Block81152.hpExp1037627, ht := by decide },
  { original := ⟨81172, by norm_num⟩, p := 1037653, hp := Block81152.hp1037653, r := 1009257, t := 235457, hrt := by decide, hc1 := Block81152.hc11037653, hpExp := Block81152.hpExp1037653, ht := by decide },
  { original := ⟨81173, by norm_num⟩, p := 1037657, hp := Block81152.hp1037657, r := 99900, t := 263609, hrt := by decide, hc1 := Block81152.hc11037657, hpExp := Block81152.hpExp1037657, ht := by decide },
  { original := ⟨81174, by norm_num⟩, p := 1037657, hp := Block81152.hp1037657, r := 337232, t := 989042, hrt := by decide, hc1 := Block81152.hc11037657, hpExp := Block81152.hpExp1037657, ht := by decide },
  { original := ⟨81175, by norm_num⟩, p := 1037657, hp := Block81152.hp1037657, r := 734270, t := 822663, hrt := by decide, hc1 := Block81152.hc11037657, hpExp := Block81152.hpExp1037657, ht := by decide },
  { original := ⟨81176, by norm_num⟩, p := 1037681, hp := Block81152.hp1037681, r := 564540, t := 144854, hrt := by decide, hc1 := Block81152.hc11037681, hpExp := Block81152.hpExp1037681, ht := by decide },
  { original := ⟨81177, by norm_num⟩, p := 1037747, hp := Block81152.hp1037747, r := 305449, t := 559056, hrt := by decide, hc1 := Block81152.hc11037747, hpExp := Block81152.hpExp1037747, ht := by decide },
  { original := ⟨81178, by norm_num⟩, p := 1037759, hp := Block81152.hp1037759, r := 74574, t := 12905, hrt := by decide, hc1 := Block81152.hc11037759, hpExp := Block81152.hpExp1037759, ht := by decide },
  { original := ⟨81179, by norm_num⟩, p := 1037791, hp := Block81152.hp1037791, r := 114067, t := 475532, hrt := by decide, hc1 := Block81152.hc11037791, hpExp := Block81152.hpExp1037791, ht := by decide },
  { original := ⟨81180, by norm_num⟩, p := 1037831, hp := Block81152.hp1037831, r := 340072, t := 965, hrt := by decide, hc1 := Block81152.hc11037831, hpExp := Block81152.hpExp1037831, ht := by decide },
  { original := ⟨81181, by norm_num⟩, p := 1037857, hp := Block81152.hp1037857, r := 941639, t := 552712, hrt := by decide, hc1 := Block81152.hc11037857, hpExp := Block81152.hpExp1037857, ht := by decide },
  { original := ⟨81182, by norm_num⟩, p := 1037873, hp := Block81152.hp1037873, r := 106149, t := 182865, hrt := by decide, hc1 := Block81152.hc11037873, hpExp := Block81152.hpExp1037873, ht := by decide },
  { original := ⟨81183, by norm_num⟩, p := 1037873, hp := Block81152.hp1037873, r := 508773, t := 857442, hrt := by decide, hc1 := Block81152.hc11037873, hpExp := Block81152.hpExp1037873, ht := by decide },
  { original := ⟨81184, by norm_num⟩, p := 1037873, hp := Block81152.hp1037873, r := 1010218, t := 1035439, hrt := by decide, hc1 := Block81152.hc11037873, hpExp := Block81152.hpExp1037873, ht := by decide },
  { original := ⟨81185, by norm_num⟩, p := 1037879, hp := Block81152.hp1037879, r := 469920, t := 647187, hrt := by decide, hc1 := Block81152.hc11037879, hpExp := Block81152.hpExp1037879, ht := by decide },
  { original := ⟨81186, by norm_num⟩, p := 1037903, hp := Block81152.hp1037903, r := 436056, t := 89737, hrt := by decide, hc1 := Block81152.hc11037903, hpExp := Block81152.hpExp1037903, ht := by decide },
  { original := ⟨81187, by norm_num⟩, p := 1037917, hp := Block81152.hp1037917, r := 338854, t := 219756, hrt := by decide, hc1 := Block81152.hc11037917, hpExp := Block81152.hpExp1037917, ht := by decide },
  { original := ⟨81188, by norm_num⟩, p := 1037929, hp := Block81152.hp1037929, r := 145833, t := 772661, hrt := by decide, hc1 := Block81152.hc11037929, hpExp := Block81152.hpExp1037929, ht := by decide },
  { original := ⟨81189, by norm_num⟩, p := 1037941, hp := Block81152.hp1037941, r := 597590, t := 872483, hrt := by decide, hc1 := Block81152.hc11037941, hpExp := Block81152.hpExp1037941, ht := by decide },
  { original := ⟨81190, by norm_num⟩, p := 1037941, hp := Block81152.hp1037941, r := 813266, t := 148360, hrt := by decide, hc1 := Block81152.hc11037941, hpExp := Block81152.hpExp1037941, ht := by decide },
  { original := ⟨81191, by norm_num⟩, p := 1037941, hp := Block81152.hp1037941, r := 971868, t := 17098, hrt := by decide, hc1 := Block81152.hc11037941, hpExp := Block81152.hpExp1037941, ht := by decide },
  { original := ⟨81192, by norm_num⟩, p := 1037957, hp := Block81152.hp1037957, r := 778703, t := 893585, hrt := by decide, hc1 := Block81152.hc11037957, hpExp := Block81152.hpExp1037957, ht := by decide },
  { original := ⟨81193, by norm_num⟩, p := 1037963, hp := Block81152.hp1037963, r := 19878, t := 266825, hrt := by decide, hc1 := Block81152.hc11037963, hpExp := Block81152.hpExp1037963, ht := by decide },
  { original := ⟨81194, by norm_num⟩, p := 1037983, hp := Block81152.hp1037983, r := 224254, t := 358026, hrt := by decide, hc1 := Block81152.hc11037983, hpExp := Block81152.hpExp1037983, ht := by decide },
  { original := ⟨81195, by norm_num⟩, p := 1037983, hp := Block81152.hp1037983, r := 300718, t := 524769, hrt := by decide, hc1 := Block81152.hc11037983, hpExp := Block81152.hpExp1037983, ht := by decide },
  { original := ⟨81196, by norm_num⟩, p := 1037983, hp := Block81152.hp1037983, r := 874415, t := 155188, hrt := by decide, hc1 := Block81152.hc11037983, hpExp := Block81152.hpExp1037983, ht := by decide },
  { original := ⟨81197, by norm_num⟩, p := 1038029, hp := Block81152.hp1038029, r := 59048, t := 188461, hrt := by decide, hc1 := Block81152.hc11038029, hpExp := Block81152.hpExp1038029, ht := by decide },
  { original := ⟨81198, by norm_num⟩, p := 1038029, hp := Block81152.hp1038029, r := 451634, t := 892588, hrt := by decide, hc1 := Block81152.hc11038029, hpExp := Block81152.hpExp1038029, ht := by decide },
  { original := ⟨81199, by norm_num⟩, p := 1038029, hp := Block81152.hp1038029, r := 1034102, t := 995009, hrt := by decide, hc1 := Block81152.hc11038029, hpExp := Block81152.hpExp1038029, ht := by decide },
  { original := ⟨81200, by norm_num⟩, p := 1038047, hp := Block81152.hp1038047, r := 183324, t := 197394, hrt := by decide, hc1 := Block81152.hc11038047, hpExp := Block81152.hpExp1038047, ht := by decide },
  { original := ⟨81201, by norm_num⟩, p := 1038047, hp := Block81152.hp1038047, r := 888124, t := 965204, hrt := by decide, hc1 := Block81152.hc11038047, hpExp := Block81152.hpExp1038047, ht := by decide },
  { original := ⟨81202, by norm_num⟩, p := 1038047, hp := Block81152.hp1038047, r := 918059, t := 913496, hrt := by decide, hc1 := Block81152.hc11038047, hpExp := Block81152.hpExp1038047, ht := by decide },
  { original := ⟨81203, by norm_num⟩, p := 1038119, hp := Block81152.hp1038119, r := 910687, t := 360459, hrt := by decide, hc1 := Block81152.hc11038119, hpExp := Block81152.hpExp1038119, ht := by decide },
  { original := ⟨81204, by norm_num⟩, p := 1038127, hp := Block81152.hp1038127, r := 544872, t := 539906, hrt := by decide, hc1 := Block81152.hc11038127, hpExp := Block81152.hpExp1038127, ht := by decide },
  { original := ⟨81205, by norm_num⟩, p := 1038143, hp := Block81152.hp1038143, r := 551125, t := 227826, hrt := by decide, hc1 := Block81152.hc11038143, hpExp := Block81152.hpExp1038143, ht := by decide },
  { original := ⟨81206, by norm_num⟩, p := 1038157, hp := Block81152.hp1038157, r := 129884, t := 843008, hrt := by decide, hc1 := Block81152.hc11038157, hpExp := Block81152.hpExp1038157, ht := by decide },
  { original := ⟨81207, by norm_num⟩, p := 1038157, hp := Block81152.hp1038157, r := 210419, t := 39884, hrt := by decide, hc1 := Block81152.hc11038157, hpExp := Block81152.hpExp1038157, ht := by decide },
  { original := ⟨81208, by norm_num⟩, p := 1038157, hp := Block81152.hp1038157, r := 977901, t := 155265, hrt := by decide, hc1 := Block81152.hc11038157, hpExp := Block81152.hpExp1038157, ht := by decide },
  { original := ⟨81209, by norm_num⟩, p := 1038187, hp := Block81152.hp1038187, r := 78958, t := 885831, hrt := by decide, hc1 := Block81152.hc11038187, hpExp := Block81152.hpExp1038187, ht := by decide },
  { original := ⟨81210, by norm_num⟩, p := 1038199, hp := Block81152.hp1038199, r := 29017, t := 266126, hrt := by decide, hc1 := Block81152.hc11038199, hpExp := Block81152.hpExp1038199, ht := by decide },
  { original := ⟨81211, by norm_num⟩, p := 1038199, hp := Block81152.hp1038199, r := 565174, t := 1008462, hrt := by decide, hc1 := Block81152.hc11038199, hpExp := Block81152.hpExp1038199, ht := by decide },
  { original := ⟨81212, by norm_num⟩, p := 1038199, hp := Block81152.hp1038199, r := 601048, t := 801810, hrt := by decide, hc1 := Block81152.hc11038199, hpExp := Block81152.hpExp1038199, ht := by decide },
  { original := ⟨81213, by norm_num⟩, p := 1038211, hp := Block81152.hp1038211, r := 129707, t := 630350, hrt := by decide, hc1 := Block81152.hc11038211, hpExp := Block81152.hpExp1038211, ht := by decide },
  { original := ⟨81214, by norm_num⟩, p := 1038211, hp := Block81152.hp1038211, r := 694448, t := 788702, hrt := by decide, hc1 := Block81152.hc11038211, hpExp := Block81152.hpExp1038211, ht := by decide },
  { original := ⟨81215, by norm_num⟩, p := 1038211, hp := Block81152.hp1038211, r := 844229, t := 657370, hrt := by decide, hc1 := Block81152.hc11038211, hpExp := Block81152.hpExp1038211, ht := by decide },
  { original := ⟨81216, by norm_num⟩, p := 1038227, hp := Block81152.hp1038227, r := 77255, t := 145567, hrt := by decide, hc1 := Block81152.hc11038227, hpExp := Block81152.hpExp1038227, ht := by decide },
  { original := ⟨81217, by norm_num⟩, p := 1038253, hp := Block81152.hp1038253, r := 219553, t := 578845, hrt := by decide, hc1 := Block81152.hc11038253, hpExp := Block81152.hpExp1038253, ht := by decide },
  { original := ⟨81218, by norm_num⟩, p := 1038253, hp := Block81152.hp1038253, r := 283955, t := 482598, hrt := by decide, hc1 := Block81152.hc11038253, hpExp := Block81152.hpExp1038253, ht := by decide },
  { original := ⟨81219, by norm_num⟩, p := 1038253, hp := Block81152.hp1038253, r := 834226, t := 1015063, hrt := by decide, hc1 := Block81152.hc11038253, hpExp := Block81152.hpExp1038253, ht := by decide },
  { original := ⟨81220, by norm_num⟩, p := 1038307, hp := Block81152.hp1038307, r := 2256, t := 292470, hrt := by decide, hc1 := Block81152.hc11038307, hpExp := Block81152.hpExp1038307, ht := by decide },
  { original := ⟨81221, by norm_num⟩, p := 1038319, hp := Block81152.hp1038319, r := 639834, t := 677802, hrt := by decide, hc1 := Block81152.hc11038319, hpExp := Block81152.hpExp1038319, ht := by decide },
  { original := ⟨81222, by norm_num⟩, p := 1038337, hp := Block81152.hp1038337, r := 615359, t := 322920, hrt := by decide, hc1 := Block81152.hc11038337, hpExp := Block81152.hpExp1038337, ht := by decide },
  { original := ⟨81223, by norm_num⟩, p := 1038383, hp := Block81152.hp1038383, r := 254212, t := 876871, hrt := by decide, hc1 := Block81152.hc11038383, hpExp := Block81152.hpExp1038383, ht := by decide },
  { original := ⟨81224, by norm_num⟩, p := 1038383, hp := Block81152.hp1038383, r := 256361, t := 531478, hrt := by decide, hc1 := Block81152.hc11038383, hpExp := Block81152.hpExp1038383, ht := by decide },
  { original := ⟨81225, by norm_num⟩, p := 1038383, hp := Block81152.hp1038383, r := 465174, t := 668417, hrt := by decide, hc1 := Block81152.hc11038383, hpExp := Block81152.hpExp1038383, ht := by decide },
  { original := ⟨81226, by norm_num⟩, p := 1038409, hp := Block81152.hp1038409, r := 241078, t := 957005, hrt := by decide, hc1 := Block81152.hc11038409, hpExp := Block81152.hpExp1038409, ht := by decide },
  { original := ⟨81227, by norm_num⟩, p := 1038421, hp := Block81152.hp1038421, r := 725769, t := 791575, hrt := by decide, hc1 := Block81152.hc11038421, hpExp := Block81152.hpExp1038421, ht := by decide },
  { original := ⟨81228, by norm_num⟩, p := 1038449, hp := Block81152.hp1038449, r := 138291, t := 252074, hrt := by decide, hc1 := Block81152.hc11038449, hpExp := Block81152.hpExp1038449, ht := by decide },
  { original := ⟨81229, by norm_num⟩, p := 1038449, hp := Block81152.hp1038449, r := 289932, t := 628911, hrt := by decide, hc1 := Block81152.hc11038449, hpExp := Block81152.hpExp1038449, ht := by decide },
  { original := ⟨81230, by norm_num⟩, p := 1038449, hp := Block81152.hp1038449, r := 975454, t := 157464, hrt := by decide, hc1 := Block81152.hc11038449, hpExp := Block81152.hpExp1038449, ht := by decide },
  { original := ⟨81231, by norm_num⟩, p := 1038463, hp := Block81152.hp1038463, r := 752604, t := 166450, hrt := by decide, hc1 := Block81152.hc11038463, hpExp := Block81152.hpExp1038463, ht := by decide },
  { original := ⟨81232, by norm_num⟩, p := 1038487, hp := Block81152.hp1038487, r := 302069, t := 760344, hrt := by decide, hc1 := Block81152.hc11038487, hpExp := Block81152.hpExp1038487, ht := by decide },
  { original := ⟨81233, by norm_num⟩, p := 1038497, hp := Block81152.hp1038497, r := 307455, t := 70464, hrt := by decide, hc1 := Block81152.hc11038497, hpExp := Block81152.hpExp1038497, ht := by decide },
  { original := ⟨81234, by norm_num⟩, p := 1038529, hp := Block81152.hp1038529, r := 461255, t := 325462, hrt := by decide, hc1 := Block81152.hc11038529, hpExp := Block81152.hpExp1038529, ht := by decide },
  { original := ⟨81235, by norm_num⟩, p := 1038539, hp := Block81152.hp1038539, r := 7699, t := 632772, hrt := by decide, hc1 := Block81152.hc11038539, hpExp := Block81152.hpExp1038539, ht := by decide },
  { original := ⟨81236, by norm_num⟩, p := 1038563, hp := Block81152.hp1038563, r := 705555, t := 1016422, hrt := by decide, hc1 := Block81152.hc11038563, hpExp := Block81152.hpExp1038563, ht := by decide },
  { original := ⟨81237, by norm_num⟩, p := 1038563, hp := Block81152.hp1038563, r := 746546, t := 272871, hrt := by decide, hc1 := Block81152.hc11038563, hpExp := Block81152.hpExp1038563, ht := by decide },
  { original := ⟨81238, by norm_num⟩, p := 1038563, hp := Block81152.hp1038563, r := 814585, t := 787833, hrt := by decide, hc1 := Block81152.hc11038563, hpExp := Block81152.hpExp1038563, ht := by decide },
  { original := ⟨81239, by norm_num⟩, p := 1038617, hp := Block81152.hp1038617, r := 158753, t := 333550, hrt := by decide, hc1 := Block81152.hc11038617, hpExp := Block81152.hpExp1038617, ht := by decide },
  { original := ⟨81240, by norm_num⟩, p := 1038617, hp := Block81152.hp1038617, r := 280714, t := 264977, hrt := by decide, hc1 := Block81152.hc11038617, hpExp := Block81152.hpExp1038617, ht := by decide },
  { original := ⟨81241, by norm_num⟩, p := 1038617, hp := Block81152.hp1038617, r := 917460, t := 440090, hrt := by decide, hc1 := Block81152.hc11038617, hpExp := Block81152.hpExp1038617, ht := by decide },
  { original := ⟨81242, by norm_num⟩, p := 1038619, hp := Block81152.hp1038619, r := 372494, t := 854801, hrt := by decide, hc1 := Block81152.hc11038619, hpExp := Block81152.hpExp1038619, ht := by decide },
  { original := ⟨81243, by norm_num⟩, p := 1038623, hp := Block81152.hp1038623, r := 97634, t := 819743, hrt := by decide, hc1 := Block81152.hc11038623, hpExp := Block81152.hpExp1038623, ht := by decide },
  { original := ⟨81244, by norm_num⟩, p := 1038623, hp := Block81152.hp1038623, r := 791353, t := 404167, hrt := by decide, hc1 := Block81152.hc11038623, hpExp := Block81152.hpExp1038623, ht := by decide },
  { original := ⟨81245, by norm_num⟩, p := 1038623, hp := Block81152.hp1038623, r := 807806, t := 853336, hrt := by decide, hc1 := Block81152.hc11038623, hpExp := Block81152.hpExp1038623, ht := by decide },
  { original := ⟨81246, by norm_num⟩, p := 1038629, hp := Block81152.hp1038629, r := 756363, t := 202959, hrt := by decide, hc1 := Block81152.hc11038629, hpExp := Block81152.hpExp1038629, ht := by decide },
  { original := ⟨81247, by norm_num⟩, p := 1038637, hp := Block81152.hp1038637, r := 117176, t := 37098, hrt := by decide, hc1 := Block81152.hc11038637, hpExp := Block81152.hpExp1038637, ht := by decide },
  { original := ⟨81248, by norm_num⟩, p := 1038637, hp := Block81152.hp1038637, r := 948628, t := 538049, hrt := by decide, hc1 := Block81152.hc11038637, hpExp := Block81152.hpExp1038637, ht := by decide },
  { original := ⟨81249, by norm_num⟩, p := 1038637, hp := Block81152.hp1038637, r := 1010527, t := 463490, hrt := by decide, hc1 := Block81152.hc11038637, hpExp := Block81152.hpExp1038637, ht := by decide },
  { original := ⟨81250, by norm_num⟩, p := 1038643, hp := Block81152.hp1038643, r := 653033, t := 583637, hrt := by decide, hc1 := Block81152.hc11038643, hpExp := Block81152.hpExp1038643, ht := by decide },
  { original := ⟨81251, by norm_num⟩, p := 1038671, hp := Block81152.hp1038671, r := 452515, t := 239523, hrt := by decide, hc1 := Block81152.hc11038671, hpExp := Block81152.hpExp1038671, ht := by decide },
  { original := ⟨81252, by norm_num⟩, p := 1038721, hp := Block81152.hp1038721, r := 597328, t := 56323, hrt := by decide, hc1 := Block81152.hc11038721, hpExp := Block81152.hpExp1038721, ht := by decide },
  { original := ⟨81253, by norm_num⟩, p := 1038727, hp := Block81152.hp1038727, r := 309012, t := 304353, hrt := by decide, hc1 := Block81152.hc11038727, hpExp := Block81152.hpExp1038727, ht := by decide },
  { original := ⟨81254, by norm_num⟩, p := 1038727, hp := Block81152.hp1038727, r := 958185, t := 952905, hrt := by decide, hc1 := Block81152.hc11038727, hpExp := Block81152.hpExp1038727, ht := by decide },
  { original := ⟨81255, by norm_num⟩, p := 1038727, hp := Block81152.hp1038727, r := 976283, t := 820196, hrt := by decide, hc1 := Block81152.hc11038727, hpExp := Block81152.hpExp1038727, ht := by decide },
  { original := ⟨81256, by norm_num⟩, p := 1038731, hp := Block81152.hp1038731, r := 1034705, t := 1006628, hrt := by decide, hc1 := Block81152.hc11038731, hpExp := Block81152.hpExp1038731, ht := by decide },
  { original := ⟨81257, by norm_num⟩, p := 1038757, hp := Block81152.hp1038757, r := 683410, t := 28725, hrt := by decide, hc1 := Block81152.hc11038757, hpExp := Block81152.hpExp1038757, ht := by decide },
  { original := ⟨81258, by norm_num⟩, p := 1038797, hp := Block81152.hp1038797, r := 153637, t := 735318, hrt := by decide, hc1 := Block81152.hc11038797, hpExp := Block81152.hpExp1038797, ht := by decide },
  { original := ⟨81259, by norm_num⟩, p := 1038811, hp := Block81152.hp1038811, r := 397970, t := 599914, hrt := by decide, hc1 := Block81152.hc11038811, hpExp := Block81152.hpExp1038811, ht := by decide },
  { original := ⟨81260, by norm_num⟩, p := 1038823, hp := Block81152.hp1038823, r := 408178, t := 955596, hrt := by decide, hc1 := Block81152.hc11038823, hpExp := Block81152.hpExp1038823, ht := by decide },
  { original := ⟨81261, by norm_num⟩, p := 1038827, hp := Block81152.hp1038827, r := 690570, t := 636326, hrt := by decide, hc1 := Block81152.hc11038827, hpExp := Block81152.hpExp1038827, ht := by decide },
  { original := ⟨81262, by norm_num⟩, p := 1038833, hp := Block81152.hp1038833, r := 80765, t := 884577, hrt := by decide, hc1 := Block81152.hc11038833, hpExp := Block81152.hpExp1038833, ht := by decide },
  { original := ⟨81263, by norm_num⟩, p := 1038833, hp := Block81152.hp1038833, r := 348924, t := 142173, hrt := by decide, hc1 := Block81152.hc11038833, hpExp := Block81152.hpExp1038833, ht := by decide },
  { original := ⟨81264, by norm_num⟩, p := 1038833, hp := Block81152.hp1038833, r := 416933, t := 12083, hrt := by decide, hc1 := Block81152.hc11038833, hpExp := Block81152.hpExp1038833, ht := by decide },
  { original := ⟨81265, by norm_num⟩, p := 1038937, hp := Block81152.hp1038937, r := 56485, t := 36348, hrt := by decide, hc1 := Block81152.hc11038937, hpExp := Block81152.hpExp1038937, ht := by decide },
  { original := ⟨81266, by norm_num⟩, p := 1038937, hp := Block81152.hp1038937, r := 929489, t := 909656, hrt := by decide, hc1 := Block81152.hc11038937, hpExp := Block81152.hpExp1038937, ht := by decide },
  { original := ⟨81267, by norm_num⟩, p := 1038937, hp := Block81152.hp1038937, r := 1024280, t := 92933, hrt := by decide, hc1 := Block81152.hc11038937, hpExp := Block81152.hpExp1038937, ht := by decide },
  { original := ⟨81268, by norm_num⟩, p := 1038941, hp := Block81152.hp1038941, r := 277982, t := 190398, hrt := by decide, hc1 := Block81152.hc11038941, hpExp := Block81152.hpExp1038941, ht := by decide },
  { original := ⟨81269, by norm_num⟩, p := 1038953, hp := Block81152.hp1038953, r := 976331, t := 1005005, hrt := by decide, hc1 := Block81152.hc11038953, hpExp := Block81152.hpExp1038953, ht := by decide },
  { original := ⟨81270, by norm_num⟩, p := 1039001, hp := Block81152.hp1039001, r := 503672, t := 481044, hrt := by decide, hc1 := Block81152.hc11039001, hpExp := Block81152.hpExp1039001, ht := by decide },
  { original := ⟨81271, by norm_num⟩, p := 1039007, hp := Block81152.hp1039007, r := 365156, t := 957616, hrt := by decide, hc1 := Block81152.hc11039007, hpExp := Block81152.hpExp1039007, ht := by decide },
  { original := ⟨81272, by norm_num⟩, p := 1039021, hp := Block81152.hp1039021, r := 172165, t := 68514, hrt := by decide, hc1 := Block81152.hc11039021, hpExp := Block81152.hpExp1039021, ht := by decide },
  { original := ⟨81273, by norm_num⟩, p := 1039033, hp := Block81152.hp1039033, r := 559850, t := 988138, hrt := by decide, hc1 := Block81152.hc11039033, hpExp := Block81152.hpExp1039033, ht := by decide },
  { original := ⟨81274, by norm_num⟩, p := 1039037, hp := Block81152.hp1039037, r := 709547, t := 895261, hrt := by decide, hc1 := Block81152.hc11039037, hpExp := Block81152.hpExp1039037, ht := by decide },
  { original := ⟨81275, by norm_num⟩, p := 1039039, hp := Block81152.hp1039039, r := 1036232, t := 985089, hrt := by decide, hc1 := Block81152.hc11039039, hpExp := Block81152.hpExp1039039, ht := by decide },
  { original := ⟨81276, by norm_num⟩, p := 1039067, hp := Block81152.hp1039067, r := 891950, t := 988643, hrt := by decide, hc1 := Block81152.hc11039067, hpExp := Block81152.hpExp1039067, ht := by decide },
  { original := ⟨81277, by norm_num⟩, p := 1039067, hp := Block81152.hp1039067, r := 953175, t := 286908, hrt := by decide, hc1 := Block81152.hc11039067, hpExp := Block81152.hpExp1039067, ht := by decide },
  { original := ⟨81278, by norm_num⟩, p := 1039067, hp := Block81152.hp1039067, r := 983596, t := 802583, hrt := by decide, hc1 := Block81152.hc11039067, hpExp := Block81152.hpExp1039067, ht := by decide },
  { original := ⟨81279, by norm_num⟩, p := 1039081, hp := Block81152.hp1039081, r := 582993, t := 860389, hrt := by decide, hc1 := Block81152.hc11039081, hpExp := Block81152.hpExp1039081, ht := by decide },
  { original := ⟨81280, by norm_num⟩, p := 1039109, hp := Block81152.hp1039109, r := 131508, t := 96598, hrt := by decide, hc1 := Block81152.hc11039109, hpExp := Block81152.hpExp1039109, ht := by decide },
  { original := ⟨81281, by norm_num⟩, p := 1039139, hp := Block81152.hp1039139, r := 172128, t := 950022, hrt := by decide, hc1 := Block81152.hc11039139, hpExp := Block81152.hpExp1039139, ht := by decide },
  { original := ⟨81282, by norm_num⟩, p := 1039139, hp := Block81152.hp1039139, r := 788176, t := 676457, hrt := by decide, hc1 := Block81152.hc11039139, hpExp := Block81152.hpExp1039139, ht := by decide },
  { original := ⟨81283, by norm_num⟩, p := 1039139, hp := Block81152.hp1039139, r := 897483, t := 451799, hrt := by decide, hc1 := Block81152.hc11039139, hpExp := Block81152.hpExp1039139, ht := by decide },
  { original := ⟨81284, by norm_num⟩, p := 1039153, hp := Block81152.hp1039153, r := 381437, t := 645085, hrt := by decide, hc1 := Block81152.hc11039153, hpExp := Block81152.hpExp1039153, ht := by decide },
  { original := ⟨81285, by norm_num⟩, p := 1039169, hp := Block81152.hp1039169, r := 146253, t := 566519, hrt := by decide, hc1 := Block81152.hc11039169, hpExp := Block81152.hpExp1039169, ht := by decide },
  { original := ⟨81286, by norm_num⟩, p := 1039187, hp := Block81152.hp1039187, r := 246898, t := 962631, hrt := by decide, hc1 := Block81152.hc11039187, hpExp := Block81152.hpExp1039187, ht := by decide },
  { original := ⟨81287, by norm_num⟩, p := 1039229, hp := Block81152.hp1039229, r := 415255, t := 250529, hrt := by decide, hc1 := Block81152.hc11039229, hpExp := Block81152.hpExp1039229, ht := by decide },
  { original := ⟨81288, by norm_num⟩, p := 1039249, hp := Block81152.hp1039249, r := 537717, t := 815223, hrt := by decide, hc1 := Block81152.hc11039249, hpExp := Block81152.hpExp1039249, ht := by decide },
  { original := ⟨81289, by norm_num⟩, p := 1039279, hp := Block81152.hp1039279, r := 26926, t := 998270, hrt := by decide, hc1 := Block81152.hc11039279, hpExp := Block81152.hpExp1039279, ht := by decide },
  { original := ⟨81290, by norm_num⟩, p := 1039321, hp := Block81152.hp1039321, r := 16535, t := 958051, hrt := by decide, hc1 := Block81152.hc11039321, hpExp := Block81152.hpExp1039321, ht := by decide },
  { original := ⟨81291, by norm_num⟩, p := 1039343, hp := Block81152.hp1039343, r := 637969, t := 600951, hrt := by decide, hc1 := Block81152.hc11039343, hpExp := Block81152.hpExp1039343, ht := by decide },
  { original := ⟨81292, by norm_num⟩, p := 1039349, hp := Block81152.hp1039349, r := 925545, t := 381475, hrt := by decide, hc1 := Block81152.hc11039349, hpExp := Block81152.hpExp1039349, ht := by decide },
  { original := ⟨81293, by norm_num⟩, p := 1039351, hp := Block81152.hp1039351, r := 579018, t := 791557, hrt := by decide, hc1 := Block81152.hc11039351, hpExp := Block81152.hpExp1039351, ht := by decide },
  { original := ⟨81294, by norm_num⟩, p := 1039387, hp := Block81152.hp1039387, r := 879630, t := 1039064, hrt := by decide, hc1 := Block81152.hc11039387, hpExp := Block81152.hpExp1039387, ht := by decide },
  { original := ⟨81295, by norm_num⟩, p := 1039421, hp := Block81152.hp1039421, r := 10753, t := 1036074, hrt := by decide, hc1 := Block81152.hc11039421, hpExp := Block81152.hpExp1039421, ht := by decide },
  { original := ⟨81296, by norm_num⟩, p := 1039427, hp := Block81152.hp1039427, r := 964536, t := 530535, hrt := by decide, hc1 := Block81152.hc11039427, hpExp := Block81152.hpExp1039427, ht := by decide },
  { original := ⟨81297, by norm_num⟩, p := 1039469, hp := Block81152.hp1039469, r := 559628, t := 519436, hrt := by decide, hc1 := Block81152.hc11039469, hpExp := Block81152.hpExp1039469, ht := by decide },
  { original := ⟨81298, by norm_num⟩, p := 1039481, hp := Block81152.hp1039481, r := 549584, t := 736820, hrt := by decide, hc1 := Block81152.hc11039481, hpExp := Block81152.hpExp1039481, ht := by decide },
  { original := ⟨81299, by norm_num⟩, p := 1039481, hp := Block81152.hp1039481, r := 618315, t := 133114, hrt := by decide, hc1 := Block81152.hc11039481, hpExp := Block81152.hpExp1039481, ht := by decide },
  { original := ⟨81300, by norm_num⟩, p := 1039481, hp := Block81152.hp1039481, r := 978984, t := 169547, hrt := by decide, hc1 := Block81152.hc11039481, hpExp := Block81152.hpExp1039481, ht := by decide },
  { original := ⟨81301, by norm_num⟩, p := 1039513, hp := Block81152.hp1039513, r := 516261, t := 495204, hrt := by decide, hc1 := Block81152.hc11039513, hpExp := Block81152.hpExp1039513, ht := by decide },
  { original := ⟨81302, by norm_num⟩, p := 1039543, hp := Block81152.hp1039543, r := 143995, t := 699573, hrt := by decide, hc1 := Block81152.hc11039543, hpExp := Block81152.hpExp1039543, ht := by decide },
  { original := ⟨81303, by norm_num⟩, p := 1039607, hp := Block81152.hp1039607, r := 368258, t := 258753, hrt := by decide, hc1 := Block81152.hc11039607, hpExp := Block81152.hpExp1039607, ht := by decide },
  { original := ⟨81304, by norm_num⟩, p := 1039631, hp := Block81152.hp1039631, r := 745360, t := 909319, hrt := by decide, hc1 := Block81152.hc11039631, hpExp := Block81152.hpExp1039631, ht := by decide },
  { original := ⟨81305, by norm_num⟩, p := 1039763, hp := Block81152.hp1039763, r := 53851, t := 254288, hrt := by decide, hc1 := Block81152.hc11039763, hpExp := Block81152.hpExp1039763, ht := by decide },
  { original := ⟨81306, by norm_num⟩, p := 1039769, hp := Block81152.hp1039769, r := 287571, t := 731708, hrt := by decide, hc1 := Block81152.hc11039769, hpExp := Block81152.hpExp1039769, ht := by decide },
  { original := ⟨81307, by norm_num⟩, p := 1039799, hp := Block81152.hp1039799, r := 272700, t := 280702, hrt := by decide, hc1 := Block81152.hc11039799, hpExp := Block81152.hpExp1039799, ht := by decide },
  { original := ⟨81308, by norm_num⟩, p := 1039817, hp := Block81152.hp1039817, r := 677262, t := 714025, hrt := by decide, hc1 := Block81152.hc11039817, hpExp := Block81152.hpExp1039817, ht := by decide },
  { original := ⟨81309, by norm_num⟩, p := 1039837, hp := Block81152.hp1039837, r := 471568, t := 860797, hrt := by decide, hc1 := Block81152.hc11039837, hpExp := Block81152.hpExp1039837, ht := by decide },
  { original := ⟨81310, by norm_num⟩, p := 1039837, hp := Block81152.hp1039837, r := 536939, t := 290698, hrt := by decide, hc1 := Block81152.hc11039837, hpExp := Block81152.hpExp1039837, ht := by decide },
  { original := ⟨81311, by norm_num⟩, p := 1039837, hp := Block81152.hp1039837, r := 619635, t := 928179, hrt := by decide, hc1 := Block81152.hc11039837, hpExp := Block81152.hpExp1039837, ht := by decide },
  { original := ⟨81312, by norm_num⟩, p := 1039897, hp := Block81152.hp1039897, r := 47221, t := 214890, hrt := by decide, hc1 := Block81152.hc11039897, hpExp := Block81152.hpExp1039897, ht := by decide },
  { original := ⟨81313, by norm_num⟩, p := 1039901, hp := Block81152.hp1039901, r := 61937, t := 234311, hrt := by decide, hc1 := Block81152.hc11039901, hpExp := Block81152.hpExp1039901, ht := by decide },
  { original := ⟨81314, by norm_num⟩, p := 1039901, hp := Block81152.hp1039901, r := 743329, t := 245619, hrt := by decide, hc1 := Block81152.hc11039901, hpExp := Block81152.hpExp1039901, ht := by decide },
  { original := ⟨81315, by norm_num⟩, p := 1039901, hp := Block81152.hp1039901, r := 950261, t := 559971, hrt := by decide, hc1 := Block81152.hc11039901, hpExp := Block81152.hpExp1039901, ht := by decide },
  { original := ⟨81316, by norm_num⟩, p := 1039943, hp := Block81152.hp1039943, r := 644562, t := 550224, hrt := by decide, hc1 := Block81152.hc11039943, hpExp := Block81152.hpExp1039943, ht := by decide },
  { original := ⟨81317, by norm_num⟩, p := 1039979, hp := Block81152.hp1039979, r := 842305, t := 782434, hrt := by decide, hc1 := Block81152.hc11039979, hpExp := Block81152.hpExp1039979, ht := by decide },
  { original := ⟨81318, by norm_num⟩, p := 1040021, hp := Block81152.hp1040021, r := 986612, t := 321803, hrt := by decide, hc1 := Block81152.hc11040021, hpExp := Block81152.hpExp1040021, ht := by decide },
  { original := ⟨81319, by norm_num⟩, p := 1040029, hp := Block81152.hp1040029, r := 887539, t := 48675, hrt := by decide, hc1 := Block81152.hc11040029, hpExp := Block81152.hpExp1040029, ht := by decide },
  { original := ⟨81320, by norm_num⟩, p := 1040051, hp := Block81152.hp1040051, r := 34635, t := 640564, hrt := by decide, hc1 := Block81152.hc11040051, hpExp := Block81152.hpExp1040051, ht := by decide },
  { original := ⟨81321, by norm_num⟩, p := 1040051, hp := Block81152.hp1040051, r := 778008, t := 148639, hrt := by decide, hc1 := Block81152.hc11040051, hpExp := Block81152.hpExp1040051, ht := by decide },
  { original := ⟨81322, by norm_num⟩, p := 1040051, hp := Block81152.hp1040051, r := 779231, t := 250848, hrt := by decide, hc1 := Block81152.hc11040051, hpExp := Block81152.hpExp1040051, ht := by decide },
  { original := ⟨81323, by norm_num⟩, p := 1040057, hp := Block81152.hp1040057, r := 345154, t := 852075, hrt := by decide, hc1 := Block81152.hc11040057, hpExp := Block81152.hpExp1040057, ht := by decide },
  { original := ⟨81324, by norm_num⟩, p := 1040059, hp := Block81152.hp1040059, r := 288143, t := 389530, hrt := by decide, hc1 := Block81152.hc11040059, hpExp := Block81152.hpExp1040059, ht := by decide },
  { original := ⟨81325, by norm_num⟩, p := 1040071, hp := Block81152.hp1040071, r := 237220, t := 335041, hrt := by decide, hc1 := Block81152.hc11040071, hpExp := Block81152.hpExp1040071, ht := by decide },
  { original := ⟨81326, by norm_num⟩, p := 1040071, hp := Block81152.hp1040071, r := 364121, t := 1024375, hrt := by decide, hc1 := Block81152.hc11040071, hpExp := Block81152.hpExp1040071, ht := by decide },
  { original := ⟨81327, by norm_num⟩, p := 1040071, hp := Block81152.hp1040071, r := 728175, t := 720726, hrt := by decide, hc1 := Block81152.hc11040071, hpExp := Block81152.hpExp1040071, ht := by decide },
  { original := ⟨81328, by norm_num⟩, p := 1040089, hp := Block81152.hp1040089, r := 979453, t := 47539, hrt := by decide, hc1 := Block81152.hc11040089, hpExp := Block81152.hpExp1040089, ht := by decide },
  { original := ⟨81329, by norm_num⟩, p := 1040093, hp := Block81152.hp1040093, r := 217821, t := 171811, hrt := by decide, hc1 := Block81152.hc11040093, hpExp := Block81152.hpExp1040093, ht := by decide },
  { original := ⟨81330, by norm_num⟩, p := 1040101, hp := Block81152.hp1040101, r := 165621, t := 303156, hrt := by decide, hc1 := Block81152.hc11040101, hpExp := Block81152.hpExp1040101, ht := by decide },
  { original := ⟨81331, by norm_num⟩, p := 1040113, hp := Block81152.hp1040113, r := 363822, t := 218454, hrt := by decide, hc1 := Block81152.hc11040113, hpExp := Block81152.hpExp1040113, ht := by decide },
  { original := ⟨81332, by norm_num⟩, p := 1040141, hp := Block81152.hp1040141, r := 678231, t := 864010, hrt := by decide, hc1 := Block81152.hc11040141, hpExp := Block81152.hpExp1040141, ht := by decide },
  { original := ⟨81333, by norm_num⟩, p := 1040161, hp := Block81152.hp1040161, r := 69611, t := 667681, hrt := by decide, hc1 := Block81152.hc11040161, hpExp := Block81152.hpExp1040161, ht := by decide },
  { original := ⟨81334, by norm_num⟩, p := 1040161, hp := Block81152.hp1040161, r := 540221, t := 117290, hrt := by decide, hc1 := Block81152.hc11040161, hpExp := Block81152.hpExp1040161, ht := by decide },
  { original := ⟨81335, by norm_num⟩, p := 1040161, hp := Block81152.hp1040161, r := 667608, t := 255190, hrt := by decide, hc1 := Block81152.hc11040161, hpExp := Block81152.hpExp1040161, ht := by decide },
  { original := ⟨81336, by norm_num⟩, p := 1040183, hp := Block81152.hp1040183, r := 40578, t := 995366, hrt := by decide, hc1 := Block81152.hc11040183, hpExp := Block81152.hpExp1040183, ht := by decide },
  { original := ⟨81337, by norm_num⟩, p := 1040183, hp := Block81152.hp1040183, r := 181162, t := 1030673, hrt := by decide, hc1 := Block81152.hc11040183, hpExp := Block81152.hpExp1040183, ht := by decide },
  { original := ⟨81338, by norm_num⟩, p := 1040183, hp := Block81152.hp1040183, r := 811063, t := 54327, hrt := by decide, hc1 := Block81152.hc11040183, hpExp := Block81152.hpExp1040183, ht := by decide },
  { original := ⟨81339, by norm_num⟩, p := 1040189, hp := Block81152.hp1040189, r := 736757, t := 364972, hrt := by decide, hc1 := Block81152.hc11040189, hpExp := Block81152.hpExp1040189, ht := by decide },
  { original := ⟨81340, by norm_num⟩, p := 1040191, hp := Block81152.hp1040191, r := 156425, t := 70462, hrt := by decide, hc1 := Block81152.hc11040191, hpExp := Block81152.hpExp1040191, ht := by decide },
  { original := ⟨81341, by norm_num⟩, p := 1040191, hp := Block81152.hp1040191, r := 167100, t := 720787, hrt := by decide, hc1 := Block81152.hc11040191, hpExp := Block81152.hpExp1040191, ht := by decide },
  { original := ⟨81342, by norm_num⟩, p := 1040191, hp := Block81152.hp1040191, r := 237530, t := 248942, hrt := by decide, hc1 := Block81152.hc11040191, hpExp := Block81152.hpExp1040191, ht := by decide },
  { original := ⟨81343, by norm_num⟩, p := 1040203, hp := Block81152.hp1040203, r := 297194, t := 173778, hrt := by decide, hc1 := Block81152.hc11040203, hpExp := Block81152.hpExp1040203, ht := by decide },
  { original := ⟨81344, by norm_num⟩, p := 1040311, hp := Block81152.hp1040311, r := 74847, t := 36241, hrt := by decide, hc1 := Block81152.hc11040311, hpExp := Block81152.hpExp1040311, ht := by decide },
  { original := ⟨81345, by norm_num⟩, p := 1040339, hp := Block81152.hp1040339, r := 899239, t := 121587, hrt := by decide, hc1 := Block81152.hc11040339, hpExp := Block81152.hpExp1040339, ht := by decide },
  { original := ⟨81346, by norm_num⟩, p := 1040371, hp := Block81152.hp1040371, r := 613440, t := 322992, hrt := by decide, hc1 := Block81152.hc11040371, hpExp := Block81152.hpExp1040371, ht := by decide },
  { original := ⟨81347, by norm_num⟩, p := 1040381, hp := Block81152.hp1040381, r := 749024, t := 522516, hrt := by decide, hc1 := Block81152.hc11040381, hpExp := Block81152.hpExp1040381, ht := by decide },
  { original := ⟨81348, by norm_num⟩, p := 1040387, hp := Block81152.hp1040387, r := 694298, t := 409049, hrt := by decide, hc1 := Block81152.hc11040387, hpExp := Block81152.hpExp1040387, ht := by decide },
  { original := ⟨81349, by norm_num⟩, p := 1040387, hp := Block81152.hp1040387, r := 731417, t := 704571, hrt := by decide, hc1 := Block81152.hc11040387, hpExp := Block81152.hpExp1040387, ht := by decide },
  { original := ⟨81350, by norm_num⟩, p := 1040387, hp := Block81152.hp1040387, r := 818787, t := 967154, hrt := by decide, hc1 := Block81152.hc11040387, hpExp := Block81152.hpExp1040387, ht := by decide },
  { original := ⟨81351, by norm_num⟩, p := 1040407, hp := Block81152.hp1040407, r := 54166, t := 304923, hrt := by decide, hc1 := Block81152.hc11040407, hpExp := Block81152.hpExp1040407, ht := by decide },
  { original := ⟨81352, by norm_num⟩, p := 1040411, hp := Block81152.hp1040411, r := 249716, t := 402257, hrt := by decide, hc1 := Block81152.hc11040411, hpExp := Block81152.hpExp1040411, ht := by decide },
  { original := ⟨81353, by norm_num⟩, p := 1040411, hp := Block81152.hp1040411, r := 387599, t := 89157, hrt := by decide, hc1 := Block81152.hc11040411, hpExp := Block81152.hpExp1040411, ht := by decide },
  { original := ⟨81354, by norm_num⟩, p := 1040411, hp := Block81152.hp1040411, r := 656021, t := 548997, hrt := by decide, hc1 := Block81152.hc11040411, hpExp := Block81152.hpExp1040411, ht := by decide },
  { original := ⟨81355, by norm_num⟩, p := 1040419, hp := Block81152.hp1040419, r := 616794, t := 301028, hrt := by decide, hc1 := Block81152.hc11040419, hpExp := Block81152.hpExp1040419, ht := by decide },
  { original := ⟨81356, by norm_num⟩, p := 1040447, hp := Block81152.hp1040447, r := 207285, t := 931562, hrt := by decide, hc1 := Block81152.hc11040447, hpExp := Block81152.hpExp1040447, ht := by decide },
  { original := ⟨81357, by norm_num⟩, p := 1040483, hp := Block81152.hp1040483, r := 631223, t := 468517, hrt := by decide, hc1 := Block81152.hc11040483, hpExp := Block81152.hpExp1040483, ht := by decide },
  { original := ⟨81358, by norm_num⟩, p := 1040489, hp := Block81152.hp1040489, r := 365554, t := 603883, hrt := by decide, hc1 := Block81152.hc11040489, hpExp := Block81152.hpExp1040489, ht := by decide },
  { original := ⟨81359, by norm_num⟩, p := 1040489, hp := Block81152.hp1040489, r := 592462, t := 835153, hrt := by decide, hc1 := Block81152.hc11040489, hpExp := Block81152.hpExp1040489, ht := by decide },
  { original := ⟨81360, by norm_num⟩, p := 1040489, hp := Block81152.hp1040489, r := 933114, t := 641942, hrt := by decide, hc1 := Block81152.hc11040489, hpExp := Block81152.hpExp1040489, ht := by decide },
  { original := ⟨81361, by norm_num⟩, p := 1040503, hp := Block81152.hp1040503, r := 1029226, t := 1022401, hrt := by decide, hc1 := Block81152.hc11040503, hpExp := Block81152.hpExp1040503, ht := by decide },
  { original := ⟨81362, by norm_num⟩, p := 1040531, hp := Block81152.hp1040531, r := 319442, t := 508490, hrt := by decide, hc1 := Block81152.hc11040531, hpExp := Block81152.hpExp1040531, ht := by decide },
  { original := ⟨81363, by norm_num⟩, p := 1040563, hp := Block81152.hp1040563, r := 164375, t := 71131, hrt := by decide, hc1 := Block81152.hc11040563, hpExp := Block81152.hpExp1040563, ht := by decide },
  { original := ⟨81364, by norm_num⟩, p := 1040579, hp := Block81152.hp1040579, r := 131660, t := 286092, hrt := by decide, hc1 := Block81152.hc11040579, hpExp := Block81152.hpExp1040579, ht := by decide },
  { original := ⟨81365, by norm_num⟩, p := 1040581, hp := Block81152.hp1040581, r := 61679, t := 490678, hrt := by decide, hc1 := Block81152.hc11040581, hpExp := Block81152.hpExp1040581, ht := by decide },
  { original := ⟨81366, by norm_num⟩, p := 1040597, hp := Block81152.hp1040597, r := 127786, t := 582521, hrt := by decide, hc1 := Block81152.hc11040597, hpExp := Block81152.hpExp1040597, ht := by decide },
  { original := ⟨81367, by norm_num⟩, p := 1040659, hp := Block81152.hp1040659, r := 336600, t := 251240, hrt := by decide, hc1 := Block81152.hc11040659, hpExp := Block81152.hpExp1040659, ht := by decide },
  { original := ⟨81368, by norm_num⟩, p := 1040671, hp := Block81152.hp1040671, r := 30894, t := 114512, hrt := by decide, hc1 := Block81152.hc11040671, hpExp := Block81152.hpExp1040671, ht := by decide },
  { original := ⟨81369, by norm_num⟩, p := 1040717, hp := Block81152.hp1040717, r := 137967, t := 695732, hrt := by decide, hc1 := Block81152.hc11040717, hpExp := Block81152.hpExp1040717, ht := by decide },
  { original := ⟨81370, by norm_num⟩, p := 1040717, hp := Block81152.hp1040717, r := 193325, t := 320332, hrt := by decide, hc1 := Block81152.hc11040717, hpExp := Block81152.hpExp1040717, ht := by decide },
  { original := ⟨81371, by norm_num⟩, p := 1040717, hp := Block81152.hp1040717, r := 416721, t := 24653, hrt := by decide, hc1 := Block81152.hc11040717, hpExp := Block81152.hpExp1040717, ht := by decide },
  { original := ⟨81372, by norm_num⟩, p := 1040731, hp := Block81152.hp1040731, r := 35234, t := 597966, hrt := by decide, hc1 := Block81152.hc11040731, hpExp := Block81152.hpExp1040731, ht := by decide },
  { original := ⟨81373, by norm_num⟩, p := 1040749, hp := Block81152.hp1040749, r := 543207, t := 122558, hrt := by decide, hc1 := Block81152.hc11040749, hpExp := Block81152.hpExp1040749, ht := by decide },
  { original := ⟨81374, by norm_num⟩, p := 1040777, hp := Block81152.hp1040777, r := 180694, t := 84303, hrt := by decide, hc1 := Block81152.hc11040777, hpExp := Block81152.hpExp1040777, ht := by decide },
  { original := ⟨81375, by norm_num⟩, p := 1040779, hp := Block81152.hp1040779, r := 479310, t := 611014, hrt := by decide, hc1 := Block81152.hc11040779, hpExp := Block81152.hpExp1040779, ht := by decide },
  { original := ⟨81376, by norm_num⟩, p := 1040779, hp := Block81152.hp1040779, r := 506256, t := 215872, hrt := by decide, hc1 := Block81152.hc11040779, hpExp := Block81152.hpExp1040779, ht := by decide },
  { original := ⟨81377, by norm_num⟩, p := 1040779, hp := Block81152.hp1040779, r := 620098, t := 213893, hrt := by decide, hc1 := Block81152.hc11040779, hpExp := Block81152.hpExp1040779, ht := by decide },
  { original := ⟨81378, by norm_num⟩, p := 1040783, hp := Block81152.hp1040783, r := 133627, t := 830506, hrt := by decide, hc1 := Block81152.hc11040783, hpExp := Block81152.hpExp1040783, ht := by decide },
  { original := ⟨81379, by norm_num⟩, p := 1040807, hp := Block81152.hp1040807, r := 351421, t := 344801, hrt := by decide, hc1 := Block81152.hc11040807, hpExp := Block81152.hpExp1040807, ht := by decide },
  { original := ⟨81380, by norm_num⟩, p := 1040813, hp := Block81152.hp1040813, r := 53375, t := 902937, hrt := by decide, hc1 := Block81152.hc11040813, hpExp := Block81152.hpExp1040813, ht := by decide },
  { original := ⟨81381, by norm_num⟩, p := 1040821, hp := Block81152.hp1040821, r := 702480, t := 125458, hrt := by decide, hc1 := Block81152.hc11040821, hpExp := Block81152.hpExp1040821, ht := by decide },
  { original := ⟨81382, by norm_num⟩, p := 1040827, hp := Block81152.hp1040827, r := 976139, t := 613541, hrt := by decide, hc1 := Block81152.hc11040827, hpExp := Block81152.hpExp1040827, ht := by decide },
  { original := ⟨81383, by norm_num⟩, p := 1040833, hp := Block81152.hp1040833, r := 2757, t := 702146, hrt := by decide, hc1 := Block81152.hc11040833, hpExp := Block81152.hpExp1040833, ht := by decide },
  { original := ⟨81384, by norm_num⟩, p := 1040833, hp := Block81152.hp1040833, r := 108248, t := 143949, hrt := by decide, hc1 := Block81152.hc11040833, hpExp := Block81152.hpExp1040833, ht := by decide },
  { original := ⟨81385, by norm_num⟩, p := 1040833, hp := Block81152.hp1040833, r := 418673, t := 194738, hrt := by decide, hc1 := Block81152.hc11040833, hpExp := Block81152.hpExp1040833, ht := by decide },
  { original := ⟨81386, by norm_num⟩, p := 1040857, hp := Block81152.hp1040857, r := 854042, t := 429742, hrt := by decide, hc1 := Block81152.hc11040857, hpExp := Block81152.hpExp1040857, ht := by decide },
  { original := ⟨81387, by norm_num⟩, p := 1040873, hp := Block81152.hp1040873, r := 663007, t := 685236, hrt := by decide, hc1 := Block81152.hc11040873, hpExp := Block81152.hpExp1040873, ht := by decide },
  { original := ⟨81388, by norm_num⟩, p := 1040891, hp := Block81152.hp1040891, r := 611022, t := 441568, hrt := by decide, hc1 := Block81152.hc11040891, hpExp := Block81152.hpExp1040891, ht := by decide },
  { original := ⟨81389, by norm_num⟩, p := 1040899, hp := Block81152.hp1040899, r := 353746, t := 169009, hrt := by decide, hc1 := Block81152.hc11040899, hpExp := Block81152.hpExp1040899, ht := by decide },
  { original := ⟨81390, by norm_num⟩, p := 1040929, hp := Block81152.hp1040929, r := 736528, t := 148865, hrt := by decide, hc1 := Block81152.hc11040929, hpExp := Block81152.hpExp1040929, ht := by decide },
  { original := ⟨81391, by norm_num⟩, p := 1040959, hp := Block81152.hp1040959, r := 403766, t := 724312, hrt := by decide, hc1 := Block81152.hc11040959, hpExp := Block81152.hpExp1040959, ht := by decide },
  { original := ⟨81392, by norm_num⟩, p := 1040989, hp := Block81152.hp1040989, r := 119140, t := 404674, hrt := by decide, hc1 := Block81152.hc11040989, hpExp := Block81152.hpExp1040989, ht := by decide },
  { original := ⟨81393, by norm_num⟩, p := 1040989, hp := Block81152.hp1040989, r := 490749, t := 1038430, hrt := by decide, hc1 := Block81152.hc11040989, hpExp := Block81152.hpExp1040989, ht := by decide },
  { original := ⟨81394, by norm_num⟩, p := 1040989, hp := Block81152.hp1040989, r := 530144, t := 638874, hrt := by decide, hc1 := Block81152.hc11040989, hpExp := Block81152.hpExp1040989, ht := by decide },
  { original := ⟨81395, by norm_num⟩, p := 1041041, hp := Block81152.hp1041041, r := 715850, t := 383217, hrt := by decide, hc1 := Block81152.hc11041041, hpExp := Block81152.hpExp1041041, ht := by decide },
  { original := ⟨81396, by norm_num⟩, p := 1041083, hp := Block81152.hp1041083, r := 369910, t := 494808, hrt := by decide, hc1 := Block81152.hc11041083, hpExp := Block81152.hpExp1041083, ht := by decide },
  { original := ⟨81397, by norm_num⟩, p := 1041109, hp := Block81152.hp1041109, r := 615851, t := 41800, hrt := by decide, hc1 := Block81152.hc11041109, hpExp := Block81152.hpExp1041109, ht := by decide },
  { original := ⟨81398, by norm_num⟩, p := 1041119, hp := Block81152.hp1041119, r := 17025, t := 429322, hrt := by decide, hc1 := Block81152.hc11041119, hpExp := Block81152.hpExp1041119, ht := by decide },
  { original := ⟨81399, by norm_num⟩, p := 1041121, hp := Block81152.hp1041121, r := 728204, t := 521437, hrt := by decide, hc1 := Block81152.hc11041121, hpExp := Block81152.hpExp1041121, ht := by decide },
  { original := ⟨81400, by norm_num⟩, p := 1041121, hp := Block81152.hp1041121, r := 855298, t := 353103, hrt := by decide, hc1 := Block81152.hc11041121, hpExp := Block81152.hpExp1041121, ht := by decide },
  { original := ⟨81401, by norm_num⟩, p := 1041121, hp := Block81152.hp1041121, r := 989729, t := 166581, hrt := by decide, hc1 := Block81152.hc11041121, hpExp := Block81152.hpExp1041121, ht := by decide },
  { original := ⟨81402, by norm_num⟩, p := 1041127, hp := Block81152.hp1041127, r := 49218, t := 103702, hrt := by decide, hc1 := Block81152.hc11041127, hpExp := Block81152.hpExp1041127, ht := by decide },
  { original := ⟨81403, by norm_num⟩, p := 1041127, hp := Block81152.hp1041127, r := 175644, t := 515550, hrt := by decide, hc1 := Block81152.hc11041127, hpExp := Block81152.hpExp1041127, ht := by decide },
  { original := ⟨81404, by norm_num⟩, p := 1041127, hp := Block81152.hp1041127, r := 473119, t := 421875, hrt := by decide, hc1 := Block81152.hc11041127, hpExp := Block81152.hpExp1041127, ht := by decide },
  { original := ⟨81405, by norm_num⟩, p := 1041137, hp := Block81152.hp1041137, r := 322752, t := 404822, hrt := by decide, hc1 := Block81152.hc11041137, hpExp := Block81152.hpExp1041137, ht := by decide },
  { original := ⟨81406, by norm_num⟩, p := 1041149, hp := Block81152.hp1041149, r := 598409, t := 755094, hrt := by decide, hc1 := Block81152.hc11041149, hpExp := Block81152.hpExp1041149, ht := by decide },
  { original := ⟨81407, by norm_num⟩, p := 1041149, hp := Block81152.hp1041149, r := 757800, t := 365865, hrt := by decide, hc1 := Block81152.hc11041149, hpExp := Block81152.hpExp1041149, ht := by decide },
  { original := ⟨81408, by norm_num⟩, p := 1041149, hp := Block81152.hp1041149, r := 874506, t := 961339, hrt := by decide, hc1 := Block81152.hc11041149, hpExp := Block81152.hpExp1041149, ht := by decide },
  { original := ⟨81409, by norm_num⟩, p := 1041163, hp := Block81152.hp1041163, r := 842808, t := 171759, hrt := by decide, hc1 := Block81152.hc11041163, hpExp := Block81152.hpExp1041163, ht := by decide },
  { original := ⟨81410, by norm_num⟩, p := 1041167, hp := Block81152.hp1041167, r := 138089, t := 237555, hrt := by decide, hc1 := Block81152.hc11041167, hpExp := Block81152.hpExp1041167, ht := by decide },
  { original := ⟨81411, by norm_num⟩, p := 1041167, hp := Block81152.hp1041167, r := 744372, t := 945280, hrt := by decide, hc1 := Block81152.hc11041167, hpExp := Block81152.hpExp1041167, ht := by decide },
  { original := ⟨81412, by norm_num⟩, p := 1041167, hp := Block81152.hp1041167, r := 766160, t := 899499, hrt := by decide, hc1 := Block81152.hc11041167, hpExp := Block81152.hpExp1041167, ht := by decide },
  { original := ⟨81413, by norm_num⟩, p := 1041223, hp := Block81152.hp1041223, r := 695951, t := 721229, hrt := by decide, hc1 := Block81152.hc11041223, hpExp := Block81152.hpExp1041223, ht := by decide },
  { original := ⟨81414, by norm_num⟩, p := 1041253, hp := Block81152.hp1041253, r := 569089, t := 151621, hrt := by decide, hc1 := Block81152.hc11041253, hpExp := Block81152.hpExp1041253, ht := by decide },
  { original := ⟨81415, by norm_num⟩, p := 1041283, hp := Block81152.hp1041283, r := 124527, t := 238656, hrt := by decide, hc1 := Block81152.hc11041283, hpExp := Block81152.hpExp1041283, ht := by decide },
  { original := ⟨81416, by norm_num⟩, p := 1041283, hp := Block81152.hp1041283, r := 244757, t := 287623, hrt := by decide, hc1 := Block81152.hc11041283, hpExp := Block81152.hpExp1041283, ht := by decide },
  { original := ⟨81417, by norm_num⟩, p := 1041283, hp := Block81152.hp1041283, r := 646031, t := 515004, hrt := by decide, hc1 := Block81152.hc11041283, hpExp := Block81152.hpExp1041283, ht := by decide },
  { original := ⟨81418, by norm_num⟩, p := 1041307, hp := Block81152.hp1041307, r := 728433, t := 862477, hrt := by decide, hc1 := Block81152.hc11041307, hpExp := Block81152.hpExp1041307, ht := by decide },
  { original := ⟨81419, by norm_num⟩, p := 1041311, hp := Block81152.hp1041311, r := 130207, t := 355505, hrt := by decide, hc1 := Block81152.hc11041311, hpExp := Block81152.hpExp1041311, ht := by decide },
  { original := ⟨81420, by norm_num⟩, p := 1041311, hp := Block81152.hp1041311, r := 333167, t := 908129, hrt := by decide, hc1 := Block81152.hc11041311, hpExp := Block81152.hpExp1041311, ht := by decide },
  { original := ⟨81421, by norm_num⟩, p := 1041311, hp := Block81152.hp1041311, r := 539328, t := 818988, hrt := by decide, hc1 := Block81152.hc11041311, hpExp := Block81152.hpExp1041311, ht := by decide },
  { original := ⟨81422, by norm_num⟩, p := 1041317, hp := Block81152.hp1041317, r := 285258, t := 435445, hrt := by decide, hc1 := Block81152.hc11041317, hpExp := Block81152.hpExp1041317, ht := by decide },
  { original := ⟨81423, by norm_num⟩, p := 1041317, hp := Block81152.hp1041317, r := 505153, t := 966996, hrt := by decide, hc1 := Block81152.hc11041317, hpExp := Block81152.hpExp1041317, ht := by decide },
  { original := ⟨81424, by norm_num⟩, p := 1041317, hp := Block81152.hp1041317, r := 702402, t := 680193, hrt := by decide, hc1 := Block81152.hc11041317, hpExp := Block81152.hpExp1041317, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime81152 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert81152 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert81152_original : CertSeq 81152 cert81152 := by intro i; fin_cases i <;> rfl

theorem cert81152_rawRoot (i : Fin 256) : rawEval (cert81152 i).p (cert81152 i).r = 0 := by
  exact cert_rawRoot (cert81152 i)

@[simp] theorem prime81152_absNorm (i : Fin 256) :
    (prime81152 i).asIdeal.absNorm = (cert81152 i).p := by
  simp [prime81152]

@[simp] theorem prime81152_inertiaDeg (i : Fin 256) :
    (prime81152 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime81152]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert81152_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert81152_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81152_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81152_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
