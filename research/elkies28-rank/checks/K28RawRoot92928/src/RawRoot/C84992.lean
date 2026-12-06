import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block84992
theorem hp1090841 : Nat.Prime 1090841 := by norm_num
theorem hc11090841 : (K28Cubic.c1 : ZMod 1090841) ≠ 0 := by decide
theorem hpExp1090841 : ¬ 1090841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090849 : Nat.Prime 1090849 := by norm_num
theorem hc11090849 : (K28Cubic.c1 : ZMod 1090849) ≠ 0 := by decide
theorem hpExp1090849 : ¬ 1090849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090877 : Nat.Prime 1090877 := by norm_num
theorem hc11090877 : (K28Cubic.c1 : ZMod 1090877) ≠ 0 := by decide
theorem hpExp1090877 : ¬ 1090877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090883 : Nat.Prime 1090883 := by norm_num
theorem hc11090883 : (K28Cubic.c1 : ZMod 1090883) ≠ 0 := by decide
theorem hpExp1090883 : ¬ 1090883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090889 : Nat.Prime 1090889 := by norm_num
theorem hc11090889 : (K28Cubic.c1 : ZMod 1090889) ≠ 0 := by decide
theorem hpExp1090889 : ¬ 1090889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090891 : Nat.Prime 1090891 := by norm_num
theorem hc11090891 : (K28Cubic.c1 : ZMod 1090891) ≠ 0 := by decide
theorem hpExp1090891 : ¬ 1090891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090897 : Nat.Prime 1090897 := by norm_num
theorem hc11090897 : (K28Cubic.c1 : ZMod 1090897) ≠ 0 := by decide
theorem hpExp1090897 : ¬ 1090897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090909 : Nat.Prime 1090909 := by norm_num
theorem hc11090909 : (K28Cubic.c1 : ZMod 1090909) ≠ 0 := by decide
theorem hpExp1090909 : ¬ 1090909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090919 : Nat.Prime 1090919 := by norm_num
theorem hc11090919 : (K28Cubic.c1 : ZMod 1090919) ≠ 0 := by decide
theorem hpExp1090919 : ¬ 1090919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090927 : Nat.Prime 1090927 := by norm_num
theorem hc11090927 : (K28Cubic.c1 : ZMod 1090927) ≠ 0 := by decide
theorem hpExp1090927 : ¬ 1090927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090937 : Nat.Prime 1090937 := by norm_num
theorem hc11090937 : (K28Cubic.c1 : ZMod 1090937) ≠ 0 := by decide
theorem hpExp1090937 : ¬ 1090937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090939 : Nat.Prime 1090939 := by norm_num
theorem hc11090939 : (K28Cubic.c1 : ZMod 1090939) ≠ 0 := by decide
theorem hpExp1090939 : ¬ 1090939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090949 : Nat.Prime 1090949 := by norm_num
theorem hc11090949 : (K28Cubic.c1 : ZMod 1090949) ≠ 0 := by decide
theorem hpExp1090949 : ¬ 1090949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090963 : Nat.Prime 1090963 := by norm_num
theorem hc11090963 : (K28Cubic.c1 : ZMod 1090963) ≠ 0 := by decide
theorem hpExp1090963 : ¬ 1090963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090967 : Nat.Prime 1090967 := by norm_num
theorem hc11090967 : (K28Cubic.c1 : ZMod 1090967) ≠ 0 := by decide
theorem hpExp1090967 : ¬ 1090967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1090997 : Nat.Prime 1090997 := by norm_num
theorem hc11090997 : (K28Cubic.c1 : ZMod 1090997) ≠ 0 := by decide
theorem hpExp1090997 : ¬ 1090997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1090997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091021 : Nat.Prime 1091021 := by norm_num
theorem hc11091021 : (K28Cubic.c1 : ZMod 1091021) ≠ 0 := by decide
theorem hpExp1091021 : ¬ 1091021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091033 : Nat.Prime 1091033 := by norm_num
theorem hc11091033 : (K28Cubic.c1 : ZMod 1091033) ≠ 0 := by decide
theorem hpExp1091033 : ¬ 1091033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091047 : Nat.Prime 1091047 := by norm_num
theorem hc11091047 : (K28Cubic.c1 : ZMod 1091047) ≠ 0 := by decide
theorem hpExp1091047 : ¬ 1091047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091053 : Nat.Prime 1091053 := by norm_num
theorem hc11091053 : (K28Cubic.c1 : ZMod 1091053) ≠ 0 := by decide
theorem hpExp1091053 : ¬ 1091053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091063 : Nat.Prime 1091063 := by norm_num
theorem hc11091063 : (K28Cubic.c1 : ZMod 1091063) ≠ 0 := by decide
theorem hpExp1091063 : ¬ 1091063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091071 : Nat.Prime 1091071 := by norm_num
theorem hc11091071 : (K28Cubic.c1 : ZMod 1091071) ≠ 0 := by decide
theorem hpExp1091071 : ¬ 1091071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091119 : Nat.Prime 1091119 := by norm_num
theorem hc11091119 : (K28Cubic.c1 : ZMod 1091119) ≠ 0 := by decide
theorem hpExp1091119 : ¬ 1091119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091147 : Nat.Prime 1091147 := by norm_num
theorem hc11091147 : (K28Cubic.c1 : ZMod 1091147) ≠ 0 := by decide
theorem hpExp1091147 : ¬ 1091147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091159 : Nat.Prime 1091159 := by norm_num
theorem hc11091159 : (K28Cubic.c1 : ZMod 1091159) ≠ 0 := by decide
theorem hpExp1091159 : ¬ 1091159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091177 : Nat.Prime 1091177 := by norm_num
theorem hc11091177 : (K28Cubic.c1 : ZMod 1091177) ≠ 0 := by decide
theorem hpExp1091177 : ¬ 1091177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091219 : Nat.Prime 1091219 := by norm_num
theorem hc11091219 : (K28Cubic.c1 : ZMod 1091219) ≠ 0 := by decide
theorem hpExp1091219 : ¬ 1091219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091239 : Nat.Prime 1091239 := by norm_num
theorem hc11091239 : (K28Cubic.c1 : ZMod 1091239) ≠ 0 := by decide
theorem hpExp1091239 : ¬ 1091239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091243 : Nat.Prime 1091243 := by norm_num
theorem hc11091243 : (K28Cubic.c1 : ZMod 1091243) ≠ 0 := by decide
theorem hpExp1091243 : ¬ 1091243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091257 : Nat.Prime 1091257 := by norm_num
theorem hc11091257 : (K28Cubic.c1 : ZMod 1091257) ≠ 0 := by decide
theorem hpExp1091257 : ¬ 1091257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091263 : Nat.Prime 1091263 := by norm_num
theorem hc11091263 : (K28Cubic.c1 : ZMod 1091263) ≠ 0 := by decide
theorem hpExp1091263 : ¬ 1091263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091269 : Nat.Prime 1091269 := by norm_num
theorem hc11091269 : (K28Cubic.c1 : ZMod 1091269) ≠ 0 := by decide
theorem hpExp1091269 : ¬ 1091269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091273 : Nat.Prime 1091273 := by norm_num
theorem hc11091273 : (K28Cubic.c1 : ZMod 1091273) ≠ 0 := by decide
theorem hpExp1091273 : ¬ 1091273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091329 : Nat.Prime 1091329 := by norm_num
theorem hc11091329 : (K28Cubic.c1 : ZMod 1091329) ≠ 0 := by decide
theorem hpExp1091329 : ¬ 1091329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091339 : Nat.Prime 1091339 := by norm_num
theorem hc11091339 : (K28Cubic.c1 : ZMod 1091339) ≠ 0 := by decide
theorem hpExp1091339 : ¬ 1091339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091381 : Nat.Prime 1091381 := by norm_num
theorem hc11091381 : (K28Cubic.c1 : ZMod 1091381) ≠ 0 := by decide
theorem hpExp1091381 : ¬ 1091381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091399 : Nat.Prime 1091399 := by norm_num
theorem hc11091399 : (K28Cubic.c1 : ZMod 1091399) ≠ 0 := by decide
theorem hpExp1091399 : ¬ 1091399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091459 : Nat.Prime 1091459 := by norm_num
theorem hc11091459 : (K28Cubic.c1 : ZMod 1091459) ≠ 0 := by decide
theorem hpExp1091459 : ¬ 1091459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091471 : Nat.Prime 1091471 := by norm_num
theorem hc11091471 : (K28Cubic.c1 : ZMod 1091471) ≠ 0 := by decide
theorem hpExp1091471 : ¬ 1091471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091477 : Nat.Prime 1091477 := by norm_num
theorem hc11091477 : (K28Cubic.c1 : ZMod 1091477) ≠ 0 := by decide
theorem hpExp1091477 : ¬ 1091477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091509 : Nat.Prime 1091509 := by norm_num
theorem hc11091509 : (K28Cubic.c1 : ZMod 1091509) ≠ 0 := by decide
theorem hpExp1091509 : ¬ 1091509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091549 : Nat.Prime 1091549 := by norm_num
theorem hc11091549 : (K28Cubic.c1 : ZMod 1091549) ≠ 0 := by decide
theorem hpExp1091549 : ¬ 1091549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091551 : Nat.Prime 1091551 := by norm_num
theorem hc11091551 : (K28Cubic.c1 : ZMod 1091551) ≠ 0 := by decide
theorem hpExp1091551 : ¬ 1091551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091581 : Nat.Prime 1091581 := by norm_num
theorem hc11091581 : (K28Cubic.c1 : ZMod 1091581) ≠ 0 := by decide
theorem hpExp1091581 : ¬ 1091581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091591 : Nat.Prime 1091591 := by norm_num
theorem hc11091591 : (K28Cubic.c1 : ZMod 1091591) ≠ 0 := by decide
theorem hpExp1091591 : ¬ 1091591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091609 : Nat.Prime 1091609 := by norm_num
theorem hc11091609 : (K28Cubic.c1 : ZMod 1091609) ≠ 0 := by decide
theorem hpExp1091609 : ¬ 1091609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091617 : Nat.Prime 1091617 := by norm_num
theorem hc11091617 : (K28Cubic.c1 : ZMod 1091617) ≠ 0 := by decide
theorem hpExp1091617 : ¬ 1091617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091659 : Nat.Prime 1091659 := by norm_num
theorem hc11091659 : (K28Cubic.c1 : ZMod 1091659) ≠ 0 := by decide
theorem hpExp1091659 : ¬ 1091659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091663 : Nat.Prime 1091663 := by norm_num
theorem hc11091663 : (K28Cubic.c1 : ZMod 1091663) ≠ 0 := by decide
theorem hpExp1091663 : ¬ 1091663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091681 : Nat.Prime 1091681 := by norm_num
theorem hc11091681 : (K28Cubic.c1 : ZMod 1091681) ≠ 0 := by decide
theorem hpExp1091681 : ¬ 1091681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091687 : Nat.Prime 1091687 := by norm_num
theorem hc11091687 : (K28Cubic.c1 : ZMod 1091687) ≠ 0 := by decide
theorem hpExp1091687 : ¬ 1091687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091729 : Nat.Prime 1091729 := by norm_num
theorem hc11091729 : (K28Cubic.c1 : ZMod 1091729) ≠ 0 := by decide
theorem hpExp1091729 : ¬ 1091729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091731 : Nat.Prime 1091731 := by norm_num
theorem hc11091731 : (K28Cubic.c1 : ZMod 1091731) ≠ 0 := by decide
theorem hpExp1091731 : ¬ 1091731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091737 : Nat.Prime 1091737 := by norm_num
theorem hc11091737 : (K28Cubic.c1 : ZMod 1091737) ≠ 0 := by decide
theorem hpExp1091737 : ¬ 1091737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091749 : Nat.Prime 1091749 := by norm_num
theorem hc11091749 : (K28Cubic.c1 : ZMod 1091749) ≠ 0 := by decide
theorem hpExp1091749 : ¬ 1091749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091777 : Nat.Prime 1091777 := by norm_num
theorem hc11091777 : (K28Cubic.c1 : ZMod 1091777) ≠ 0 := by decide
theorem hpExp1091777 : ¬ 1091777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091837 : Nat.Prime 1091837 := by norm_num
theorem hc11091837 : (K28Cubic.c1 : ZMod 1091837) ≠ 0 := by decide
theorem hpExp1091837 : ¬ 1091837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091843 : Nat.Prime 1091843 := by norm_num
theorem hc11091843 : (K28Cubic.c1 : ZMod 1091843) ≠ 0 := by decide
theorem hpExp1091843 : ¬ 1091843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091863 : Nat.Prime 1091863 := by norm_num
theorem hc11091863 : (K28Cubic.c1 : ZMod 1091863) ≠ 0 := by decide
theorem hpExp1091863 : ¬ 1091863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091869 : Nat.Prime 1091869 := by norm_num
theorem hc11091869 : (K28Cubic.c1 : ZMod 1091869) ≠ 0 := by decide
theorem hpExp1091869 : ¬ 1091869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091887 : Nat.Prime 1091887 := by norm_num
theorem hc11091887 : (K28Cubic.c1 : ZMod 1091887) ≠ 0 := by decide
theorem hpExp1091887 : ¬ 1091887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091917 : Nat.Prime 1091917 := by norm_num
theorem hc11091917 : (K28Cubic.c1 : ZMod 1091917) ≠ 0 := by decide
theorem hpExp1091917 : ¬ 1091917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091957 : Nat.Prime 1091957 := by norm_num
theorem hc11091957 : (K28Cubic.c1 : ZMod 1091957) ≠ 0 := by decide
theorem hpExp1091957 : ¬ 1091957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1091983 : Nat.Prime 1091983 := by norm_num
theorem hc11091983 : (K28Cubic.c1 : ZMod 1091983) ≠ 0 := by decide
theorem hpExp1091983 : ¬ 1091983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092019 : Nat.Prime 1092019 := by norm_num
theorem hc11092019 : (K28Cubic.c1 : ZMod 1092019) ≠ 0 := by decide
theorem hpExp1092019 : ¬ 1092019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092023 : Nat.Prime 1092023 := by norm_num
theorem hc11092023 : (K28Cubic.c1 : ZMod 1092023) ≠ 0 := by decide
theorem hpExp1092023 : ¬ 1092023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092041 : Nat.Prime 1092041 := by norm_num
theorem hc11092041 : (K28Cubic.c1 : ZMod 1092041) ≠ 0 := by decide
theorem hpExp1092041 : ¬ 1092041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092043 : Nat.Prime 1092043 := by norm_num
theorem hc11092043 : (K28Cubic.c1 : ZMod 1092043) ≠ 0 := by decide
theorem hpExp1092043 : ¬ 1092043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092061 : Nat.Prime 1092061 := by norm_num
theorem hc11092061 : (K28Cubic.c1 : ZMod 1092061) ≠ 0 := by decide
theorem hpExp1092061 : ¬ 1092061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092103 : Nat.Prime 1092103 := by norm_num
theorem hc11092103 : (K28Cubic.c1 : ZMod 1092103) ≠ 0 := by decide
theorem hpExp1092103 : ¬ 1092103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092107 : Nat.Prime 1092107 := by norm_num
theorem hc11092107 : (K28Cubic.c1 : ZMod 1092107) ≠ 0 := by decide
theorem hpExp1092107 : ¬ 1092107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092127 : Nat.Prime 1092127 := by norm_num
theorem hc11092127 : (K28Cubic.c1 : ZMod 1092127) ≠ 0 := by decide
theorem hpExp1092127 : ¬ 1092127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092137 : Nat.Prime 1092137 := by norm_num
theorem hc11092137 : (K28Cubic.c1 : ZMod 1092137) ≠ 0 := by decide
theorem hpExp1092137 : ¬ 1092137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092151 : Nat.Prime 1092151 := by norm_num
theorem hc11092151 : (K28Cubic.c1 : ZMod 1092151) ≠ 0 := by decide
theorem hpExp1092151 : ¬ 1092151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092163 : Nat.Prime 1092163 := by norm_num
theorem hc11092163 : (K28Cubic.c1 : ZMod 1092163) ≠ 0 := by decide
theorem hpExp1092163 : ¬ 1092163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092173 : Nat.Prime 1092173 := by norm_num
theorem hc11092173 : (K28Cubic.c1 : ZMod 1092173) ≠ 0 := by decide
theorem hpExp1092173 : ¬ 1092173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092181 : Nat.Prime 1092181 := by norm_num
theorem hc11092181 : (K28Cubic.c1 : ZMod 1092181) ≠ 0 := by decide
theorem hpExp1092181 : ¬ 1092181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092191 : Nat.Prime 1092191 := by norm_num
theorem hc11092191 : (K28Cubic.c1 : ZMod 1092191) ≠ 0 := by decide
theorem hpExp1092191 : ¬ 1092191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092209 : Nat.Prime 1092209 := by norm_num
theorem hc11092209 : (K28Cubic.c1 : ZMod 1092209) ≠ 0 := by decide
theorem hpExp1092209 : ¬ 1092209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092229 : Nat.Prime 1092229 := by norm_num
theorem hc11092229 : (K28Cubic.c1 : ZMod 1092229) ≠ 0 := by decide
theorem hpExp1092229 : ¬ 1092229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092283 : Nat.Prime 1092283 := by norm_num
theorem hc11092283 : (K28Cubic.c1 : ZMod 1092283) ≠ 0 := by decide
theorem hpExp1092283 : ¬ 1092283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092307 : Nat.Prime 1092307 := by norm_num
theorem hc11092307 : (K28Cubic.c1 : ZMod 1092307) ≠ 0 := by decide
theorem hpExp1092307 : ¬ 1092307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092337 : Nat.Prime 1092337 := by norm_num
theorem hc11092337 : (K28Cubic.c1 : ZMod 1092337) ≠ 0 := by decide
theorem hpExp1092337 : ¬ 1092337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092349 : Nat.Prime 1092349 := by norm_num
theorem hc11092349 : (K28Cubic.c1 : ZMod 1092349) ≠ 0 := by decide
theorem hpExp1092349 : ¬ 1092349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092353 : Nat.Prime 1092353 := by norm_num
theorem hc11092353 : (K28Cubic.c1 : ZMod 1092353) ≠ 0 := by decide
theorem hpExp1092353 : ¬ 1092353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092361 : Nat.Prime 1092361 := by norm_num
theorem hc11092361 : (K28Cubic.c1 : ZMod 1092361) ≠ 0 := by decide
theorem hpExp1092361 : ¬ 1092361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092373 : Nat.Prime 1092373 := by norm_num
theorem hc11092373 : (K28Cubic.c1 : ZMod 1092373) ≠ 0 := by decide
theorem hpExp1092373 : ¬ 1092373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092379 : Nat.Prime 1092379 := by norm_num
theorem hc11092379 : (K28Cubic.c1 : ZMod 1092379) ≠ 0 := by decide
theorem hpExp1092379 : ¬ 1092379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092389 : Nat.Prime 1092389 := by norm_num
theorem hc11092389 : (K28Cubic.c1 : ZMod 1092389) ≠ 0 := by decide
theorem hpExp1092389 : ¬ 1092389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092419 : Nat.Prime 1092419 := by norm_num
theorem hc11092419 : (K28Cubic.c1 : ZMod 1092419) ≠ 0 := by decide
theorem hpExp1092419 : ¬ 1092419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092433 : Nat.Prime 1092433 := by norm_num
theorem hc11092433 : (K28Cubic.c1 : ZMod 1092433) ≠ 0 := by decide
theorem hpExp1092433 : ¬ 1092433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092451 : Nat.Prime 1092451 := by norm_num
theorem hc11092451 : (K28Cubic.c1 : ZMod 1092451) ≠ 0 := by decide
theorem hpExp1092451 : ¬ 1092451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092461 : Nat.Prime 1092461 := by norm_num
theorem hc11092461 : (K28Cubic.c1 : ZMod 1092461) ≠ 0 := by decide
theorem hpExp1092461 : ¬ 1092461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092463 : Nat.Prime 1092463 := by norm_num
theorem hc11092463 : (K28Cubic.c1 : ZMod 1092463) ≠ 0 := by decide
theorem hpExp1092463 : ¬ 1092463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092473 : Nat.Prime 1092473 := by norm_num
theorem hc11092473 : (K28Cubic.c1 : ZMod 1092473) ≠ 0 := by decide
theorem hpExp1092473 : ¬ 1092473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092479 : Nat.Prime 1092479 := by norm_num
theorem hc11092479 : (K28Cubic.c1 : ZMod 1092479) ≠ 0 := by decide
theorem hpExp1092479 : ¬ 1092479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092493 : Nat.Prime 1092493 := by norm_num
theorem hc11092493 : (K28Cubic.c1 : ZMod 1092493) ≠ 0 := by decide
theorem hpExp1092493 : ¬ 1092493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092583 : Nat.Prime 1092583 := by norm_num
theorem hc11092583 : (K28Cubic.c1 : ZMod 1092583) ≠ 0 := by decide
theorem hpExp1092583 : ¬ 1092583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092593 : Nat.Prime 1092593 := by norm_num
theorem hc11092593 : (K28Cubic.c1 : ZMod 1092593) ≠ 0 := by decide
theorem hpExp1092593 : ¬ 1092593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092629 : Nat.Prime 1092629 := by norm_num
theorem hc11092629 : (K28Cubic.c1 : ZMod 1092629) ≠ 0 := by decide
theorem hpExp1092629 : ¬ 1092629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092643 : Nat.Prime 1092643 := by norm_num
theorem hc11092643 : (K28Cubic.c1 : ZMod 1092643) ≠ 0 := by decide
theorem hpExp1092643 : ¬ 1092643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092659 : Nat.Prime 1092659 := by norm_num
theorem hc11092659 : (K28Cubic.c1 : ZMod 1092659) ≠ 0 := by decide
theorem hpExp1092659 : ¬ 1092659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092667 : Nat.Prime 1092667 := by norm_num
theorem hc11092667 : (K28Cubic.c1 : ZMod 1092667) ≠ 0 := by decide
theorem hpExp1092667 : ¬ 1092667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092677 : Nat.Prime 1092677 := by norm_num
theorem hc11092677 : (K28Cubic.c1 : ZMod 1092677) ≠ 0 := by decide
theorem hpExp1092677 : ¬ 1092677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092713 : Nat.Prime 1092713 := by norm_num
theorem hc11092713 : (K28Cubic.c1 : ZMod 1092713) ≠ 0 := by decide
theorem hpExp1092713 : ¬ 1092713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092733 : Nat.Prime 1092733 := by norm_num
theorem hc11092733 : (K28Cubic.c1 : ZMod 1092733) ≠ 0 := by decide
theorem hpExp1092733 : ¬ 1092733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092757 : Nat.Prime 1092757 := by norm_num
theorem hc11092757 : (K28Cubic.c1 : ZMod 1092757) ≠ 0 := by decide
theorem hpExp1092757 : ¬ 1092757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092821 : Nat.Prime 1092821 := by norm_num
theorem hc11092821 : (K28Cubic.c1 : ZMod 1092821) ≠ 0 := by decide
theorem hpExp1092821 : ¬ 1092821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092829 : Nat.Prime 1092829 := by norm_num
theorem hc11092829 : (K28Cubic.c1 : ZMod 1092829) ≠ 0 := by decide
theorem hpExp1092829 : ¬ 1092829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092851 : Nat.Prime 1092851 := by norm_num
theorem hc11092851 : (K28Cubic.c1 : ZMod 1092851) ≠ 0 := by decide
theorem hpExp1092851 : ¬ 1092851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092853 : Nat.Prime 1092853 := by norm_num
theorem hc11092853 : (K28Cubic.c1 : ZMod 1092853) ≠ 0 := by decide
theorem hpExp1092853 : ¬ 1092853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092893 : Nat.Prime 1092893 := by norm_num
theorem hc11092893 : (K28Cubic.c1 : ZMod 1092893) ≠ 0 := by decide
theorem hpExp1092893 : ¬ 1092893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092901 : Nat.Prime 1092901 := by norm_num
theorem hc11092901 : (K28Cubic.c1 : ZMod 1092901) ≠ 0 := by decide
theorem hpExp1092901 : ¬ 1092901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092911 : Nat.Prime 1092911 := by norm_num
theorem hc11092911 : (K28Cubic.c1 : ZMod 1092911) ≠ 0 := by decide
theorem hpExp1092911 : ¬ 1092911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092929 : Nat.Prime 1092929 := by norm_num
theorem hc11092929 : (K28Cubic.c1 : ZMod 1092929) ≠ 0 := by decide
theorem hpExp1092929 : ¬ 1092929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092961 : Nat.Prime 1092961 := by norm_num
theorem hc11092961 : (K28Cubic.c1 : ZMod 1092961) ≠ 0 := by decide
theorem hpExp1092961 : ¬ 1092961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1092991 : Nat.Prime 1092991 := by norm_num
theorem hc11092991 : (K28Cubic.c1 : ZMod 1092991) ≠ 0 := by decide
theorem hpExp1092991 : ¬ 1092991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1092991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093007 : Nat.Prime 1093007 := by norm_num
theorem hc11093007 : (K28Cubic.c1 : ZMod 1093007) ≠ 0 := by decide
theorem hpExp1093007 : ¬ 1093007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093033 : Nat.Prime 1093033 := by norm_num
theorem hc11093033 : (K28Cubic.c1 : ZMod 1093033) ≠ 0 := by decide
theorem hpExp1093033 : ¬ 1093033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093061 : Nat.Prime 1093061 := by norm_num
theorem hc11093061 : (K28Cubic.c1 : ZMod 1093061) ≠ 0 := by decide
theorem hpExp1093061 : ¬ 1093061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093069 : Nat.Prime 1093069 := by norm_num
theorem hc11093069 : (K28Cubic.c1 : ZMod 1093069) ≠ 0 := by decide
theorem hpExp1093069 : ¬ 1093069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093087 : Nat.Prime 1093087 := by norm_num
theorem hc11093087 : (K28Cubic.c1 : ZMod 1093087) ≠ 0 := by decide
theorem hpExp1093087 : ¬ 1093087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093109 : Nat.Prime 1093109 := by norm_num
theorem hc11093109 : (K28Cubic.c1 : ZMod 1093109) ≠ 0 := by decide
theorem hpExp1093109 : ¬ 1093109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093129 : Nat.Prime 1093129 := by norm_num
theorem hc11093129 : (K28Cubic.c1 : ZMod 1093129) ≠ 0 := by decide
theorem hpExp1093129 : ¬ 1093129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093133 : Nat.Prime 1093133 := by norm_num
theorem hc11093133 : (K28Cubic.c1 : ZMod 1093133) ≠ 0 := by decide
theorem hpExp1093133 : ¬ 1093133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093159 : Nat.Prime 1093159 := by norm_num
theorem hc11093159 : (K28Cubic.c1 : ZMod 1093159) ≠ 0 := by decide
theorem hpExp1093159 : ¬ 1093159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093163 : Nat.Prime 1093163 := by norm_num
theorem hc11093163 : (K28Cubic.c1 : ZMod 1093163) ≠ 0 := by decide
theorem hpExp1093163 : ¬ 1093163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093177 : Nat.Prime 1093177 := by norm_num
theorem hc11093177 : (K28Cubic.c1 : ZMod 1093177) ≠ 0 := by decide
theorem hpExp1093177 : ¬ 1093177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093201 : Nat.Prime 1093201 := by norm_num
theorem hc11093201 : (K28Cubic.c1 : ZMod 1093201) ≠ 0 := by decide
theorem hpExp1093201 : ¬ 1093201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093223 : Nat.Prime 1093223 := by norm_num
theorem hc11093223 : (K28Cubic.c1 : ZMod 1093223) ≠ 0 := by decide
theorem hpExp1093223 : ¬ 1093223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093237 : Nat.Prime 1093237 := by norm_num
theorem hc11093237 : (K28Cubic.c1 : ZMod 1093237) ≠ 0 := by decide
theorem hpExp1093237 : ¬ 1093237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093243 : Nat.Prime 1093243 := by norm_num
theorem hc11093243 : (K28Cubic.c1 : ZMod 1093243) ≠ 0 := by decide
theorem hpExp1093243 : ¬ 1093243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093273 : Nat.Prime 1093273 := by norm_num
theorem hc11093273 : (K28Cubic.c1 : ZMod 1093273) ≠ 0 := by decide
theorem hpExp1093273 : ¬ 1093273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093283 : Nat.Prime 1093283 := by norm_num
theorem hc11093283 : (K28Cubic.c1 : ZMod 1093283) ≠ 0 := by decide
theorem hpExp1093283 : ¬ 1093283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093289 : Nat.Prime 1093289 := by norm_num
theorem hc11093289 : (K28Cubic.c1 : ZMod 1093289) ≠ 0 := by decide
theorem hpExp1093289 : ¬ 1093289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093307 : Nat.Prime 1093307 := by norm_num
theorem hc11093307 : (K28Cubic.c1 : ZMod 1093307) ≠ 0 := by decide
theorem hpExp1093307 : ¬ 1093307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093331 : Nat.Prime 1093331 := by norm_num
theorem hc11093331 : (K28Cubic.c1 : ZMod 1093331) ≠ 0 := by decide
theorem hpExp1093331 : ¬ 1093331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093357 : Nat.Prime 1093357 := by norm_num
theorem hc11093357 : (K28Cubic.c1 : ZMod 1093357) ≠ 0 := by decide
theorem hpExp1093357 : ¬ 1093357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093363 : Nat.Prime 1093363 := by norm_num
theorem hc11093363 : (K28Cubic.c1 : ZMod 1093363) ≠ 0 := by decide
theorem hpExp1093363 : ¬ 1093363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093381 : Nat.Prime 1093381 := by norm_num
theorem hc11093381 : (K28Cubic.c1 : ZMod 1093381) ≠ 0 := by decide
theorem hpExp1093381 : ¬ 1093381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093399 : Nat.Prime 1093399 := by norm_num
theorem hc11093399 : (K28Cubic.c1 : ZMod 1093399) ≠ 0 := by decide
theorem hpExp1093399 : ¬ 1093399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093409 : Nat.Prime 1093409 := by norm_num
theorem hc11093409 : (K28Cubic.c1 : ZMod 1093409) ≠ 0 := by decide
theorem hpExp1093409 : ¬ 1093409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093427 : Nat.Prime 1093427 := by norm_num
theorem hc11093427 : (K28Cubic.c1 : ZMod 1093427) ≠ 0 := by decide
theorem hpExp1093427 : ¬ 1093427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093487 : Nat.Prime 1093487 := by norm_num
theorem hc11093487 : (K28Cubic.c1 : ZMod 1093487) ≠ 0 := by decide
theorem hpExp1093487 : ¬ 1093487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093529 : Nat.Prime 1093529 := by norm_num
theorem hc11093529 : (K28Cubic.c1 : ZMod 1093529) ≠ 0 := by decide
theorem hpExp1093529 : ¬ 1093529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093531 : Nat.Prime 1093531 := by norm_num
theorem hc11093531 : (K28Cubic.c1 : ZMod 1093531) ≠ 0 := by decide
theorem hpExp1093531 : ¬ 1093531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093537 : Nat.Prime 1093537 := by norm_num
theorem hc11093537 : (K28Cubic.c1 : ZMod 1093537) ≠ 0 := by decide
theorem hpExp1093537 : ¬ 1093537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093541 : Nat.Prime 1093541 := by norm_num
theorem hc11093541 : (K28Cubic.c1 : ZMod 1093541) ≠ 0 := by decide
theorem hpExp1093541 : ¬ 1093541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093553 : Nat.Prime 1093553 := by norm_num
theorem hc11093553 : (K28Cubic.c1 : ZMod 1093553) ≠ 0 := by decide
theorem hpExp1093553 : ¬ 1093553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093571 : Nat.Prime 1093571 := by norm_num
theorem hc11093571 : (K28Cubic.c1 : ZMod 1093571) ≠ 0 := by decide
theorem hpExp1093571 : ¬ 1093571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093577 : Nat.Prime 1093577 := by norm_num
theorem hc11093577 : (K28Cubic.c1 : ZMod 1093577) ≠ 0 := by decide
theorem hpExp1093577 : ¬ 1093577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093591 : Nat.Prime 1093591 := by norm_num
theorem hc11093591 : (K28Cubic.c1 : ZMod 1093591) ≠ 0 := by decide
theorem hpExp1093591 : ¬ 1093591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093639 : Nat.Prime 1093639 := by norm_num
theorem hc11093639 : (K28Cubic.c1 : ZMod 1093639) ≠ 0 := by decide
theorem hpExp1093639 : ¬ 1093639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093657 : Nat.Prime 1093657 := by norm_num
theorem hc11093657 : (K28Cubic.c1 : ZMod 1093657) ≠ 0 := by decide
theorem hpExp1093657 : ¬ 1093657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093663 : Nat.Prime 1093663 := by norm_num
theorem hc11093663 : (K28Cubic.c1 : ZMod 1093663) ≠ 0 := by decide
theorem hpExp1093663 : ¬ 1093663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093667 : Nat.Prime 1093667 := by norm_num
theorem hc11093667 : (K28Cubic.c1 : ZMod 1093667) ≠ 0 := by decide
theorem hpExp1093667 : ¬ 1093667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093679 : Nat.Prime 1093679 := by norm_num
theorem hc11093679 : (K28Cubic.c1 : ZMod 1093679) ≠ 0 := by decide
theorem hpExp1093679 : ¬ 1093679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093699 : Nat.Prime 1093699 := by norm_num
theorem hc11093699 : (K28Cubic.c1 : ZMod 1093699) ≠ 0 := by decide
theorem hpExp1093699 : ¬ 1093699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093723 : Nat.Prime 1093723 := by norm_num
theorem hc11093723 : (K28Cubic.c1 : ZMod 1093723) ≠ 0 := by decide
theorem hpExp1093723 : ¬ 1093723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093733 : Nat.Prime 1093733 := by norm_num
theorem hc11093733 : (K28Cubic.c1 : ZMod 1093733) ≠ 0 := by decide
theorem hpExp1093733 : ¬ 1093733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093739 : Nat.Prime 1093739 := by norm_num
theorem hc11093739 : (K28Cubic.c1 : ZMod 1093739) ≠ 0 := by decide
theorem hpExp1093739 : ¬ 1093739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093753 : Nat.Prime 1093753 := by norm_num
theorem hc11093753 : (K28Cubic.c1 : ZMod 1093753) ≠ 0 := by decide
theorem hpExp1093753 : ¬ 1093753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093789 : Nat.Prime 1093789 := by norm_num
theorem hc11093789 : (K28Cubic.c1 : ZMod 1093789) ≠ 0 := by decide
theorem hpExp1093789 : ¬ 1093789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093837 : Nat.Prime 1093837 := by norm_num
theorem hc11093837 : (K28Cubic.c1 : ZMod 1093837) ≠ 0 := by decide
theorem hpExp1093837 : ¬ 1093837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093843 : Nat.Prime 1093843 := by norm_num
theorem hc11093843 : (K28Cubic.c1 : ZMod 1093843) ≠ 0 := by decide
theorem hpExp1093843 : ¬ 1093843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093847 : Nat.Prime 1093847 := by norm_num
theorem hc11093847 : (K28Cubic.c1 : ZMod 1093847) ≠ 0 := by decide
theorem hpExp1093847 : ¬ 1093847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093871 : Nat.Prime 1093871 := by norm_num
theorem hc11093871 : (K28Cubic.c1 : ZMod 1093871) ≠ 0 := by decide
theorem hpExp1093871 : ¬ 1093871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093889 : Nat.Prime 1093889 := by norm_num
theorem hc11093889 : (K28Cubic.c1 : ZMod 1093889) ≠ 0 := by decide
theorem hpExp1093889 : ¬ 1093889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093901 : Nat.Prime 1093901 := by norm_num
theorem hc11093901 : (K28Cubic.c1 : ZMod 1093901) ≠ 0 := by decide
theorem hpExp1093901 : ¬ 1093901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093907 : Nat.Prime 1093907 := by norm_num
theorem hc11093907 : (K28Cubic.c1 : ZMod 1093907) ≠ 0 := by decide
theorem hpExp1093907 : ¬ 1093907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093927 : Nat.Prime 1093927 := by norm_num
theorem hc11093927 : (K28Cubic.c1 : ZMod 1093927) ≠ 0 := by decide
theorem hpExp1093927 : ¬ 1093927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093943 : Nat.Prime 1093943 := by norm_num
theorem hc11093943 : (K28Cubic.c1 : ZMod 1093943) ≠ 0 := by decide
theorem hpExp1093943 : ¬ 1093943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093951 : Nat.Prime 1093951 := by norm_num
theorem hc11093951 : (K28Cubic.c1 : ZMod 1093951) ≠ 0 := by decide
theorem hpExp1093951 : ¬ 1093951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093957 : Nat.Prime 1093957 := by norm_num
theorem hc11093957 : (K28Cubic.c1 : ZMod 1093957) ≠ 0 := by decide
theorem hpExp1093957 : ¬ 1093957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093991 : Nat.Prime 1093991 := by norm_num
theorem hc11093991 : (K28Cubic.c1 : ZMod 1093991) ≠ 0 := by decide
theorem hpExp1093991 : ¬ 1093991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093993 : Nat.Prime 1093993 := by norm_num
theorem hc11093993 : (K28Cubic.c1 : ZMod 1093993) ≠ 0 := by decide
theorem hpExp1093993 : ¬ 1093993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093997 : Nat.Prime 1093997 := by norm_num
theorem hc11093997 : (K28Cubic.c1 : ZMod 1093997) ≠ 0 := by decide
theorem hpExp1093997 : ¬ 1093997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1093999 : Nat.Prime 1093999 := by norm_num
theorem hc11093999 : (K28Cubic.c1 : ZMod 1093999) ≠ 0 := by decide
theorem hpExp1093999 : ¬ 1093999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094011 : Nat.Prime 1094011 := by norm_num
theorem hc11094011 : (K28Cubic.c1 : ZMod 1094011) ≠ 0 := by decide
theorem hpExp1094011 : ¬ 1094011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094029 : Nat.Prime 1094029 := by norm_num
theorem hc11094029 : (K28Cubic.c1 : ZMod 1094029) ≠ 0 := by decide
theorem hpExp1094029 : ¬ 1094029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094047 : Nat.Prime 1094047 := by norm_num
theorem hc11094047 : (K28Cubic.c1 : ZMod 1094047) ≠ 0 := by decide
theorem hpExp1094047 : ¬ 1094047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1094057 : Nat.Prime 1094057 := by norm_num
theorem hc11094057 : (K28Cubic.c1 : ZMod 1094057) ≠ 0 := by decide
theorem hpExp1094057 : ¬ 1094057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1094057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block84992

/-- Raw-root certificates 84992 through 85247; original columns are stored explicitly. -/
def cert84992 : Fin 256 → RootCert := ![
  { original := ⟨85009, by norm_num⟩, p := 1090841, hp := Block84992.hp1090841, r := 1077565, t := 538343, hrt := by decide, hc1 := Block84992.hc11090841, hpExp := Block84992.hpExp1090841, ht := by decide },
  { original := ⟨85010, by norm_num⟩, p := 1090849, hp := Block84992.hp1090849, r := 102506, t := 545098, hrt := by decide, hc1 := Block84992.hc11090849, hpExp := Block84992.hpExp1090849, ht := by decide },
  { original := ⟨85011, by norm_num⟩, p := 1090877, hp := Block84992.hp1090877, r := 784421, t := 56867, hrt := by decide, hc1 := Block84992.hc11090877, hpExp := Block84992.hpExp1090877, ht := by decide },
  { original := ⟨85012, by norm_num⟩, p := 1090883, hp := Block84992.hp1090883, r := 422881, t := 54649, hrt := by decide, hc1 := Block84992.hc11090883, hpExp := Block84992.hpExp1090883, ht := by decide },
  { original := ⟨85013, by norm_num⟩, p := 1090889, hp := Block84992.hp1090889, r := 200187, t := 924545, hrt := by decide, hc1 := Block84992.hc11090889, hpExp := Block84992.hpExp1090889, ht := by decide },
  { original := ⟨85014, by norm_num⟩, p := 1090891, hp := Block84992.hp1090891, r := 164317, t := 430971, hrt := by decide, hc1 := Block84992.hc11090891, hpExp := Block84992.hpExp1090891, ht := by decide },
  { original := ⟨85015, by norm_num⟩, p := 1090891, hp := Block84992.hp1090891, r := 452877, t := 124585, hrt := by decide, hc1 := Block84992.hc11090891, hpExp := Block84992.hpExp1090891, ht := by decide },
  { original := ⟨85016, by norm_num⟩, p := 1090891, hp := Block84992.hp1090891, r := 861066, t := 535335, hrt := by decide, hc1 := Block84992.hc11090891, hpExp := Block84992.hpExp1090891, ht := by decide },
  { original := ⟨85017, by norm_num⟩, p := 1090897, hp := Block84992.hp1090897, r := 29891, t := 186793, hrt := by decide, hc1 := Block84992.hc11090897, hpExp := Block84992.hpExp1090897, ht := by decide },
  { original := ⟨85018, by norm_num⟩, p := 1090909, hp := Block84992.hp1090909, r := 293278, t := 702475, hrt := by decide, hc1 := Block84992.hc11090909, hpExp := Block84992.hpExp1090909, ht := by decide },
  { original := ⟨85019, by norm_num⟩, p := 1090919, hp := Block84992.hp1090919, r := 601723, t := 707068, hrt := by decide, hc1 := Block84992.hc11090919, hpExp := Block84992.hpExp1090919, ht := by decide },
  { original := ⟨85020, by norm_num⟩, p := 1090919, hp := Block84992.hp1090919, r := 614214, t := 456474, hrt := by decide, hc1 := Block84992.hc11090919, hpExp := Block84992.hpExp1090919, ht := by decide },
  { original := ⟨85021, by norm_num⟩, p := 1090919, hp := Block84992.hp1090919, r := 708399, t := 1018296, hrt := by decide, hc1 := Block84992.hc11090919, hpExp := Block84992.hpExp1090919, ht := by decide },
  { original := ⟨85022, by norm_num⟩, p := 1090927, hp := Block84992.hp1090927, r := 796087, t := 261738, hrt := by decide, hc1 := Block84992.hc11090927, hpExp := Block84992.hpExp1090927, ht := by decide },
  { original := ⟨85023, by norm_num⟩, p := 1090937, hp := Block84992.hp1090937, r := 322087, t := 706173, hrt := by decide, hc1 := Block84992.hc11090937, hpExp := Block84992.hpExp1090937, ht := by decide },
  { original := ⟨85024, by norm_num⟩, p := 1090939, hp := Block84992.hp1090939, r := 125354, t := 954027, hrt := by decide, hc1 := Block84992.hc11090939, hpExp := Block84992.hpExp1090939, ht := by decide },
  { original := ⟨85025, by norm_num⟩, p := 1090949, hp := Block84992.hp1090949, r := 960891, t := 554612, hrt := by decide, hc1 := Block84992.hc11090949, hpExp := Block84992.hpExp1090949, ht := by decide },
  { original := ⟨85026, by norm_num⟩, p := 1090963, hp := Block84992.hp1090963, r := 638287, t := 689280, hrt := by decide, hc1 := Block84992.hc11090963, hpExp := Block84992.hpExp1090963, ht := by decide },
  { original := ⟨85027, by norm_num⟩, p := 1090967, hp := Block84992.hp1090967, r := 453401, t := 246608, hrt := by decide, hc1 := Block84992.hc11090967, hpExp := Block84992.hpExp1090967, ht := by decide },
  { original := ⟨85028, by norm_num⟩, p := 1090997, hp := Block84992.hp1090997, r := 18267, t := 316858, hrt := by decide, hc1 := Block84992.hc11090997, hpExp := Block84992.hpExp1090997, ht := by decide },
  { original := ⟨85029, by norm_num⟩, p := 1090997, hp := Block84992.hp1090997, r := 43075, t := 893578, hrt := by decide, hc1 := Block84992.hc11090997, hpExp := Block84992.hpExp1090997, ht := by decide },
  { original := ⟨85030, by norm_num⟩, p := 1090997, hp := Block84992.hp1090997, r := 76697, t := 971558, hrt := by decide, hc1 := Block84992.hc11090997, hpExp := Block84992.hpExp1090997, ht := by decide },
  { original := ⟨85031, by norm_num⟩, p := 1091021, hp := Block84992.hp1091021, r := 252784, t := 1035899, hrt := by decide, hc1 := Block84992.hc11091021, hpExp := Block84992.hpExp1091021, ht := by decide },
  { original := ⟨85032, by norm_num⟩, p := 1091021, hp := Block84992.hp1091021, r := 300496, t := 458041, hrt := by decide, hc1 := Block84992.hc11091021, hpExp := Block84992.hpExp1091021, ht := by decide },
  { original := ⟨85033, by norm_num⟩, p := 1091021, hp := Block84992.hp1091021, r := 771799, t := 688102, hrt := by decide, hc1 := Block84992.hc11091021, hpExp := Block84992.hpExp1091021, ht := by decide },
  { original := ⟨85034, by norm_num⟩, p := 1091033, hp := Block84992.hp1091033, r := 436291, t := 108592, hrt := by decide, hc1 := Block84992.hc11091033, hpExp := Block84992.hpExp1091033, ht := by decide },
  { original := ⟨85035, by norm_num⟩, p := 1091047, hp := Block84992.hp1091047, r := 541947, t := 384398, hrt := by decide, hc1 := Block84992.hc11091047, hpExp := Block84992.hpExp1091047, ht := by decide },
  { original := ⟨85036, by norm_num⟩, p := 1091053, hp := Block84992.hp1091053, r := 195965, t := 549853, hrt := by decide, hc1 := Block84992.hc11091053, hpExp := Block84992.hpExp1091053, ht := by decide },
  { original := ⟨85037, by norm_num⟩, p := 1091063, hp := Block84992.hp1091063, r := 194042, t := 116885, hrt := by decide, hc1 := Block84992.hc11091063, hpExp := Block84992.hpExp1091063, ht := by decide },
  { original := ⟨85038, by norm_num⟩, p := 1091063, hp := Block84992.hp1091063, r := 291654, t := 720610, hrt := by decide, hc1 := Block84992.hc11091063, hpExp := Block84992.hpExp1091063, ht := by decide },
  { original := ⟨85039, by norm_num⟩, p := 1091063, hp := Block84992.hp1091063, r := 674873, t := 253568, hrt := by decide, hc1 := Block84992.hc11091063, hpExp := Block84992.hpExp1091063, ht := by decide },
  { original := ⟨85040, by norm_num⟩, p := 1091071, hp := Block84992.hp1091071, r := 663495, t := 1044650, hrt := by decide, hc1 := Block84992.hc11091071, hpExp := Block84992.hpExp1091071, ht := by decide },
  { original := ⟨85041, by norm_num⟩, p := 1091119, hp := Block84992.hp1091119, r := 139916, t := 59498, hrt := by decide, hc1 := Block84992.hc11091119, hpExp := Block84992.hpExp1091119, ht := by decide },
  { original := ⟨85042, by norm_num⟩, p := 1091147, hp := Block84992.hp1091147, r := 995048, t := 796681, hrt := by decide, hc1 := Block84992.hc11091147, hpExp := Block84992.hpExp1091147, ht := by decide },
  { original := ⟨85043, by norm_num⟩, p := 1091159, hp := Block84992.hp1091159, r := 496286, t := 267589, hrt := by decide, hc1 := Block84992.hc11091159, hpExp := Block84992.hpExp1091159, ht := by decide },
  { original := ⟨85044, by norm_num⟩, p := 1091177, hp := Block84992.hp1091177, r := 354530, t := 237294, hrt := by decide, hc1 := Block84992.hc11091177, hpExp := Block84992.hpExp1091177, ht := by decide },
  { original := ⟨85045, by norm_num⟩, p := 1091219, hp := Block84992.hp1091219, r := 60879, t := 179275, hrt := by decide, hc1 := Block84992.hc11091219, hpExp := Block84992.hpExp1091219, ht := by decide },
  { original := ⟨85046, by norm_num⟩, p := 1091239, hp := Block84992.hp1091239, r := 90934, t := 1074179, hrt := by decide, hc1 := Block84992.hc11091239, hpExp := Block84992.hpExp1091239, ht := by decide },
  { original := ⟨85047, by norm_num⟩, p := 1091243, hp := Block84992.hp1091243, r := 762684, t := 383485, hrt := by decide, hc1 := Block84992.hc11091243, hpExp := Block84992.hpExp1091243, ht := by decide },
  { original := ⟨85048, by norm_num⟩, p := 1091257, hp := Block84992.hp1091257, r := 719928, t := 794478, hrt := by decide, hc1 := Block84992.hc11091257, hpExp := Block84992.hpExp1091257, ht := by decide },
  { original := ⟨85049, by norm_num⟩, p := 1091263, hp := Block84992.hp1091263, r := 165695, t := 553810, hrt := by decide, hc1 := Block84992.hc11091263, hpExp := Block84992.hpExp1091263, ht := by decide },
  { original := ⟨85050, by norm_num⟩, p := 1091269, hp := Block84992.hp1091269, r := 743695, t := 780587, hrt := by decide, hc1 := Block84992.hc11091269, hpExp := Block84992.hpExp1091269, ht := by decide },
  { original := ⟨85051, by norm_num⟩, p := 1091273, hp := Block84992.hp1091273, r := 854679, t := 1056418, hrt := by decide, hc1 := Block84992.hc11091273, hpExp := Block84992.hpExp1091273, ht := by decide },
  { original := ⟨85052, by norm_num⟩, p := 1091329, hp := Block84992.hp1091329, r := 368605, t := 351136, hrt := by decide, hc1 := Block84992.hc11091329, hpExp := Block84992.hpExp1091329, ht := by decide },
  { original := ⟨85053, by norm_num⟩, p := 1091329, hp := Block84992.hp1091329, r := 558540, t := 250590, hrt := by decide, hc1 := Block84992.hc11091329, hpExp := Block84992.hpExp1091329, ht := by decide },
  { original := ⟨85054, by norm_num⟩, p := 1091329, hp := Block84992.hp1091329, r := 749540, t := 489603, hrt := by decide, hc1 := Block84992.hc11091329, hpExp := Block84992.hpExp1091329, ht := by decide },
  { original := ⟨85055, by norm_num⟩, p := 1091339, hp := Block84992.hp1091339, r := 81613, t := 178655, hrt := by decide, hc1 := Block84992.hc11091339, hpExp := Block84992.hpExp1091339, ht := by decide },
  { original := ⟨85056, by norm_num⟩, p := 1091381, hp := Block84992.hp1091381, r := 434240, t := 998034, hrt := by decide, hc1 := Block84992.hc11091381, hpExp := Block84992.hpExp1091381, ht := by decide },
  { original := ⟨85057, by norm_num⟩, p := 1091399, hp := Block84992.hp1091399, r := 800637, t := 920047, hrt := by decide, hc1 := Block84992.hc11091399, hpExp := Block84992.hpExp1091399, ht := by decide },
  { original := ⟨85058, by norm_num⟩, p := 1091399, hp := Block84992.hp1091399, r := 897689, t := 1005391, hrt := by decide, hc1 := Block84992.hc11091399, hpExp := Block84992.hpExp1091399, ht := by decide },
  { original := ⟨85059, by norm_num⟩, p := 1091399, hp := Block84992.hp1091399, r := 980017, t := 257360, hrt := by decide, hc1 := Block84992.hc11091399, hpExp := Block84992.hpExp1091399, ht := by decide },
  { original := ⟨85060, by norm_num⟩, p := 1091459, hp := Block84992.hp1091459, r := 145539, t := 968696, hrt := by decide, hc1 := Block84992.hc11091459, hpExp := Block84992.hpExp1091459, ht := by decide },
  { original := ⟨85061, by norm_num⟩, p := 1091459, hp := Block84992.hp1091459, r := 246705, t := 827411, hrt := by decide, hc1 := Block84992.hc11091459, hpExp := Block84992.hpExp1091459, ht := by decide },
  { original := ⟨85062, by norm_num⟩, p := 1091459, hp := Block84992.hp1091459, r := 903571, t := 386811, hrt := by decide, hc1 := Block84992.hc11091459, hpExp := Block84992.hpExp1091459, ht := by decide },
  { original := ⟨85063, by norm_num⟩, p := 1091471, hp := Block84992.hp1091471, r := 809430, t := 25961, hrt := by decide, hc1 := Block84992.hc11091471, hpExp := Block84992.hpExp1091471, ht := by decide },
  { original := ⟨85064, by norm_num⟩, p := 1091477, hp := Block84992.hp1091477, r := 772542, t := 648859, hrt := by decide, hc1 := Block84992.hc11091477, hpExp := Block84992.hpExp1091477, ht := by decide },
  { original := ⟨85065, by norm_num⟩, p := 1091509, hp := Block84992.hp1091509, r := 747191, t := 828515, hrt := by decide, hc1 := Block84992.hc11091509, hpExp := Block84992.hpExp1091509, ht := by decide },
  { original := ⟨85066, by norm_num⟩, p := 1091549, hp := Block84992.hp1091549, r := 389465, t := 342978, hrt := by decide, hc1 := Block84992.hc11091549, hpExp := Block84992.hpExp1091549, ht := by decide },
  { original := ⟨85067, by norm_num⟩, p := 1091551, hp := Block84992.hp1091551, r := 352439, t := 937059, hrt := by decide, hc1 := Block84992.hc11091551, hpExp := Block84992.hpExp1091551, ht := by decide },
  { original := ⟨85068, by norm_num⟩, p := 1091581, hp := Block84992.hp1091581, r := 506505, t := 259987, hrt := by decide, hc1 := Block84992.hc11091581, hpExp := Block84992.hpExp1091581, ht := by decide },
  { original := ⟨85069, by norm_num⟩, p := 1091591, hp := Block84992.hp1091591, r := 141380, t := 764209, hrt := by decide, hc1 := Block84992.hc11091591, hpExp := Block84992.hpExp1091591, ht := by decide },
  { original := ⟨85070, by norm_num⟩, p := 1091609, hp := Block84992.hp1091609, r := 559555, t := 255369, hrt := by decide, hc1 := Block84992.hc11091609, hpExp := Block84992.hpExp1091609, ht := by decide },
  { original := ⟨85071, by norm_num⟩, p := 1091617, hp := Block84992.hp1091617, r := 476838, t := 417639, hrt := by decide, hc1 := Block84992.hc11091617, hpExp := Block84992.hpExp1091617, ht := by decide },
  { original := ⟨85072, by norm_num⟩, p := 1091617, hp := Block84992.hp1091617, r := 772268, t := 316819, hrt := by decide, hc1 := Block84992.hc11091617, hpExp := Block84992.hpExp1091617, ht := by decide },
  { original := ⟨85073, by norm_num⟩, p := 1091617, hp := Block84992.hp1091617, r := 818204, t := 357159, hrt := by decide, hc1 := Block84992.hc11091617, hpExp := Block84992.hpExp1091617, ht := by decide },
  { original := ⟨85074, by norm_num⟩, p := 1091659, hp := Block84992.hp1091659, r := 386988, t := 568573, hrt := by decide, hc1 := Block84992.hc11091659, hpExp := Block84992.hpExp1091659, ht := by decide },
  { original := ⟨85075, by norm_num⟩, p := 1091663, hp := Block84992.hp1091663, r := 176955, t := 985459, hrt := by decide, hc1 := Block84992.hc11091663, hpExp := Block84992.hpExp1091663, ht := by decide },
  { original := ⟨85076, by norm_num⟩, p := 1091663, hp := Block84992.hp1091663, r := 710818, t := 626563, hrt := by decide, hc1 := Block84992.hc11091663, hpExp := Block84992.hpExp1091663, ht := by decide },
  { original := ⟨85077, by norm_num⟩, p := 1091663, hp := Block84992.hp1091663, r := 1064816, t := 571304, hrt := by decide, hc1 := Block84992.hc11091663, hpExp := Block84992.hpExp1091663, ht := by decide },
  { original := ⟨85078, by norm_num⟩, p := 1091681, hp := Block84992.hp1091681, r := 549069, t := 1055966, hrt := by decide, hc1 := Block84992.hc11091681, hpExp := Block84992.hpExp1091681, ht := by decide },
  { original := ⟨85079, by norm_num⟩, p := 1091687, hp := Block84992.hp1091687, r := 58388, t := 594500, hrt := by decide, hc1 := Block84992.hc11091687, hpExp := Block84992.hpExp1091687, ht := by decide },
  { original := ⟨85080, by norm_num⟩, p := 1091687, hp := Block84992.hp1091687, r := 617610, t := 63008, hrt := by decide, hc1 := Block84992.hc11091687, hpExp := Block84992.hpExp1091687, ht := by decide },
  { original := ⟨85081, by norm_num⟩, p := 1091687, hp := Block84992.hp1091687, r := 813915, t := 434179, hrt := by decide, hc1 := Block84992.hc11091687, hpExp := Block84992.hpExp1091687, ht := by decide },
  { original := ⟨85082, by norm_num⟩, p := 1091729, hp := Block84992.hp1091729, r := 636810, t := 254411, hrt := by decide, hc1 := Block84992.hc11091729, hpExp := Block84992.hpExp1091729, ht := by decide },
  { original := ⟨85083, by norm_num⟩, p := 1091731, hp := Block84992.hp1091731, r := 713190, t := 442913, hrt := by decide, hc1 := Block84992.hc11091731, hpExp := Block84992.hpExp1091731, ht := by decide },
  { original := ⟨85084, by norm_num⟩, p := 1091737, hp := Block84992.hp1091737, r := 605582, t := 228112, hrt := by decide, hc1 := Block84992.hc11091737, hpExp := Block84992.hpExp1091737, ht := by decide },
  { original := ⟨85085, by norm_num⟩, p := 1091749, hp := Block84992.hp1091749, r := 30106, t := 213918, hrt := by decide, hc1 := Block84992.hc11091749, hpExp := Block84992.hpExp1091749, ht := by decide },
  { original := ⟨85086, by norm_num⟩, p := 1091749, hp := Block84992.hp1091749, r := 228161, t := 956227, hrt := by decide, hc1 := Block84992.hc11091749, hpExp := Block84992.hpExp1091749, ht := by decide },
  { original := ⟨85087, by norm_num⟩, p := 1091749, hp := Block84992.hp1091749, r := 872034, t := 1013353, hrt := by decide, hc1 := Block84992.hc11091749, hpExp := Block84992.hpExp1091749, ht := by decide },
  { original := ⟨85088, by norm_num⟩, p := 1091777, hp := Block84992.hp1091777, r := 157236, t := 967535, hrt := by decide, hc1 := Block84992.hc11091777, hpExp := Block84992.hpExp1091777, ht := by decide },
  { original := ⟨85089, by norm_num⟩, p := 1091777, hp := Block84992.hp1091777, r := 798225, t := 455804, hrt := by decide, hc1 := Block84992.hc11091777, hpExp := Block84992.hpExp1091777, ht := by decide },
  { original := ⟨85090, by norm_num⟩, p := 1091777, hp := Block84992.hp1091777, r := 996462, t := 760215, hrt := by decide, hc1 := Block84992.hc11091777, hpExp := Block84992.hpExp1091777, ht := by decide },
  { original := ⟨85091, by norm_num⟩, p := 1091837, hp := Block84992.hp1091837, r := 180398, t := 467898, hrt := by decide, hc1 := Block84992.hc11091837, hpExp := Block84992.hpExp1091837, ht := by decide },
  { original := ⟨85092, by norm_num⟩, p := 1091843, hp := Block84992.hp1091843, r := 287342, t := 450614, hrt := by decide, hc1 := Block84992.hc11091843, hpExp := Block84992.hpExp1091843, ht := by decide },
  { original := ⟨85093, by norm_num⟩, p := 1091863, hp := Block84992.hp1091863, r := 168842, t := 92449, hrt := by decide, hc1 := Block84992.hc11091863, hpExp := Block84992.hpExp1091863, ht := by decide },
  { original := ⟨85094, by norm_num⟩, p := 1091869, hp := Block84992.hp1091869, r := 1048590, t := 437848, hrt := by decide, hc1 := Block84992.hc11091869, hpExp := Block84992.hpExp1091869, ht := by decide },
  { original := ⟨85095, by norm_num⟩, p := 1091887, hp := Block84992.hp1091887, r := 67368, t := 130985, hrt := by decide, hc1 := Block84992.hc11091887, hpExp := Block84992.hpExp1091887, ht := by decide },
  { original := ⟨85096, by norm_num⟩, p := 1091887, hp := Block84992.hp1091887, r := 399455, t := 175435, hrt := by decide, hc1 := Block84992.hc11091887, hpExp := Block84992.hpExp1091887, ht := by decide },
  { original := ⟨85097, by norm_num⟩, p := 1091887, hp := Block84992.hp1091887, r := 1006279, t := 785467, hrt := by decide, hc1 := Block84992.hc11091887, hpExp := Block84992.hpExp1091887, ht := by decide },
  { original := ⟨85098, by norm_num⟩, p := 1091917, hp := Block84992.hp1091917, r := 277301, t := 524370, hrt := by decide, hc1 := Block84992.hc11091917, hpExp := Block84992.hpExp1091917, ht := by decide },
  { original := ⟨85099, by norm_num⟩, p := 1091957, hp := Block84992.hp1091957, r := 357922, t := 118106, hrt := by decide, hc1 := Block84992.hc11091957, hpExp := Block84992.hpExp1091957, ht := by decide },
  { original := ⟨85100, by norm_num⟩, p := 1091957, hp := Block84992.hp1091957, r := 695516, t := 242761, hrt := by decide, hc1 := Block84992.hc11091957, hpExp := Block84992.hpExp1091957, ht := by decide },
  { original := ⟨85101, by norm_num⟩, p := 1091957, hp := Block84992.hp1091957, r := 713919, t := 731090, hrt := by decide, hc1 := Block84992.hc11091957, hpExp := Block84992.hpExp1091957, ht := by decide },
  { original := ⟨85102, by norm_num⟩, p := 1091983, hp := Block84992.hp1091983, r := 383554, t := 548122, hrt := by decide, hc1 := Block84992.hc11091983, hpExp := Block84992.hpExp1091983, ht := by decide },
  { original := ⟨85103, by norm_num⟩, p := 1092019, hp := Block84992.hp1092019, r := 483938, t := 696965, hrt := by decide, hc1 := Block84992.hc11092019, hpExp := Block84992.hpExp1092019, ht := by decide },
  { original := ⟨85104, by norm_num⟩, p := 1092023, hp := Block84992.hp1092023, r := 1042936, t := 8267, hrt := by decide, hc1 := Block84992.hc11092023, hpExp := Block84992.hpExp1092023, ht := by decide },
  { original := ⟨85105, by norm_num⟩, p := 1092041, hp := Block84992.hp1092041, r := 226150, t := 132236, hrt := by decide, hc1 := Block84992.hc11092041, hpExp := Block84992.hpExp1092041, ht := by decide },
  { original := ⟨85106, by norm_num⟩, p := 1092043, hp := Block84992.hp1092043, r := 578292, t := 151944, hrt := by decide, hc1 := Block84992.hc11092043, hpExp := Block84992.hpExp1092043, ht := by decide },
  { original := ⟨85107, by norm_num⟩, p := 1092061, hp := Block84992.hp1092061, r := 162692, t := 207482, hrt := by decide, hc1 := Block84992.hc11092061, hpExp := Block84992.hpExp1092061, ht := by decide },
  { original := ⟨85108, by norm_num⟩, p := 1092103, hp := Block84992.hp1092103, r := 899823, t := 618753, hrt := by decide, hc1 := Block84992.hc11092103, hpExp := Block84992.hpExp1092103, ht := by decide },
  { original := ⟨85109, by norm_num⟩, p := 1092107, hp := Block84992.hp1092107, r := 676916, t := 957153, hrt := by decide, hc1 := Block84992.hc11092107, hpExp := Block84992.hpExp1092107, ht := by decide },
  { original := ⟨85110, by norm_num⟩, p := 1092127, hp := Block84992.hp1092127, r := 370486, t := 690725, hrt := by decide, hc1 := Block84992.hc11092127, hpExp := Block84992.hpExp1092127, ht := by decide },
  { original := ⟨85111, by norm_num⟩, p := 1092137, hp := Block84992.hp1092137, r := 1005099, t := 120248, hrt := by decide, hc1 := Block84992.hc11092137, hpExp := Block84992.hpExp1092137, ht := by decide },
  { original := ⟨85112, by norm_num⟩, p := 1092151, hp := Block84992.hp1092151, r := 924755, t := 685132, hrt := by decide, hc1 := Block84992.hc11092151, hpExp := Block84992.hpExp1092151, ht := by decide },
  { original := ⟨85113, by norm_num⟩, p := 1092163, hp := Block84992.hp1092163, r := 669622, t := 531916, hrt := by decide, hc1 := Block84992.hc11092163, hpExp := Block84992.hpExp1092163, ht := by decide },
  { original := ⟨85114, by norm_num⟩, p := 1092173, hp := Block84992.hp1092173, r := 255034, t := 430667, hrt := by decide, hc1 := Block84992.hc11092173, hpExp := Block84992.hpExp1092173, ht := by decide },
  { original := ⟨85115, by norm_num⟩, p := 1092173, hp := Block84992.hp1092173, r := 899798, t := 243759, hrt := by decide, hc1 := Block84992.hc11092173, hpExp := Block84992.hpExp1092173, ht := by decide },
  { original := ⟨85116, by norm_num⟩, p := 1092173, hp := Block84992.hp1092173, r := 945366, t := 417747, hrt := by decide, hc1 := Block84992.hc11092173, hpExp := Block84992.hpExp1092173, ht := by decide },
  { original := ⟨85117, by norm_num⟩, p := 1092181, hp := Block84992.hp1092181, r := 255649, t := 385806, hrt := by decide, hc1 := Block84992.hc11092181, hpExp := Block84992.hpExp1092181, ht := by decide },
  { original := ⟨85118, by norm_num⟩, p := 1092191, hp := Block84992.hp1092191, r := 619505, t := 671834, hrt := by decide, hc1 := Block84992.hc11092191, hpExp := Block84992.hpExp1092191, ht := by decide },
  { original := ⟨85119, by norm_num⟩, p := 1092209, hp := Block84992.hp1092209, r := 869741, t := 151626, hrt := by decide, hc1 := Block84992.hc11092209, hpExp := Block84992.hpExp1092209, ht := by decide },
  { original := ⟨85120, by norm_num⟩, p := 1092229, hp := Block84992.hp1092229, r := 465764, t := 628635, hrt := by decide, hc1 := Block84992.hc11092229, hpExp := Block84992.hpExp1092229, ht := by decide },
  { original := ⟨85121, by norm_num⟩, p := 1092229, hp := Block84992.hp1092229, r := 468913, t := 725401, hrt := by decide, hc1 := Block84992.hc11092229, hpExp := Block84992.hpExp1092229, ht := by decide },
  { original := ⟨85122, by norm_num⟩, p := 1092229, hp := Block84992.hp1092229, r := 886090, t := 830422, hrt := by decide, hc1 := Block84992.hc11092229, hpExp := Block84992.hpExp1092229, ht := by decide },
  { original := ⟨85123, by norm_num⟩, p := 1092283, hp := Block84992.hp1092283, r := 474567, t := 396966, hrt := by decide, hc1 := Block84992.hc11092283, hpExp := Block84992.hpExp1092283, ht := by decide },
  { original := ⟨85124, by norm_num⟩, p := 1092307, hp := Block84992.hp1092307, r := 33146, t := 584168, hrt := by decide, hc1 := Block84992.hc11092307, hpExp := Block84992.hpExp1092307, ht := by decide },
  { original := ⟨85125, by norm_num⟩, p := 1092337, hp := Block84992.hp1092337, r := 99550, t := 872874, hrt := by decide, hc1 := Block84992.hc11092337, hpExp := Block84992.hpExp1092337, ht := by decide },
  { original := ⟨85126, by norm_num⟩, p := 1092349, hp := Block84992.hp1092349, r := 239587, t := 798008, hrt := by decide, hc1 := Block84992.hc11092349, hpExp := Block84992.hpExp1092349, ht := by decide },
  { original := ⟨85127, by norm_num⟩, p := 1092353, hp := Block84992.hp1092353, r := 245986, t := 91042, hrt := by decide, hc1 := Block84992.hc11092353, hpExp := Block84992.hpExp1092353, ht := by decide },
  { original := ⟨85128, by norm_num⟩, p := 1092353, hp := Block84992.hp1092353, r := 308409, t := 694277, hrt := by decide, hc1 := Block84992.hc11092353, hpExp := Block84992.hpExp1092353, ht := by decide },
  { original := ⟨85129, by norm_num⟩, p := 1092353, hp := Block84992.hp1092353, r := 390229, t := 307034, hrt := by decide, hc1 := Block84992.hc11092353, hpExp := Block84992.hpExp1092353, ht := by decide },
  { original := ⟨85130, by norm_num⟩, p := 1092361, hp := Block84992.hp1092361, r := 163140, t := 487557, hrt := by decide, hc1 := Block84992.hc11092361, hpExp := Block84992.hpExp1092361, ht := by decide },
  { original := ⟨85131, by norm_num⟩, p := 1092373, hp := Block84992.hp1092373, r := 926178, t := 227592, hrt := by decide, hc1 := Block84992.hc11092373, hpExp := Block84992.hpExp1092373, ht := by decide },
  { original := ⟨85132, by norm_num⟩, p := 1092379, hp := Block84992.hp1092379, r := 24768, t := 266718, hrt := by decide, hc1 := Block84992.hc11092379, hpExp := Block84992.hpExp1092379, ht := by decide },
  { original := ⟨85133, by norm_num⟩, p := 1092379, hp := Block84992.hp1092379, r := 102481, t := 794861, hrt := by decide, hc1 := Block84992.hc11092379, hpExp := Block84992.hpExp1092379, ht := by decide },
  { original := ⟨85134, by norm_num⟩, p := 1092379, hp := Block84992.hp1092379, r := 862035, t := 30800, hrt := by decide, hc1 := Block84992.hc11092379, hpExp := Block84992.hpExp1092379, ht := by decide },
  { original := ⟨85135, by norm_num⟩, p := 1092389, hp := Block84992.hp1092389, r := 780992, t := 352541, hrt := by decide, hc1 := Block84992.hc11092389, hpExp := Block84992.hpExp1092389, ht := by decide },
  { original := ⟨85136, by norm_num⟩, p := 1092419, hp := Block84992.hp1092419, r := 1069316, t := 1085281, hrt := by decide, hc1 := Block84992.hc11092419, hpExp := Block84992.hpExp1092419, ht := by decide },
  { original := ⟨85137, by norm_num⟩, p := 1092433, hp := Block84992.hp1092433, r := 418848, t := 90200, hrt := by decide, hc1 := Block84992.hc11092433, hpExp := Block84992.hpExp1092433, ht := by decide },
  { original := ⟨85138, by norm_num⟩, p := 1092451, hp := Block84992.hp1092451, r := 302486, t := 638066, hrt := by decide, hc1 := Block84992.hc11092451, hpExp := Block84992.hpExp1092451, ht := by decide },
  { original := ⟨85139, by norm_num⟩, p := 1092461, hp := Block84992.hp1092461, r := 451475, t := 848361, hrt := by decide, hc1 := Block84992.hc11092461, hpExp := Block84992.hpExp1092461, ht := by decide },
  { original := ⟨85140, by norm_num⟩, p := 1092463, hp := Block84992.hp1092463, r := 125050, t := 753284, hrt := by decide, hc1 := Block84992.hc11092463, hpExp := Block84992.hpExp1092463, ht := by decide },
  { original := ⟨85141, by norm_num⟩, p := 1092473, hp := Block84992.hp1092473, r := 814648, t := 453665, hrt := by decide, hc1 := Block84992.hc11092473, hpExp := Block84992.hpExp1092473, ht := by decide },
  { original := ⟨85142, by norm_num⟩, p := 1092479, hp := Block84992.hp1092479, r := 532229, t := 172825, hrt := by decide, hc1 := Block84992.hc11092479, hpExp := Block84992.hpExp1092479, ht := by decide },
  { original := ⟨85143, by norm_num⟩, p := 1092493, hp := Block84992.hp1092493, r := 1026732, t := 704071, hrt := by decide, hc1 := Block84992.hc11092493, hpExp := Block84992.hpExp1092493, ht := by decide },
  { original := ⟨85144, by norm_num⟩, p := 1092583, hp := Block84992.hp1092583, r := 853026, t := 928511, hrt := by decide, hc1 := Block84992.hc11092583, hpExp := Block84992.hpExp1092583, ht := by decide },
  { original := ⟨85145, by norm_num⟩, p := 1092583, hp := Block84992.hp1092583, r := 982566, t := 65167, hrt := by decide, hc1 := Block84992.hc11092583, hpExp := Block84992.hpExp1092583, ht := by decide },
  { original := ⟨85146, by norm_num⟩, p := 1092583, hp := Block84992.hp1092583, r := 1036376, t := 98905, hrt := by decide, hc1 := Block84992.hc11092583, hpExp := Block84992.hpExp1092583, ht := by decide },
  { original := ⟨85147, by norm_num⟩, p := 1092593, hp := Block84992.hp1092593, r := 560882, t := 509367, hrt := by decide, hc1 := Block84992.hc11092593, hpExp := Block84992.hpExp1092593, ht := by decide },
  { original := ⟨85148, by norm_num⟩, p := 1092629, hp := Block84992.hp1092629, r := 133200, t := 281693, hrt := by decide, hc1 := Block84992.hc11092629, hpExp := Block84992.hpExp1092629, ht := by decide },
  { original := ⟨85149, by norm_num⟩, p := 1092629, hp := Block84992.hp1092629, r := 347924, t := 847103, hrt := by decide, hc1 := Block84992.hc11092629, hpExp := Block84992.hpExp1092629, ht := by decide },
  { original := ⟨85150, by norm_num⟩, p := 1092629, hp := Block84992.hp1092629, r := 924026, t := 1056462, hrt := by decide, hc1 := Block84992.hc11092629, hpExp := Block84992.hpExp1092629, ht := by decide },
  { original := ⟨85151, by norm_num⟩, p := 1092643, hp := Block84992.hp1092643, r := 676288, t := 268470, hrt := by decide, hc1 := Block84992.hc11092643, hpExp := Block84992.hpExp1092643, ht := by decide },
  { original := ⟨85152, by norm_num⟩, p := 1092659, hp := Block84992.hp1092659, r := 1008726, t := 785071, hrt := by decide, hc1 := Block84992.hc11092659, hpExp := Block84992.hpExp1092659, ht := by decide },
  { original := ⟨85153, by norm_num⟩, p := 1092667, hp := Block84992.hp1092667, r := 266683, t := 616940, hrt := by decide, hc1 := Block84992.hc11092667, hpExp := Block84992.hpExp1092667, ht := by decide },
  { original := ⟨85154, by norm_num⟩, p := 1092677, hp := Block84992.hp1092677, r := 18959, t := 916224, hrt := by decide, hc1 := Block84992.hc11092677, hpExp := Block84992.hpExp1092677, ht := by decide },
  { original := ⟨85155, by norm_num⟩, p := 1092713, hp := Block84992.hp1092713, r := 797333, t := 307082, hrt := by decide, hc1 := Block84992.hc11092713, hpExp := Block84992.hpExp1092713, ht := by decide },
  { original := ⟨85156, by norm_num⟩, p := 1092733, hp := Block84992.hp1092733, r := 183382, t := 628198, hrt := by decide, hc1 := Block84992.hc11092733, hpExp := Block84992.hpExp1092733, ht := by decide },
  { original := ⟨85157, by norm_num⟩, p := 1092757, hp := Block84992.hp1092757, r := 29436, t := 128669, hrt := by decide, hc1 := Block84992.hc11092757, hpExp := Block84992.hpExp1092757, ht := by decide },
  { original := ⟨85158, by norm_num⟩, p := 1092757, hp := Block84992.hp1092757, r := 243596, t := 174767, hrt := by decide, hc1 := Block84992.hc11092757, hpExp := Block84992.hpExp1092757, ht := by decide },
  { original := ⟨85159, by norm_num⟩, p := 1092757, hp := Block84992.hp1092757, r := 1055190, t := 789321, hrt := by decide, hc1 := Block84992.hc11092757, hpExp := Block84992.hpExp1092757, ht := by decide },
  { original := ⟨85160, by norm_num⟩, p := 1092821, hp := Block84992.hp1092821, r := 11654, t := 178099, hrt := by decide, hc1 := Block84992.hc11092821, hpExp := Block84992.hpExp1092821, ht := by decide },
  { original := ⟨85161, by norm_num⟩, p := 1092829, hp := Block84992.hp1092829, r := 946037, t := 549537, hrt := by decide, hc1 := Block84992.hc11092829, hpExp := Block84992.hpExp1092829, ht := by decide },
  { original := ⟨85162, by norm_num⟩, p := 1092851, hp := Block84992.hp1092851, r := 827640, t := 358677, hrt := by decide, hc1 := Block84992.hc11092851, hpExp := Block84992.hpExp1092851, ht := by decide },
  { original := ⟨85163, by norm_num⟩, p := 1092853, hp := Block84992.hp1092853, r := 636046, t := 228700, hrt := by decide, hc1 := Block84992.hc11092853, hpExp := Block84992.hpExp1092853, ht := by decide },
  { original := ⟨85164, by norm_num⟩, p := 1092853, hp := Block84992.hp1092853, r := 840697, t := 333, hrt := by decide, hc1 := Block84992.hc11092853, hpExp := Block84992.hpExp1092853, ht := by decide },
  { original := ⟨85165, by norm_num⟩, p := 1092853, hp := Block84992.hp1092853, r := 893461, t := 863820, hrt := by decide, hc1 := Block84992.hc11092853, hpExp := Block84992.hpExp1092853, ht := by decide },
  { original := ⟨85166, by norm_num⟩, p := 1092893, hp := Block84992.hp1092893, r := 440844, t := 771068, hrt := by decide, hc1 := Block84992.hc11092893, hpExp := Block84992.hpExp1092893, ht := by decide },
  { original := ⟨85167, by norm_num⟩, p := 1092893, hp := Block84992.hp1092893, r := 590510, t := 9945, hrt := by decide, hc1 := Block84992.hc11092893, hpExp := Block84992.hpExp1092893, ht := by decide },
  { original := ⟨85168, by norm_num⟩, p := 1092893, hp := Block84992.hp1092893, r := 719997, t := 311880, hrt := by decide, hc1 := Block84992.hc11092893, hpExp := Block84992.hpExp1092893, ht := by decide },
  { original := ⟨85169, by norm_num⟩, p := 1092901, hp := Block84992.hp1092901, r := 352195, t := 351853, hrt := by decide, hc1 := Block84992.hc11092901, hpExp := Block84992.hpExp1092901, ht := by decide },
  { original := ⟨85170, by norm_num⟩, p := 1092911, hp := Block84992.hp1092911, r := 397158, t := 580978, hrt := by decide, hc1 := Block84992.hc11092911, hpExp := Block84992.hpExp1092911, ht := by decide },
  { original := ⟨85171, by norm_num⟩, p := 1092929, hp := Block84992.hp1092929, r := 43031, t := 441962, hrt := by decide, hc1 := Block84992.hc11092929, hpExp := Block84992.hpExp1092929, ht := by decide },
  { original := ⟨85172, by norm_num⟩, p := 1092929, hp := Block84992.hp1092929, r := 435937, t := 994514, hrt := by decide, hc1 := Block84992.hc11092929, hpExp := Block84992.hpExp1092929, ht := by decide },
  { original := ⟨85173, by norm_num⟩, p := 1092929, hp := Block84992.hp1092929, r := 698238, t := 749382, hrt := by decide, hc1 := Block84992.hc11092929, hpExp := Block84992.hpExp1092929, ht := by decide },
  { original := ⟨85174, by norm_num⟩, p := 1092961, hp := Block84992.hp1092961, r := 148650, t := 740383, hrt := by decide, hc1 := Block84992.hc11092961, hpExp := Block84992.hpExp1092961, ht := by decide },
  { original := ⟨85175, by norm_num⟩, p := 1092961, hp := Block84992.hp1092961, r := 880136, t := 354997, hrt := by decide, hc1 := Block84992.hc11092961, hpExp := Block84992.hpExp1092961, ht := by decide },
  { original := ⟨85176, by norm_num⟩, p := 1092961, hp := Block84992.hp1092961, r := 943441, t := 1090542, hrt := by decide, hc1 := Block84992.hc11092961, hpExp := Block84992.hpExp1092961, ht := by decide },
  { original := ⟨85177, by norm_num⟩, p := 1092991, hp := Block84992.hp1092991, r := 189323, t := 547519, hrt := by decide, hc1 := Block84992.hc11092991, hpExp := Block84992.hpExp1092991, ht := by decide },
  { original := ⟨85178, by norm_num⟩, p := 1092991, hp := Block84992.hp1092991, r := 390311, t := 345601, hrt := by decide, hc1 := Block84992.hc11092991, hpExp := Block84992.hpExp1092991, ht := by decide },
  { original := ⟨85179, by norm_num⟩, p := 1092991, hp := Block84992.hp1092991, r := 412537, t := 199871, hrt := by decide, hc1 := Block84992.hc11092991, hpExp := Block84992.hpExp1092991, ht := by decide },
  { original := ⟨85180, by norm_num⟩, p := 1093007, hp := Block84992.hp1093007, r := 296160, t := 795055, hrt := by decide, hc1 := Block84992.hc11093007, hpExp := Block84992.hpExp1093007, ht := by decide },
  { original := ⟨85181, by norm_num⟩, p := 1093033, hp := Block84992.hp1093033, r := 322235, t := 1079238, hrt := by decide, hc1 := Block84992.hc11093033, hpExp := Block84992.hpExp1093033, ht := by decide },
  { original := ⟨85182, by norm_num⟩, p := 1093061, hp := Block84992.hp1093061, r := 386256, t := 847297, hrt := by decide, hc1 := Block84992.hc11093061, hpExp := Block84992.hpExp1093061, ht := by decide },
  { original := ⟨85183, by norm_num⟩, p := 1093069, hp := Block84992.hp1093069, r := 853453, t := 390889, hrt := by decide, hc1 := Block84992.hc11093069, hpExp := Block84992.hpExp1093069, ht := by decide },
  { original := ⟨85184, by norm_num⟩, p := 1093087, hp := Block84992.hp1093087, r := 183435, t := 1034168, hrt := by decide, hc1 := Block84992.hc11093087, hpExp := Block84992.hpExp1093087, ht := by decide },
  { original := ⟨85185, by norm_num⟩, p := 1093087, hp := Block84992.hp1093087, r := 808251, t := 88210, hrt := by decide, hc1 := Block84992.hc11093087, hpExp := Block84992.hpExp1093087, ht := by decide },
  { original := ⟨85186, by norm_num⟩, p := 1093087, hp := Block84992.hp1093087, r := 816116, t := 1063796, hrt := by decide, hc1 := Block84992.hc11093087, hpExp := Block84992.hpExp1093087, ht := by decide },
  { original := ⟨85187, by norm_num⟩, p := 1093109, hp := Block84992.hp1093109, r := 361683, t := 791939, hrt := by decide, hc1 := Block84992.hc11093109, hpExp := Block84992.hpExp1093109, ht := by decide },
  { original := ⟨85188, by norm_num⟩, p := 1093129, hp := Block84992.hp1093129, r := 128991, t := 1027635, hrt := by decide, hc1 := Block84992.hc11093129, hpExp := Block84992.hpExp1093129, ht := by decide },
  { original := ⟨85189, by norm_num⟩, p := 1093129, hp := Block84992.hp1093129, r := 445013, t := 932582, hrt := by decide, hc1 := Block84992.hc11093129, hpExp := Block84992.hpExp1093129, ht := by decide },
  { original := ⟨85190, by norm_num⟩, p := 1093129, hp := Block84992.hp1093129, r := 910955, t := 226041, hrt := by decide, hc1 := Block84992.hc11093129, hpExp := Block84992.hpExp1093129, ht := by decide },
  { original := ⟨85191, by norm_num⟩, p := 1093133, hp := Block84992.hp1093133, r := 704487, t := 3115, hrt := by decide, hc1 := Block84992.hc11093133, hpExp := Block84992.hpExp1093133, ht := by decide },
  { original := ⟨85192, by norm_num⟩, p := 1093159, hp := Block84992.hp1093159, r := 518645, t := 275148, hrt := by decide, hc1 := Block84992.hc11093159, hpExp := Block84992.hpExp1093159, ht := by decide },
  { original := ⟨85193, by norm_num⟩, p := 1093163, hp := Block84992.hp1093163, r := 236201, t := 499289, hrt := by decide, hc1 := Block84992.hc11093163, hpExp := Block84992.hpExp1093163, ht := by decide },
  { original := ⟨85194, by norm_num⟩, p := 1093177, hp := Block84992.hp1093177, r := 1010091, t := 314197, hrt := by decide, hc1 := Block84992.hc11093177, hpExp := Block84992.hpExp1093177, ht := by decide },
  { original := ⟨85195, by norm_num⟩, p := 1093201, hp := Block84992.hp1093201, r := 418738, t := 86880, hrt := by decide, hc1 := Block84992.hc11093201, hpExp := Block84992.hpExp1093201, ht := by decide },
  { original := ⟨85196, by norm_num⟩, p := 1093223, hp := Block84992.hp1093223, r := 303481, t := 665969, hrt := by decide, hc1 := Block84992.hc11093223, hpExp := Block84992.hpExp1093223, ht := by decide },
  { original := ⟨85197, by norm_num⟩, p := 1093237, hp := Block84992.hp1093237, r := 28780, t := 55819, hrt := by decide, hc1 := Block84992.hc11093237, hpExp := Block84992.hpExp1093237, ht := by decide },
  { original := ⟨85198, by norm_num⟩, p := 1093237, hp := Block84992.hp1093237, r := 1023773, t := 438031, hrt := by decide, hc1 := Block84992.hc11093237, hpExp := Block84992.hpExp1093237, ht := by decide },
  { original := ⟨85199, by norm_num⟩, p := 1093237, hp := Block84992.hp1093237, r := 1048302, t := 599387, hrt := by decide, hc1 := Block84992.hc11093237, hpExp := Block84992.hpExp1093237, ht := by decide },
  { original := ⟨85200, by norm_num⟩, p := 1093243, hp := Block84992.hp1093243, r := 970696, t := 301778, hrt := by decide, hc1 := Block84992.hc11093243, hpExp := Block84992.hpExp1093243, ht := by decide },
  { original := ⟨85201, by norm_num⟩, p := 1093273, hp := Block84992.hp1093273, r := 653108, t := 949870, hrt := by decide, hc1 := Block84992.hc11093273, hpExp := Block84992.hpExp1093273, ht := by decide },
  { original := ⟨85202, by norm_num⟩, p := 1093283, hp := Block84992.hp1093283, r := 248644, t := 804508, hrt := by decide, hc1 := Block84992.hc11093283, hpExp := Block84992.hpExp1093283, ht := by decide },
  { original := ⟨85203, by norm_num⟩, p := 1093289, hp := Block84992.hp1093289, r := 603825, t := 496666, hrt := by decide, hc1 := Block84992.hc11093289, hpExp := Block84992.hpExp1093289, ht := by decide },
  { original := ⟨85204, by norm_num⟩, p := 1093307, hp := Block84992.hp1093307, r := 194893, t := 874944, hrt := by decide, hc1 := Block84992.hc11093307, hpExp := Block84992.hpExp1093307, ht := by decide },
  { original := ⟨85205, by norm_num⟩, p := 1093331, hp := Block84992.hp1093331, r := 585332, t := 838019, hrt := by decide, hc1 := Block84992.hc11093331, hpExp := Block84992.hpExp1093331, ht := by decide },
  { original := ⟨85206, by norm_num⟩, p := 1093357, hp := Block84992.hp1093357, r := 57367, t := 132794, hrt := by decide, hc1 := Block84992.hc11093357, hpExp := Block84992.hpExp1093357, ht := by decide },
  { original := ⟨85207, by norm_num⟩, p := 1093357, hp := Block84992.hp1093357, r := 651148, t := 806785, hrt := by decide, hc1 := Block84992.hc11093357, hpExp := Block84992.hpExp1093357, ht := by decide },
  { original := ⟨85208, by norm_num⟩, p := 1093357, hp := Block84992.hp1093357, r := 1088882, t := 153778, hrt := by decide, hc1 := Block84992.hc11093357, hpExp := Block84992.hpExp1093357, ht := by decide },
  { original := ⟨85209, by norm_num⟩, p := 1093363, hp := Block84992.hp1093363, r := 478655, t := 375887, hrt := by decide, hc1 := Block84992.hc11093363, hpExp := Block84992.hpExp1093363, ht := by decide },
  { original := ⟨85210, by norm_num⟩, p := 1093381, hp := Block84992.hp1093381, r := 397612, t := 940573, hrt := by decide, hc1 := Block84992.hc11093381, hpExp := Block84992.hpExp1093381, ht := by decide },
  { original := ⟨85211, by norm_num⟩, p := 1093399, hp := Block84992.hp1093399, r := 122652, t := 679833, hrt := by decide, hc1 := Block84992.hc11093399, hpExp := Block84992.hpExp1093399, ht := by decide },
  { original := ⟨85212, by norm_num⟩, p := 1093409, hp := Block84992.hp1093409, r := 108622, t := 493100, hrt := by decide, hc1 := Block84992.hc11093409, hpExp := Block84992.hpExp1093409, ht := by decide },
  { original := ⟨85213, by norm_num⟩, p := 1093427, hp := Block84992.hp1093427, r := 291768, t := 7890, hrt := by decide, hc1 := Block84992.hc11093427, hpExp := Block84992.hpExp1093427, ht := by decide },
  { original := ⟨85214, by norm_num⟩, p := 1093427, hp := Block84992.hp1093427, r := 464242, t := 11983, hrt := by decide, hc1 := Block84992.hc11093427, hpExp := Block84992.hpExp1093427, ht := by decide },
  { original := ⟨85215, by norm_num⟩, p := 1093427, hp := Block84992.hp1093427, r := 649675, t := 1073554, hrt := by decide, hc1 := Block84992.hc11093427, hpExp := Block84992.hpExp1093427, ht := by decide },
  { original := ⟨85216, by norm_num⟩, p := 1093487, hp := Block84992.hp1093487, r := 435513, t := 297053, hrt := by decide, hc1 := Block84992.hc11093487, hpExp := Block84992.hpExp1093487, ht := by decide },
  { original := ⟨85217, by norm_num⟩, p := 1093529, hp := Block84992.hp1093529, r := 277323, t := 959141, hrt := by decide, hc1 := Block84992.hc11093529, hpExp := Block84992.hpExp1093529, ht := by decide },
  { original := ⟨85218, by norm_num⟩, p := 1093531, hp := Block84992.hp1093531, r := 518538, t := 956052, hrt := by decide, hc1 := Block84992.hc11093531, hpExp := Block84992.hpExp1093531, ht := by decide },
  { original := ⟨85219, by norm_num⟩, p := 1093537, hp := Block84992.hp1093537, r := 543455, t := 976228, hrt := by decide, hc1 := Block84992.hc11093537, hpExp := Block84992.hpExp1093537, ht := by decide },
  { original := ⟨85220, by norm_num⟩, p := 1093541, hp := Block84992.hp1093541, r := 481073, t := 241500, hrt := by decide, hc1 := Block84992.hc11093541, hpExp := Block84992.hpExp1093541, ht := by decide },
  { original := ⟨85221, by norm_num⟩, p := 1093553, hp := Block84992.hp1093553, r := 365924, t := 692297, hrt := by decide, hc1 := Block84992.hc11093553, hpExp := Block84992.hpExp1093553, ht := by decide },
  { original := ⟨85222, by norm_num⟩, p := 1093553, hp := Block84992.hp1093553, r := 675769, t := 1047182, hrt := by decide, hc1 := Block84992.hc11093553, hpExp := Block84992.hpExp1093553, ht := by decide },
  { original := ⟨85223, by norm_num⟩, p := 1093553, hp := Block84992.hp1093553, r := 1074809, t := 447627, hrt := by decide, hc1 := Block84992.hc11093553, hpExp := Block84992.hpExp1093553, ht := by decide },
  { original := ⟨85224, by norm_num⟩, p := 1093571, hp := Block84992.hp1093571, r := 423302, t := 267560, hrt := by decide, hc1 := Block84992.hc11093571, hpExp := Block84992.hpExp1093571, ht := by decide },
  { original := ⟨85225, by norm_num⟩, p := 1093577, hp := Block84992.hp1093577, r := 126839, t := 355827, hrt := by decide, hc1 := Block84992.hc11093577, hpExp := Block84992.hpExp1093577, ht := by decide },
  { original := ⟨85226, by norm_num⟩, p := 1093591, hp := Block84992.hp1093591, r := 952192, t := 839219, hrt := by decide, hc1 := Block84992.hc11093591, hpExp := Block84992.hpExp1093591, ht := by decide },
  { original := ⟨85227, by norm_num⟩, p := 1093639, hp := Block84992.hp1093639, r := 783389, t := 1088507, hrt := by decide, hc1 := Block84992.hc11093639, hpExp := Block84992.hpExp1093639, ht := by decide },
  { original := ⟨85228, by norm_num⟩, p := 1093657, hp := Block84992.hp1093657, r := 391156, t := 1050167, hrt := by decide, hc1 := Block84992.hc11093657, hpExp := Block84992.hpExp1093657, ht := by decide },
  { original := ⟨85229, by norm_num⟩, p := 1093663, hp := Block84992.hp1093663, r := 270532, t := 947221, hrt := by decide, hc1 := Block84992.hc11093663, hpExp := Block84992.hpExp1093663, ht := by decide },
  { original := ⟨85230, by norm_num⟩, p := 1093667, hp := Block84992.hp1093667, r := 183349, t := 553918, hrt := by decide, hc1 := Block84992.hc11093667, hpExp := Block84992.hpExp1093667, ht := by decide },
  { original := ⟨85231, by norm_num⟩, p := 1093679, hp := Block84992.hp1093679, r := 511714, t := 430149, hrt := by decide, hc1 := Block84992.hc11093679, hpExp := Block84992.hpExp1093679, ht := by decide },
  { original := ⟨85232, by norm_num⟩, p := 1093679, hp := Block84992.hp1093679, r := 628928, t := 56249, hrt := by decide, hc1 := Block84992.hc11093679, hpExp := Block84992.hpExp1093679, ht := by decide },
  { original := ⟨85233, by norm_num⟩, p := 1093679, hp := Block84992.hp1093679, r := 1043864, t := 607281, hrt := by decide, hc1 := Block84992.hc11093679, hpExp := Block84992.hpExp1093679, ht := by decide },
  { original := ⟨85234, by norm_num⟩, p := 1093699, hp := Block84992.hp1093699, r := 971551, t := 616099, hrt := by decide, hc1 := Block84992.hc11093699, hpExp := Block84992.hpExp1093699, ht := by decide },
  { original := ⟨85235, by norm_num⟩, p := 1093723, hp := Block84992.hp1093723, r := 542591, t := 136633, hrt := by decide, hc1 := Block84992.hc11093723, hpExp := Block84992.hpExp1093723, ht := by decide },
  { original := ⟨85236, by norm_num⟩, p := 1093733, hp := Block84992.hp1093733, r := 378538, t := 42669, hrt := by decide, hc1 := Block84992.hc11093733, hpExp := Block84992.hpExp1093733, ht := by decide },
  { original := ⟨85237, by norm_num⟩, p := 1093739, hp := Block84992.hp1093739, r := 954124, t := 607326, hrt := by decide, hc1 := Block84992.hc11093739, hpExp := Block84992.hpExp1093739, ht := by decide },
  { original := ⟨85238, by norm_num⟩, p := 1093753, hp := Block84992.hp1093753, r := 839163, t := 593158, hrt := by decide, hc1 := Block84992.hc11093753, hpExp := Block84992.hpExp1093753, ht := by decide },
  { original := ⟨85239, by norm_num⟩, p := 1093789, hp := Block84992.hp1093789, r := 451670, t := 781767, hrt := by decide, hc1 := Block84992.hc11093789, hpExp := Block84992.hpExp1093789, ht := by decide },
  { original := ⟨85240, by norm_num⟩, p := 1093837, hp := Block84992.hp1093837, r := 224805, t := 730320, hrt := by decide, hc1 := Block84992.hc11093837, hpExp := Block84992.hpExp1093837, ht := by decide },
  { original := ⟨85241, by norm_num⟩, p := 1093843, hp := Block84992.hp1093843, r := 91756, t := 559027, hrt := by decide, hc1 := Block84992.hc11093843, hpExp := Block84992.hpExp1093843, ht := by decide },
  { original := ⟨85242, by norm_num⟩, p := 1093847, hp := Block84992.hp1093847, r := 776828, t := 421096, hrt := by decide, hc1 := Block84992.hc11093847, hpExp := Block84992.hpExp1093847, ht := by decide },
  { original := ⟨85243, by norm_num⟩, p := 1093871, hp := Block84992.hp1093871, r := 301953, t := 227658, hrt := by decide, hc1 := Block84992.hc11093871, hpExp := Block84992.hpExp1093871, ht := by decide },
  { original := ⟨85244, by norm_num⟩, p := 1093889, hp := Block84992.hp1093889, r := 701450, t := 605838, hrt := by decide, hc1 := Block84992.hc11093889, hpExp := Block84992.hpExp1093889, ht := by decide },
  { original := ⟨85245, by norm_num⟩, p := 1093901, hp := Block84992.hp1093901, r := 651686, t := 298244, hrt := by decide, hc1 := Block84992.hc11093901, hpExp := Block84992.hpExp1093901, ht := by decide },
  { original := ⟨85246, by norm_num⟩, p := 1093907, hp := Block84992.hp1093907, r := 257578, t := 782549, hrt := by decide, hc1 := Block84992.hc11093907, hpExp := Block84992.hpExp1093907, ht := by decide },
  { original := ⟨85247, by norm_num⟩, p := 1093907, hp := Block84992.hp1093907, r := 757789, t := 95514, hrt := by decide, hc1 := Block84992.hc11093907, hpExp := Block84992.hpExp1093907, ht := by decide },
  { original := ⟨85248, by norm_num⟩, p := 1093907, hp := Block84992.hp1093907, r := 809467, t := 215844, hrt := by decide, hc1 := Block84992.hc11093907, hpExp := Block84992.hpExp1093907, ht := by decide },
  { original := ⟨85249, by norm_num⟩, p := 1093927, hp := Block84992.hp1093927, r := 699026, t := 24825, hrt := by decide, hc1 := Block84992.hc11093927, hpExp := Block84992.hpExp1093927, ht := by decide },
  { original := ⟨85250, by norm_num⟩, p := 1093943, hp := Block84992.hp1093943, r := 873905, t := 827561, hrt := by decide, hc1 := Block84992.hc11093943, hpExp := Block84992.hpExp1093943, ht := by decide },
  { original := ⟨85251, by norm_num⟩, p := 1093951, hp := Block84992.hp1093951, r := 307674, t := 1081393, hrt := by decide, hc1 := Block84992.hc11093951, hpExp := Block84992.hpExp1093951, ht := by decide },
  { original := ⟨85252, by norm_num⟩, p := 1093951, hp := Block84992.hp1093951, r := 696798, t := 233405, hrt := by decide, hc1 := Block84992.hc11093951, hpExp := Block84992.hpExp1093951, ht := by decide },
  { original := ⟨85253, by norm_num⟩, p := 1093951, hp := Block84992.hp1093951, r := 732847, t := 873104, hrt := by decide, hc1 := Block84992.hc11093951, hpExp := Block84992.hpExp1093951, ht := by decide },
  { original := ⟨85254, by norm_num⟩, p := 1093957, hp := Block84992.hp1093957, r := 1022032, t := 346150, hrt := by decide, hc1 := Block84992.hc11093957, hpExp := Block84992.hpExp1093957, ht := by decide },
  { original := ⟨85255, by norm_num⟩, p := 1093991, hp := Block84992.hp1093991, r := 902937, t := 578295, hrt := by decide, hc1 := Block84992.hc11093991, hpExp := Block84992.hpExp1093991, ht := by decide },
  { original := ⟨85256, by norm_num⟩, p := 1093993, hp := Block84992.hp1093993, r := 728842, t := 1712, hrt := by decide, hc1 := Block84992.hc11093993, hpExp := Block84992.hpExp1093993, ht := by decide },
  { original := ⟨85257, by norm_num⟩, p := 1093997, hp := Block84992.hp1093997, r := 321287, t := 838056, hrt := by decide, hc1 := Block84992.hc11093997, hpExp := Block84992.hpExp1093997, ht := by decide },
  { original := ⟨85258, by norm_num⟩, p := 1093997, hp := Block84992.hp1093997, r := 579194, t := 540233, hrt := by decide, hc1 := Block84992.hc11093997, hpExp := Block84992.hpExp1093997, ht := by decide },
  { original := ⟨85259, by norm_num⟩, p := 1093997, hp := Block84992.hp1093997, r := 660755, t := 809705, hrt := by decide, hc1 := Block84992.hc11093997, hpExp := Block84992.hpExp1093997, ht := by decide },
  { original := ⟨85260, by norm_num⟩, p := 1093999, hp := Block84992.hp1093999, r := 627031, t := 999093, hrt := by decide, hc1 := Block84992.hc11093999, hpExp := Block84992.hpExp1093999, ht := by decide },
  { original := ⟨85261, by norm_num⟩, p := 1094011, hp := Block84992.hp1094011, r := 396525, t := 465776, hrt := by decide, hc1 := Block84992.hc11094011, hpExp := Block84992.hpExp1094011, ht := by decide },
  { original := ⟨85262, by norm_num⟩, p := 1094029, hp := Block84992.hp1094029, r := 233996, t := 67083, hrt := by decide, hc1 := Block84992.hc11094029, hpExp := Block84992.hpExp1094029, ht := by decide },
  { original := ⟨85263, by norm_num⟩, p := 1094047, hp := Block84992.hp1094047, r := 624255, t := 914395, hrt := by decide, hc1 := Block84992.hc11094047, hpExp := Block84992.hpExp1094047, ht := by decide },
  { original := ⟨85264, by norm_num⟩, p := 1094057, hp := Block84992.hp1094057, r := 405455, t := 553812, hrt := by decide, hc1 := Block84992.hc11094057, hpExp := Block84992.hpExp1094057, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime84992 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert84992 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert84992_original : CertSeq 84992 cert84992 := by intro i; fin_cases i <;> rfl

theorem cert84992_rawRoot (i : Fin 256) : rawEval (cert84992 i).p (cert84992 i).r = 0 := by
  exact cert_rawRoot (cert84992 i)

@[simp] theorem prime84992_absNorm (i : Fin 256) :
    (prime84992 i).asIdeal.absNorm = (cert84992 i).p := by
  simp [prime84992]

@[simp] theorem prime84992_inertiaDeg (i : Fin 256) :
    (prime84992 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime84992]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert84992_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert84992_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84992_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84992_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
