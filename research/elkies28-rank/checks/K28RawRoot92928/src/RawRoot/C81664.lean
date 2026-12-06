import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block81664
theorem hp1044749 : Nat.Prime 1044749 := by norm_num
theorem hc11044749 : (K28Cubic.c1 : ZMod 1044749) ≠ 0 := by decide
theorem hpExp1044749 : ¬ 1044749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044751 : Nat.Prime 1044751 := by norm_num
theorem hc11044751 : (K28Cubic.c1 : ZMod 1044751) ≠ 0 := by decide
theorem hpExp1044751 : ¬ 1044751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044779 : Nat.Prime 1044779 := by norm_num
theorem hc11044779 : (K28Cubic.c1 : ZMod 1044779) ≠ 0 := by decide
theorem hpExp1044779 : ¬ 1044779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044833 : Nat.Prime 1044833 := by norm_num
theorem hc11044833 : (K28Cubic.c1 : ZMod 1044833) ≠ 0 := by decide
theorem hpExp1044833 : ¬ 1044833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044839 : Nat.Prime 1044839 := by norm_num
theorem hc11044839 : (K28Cubic.c1 : ZMod 1044839) ≠ 0 := by decide
theorem hpExp1044839 : ¬ 1044839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044851 : Nat.Prime 1044851 := by norm_num
theorem hc11044851 : (K28Cubic.c1 : ZMod 1044851) ≠ 0 := by decide
theorem hpExp1044851 : ¬ 1044851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044877 : Nat.Prime 1044877 := by norm_num
theorem hc11044877 : (K28Cubic.c1 : ZMod 1044877) ≠ 0 := by decide
theorem hpExp1044877 : ¬ 1044877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044889 : Nat.Prime 1044889 := by norm_num
theorem hc11044889 : (K28Cubic.c1 : ZMod 1044889) ≠ 0 := by decide
theorem hpExp1044889 : ¬ 1044889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044931 : Nat.Prime 1044931 := by norm_num
theorem hc11044931 : (K28Cubic.c1 : ZMod 1044931) ≠ 0 := by decide
theorem hpExp1044931 : ¬ 1044931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044971 : Nat.Prime 1044971 := by norm_num
theorem hc11044971 : (K28Cubic.c1 : ZMod 1044971) ≠ 0 := by decide
theorem hpExp1044971 : ¬ 1044971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044997 : Nat.Prime 1044997 := by norm_num
theorem hc11044997 : (K28Cubic.c1 : ZMod 1044997) ≠ 0 := by decide
theorem hpExp1044997 : ¬ 1044997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045003 : Nat.Prime 1045003 := by norm_num
theorem hc11045003 : (K28Cubic.c1 : ZMod 1045003) ≠ 0 := by decide
theorem hpExp1045003 : ¬ 1045003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045013 : Nat.Prime 1045013 := by norm_num
theorem hc11045013 : (K28Cubic.c1 : ZMod 1045013) ≠ 0 := by decide
theorem hpExp1045013 : ¬ 1045013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045027 : Nat.Prime 1045027 := by norm_num
theorem hc11045027 : (K28Cubic.c1 : ZMod 1045027) ≠ 0 := by decide
theorem hpExp1045027 : ¬ 1045027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045043 : Nat.Prime 1045043 := by norm_num
theorem hc11045043 : (K28Cubic.c1 : ZMod 1045043) ≠ 0 := by decide
theorem hpExp1045043 : ¬ 1045043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045063 : Nat.Prime 1045063 := by norm_num
theorem hc11045063 : (K28Cubic.c1 : ZMod 1045063) ≠ 0 := by decide
theorem hpExp1045063 : ¬ 1045063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045081 : Nat.Prime 1045081 := by norm_num
theorem hc11045081 : (K28Cubic.c1 : ZMod 1045081) ≠ 0 := by decide
theorem hpExp1045081 : ¬ 1045081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045111 : Nat.Prime 1045111 := by norm_num
theorem hc11045111 : (K28Cubic.c1 : ZMod 1045111) ≠ 0 := by decide
theorem hpExp1045111 : ¬ 1045111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045117 : Nat.Prime 1045117 := by norm_num
theorem hc11045117 : (K28Cubic.c1 : ZMod 1045117) ≠ 0 := by decide
theorem hpExp1045117 : ¬ 1045117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045151 : Nat.Prime 1045151 := by norm_num
theorem hc11045151 : (K28Cubic.c1 : ZMod 1045151) ≠ 0 := by decide
theorem hpExp1045151 : ¬ 1045151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045157 : Nat.Prime 1045157 := by norm_num
theorem hc11045157 : (K28Cubic.c1 : ZMod 1045157) ≠ 0 := by decide
theorem hpExp1045157 : ¬ 1045157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045183 : Nat.Prime 1045183 := by norm_num
theorem hc11045183 : (K28Cubic.c1 : ZMod 1045183) ≠ 0 := by decide
theorem hpExp1045183 : ¬ 1045183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045193 : Nat.Prime 1045193 := by norm_num
theorem hc11045193 : (K28Cubic.c1 : ZMod 1045193) ≠ 0 := by decide
theorem hpExp1045193 : ¬ 1045193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045223 : Nat.Prime 1045223 := by norm_num
theorem hc11045223 : (K28Cubic.c1 : ZMod 1045223) ≠ 0 := by decide
theorem hpExp1045223 : ¬ 1045223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045241 : Nat.Prime 1045241 := by norm_num
theorem hc11045241 : (K28Cubic.c1 : ZMod 1045241) ≠ 0 := by decide
theorem hpExp1045241 : ¬ 1045241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045273 : Nat.Prime 1045273 := by norm_num
theorem hc11045273 : (K28Cubic.c1 : ZMod 1045273) ≠ 0 := by decide
theorem hpExp1045273 : ¬ 1045273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045277 : Nat.Prime 1045277 := by norm_num
theorem hc11045277 : (K28Cubic.c1 : ZMod 1045277) ≠ 0 := by decide
theorem hpExp1045277 : ¬ 1045277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045367 : Nat.Prime 1045367 := by norm_num
theorem hc11045367 : (K28Cubic.c1 : ZMod 1045367) ≠ 0 := by decide
theorem hpExp1045367 : ¬ 1045367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045393 : Nat.Prime 1045393 := by norm_num
theorem hc11045393 : (K28Cubic.c1 : ZMod 1045393) ≠ 0 := by decide
theorem hpExp1045393 : ¬ 1045393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045409 : Nat.Prime 1045409 := by norm_num
theorem hc11045409 : (K28Cubic.c1 : ZMod 1045409) ≠ 0 := by decide
theorem hpExp1045409 : ¬ 1045409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045423 : Nat.Prime 1045423 := by norm_num
theorem hc11045423 : (K28Cubic.c1 : ZMod 1045423) ≠ 0 := by decide
theorem hpExp1045423 : ¬ 1045423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045427 : Nat.Prime 1045427 := by norm_num
theorem hc11045427 : (K28Cubic.c1 : ZMod 1045427) ≠ 0 := by decide
theorem hpExp1045427 : ¬ 1045427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045469 : Nat.Prime 1045469 := by norm_num
theorem hc11045469 : (K28Cubic.c1 : ZMod 1045469) ≠ 0 := by decide
theorem hpExp1045469 : ¬ 1045469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045487 : Nat.Prime 1045487 := by norm_num
theorem hc11045487 : (K28Cubic.c1 : ZMod 1045487) ≠ 0 := by decide
theorem hpExp1045487 : ¬ 1045487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045507 : Nat.Prime 1045507 := by norm_num
theorem hc11045507 : (K28Cubic.c1 : ZMod 1045507) ≠ 0 := by decide
theorem hpExp1045507 : ¬ 1045507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045529 : Nat.Prime 1045529 := by norm_num
theorem hc11045529 : (K28Cubic.c1 : ZMod 1045529) ≠ 0 := by decide
theorem hpExp1045529 : ¬ 1045529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045543 : Nat.Prime 1045543 := by norm_num
theorem hc11045543 : (K28Cubic.c1 : ZMod 1045543) ≠ 0 := by decide
theorem hpExp1045543 : ¬ 1045543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045559 : Nat.Prime 1045559 := by norm_num
theorem hc11045559 : (K28Cubic.c1 : ZMod 1045559) ≠ 0 := by decide
theorem hpExp1045559 : ¬ 1045559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045573 : Nat.Prime 1045573 := by norm_num
theorem hc11045573 : (K28Cubic.c1 : ZMod 1045573) ≠ 0 := by decide
theorem hpExp1045573 : ¬ 1045573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045607 : Nat.Prime 1045607 := by norm_num
theorem hc11045607 : (K28Cubic.c1 : ZMod 1045607) ≠ 0 := by decide
theorem hpExp1045607 : ¬ 1045607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045633 : Nat.Prime 1045633 := by norm_num
theorem hc11045633 : (K28Cubic.c1 : ZMod 1045633) ≠ 0 := by decide
theorem hpExp1045633 : ¬ 1045633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045643 : Nat.Prime 1045643 := by norm_num
theorem hc11045643 : (K28Cubic.c1 : ZMod 1045643) ≠ 0 := by decide
theorem hpExp1045643 : ¬ 1045643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045651 : Nat.Prime 1045651 := by norm_num
theorem hc11045651 : (K28Cubic.c1 : ZMod 1045651) ≠ 0 := by decide
theorem hpExp1045651 : ¬ 1045651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045663 : Nat.Prime 1045663 := by norm_num
theorem hc11045663 : (K28Cubic.c1 : ZMod 1045663) ≠ 0 := by decide
theorem hpExp1045663 : ¬ 1045663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045679 : Nat.Prime 1045679 := by norm_num
theorem hc11045679 : (K28Cubic.c1 : ZMod 1045679) ≠ 0 := by decide
theorem hpExp1045679 : ¬ 1045679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045691 : Nat.Prime 1045691 := by norm_num
theorem hc11045691 : (K28Cubic.c1 : ZMod 1045691) ≠ 0 := by decide
theorem hpExp1045691 : ¬ 1045691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045727 : Nat.Prime 1045727 := by norm_num
theorem hc11045727 : (K28Cubic.c1 : ZMod 1045727) ≠ 0 := by decide
theorem hpExp1045727 : ¬ 1045727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045729 : Nat.Prime 1045729 := by norm_num
theorem hc11045729 : (K28Cubic.c1 : ZMod 1045729) ≠ 0 := by decide
theorem hpExp1045729 : ¬ 1045729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045739 : Nat.Prime 1045739 := by norm_num
theorem hc11045739 : (K28Cubic.c1 : ZMod 1045739) ≠ 0 := by decide
theorem hpExp1045739 : ¬ 1045739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045799 : Nat.Prime 1045799 := by norm_num
theorem hc11045799 : (K28Cubic.c1 : ZMod 1045799) ≠ 0 := by decide
theorem hpExp1045799 : ¬ 1045799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045801 : Nat.Prime 1045801 := by norm_num
theorem hc11045801 : (K28Cubic.c1 : ZMod 1045801) ≠ 0 := by decide
theorem hpExp1045801 : ¬ 1045801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045819 : Nat.Prime 1045819 := by norm_num
theorem hc11045819 : (K28Cubic.c1 : ZMod 1045819) ≠ 0 := by decide
theorem hpExp1045819 : ¬ 1045819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045829 : Nat.Prime 1045829 := by norm_num
theorem hc11045829 : (K28Cubic.c1 : ZMod 1045829) ≠ 0 := by decide
theorem hpExp1045829 : ¬ 1045829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045841 : Nat.Prime 1045841 := by norm_num
theorem hc11045841 : (K28Cubic.c1 : ZMod 1045841) ≠ 0 := by decide
theorem hpExp1045841 : ¬ 1045841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045859 : Nat.Prime 1045859 := by norm_num
theorem hc11045859 : (K28Cubic.c1 : ZMod 1045859) ≠ 0 := by decide
theorem hpExp1045859 : ¬ 1045859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045903 : Nat.Prime 1045903 := by norm_num
theorem hc11045903 : (K28Cubic.c1 : ZMod 1045903) ≠ 0 := by decide
theorem hpExp1045903 : ¬ 1045903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045907 : Nat.Prime 1045907 := by norm_num
theorem hc11045907 : (K28Cubic.c1 : ZMod 1045907) ≠ 0 := by decide
theorem hpExp1045907 : ¬ 1045907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045963 : Nat.Prime 1045963 := by norm_num
theorem hc11045963 : (K28Cubic.c1 : ZMod 1045963) ≠ 0 := by decide
theorem hpExp1045963 : ¬ 1045963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045987 : Nat.Prime 1045987 := by norm_num
theorem hc11045987 : (K28Cubic.c1 : ZMod 1045987) ≠ 0 := by decide
theorem hpExp1045987 : ¬ 1045987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1045997 : Nat.Prime 1045997 := by norm_num
theorem hc11045997 : (K28Cubic.c1 : ZMod 1045997) ≠ 0 := by decide
theorem hpExp1045997 : ¬ 1045997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1045997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046047 : Nat.Prime 1046047 := by norm_num
theorem hc11046047 : (K28Cubic.c1 : ZMod 1046047) ≠ 0 := by decide
theorem hpExp1046047 : ¬ 1046047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046069 : Nat.Prime 1046069 := by norm_num
theorem hc11046069 : (K28Cubic.c1 : ZMod 1046069) ≠ 0 := by decide
theorem hpExp1046069 : ¬ 1046069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046077 : Nat.Prime 1046077 := by norm_num
theorem hc11046077 : (K28Cubic.c1 : ZMod 1046077) ≠ 0 := by decide
theorem hpExp1046077 : ¬ 1046077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046081 : Nat.Prime 1046081 := by norm_num
theorem hc11046081 : (K28Cubic.c1 : ZMod 1046081) ≠ 0 := by decide
theorem hpExp1046081 : ¬ 1046081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046113 : Nat.Prime 1046113 := by norm_num
theorem hc11046113 : (K28Cubic.c1 : ZMod 1046113) ≠ 0 := by decide
theorem hpExp1046113 : ¬ 1046113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046119 : Nat.Prime 1046119 := by norm_num
theorem hc11046119 : (K28Cubic.c1 : ZMod 1046119) ≠ 0 := by decide
theorem hpExp1046119 : ¬ 1046119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046179 : Nat.Prime 1046179 := by norm_num
theorem hc11046179 : (K28Cubic.c1 : ZMod 1046179) ≠ 0 := by decide
theorem hpExp1046179 : ¬ 1046179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046183 : Nat.Prime 1046183 := by norm_num
theorem hc11046183 : (K28Cubic.c1 : ZMod 1046183) ≠ 0 := by decide
theorem hpExp1046183 : ¬ 1046183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046189 : Nat.Prime 1046189 := by norm_num
theorem hc11046189 : (K28Cubic.c1 : ZMod 1046189) ≠ 0 := by decide
theorem hpExp1046189 : ¬ 1046189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046191 : Nat.Prime 1046191 := by norm_num
theorem hc11046191 : (K28Cubic.c1 : ZMod 1046191) ≠ 0 := by decide
theorem hpExp1046191 : ¬ 1046191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046203 : Nat.Prime 1046203 := by norm_num
theorem hc11046203 : (K28Cubic.c1 : ZMod 1046203) ≠ 0 := by decide
theorem hpExp1046203 : ¬ 1046203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046207 : Nat.Prime 1046207 := by norm_num
theorem hc11046207 : (K28Cubic.c1 : ZMod 1046207) ≠ 0 := by decide
theorem hpExp1046207 : ¬ 1046207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046329 : Nat.Prime 1046329 := by norm_num
theorem hc11046329 : (K28Cubic.c1 : ZMod 1046329) ≠ 0 := by decide
theorem hpExp1046329 : ¬ 1046329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046371 : Nat.Prime 1046371 := by norm_num
theorem hc11046371 : (K28Cubic.c1 : ZMod 1046371) ≠ 0 := by decide
theorem hpExp1046371 : ¬ 1046371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046393 : Nat.Prime 1046393 := by norm_num
theorem hc11046393 : (K28Cubic.c1 : ZMod 1046393) ≠ 0 := by decide
theorem hpExp1046393 : ¬ 1046393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046413 : Nat.Prime 1046413 := by norm_num
theorem hc11046413 : (K28Cubic.c1 : ZMod 1046413) ≠ 0 := by decide
theorem hpExp1046413 : ¬ 1046413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046449 : Nat.Prime 1046449 := by norm_num
theorem hc11046449 : (K28Cubic.c1 : ZMod 1046449) ≠ 0 := by decide
theorem hpExp1046449 : ¬ 1046449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046459 : Nat.Prime 1046459 := by norm_num
theorem hc11046459 : (K28Cubic.c1 : ZMod 1046459) ≠ 0 := by decide
theorem hpExp1046459 : ¬ 1046459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046497 : Nat.Prime 1046497 := by norm_num
theorem hc11046497 : (K28Cubic.c1 : ZMod 1046497) ≠ 0 := by decide
theorem hpExp1046497 : ¬ 1046497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046519 : Nat.Prime 1046519 := by norm_num
theorem hc11046519 : (K28Cubic.c1 : ZMod 1046519) ≠ 0 := by decide
theorem hpExp1046519 : ¬ 1046519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046557 : Nat.Prime 1046557 := by norm_num
theorem hc11046557 : (K28Cubic.c1 : ZMod 1046557) ≠ 0 := by decide
theorem hpExp1046557 : ¬ 1046557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046579 : Nat.Prime 1046579 := by norm_num
theorem hc11046579 : (K28Cubic.c1 : ZMod 1046579) ≠ 0 := by decide
theorem hpExp1046579 : ¬ 1046579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046597 : Nat.Prime 1046597 := by norm_num
theorem hc11046597 : (K28Cubic.c1 : ZMod 1046597) ≠ 0 := by decide
theorem hpExp1046597 : ¬ 1046597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046627 : Nat.Prime 1046627 := by norm_num
theorem hc11046627 : (K28Cubic.c1 : ZMod 1046627) ≠ 0 := by decide
theorem hpExp1046627 : ¬ 1046627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046657 : Nat.Prime 1046657 := by norm_num
theorem hc11046657 : (K28Cubic.c1 : ZMod 1046657) ≠ 0 := by decide
theorem hpExp1046657 : ¬ 1046657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046659 : Nat.Prime 1046659 := by norm_num
theorem hc11046659 : (K28Cubic.c1 : ZMod 1046659) ≠ 0 := by decide
theorem hpExp1046659 : ¬ 1046659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046677 : Nat.Prime 1046677 := by norm_num
theorem hc11046677 : (K28Cubic.c1 : ZMod 1046677) ≠ 0 := by decide
theorem hpExp1046677 : ¬ 1046677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046681 : Nat.Prime 1046681 := by norm_num
theorem hc11046681 : (K28Cubic.c1 : ZMod 1046681) ≠ 0 := by decide
theorem hpExp1046681 : ¬ 1046681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046701 : Nat.Prime 1046701 := by norm_num
theorem hc11046701 : (K28Cubic.c1 : ZMod 1046701) ≠ 0 := by decide
theorem hpExp1046701 : ¬ 1046701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046711 : Nat.Prime 1046711 := by norm_num
theorem hc11046711 : (K28Cubic.c1 : ZMod 1046711) ≠ 0 := by decide
theorem hpExp1046711 : ¬ 1046711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046791 : Nat.Prime 1046791 := by norm_num
theorem hc11046791 : (K28Cubic.c1 : ZMod 1046791) ≠ 0 := by decide
theorem hpExp1046791 : ¬ 1046791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046797 : Nat.Prime 1046797 := by norm_num
theorem hc11046797 : (K28Cubic.c1 : ZMod 1046797) ≠ 0 := by decide
theorem hpExp1046797 : ¬ 1046797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046807 : Nat.Prime 1046807 := by norm_num
theorem hc11046807 : (K28Cubic.c1 : ZMod 1046807) ≠ 0 := by decide
theorem hpExp1046807 : ¬ 1046807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046849 : Nat.Prime 1046849 := by norm_num
theorem hc11046849 : (K28Cubic.c1 : ZMod 1046849) ≠ 0 := by decide
theorem hpExp1046849 : ¬ 1046849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046863 : Nat.Prime 1046863 := by norm_num
theorem hc11046863 : (K28Cubic.c1 : ZMod 1046863) ≠ 0 := by decide
theorem hpExp1046863 : ¬ 1046863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046867 : Nat.Prime 1046867 := by norm_num
theorem hc11046867 : (K28Cubic.c1 : ZMod 1046867) ≠ 0 := by decide
theorem hpExp1046867 : ¬ 1046867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046897 : Nat.Prime 1046897 := by norm_num
theorem hc11046897 : (K28Cubic.c1 : ZMod 1046897) ≠ 0 := by decide
theorem hpExp1046897 : ¬ 1046897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046933 : Nat.Prime 1046933 := by norm_num
theorem hc11046933 : (K28Cubic.c1 : ZMod 1046933) ≠ 0 := by decide
theorem hpExp1046933 : ¬ 1046933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046951 : Nat.Prime 1046951 := by norm_num
theorem hc11046951 : (K28Cubic.c1 : ZMod 1046951) ≠ 0 := by decide
theorem hpExp1046951 : ¬ 1046951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046959 : Nat.Prime 1046959 := by norm_num
theorem hc11046959 : (K28Cubic.c1 : ZMod 1046959) ≠ 0 := by decide
theorem hpExp1046959 : ¬ 1046959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1046977 : Nat.Prime 1046977 := by norm_num
theorem hc11046977 : (K28Cubic.c1 : ZMod 1046977) ≠ 0 := by decide
theorem hpExp1046977 : ¬ 1046977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1046977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047031 : Nat.Prime 1047031 := by norm_num
theorem hc11047031 : (K28Cubic.c1 : ZMod 1047031) ≠ 0 := by decide
theorem hpExp1047031 : ¬ 1047031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047043 : Nat.Prime 1047043 := by norm_num
theorem hc11047043 : (K28Cubic.c1 : ZMod 1047043) ≠ 0 := by decide
theorem hpExp1047043 : ¬ 1047043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047061 : Nat.Prime 1047061 := by norm_num
theorem hc11047061 : (K28Cubic.c1 : ZMod 1047061) ≠ 0 := by decide
theorem hpExp1047061 : ¬ 1047061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047077 : Nat.Prime 1047077 := by norm_num
theorem hc11047077 : (K28Cubic.c1 : ZMod 1047077) ≠ 0 := by decide
theorem hpExp1047077 : ¬ 1047077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047089 : Nat.Prime 1047089 := by norm_num
theorem hc11047089 : (K28Cubic.c1 : ZMod 1047089) ≠ 0 := by decide
theorem hpExp1047089 : ¬ 1047089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047107 : Nat.Prime 1047107 := by norm_num
theorem hc11047107 : (K28Cubic.c1 : ZMod 1047107) ≠ 0 := by decide
theorem hpExp1047107 : ¬ 1047107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047127 : Nat.Prime 1047127 := by norm_num
theorem hc11047127 : (K28Cubic.c1 : ZMod 1047127) ≠ 0 := by decide
theorem hpExp1047127 : ¬ 1047127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047133 : Nat.Prime 1047133 := by norm_num
theorem hc11047133 : (K28Cubic.c1 : ZMod 1047133) ≠ 0 := by decide
theorem hpExp1047133 : ¬ 1047133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047139 : Nat.Prime 1047139 := by norm_num
theorem hc11047139 : (K28Cubic.c1 : ZMod 1047139) ≠ 0 := by decide
theorem hpExp1047139 : ¬ 1047139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047157 : Nat.Prime 1047157 := by norm_num
theorem hc11047157 : (K28Cubic.c1 : ZMod 1047157) ≠ 0 := by decide
theorem hpExp1047157 : ¬ 1047157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047173 : Nat.Prime 1047173 := by norm_num
theorem hc11047173 : (K28Cubic.c1 : ZMod 1047173) ≠ 0 := by decide
theorem hpExp1047173 : ¬ 1047173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047197 : Nat.Prime 1047197 := by norm_num
theorem hc11047197 : (K28Cubic.c1 : ZMod 1047197) ≠ 0 := by decide
theorem hpExp1047197 : ¬ 1047197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047199 : Nat.Prime 1047199 := by norm_num
theorem hc11047199 : (K28Cubic.c1 : ZMod 1047199) ≠ 0 := by decide
theorem hpExp1047199 : ¬ 1047199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047247 : Nat.Prime 1047247 := by norm_num
theorem hc11047247 : (K28Cubic.c1 : ZMod 1047247) ≠ 0 := by decide
theorem hpExp1047247 : ¬ 1047247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047281 : Nat.Prime 1047281 := by norm_num
theorem hc11047281 : (K28Cubic.c1 : ZMod 1047281) ≠ 0 := by decide
theorem hpExp1047281 : ¬ 1047281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047289 : Nat.Prime 1047289 := by norm_num
theorem hc11047289 : (K28Cubic.c1 : ZMod 1047289) ≠ 0 := by decide
theorem hpExp1047289 : ¬ 1047289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047307 : Nat.Prime 1047307 := by norm_num
theorem hc11047307 : (K28Cubic.c1 : ZMod 1047307) ≠ 0 := by decide
theorem hpExp1047307 : ¬ 1047307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047313 : Nat.Prime 1047313 := by norm_num
theorem hc11047313 : (K28Cubic.c1 : ZMod 1047313) ≠ 0 := by decide
theorem hpExp1047313 : ¬ 1047313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047323 : Nat.Prime 1047323 := by norm_num
theorem hc11047323 : (K28Cubic.c1 : ZMod 1047323) ≠ 0 := by decide
theorem hpExp1047323 : ¬ 1047323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047341 : Nat.Prime 1047341 := by norm_num
theorem hc11047341 : (K28Cubic.c1 : ZMod 1047341) ≠ 0 := by decide
theorem hpExp1047341 : ¬ 1047341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047373 : Nat.Prime 1047373 := by norm_num
theorem hc11047373 : (K28Cubic.c1 : ZMod 1047373) ≠ 0 := by decide
theorem hpExp1047373 : ¬ 1047373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047379 : Nat.Prime 1047379 := by norm_num
theorem hc11047379 : (K28Cubic.c1 : ZMod 1047379) ≠ 0 := by decide
theorem hpExp1047379 : ¬ 1047379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047467 : Nat.Prime 1047467 := by norm_num
theorem hc11047467 : (K28Cubic.c1 : ZMod 1047467) ≠ 0 := by decide
theorem hpExp1047467 : ¬ 1047467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047479 : Nat.Prime 1047479 := by norm_num
theorem hc11047479 : (K28Cubic.c1 : ZMod 1047479) ≠ 0 := by decide
theorem hpExp1047479 : ¬ 1047479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047491 : Nat.Prime 1047491 := by norm_num
theorem hc11047491 : (K28Cubic.c1 : ZMod 1047491) ≠ 0 := by decide
theorem hpExp1047491 : ¬ 1047491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047499 : Nat.Prime 1047499 := by norm_num
theorem hc11047499 : (K28Cubic.c1 : ZMod 1047499) ≠ 0 := by decide
theorem hpExp1047499 : ¬ 1047499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047511 : Nat.Prime 1047511 := by norm_num
theorem hc11047511 : (K28Cubic.c1 : ZMod 1047511) ≠ 0 := by decide
theorem hpExp1047511 : ¬ 1047511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047539 : Nat.Prime 1047539 := by norm_num
theorem hc11047539 : (K28Cubic.c1 : ZMod 1047539) ≠ 0 := by decide
theorem hpExp1047539 : ¬ 1047539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047551 : Nat.Prime 1047551 := by norm_num
theorem hc11047551 : (K28Cubic.c1 : ZMod 1047551) ≠ 0 := by decide
theorem hpExp1047551 : ¬ 1047551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047589 : Nat.Prime 1047589 := by norm_num
theorem hc11047589 : (K28Cubic.c1 : ZMod 1047589) ≠ 0 := by decide
theorem hpExp1047589 : ¬ 1047589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047647 : Nat.Prime 1047647 := by norm_num
theorem hc11047647 : (K28Cubic.c1 : ZMod 1047647) ≠ 0 := by decide
theorem hpExp1047647 : ¬ 1047647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047649 : Nat.Prime 1047649 := by norm_num
theorem hc11047649 : (K28Cubic.c1 : ZMod 1047649) ≠ 0 := by decide
theorem hpExp1047649 : ¬ 1047649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047653 : Nat.Prime 1047653 := by norm_num
theorem hc11047653 : (K28Cubic.c1 : ZMod 1047653) ≠ 0 := by decide
theorem hpExp1047653 : ¬ 1047653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047667 : Nat.Prime 1047667 := by norm_num
theorem hc11047667 : (K28Cubic.c1 : ZMod 1047667) ≠ 0 := by decide
theorem hpExp1047667 : ¬ 1047667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047671 : Nat.Prime 1047671 := by norm_num
theorem hc11047671 : (K28Cubic.c1 : ZMod 1047671) ≠ 0 := by decide
theorem hpExp1047671 : ¬ 1047671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047689 : Nat.Prime 1047689 := by norm_num
theorem hc11047689 : (K28Cubic.c1 : ZMod 1047689) ≠ 0 := by decide
theorem hpExp1047689 : ¬ 1047689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047713 : Nat.Prime 1047713 := by norm_num
theorem hc11047713 : (K28Cubic.c1 : ZMod 1047713) ≠ 0 := by decide
theorem hpExp1047713 : ¬ 1047713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047721 : Nat.Prime 1047721 := by norm_num
theorem hc11047721 : (K28Cubic.c1 : ZMod 1047721) ≠ 0 := by decide
theorem hpExp1047721 : ¬ 1047721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047737 : Nat.Prime 1047737 := by norm_num
theorem hc11047737 : (K28Cubic.c1 : ZMod 1047737) ≠ 0 := by decide
theorem hpExp1047737 : ¬ 1047737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047773 : Nat.Prime 1047773 := by norm_num
theorem hc11047773 : (K28Cubic.c1 : ZMod 1047773) ≠ 0 := by decide
theorem hpExp1047773 : ¬ 1047773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047841 : Nat.Prime 1047841 := by norm_num
theorem hc11047841 : (K28Cubic.c1 : ZMod 1047841) ≠ 0 := by decide
theorem hpExp1047841 : ¬ 1047841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047883 : Nat.Prime 1047883 := by norm_num
theorem hc11047883 : (K28Cubic.c1 : ZMod 1047883) ≠ 0 := by decide
theorem hpExp1047883 : ¬ 1047883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047887 : Nat.Prime 1047887 := by norm_num
theorem hc11047887 : (K28Cubic.c1 : ZMod 1047887) ≠ 0 := by decide
theorem hpExp1047887 : ¬ 1047887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047923 : Nat.Prime 1047923 := by norm_num
theorem hc11047923 : (K28Cubic.c1 : ZMod 1047923) ≠ 0 := by decide
theorem hpExp1047923 : ¬ 1047923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047929 : Nat.Prime 1047929 := by norm_num
theorem hc11047929 : (K28Cubic.c1 : ZMod 1047929) ≠ 0 := by decide
theorem hpExp1047929 : ¬ 1047929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047941 : Nat.Prime 1047941 := by norm_num
theorem hc11047941 : (K28Cubic.c1 : ZMod 1047941) ≠ 0 := by decide
theorem hpExp1047941 : ¬ 1047941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047971 : Nat.Prime 1047971 := by norm_num
theorem hc11047971 : (K28Cubic.c1 : ZMod 1047971) ≠ 0 := by decide
theorem hpExp1047971 : ¬ 1047971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047979 : Nat.Prime 1047979 := by norm_num
theorem hc11047979 : (K28Cubic.c1 : ZMod 1047979) ≠ 0 := by decide
theorem hpExp1047979 : ¬ 1047979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047989 : Nat.Prime 1047989 := by norm_num
theorem hc11047989 : (K28Cubic.c1 : ZMod 1047989) ≠ 0 := by decide
theorem hpExp1047989 : ¬ 1047989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1047997 : Nat.Prime 1047997 := by norm_num
theorem hc11047997 : (K28Cubic.c1 : ZMod 1047997) ≠ 0 := by decide
theorem hpExp1047997 : ¬ 1047997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1047997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048007 : Nat.Prime 1048007 := by norm_num
theorem hc11048007 : (K28Cubic.c1 : ZMod 1048007) ≠ 0 := by decide
theorem hpExp1048007 : ¬ 1048007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048009 : Nat.Prime 1048009 := by norm_num
theorem hc11048009 : (K28Cubic.c1 : ZMod 1048009) ≠ 0 := by decide
theorem hpExp1048009 : ¬ 1048009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048043 : Nat.Prime 1048043 := by norm_num
theorem hc11048043 : (K28Cubic.c1 : ZMod 1048043) ≠ 0 := by decide
theorem hpExp1048043 : ¬ 1048043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048051 : Nat.Prime 1048051 := by norm_num
theorem hc11048051 : (K28Cubic.c1 : ZMod 1048051) ≠ 0 := by decide
theorem hpExp1048051 : ¬ 1048051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048063 : Nat.Prime 1048063 := by norm_num
theorem hc11048063 : (K28Cubic.c1 : ZMod 1048063) ≠ 0 := by decide
theorem hpExp1048063 : ¬ 1048063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048127 : Nat.Prime 1048127 := by norm_num
theorem hc11048127 : (K28Cubic.c1 : ZMod 1048127) ≠ 0 := by decide
theorem hpExp1048127 : ¬ 1048127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048139 : Nat.Prime 1048139 := by norm_num
theorem hc11048139 : (K28Cubic.c1 : ZMod 1048139) ≠ 0 := by decide
theorem hpExp1048139 : ¬ 1048139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048189 : Nat.Prime 1048189 := by norm_num
theorem hc11048189 : (K28Cubic.c1 : ZMod 1048189) ≠ 0 := by decide
theorem hpExp1048189 : ¬ 1048189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048193 : Nat.Prime 1048193 := by norm_num
theorem hc11048193 : (K28Cubic.c1 : ZMod 1048193) ≠ 0 := by decide
theorem hpExp1048193 : ¬ 1048193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048217 : Nat.Prime 1048217 := by norm_num
theorem hc11048217 : (K28Cubic.c1 : ZMod 1048217) ≠ 0 := by decide
theorem hpExp1048217 : ¬ 1048217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048261 : Nat.Prime 1048261 := by norm_num
theorem hc11048261 : (K28Cubic.c1 : ZMod 1048261) ≠ 0 := by decide
theorem hpExp1048261 : ¬ 1048261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048291 : Nat.Prime 1048291 := by norm_num
theorem hc11048291 : (K28Cubic.c1 : ZMod 1048291) ≠ 0 := by decide
theorem hpExp1048291 : ¬ 1048291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048309 : Nat.Prime 1048309 := by norm_num
theorem hc11048309 : (K28Cubic.c1 : ZMod 1048309) ≠ 0 := by decide
theorem hpExp1048309 : ¬ 1048309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048343 : Nat.Prime 1048343 := by norm_num
theorem hc11048343 : (K28Cubic.c1 : ZMod 1048343) ≠ 0 := by decide
theorem hpExp1048343 : ¬ 1048343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048357 : Nat.Prime 1048357 := by norm_num
theorem hc11048357 : (K28Cubic.c1 : ZMod 1048357) ≠ 0 := by decide
theorem hpExp1048357 : ¬ 1048357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048361 : Nat.Prime 1048361 := by norm_num
theorem hc11048361 : (K28Cubic.c1 : ZMod 1048361) ≠ 0 := by decide
theorem hpExp1048361 : ¬ 1048361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1048387 : Nat.Prime 1048387 := by norm_num
theorem hc11048387 : (K28Cubic.c1 : ZMod 1048387) ≠ 0 := by decide
theorem hpExp1048387 : ¬ 1048387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1048387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block81664

/-- Raw-root certificates 81664 through 81919; original columns are stored explicitly. -/
def cert81664 : Fin 256 → RootCert := ![
  { original := ⟨81681, by norm_num⟩, p := 1044749, hp := Block81664.hp1044749, r := 78995, t := 327390, hrt := by decide, hc1 := Block81664.hc11044749, hpExp := Block81664.hpExp1044749, ht := by decide },
  { original := ⟨81682, by norm_num⟩, p := 1044751, hp := Block81664.hp1044751, r := 137336, t := 365032, hrt := by decide, hc1 := Block81664.hc11044751, hpExp := Block81664.hpExp1044751, ht := by decide },
  { original := ⟨81683, by norm_num⟩, p := 1044779, hp := Block81664.hp1044779, r := 557450, t := 610637, hrt := by decide, hc1 := Block81664.hc11044779, hpExp := Block81664.hpExp1044779, ht := by decide },
  { original := ⟨81684, by norm_num⟩, p := 1044833, hp := Block81664.hp1044833, r := 402283, t := 212720, hrt := by decide, hc1 := Block81664.hc11044833, hpExp := Block81664.hpExp1044833, ht := by decide },
  { original := ⟨81685, by norm_num⟩, p := 1044833, hp := Block81664.hp1044833, r := 958140, t := 359058, hrt := by decide, hc1 := Block81664.hc11044833, hpExp := Block81664.hpExp1044833, ht := by decide },
  { original := ⟨81686, by norm_num⟩, p := 1044833, hp := Block81664.hp1044833, r := 983701, t := 473055, hrt := by decide, hc1 := Block81664.hc11044833, hpExp := Block81664.hpExp1044833, ht := by decide },
  { original := ⟨81687, by norm_num⟩, p := 1044839, hp := Block81664.hp1044839, r := 56081, t := 688667, hrt := by decide, hc1 := Block81664.hc11044839, hpExp := Block81664.hpExp1044839, ht := by decide },
  { original := ⟨81688, by norm_num⟩, p := 1044851, hp := Block81664.hp1044851, r := 166239, t := 928991, hrt := by decide, hc1 := Block81664.hc11044851, hpExp := Block81664.hpExp1044851, ht := by decide },
  { original := ⟨81689, by norm_num⟩, p := 1044851, hp := Block81664.hp1044851, r := 610764, t := 1020554, hrt := by decide, hc1 := Block81664.hc11044851, hpExp := Block81664.hpExp1044851, ht := by decide },
  { original := ⟨81690, by norm_num⟩, p := 1044851, hp := Block81664.hp1044851, r := 714183, t := 140157, hrt := by decide, hc1 := Block81664.hc11044851, hpExp := Block81664.hpExp1044851, ht := by decide },
  { original := ⟨81691, by norm_num⟩, p := 1044877, hp := Block81664.hp1044877, r := 255280, t := 250870, hrt := by decide, hc1 := Block81664.hc11044877, hpExp := Block81664.hpExp1044877, ht := by decide },
  { original := ⟨81692, by norm_num⟩, p := 1044877, hp := Block81664.hp1044877, r := 668075, t := 574972, hrt := by decide, hc1 := Block81664.hc11044877, hpExp := Block81664.hpExp1044877, ht := by decide },
  { original := ⟨81693, by norm_num⟩, p := 1044877, hp := Block81664.hp1044877, r := 848229, t := 219035, hrt := by decide, hc1 := Block81664.hc11044877, hpExp := Block81664.hpExp1044877, ht := by decide },
  { original := ⟨81694, by norm_num⟩, p := 1044889, hp := Block81664.hp1044889, r := 892473, t := 318247, hrt := by decide, hc1 := Block81664.hc11044889, hpExp := Block81664.hpExp1044889, ht := by decide },
  { original := ⟨81695, by norm_num⟩, p := 1044931, hp := Block81664.hp1044931, r := 164868, t := 644218, hrt := by decide, hc1 := Block81664.hc11044931, hpExp := Block81664.hpExp1044931, ht := by decide },
  { original := ⟨81696, by norm_num⟩, p := 1044931, hp := Block81664.hp1044931, r := 912564, t := 608999, hrt := by decide, hc1 := Block81664.hc11044931, hpExp := Block81664.hpExp1044931, ht := by decide },
  { original := ⟨81697, by norm_num⟩, p := 1044931, hp := Block81664.hp1044931, r := 966588, t := 836645, hrt := by decide, hc1 := Block81664.hc11044931, hpExp := Block81664.hpExp1044931, ht := by decide },
  { original := ⟨81698, by norm_num⟩, p := 1044971, hp := Block81664.hp1044971, r := 235070, t := 132871, hrt := by decide, hc1 := Block81664.hc11044971, hpExp := Block81664.hpExp1044971, ht := by decide },
  { original := ⟨81699, by norm_num⟩, p := 1044997, hp := Block81664.hp1044997, r := 444882, t := 808227, hrt := by decide, hc1 := Block81664.hc11044997, hpExp := Block81664.hpExp1044997, ht := by decide },
  { original := ⟨81700, by norm_num⟩, p := 1045003, hp := Block81664.hp1045003, r := 332621, t := 849791, hrt := by decide, hc1 := Block81664.hc11045003, hpExp := Block81664.hpExp1045003, ht := by decide },
  { original := ⟨81701, by norm_num⟩, p := 1045013, hp := Block81664.hp1045013, r := 821158, t := 431188, hrt := by decide, hc1 := Block81664.hc11045013, hpExp := Block81664.hpExp1045013, ht := by decide },
  { original := ⟨81702, by norm_num⟩, p := 1045027, hp := Block81664.hp1045027, r := 271073, t := 11096, hrt := by decide, hc1 := Block81664.hc11045027, hpExp := Block81664.hpExp1045027, ht := by decide },
  { original := ⟨81703, by norm_num⟩, p := 1045027, hp := Block81664.hp1045027, r := 360884, t := 515403, hrt := by decide, hc1 := Block81664.hc11045027, hpExp := Block81664.hpExp1045027, ht := by decide },
  { original := ⟨81704, by norm_num⟩, p := 1045027, hp := Block81664.hp1045027, r := 592139, t := 518528, hrt := by decide, hc1 := Block81664.hc11045027, hpExp := Block81664.hpExp1045027, ht := by decide },
  { original := ⟨81705, by norm_num⟩, p := 1045043, hp := Block81664.hp1045043, r := 681506, t := 322859, hrt := by decide, hc1 := Block81664.hc11045043, hpExp := Block81664.hpExp1045043, ht := by decide },
  { original := ⟨81706, by norm_num⟩, p := 1045063, hp := Block81664.hp1045063, r := 539009, t := 778841, hrt := by decide, hc1 := Block81664.hc11045063, hpExp := Block81664.hpExp1045063, ht := by decide },
  { original := ⟨81707, by norm_num⟩, p := 1045081, hp := Block81664.hp1045081, r := 584899, t := 70394, hrt := by decide, hc1 := Block81664.hc11045081, hpExp := Block81664.hpExp1045081, ht := by decide },
  { original := ⟨81708, by norm_num⟩, p := 1045111, hp := Block81664.hp1045111, r := 410956, t := 284042, hrt := by decide, hc1 := Block81664.hc11045111, hpExp := Block81664.hpExp1045111, ht := by decide },
  { original := ⟨81709, by norm_num⟩, p := 1045117, hp := Block81664.hp1045117, r := 267882, t := 75188, hrt := by decide, hc1 := Block81664.hc11045117, hpExp := Block81664.hpExp1045117, ht := by decide },
  { original := ⟨81710, by norm_num⟩, p := 1045117, hp := Block81664.hp1045117, r := 541120, t := 711344, hrt := by decide, hc1 := Block81664.hc11045117, hpExp := Block81664.hpExp1045117, ht := by decide },
  { original := ⟨81711, by norm_num⟩, p := 1045117, hp := Block81664.hp1045117, r := 1005550, t := 258585, hrt := by decide, hc1 := Block81664.hc11045117, hpExp := Block81664.hpExp1045117, ht := by decide },
  { original := ⟨81712, by norm_num⟩, p := 1045151, hp := Block81664.hp1045151, r := 84318, t := 204936, hrt := by decide, hc1 := Block81664.hc11045151, hpExp := Block81664.hpExp1045151, ht := by decide },
  { original := ⟨81713, by norm_num⟩, p := 1045151, hp := Block81664.hp1045151, r := 912398, t := 901408, hrt := by decide, hc1 := Block81664.hc11045151, hpExp := Block81664.hpExp1045151, ht := by decide },
  { original := ⟨81714, by norm_num⟩, p := 1045151, hp := Block81664.hp1045151, r := 963451, t := 983958, hrt := by decide, hc1 := Block81664.hc11045151, hpExp := Block81664.hpExp1045151, ht := by decide },
  { original := ⟨81715, by norm_num⟩, p := 1045157, hp := Block81664.hp1045157, r := 71134, t := 71555, hrt := by decide, hc1 := Block81664.hc11045157, hpExp := Block81664.hpExp1045157, ht := by decide },
  { original := ⟨81716, by norm_num⟩, p := 1045157, hp := Block81664.hp1045157, r := 128129, t := 709063, hrt := by decide, hc1 := Block81664.hc11045157, hpExp := Block81664.hpExp1045157, ht := by decide },
  { original := ⟨81717, by norm_num⟩, p := 1045157, hp := Block81664.hp1045157, r := 365407, t := 264539, hrt := by decide, hc1 := Block81664.hc11045157, hpExp := Block81664.hpExp1045157, ht := by decide },
  { original := ⟨81718, by norm_num⟩, p := 1045183, hp := Block81664.hp1045183, r := 978752, t := 202339, hrt := by decide, hc1 := Block81664.hc11045183, hpExp := Block81664.hpExp1045183, ht := by decide },
  { original := ⟨81719, by norm_num⟩, p := 1045193, hp := Block81664.hp1045193, r := 792004, t := 1009916, hrt := by decide, hc1 := Block81664.hc11045193, hpExp := Block81664.hpExp1045193, ht := by decide },
  { original := ⟨81720, by norm_num⟩, p := 1045193, hp := Block81664.hp1045193, r := 810339, t := 990723, hrt := by decide, hc1 := Block81664.hc11045193, hpExp := Block81664.hpExp1045193, ht := by decide },
  { original := ⟨81721, by norm_num⟩, p := 1045193, hp := Block81664.hp1045193, r := 811271, t := 89747, hrt := by decide, hc1 := Block81664.hc11045193, hpExp := Block81664.hpExp1045193, ht := by decide },
  { original := ⟨81722, by norm_num⟩, p := 1045223, hp := Block81664.hp1045223, r := 696627, t := 781802, hrt := by decide, hc1 := Block81664.hc11045223, hpExp := Block81664.hpExp1045223, ht := by decide },
  { original := ⟨81723, by norm_num⟩, p := 1045241, hp := Block81664.hp1045241, r := 454645, t := 1019624, hrt := by decide, hc1 := Block81664.hc11045241, hpExp := Block81664.hpExp1045241, ht := by decide },
  { original := ⟨81724, by norm_num⟩, p := 1045241, hp := Block81664.hp1045241, r := 574877, t := 337956, hrt := by decide, hc1 := Block81664.hc11045241, hpExp := Block81664.hpExp1045241, ht := by decide },
  { original := ⟨81725, by norm_num⟩, p := 1045241, hp := Block81664.hp1045241, r := 1010771, t := 732902, hrt := by decide, hc1 := Block81664.hc11045241, hpExp := Block81664.hpExp1045241, ht := by decide },
  { original := ⟨81726, by norm_num⟩, p := 1045273, hp := Block81664.hp1045273, r := 345354, t := 662300, hrt := by decide, hc1 := Block81664.hc11045273, hpExp := Block81664.hpExp1045273, ht := by decide },
  { original := ⟨81727, by norm_num⟩, p := 1045277, hp := Block81664.hp1045277, r := 432235, t := 739320, hrt := by decide, hc1 := Block81664.hc11045277, hpExp := Block81664.hpExp1045277, ht := by decide },
  { original := ⟨81728, by norm_num⟩, p := 1045367, hp := Block81664.hp1045367, r := 333646, t := 577765, hrt := by decide, hc1 := Block81664.hc11045367, hpExp := Block81664.hpExp1045367, ht := by decide },
  { original := ⟨81729, by norm_num⟩, p := 1045393, hp := Block81664.hp1045393, r := 921330, t := 64265, hrt := by decide, hc1 := Block81664.hc11045393, hpExp := Block81664.hpExp1045393, ht := by decide },
  { original := ⟨81730, by norm_num⟩, p := 1045409, hp := Block81664.hp1045409, r := 292144, t := 207686, hrt := by decide, hc1 := Block81664.hc11045409, hpExp := Block81664.hpExp1045409, ht := by decide },
  { original := ⟨81731, by norm_num⟩, p := 1045409, hp := Block81664.hp1045409, r := 650226, t := 468377, hrt := by decide, hc1 := Block81664.hc11045409, hpExp := Block81664.hpExp1045409, ht := by decide },
  { original := ⟨81732, by norm_num⟩, p := 1045409, hp := Block81664.hp1045409, r := 949271, t := 369346, hrt := by decide, hc1 := Block81664.hc11045409, hpExp := Block81664.hpExp1045409, ht := by decide },
  { original := ⟨81733, by norm_num⟩, p := 1045423, hp := Block81664.hp1045423, r := 726432, t := 961143, hrt := by decide, hc1 := Block81664.hc11045423, hpExp := Block81664.hpExp1045423, ht := by decide },
  { original := ⟨81734, by norm_num⟩, p := 1045427, hp := Block81664.hp1045427, r := 824718, t := 364242, hrt := by decide, hc1 := Block81664.hc11045427, hpExp := Block81664.hpExp1045427, ht := by decide },
  { original := ⟨81735, by norm_num⟩, p := 1045469, hp := Block81664.hp1045469, r := 43404, t := 71741, hrt := by decide, hc1 := Block81664.hc11045469, hpExp := Block81664.hpExp1045469, ht := by decide },
  { original := ⟨81736, by norm_num⟩, p := 1045487, hp := Block81664.hp1045487, r := 951267, t := 268606, hrt := by decide, hc1 := Block81664.hc11045487, hpExp := Block81664.hpExp1045487, ht := by decide },
  { original := ⟨81737, by norm_num⟩, p := 1045507, hp := Block81664.hp1045507, r := 98119, t := 254641, hrt := by decide, hc1 := Block81664.hc11045507, hpExp := Block81664.hpExp1045507, ht := by decide },
  { original := ⟨81738, by norm_num⟩, p := 1045507, hp := Block81664.hp1045507, r := 98152, t := 716393, hrt := by decide, hc1 := Block81664.hc11045507, hpExp := Block81664.hpExp1045507, ht := by decide },
  { original := ⟨81739, by norm_num⟩, p := 1045507, hp := Block81664.hp1045507, r := 407996, t := 74473, hrt := by decide, hc1 := Block81664.hc11045507, hpExp := Block81664.hpExp1045507, ht := by decide },
  { original := ⟨81740, by norm_num⟩, p := 1045529, hp := Block81664.hp1045529, r := 157723, t := 221281, hrt := by decide, hc1 := Block81664.hc11045529, hpExp := Block81664.hpExp1045529, ht := by decide },
  { original := ⟨81741, by norm_num⟩, p := 1045543, hp := Block81664.hp1045543, r := 193008, t := 2980, hrt := by decide, hc1 := Block81664.hc11045543, hpExp := Block81664.hpExp1045543, ht := by decide },
  { original := ⟨81742, by norm_num⟩, p := 1045559, hp := Block81664.hp1045559, r := 632856, t := 371891, hrt := by decide, hc1 := Block81664.hc11045559, hpExp := Block81664.hpExp1045559, ht := by decide },
  { original := ⟨81743, by norm_num⟩, p := 1045573, hp := Block81664.hp1045573, r := 675251, t := 67557, hrt := by decide, hc1 := Block81664.hc11045573, hpExp := Block81664.hpExp1045573, ht := by decide },
  { original := ⟨81744, by norm_num⟩, p := 1045573, hp := Block81664.hp1045573, r := 695924, t := 880517, hrt := by decide, hc1 := Block81664.hc11045573, hpExp := Block81664.hpExp1045573, ht := by decide },
  { original := ⟨81745, by norm_num⟩, p := 1045573, hp := Block81664.hp1045573, r := 1043869, t := 97499, hrt := by decide, hc1 := Block81664.hc11045573, hpExp := Block81664.hpExp1045573, ht := by decide },
  { original := ⟨81746, by norm_num⟩, p := 1045607, hp := Block81664.hp1045607, r := 257723, t := 536395, hrt := by decide, hc1 := Block81664.hc11045607, hpExp := Block81664.hpExp1045607, ht := by decide },
  { original := ⟨81747, by norm_num⟩, p := 1045607, hp := Block81664.hp1045607, r := 372076, t := 666104, hrt := by decide, hc1 := Block81664.hc11045607, hpExp := Block81664.hpExp1045607, ht := by decide },
  { original := ⟨81748, by norm_num⟩, p := 1045607, hp := Block81664.hp1045607, r := 494605, t := 888715, hrt := by decide, hc1 := Block81664.hc11045607, hpExp := Block81664.hpExp1045607, ht := by decide },
  { original := ⟨81749, by norm_num⟩, p := 1045633, hp := Block81664.hp1045633, r := 1002519, t := 514488, hrt := by decide, hc1 := Block81664.hc11045633, hpExp := Block81664.hpExp1045633, ht := by decide },
  { original := ⟨81750, by norm_num⟩, p := 1045643, hp := Block81664.hp1045643, r := 532320, t := 692641, hrt := by decide, hc1 := Block81664.hc11045643, hpExp := Block81664.hpExp1045643, ht := by decide },
  { original := ⟨81751, by norm_num⟩, p := 1045651, hp := Block81664.hp1045651, r := 814996, t := 802709, hrt := by decide, hc1 := Block81664.hc11045651, hpExp := Block81664.hpExp1045651, ht := by decide },
  { original := ⟨81752, by norm_num⟩, p := 1045663, hp := Block81664.hp1045663, r := 553478, t := 420115, hrt := by decide, hc1 := Block81664.hc11045663, hpExp := Block81664.hpExp1045663, ht := by decide },
  { original := ⟨81753, by norm_num⟩, p := 1045679, hp := Block81664.hp1045679, r := 579664, t := 993880, hrt := by decide, hc1 := Block81664.hc11045679, hpExp := Block81664.hpExp1045679, ht := by decide },
  { original := ⟨81754, by norm_num⟩, p := 1045691, hp := Block81664.hp1045691, r := 891553, t := 157508, hrt := by decide, hc1 := Block81664.hc11045691, hpExp := Block81664.hpExp1045691, ht := by decide },
  { original := ⟨81755, by norm_num⟩, p := 1045727, hp := Block81664.hp1045727, r := 733819, t := 971209, hrt := by decide, hc1 := Block81664.hc11045727, hpExp := Block81664.hpExp1045727, ht := by decide },
  { original := ⟨81756, by norm_num⟩, p := 1045729, hp := Block81664.hp1045729, r := 559463, t := 553054, hrt := by decide, hc1 := Block81664.hc11045729, hpExp := Block81664.hpExp1045729, ht := by decide },
  { original := ⟨81757, by norm_num⟩, p := 1045739, hp := Block81664.hp1045739, r := 13589, t := 288084, hrt := by decide, hc1 := Block81664.hc11045739, hpExp := Block81664.hpExp1045739, ht := by decide },
  { original := ⟨81758, by norm_num⟩, p := 1045799, hp := Block81664.hp1045799, r := 141073, t := 442739, hrt := by decide, hc1 := Block81664.hc11045799, hpExp := Block81664.hpExp1045799, ht := by decide },
  { original := ⟨81759, by norm_num⟩, p := 1045801, hp := Block81664.hp1045801, r := 15786, t := 338739, hrt := by decide, hc1 := Block81664.hc11045801, hpExp := Block81664.hpExp1045801, ht := by decide },
  { original := ⟨81760, by norm_num⟩, p := 1045801, hp := Block81664.hp1045801, r := 285537, t := 245980, hrt := by decide, hc1 := Block81664.hc11045801, hpExp := Block81664.hpExp1045801, ht := by decide },
  { original := ⟨81761, by norm_num⟩, p := 1045801, hp := Block81664.hp1045801, r := 393886, t := 461082, hrt := by decide, hc1 := Block81664.hc11045801, hpExp := Block81664.hpExp1045801, ht := by decide },
  { original := ⟨81762, by norm_num⟩, p := 1045819, hp := Block81664.hp1045819, r := 141294, t := 766126, hrt := by decide, hc1 := Block81664.hc11045819, hpExp := Block81664.hpExp1045819, ht := by decide },
  { original := ⟨81763, by norm_num⟩, p := 1045829, hp := Block81664.hp1045829, r := 40609, t := 491746, hrt := by decide, hc1 := Block81664.hc11045829, hpExp := Block81664.hpExp1045829, ht := by decide },
  { original := ⟨81764, by norm_num⟩, p := 1045829, hp := Block81664.hp1045829, r := 416484, t := 216952, hrt := by decide, hc1 := Block81664.hc11045829, hpExp := Block81664.hpExp1045829, ht := by decide },
  { original := ⟨81765, by norm_num⟩, p := 1045829, hp := Block81664.hp1045829, r := 928975, t := 337131, hrt := by decide, hc1 := Block81664.hc11045829, hpExp := Block81664.hpExp1045829, ht := by decide },
  { original := ⟨81766, by norm_num⟩, p := 1045841, hp := Block81664.hp1045841, r := 951726, t := 304999, hrt := by decide, hc1 := Block81664.hc11045841, hpExp := Block81664.hpExp1045841, ht := by decide },
  { original := ⟨81767, by norm_num⟩, p := 1045859, hp := Block81664.hp1045859, r := 385162, t := 812962, hrt := by decide, hc1 := Block81664.hc11045859, hpExp := Block81664.hpExp1045859, ht := by decide },
  { original := ⟨81768, by norm_num⟩, p := 1045903, hp := Block81664.hp1045903, r := 338394, t := 129418, hrt := by decide, hc1 := Block81664.hc11045903, hpExp := Block81664.hpExp1045903, ht := by decide },
  { original := ⟨81769, by norm_num⟩, p := 1045907, hp := Block81664.hp1045907, r := 272011, t := 896573, hrt := by decide, hc1 := Block81664.hc11045907, hpExp := Block81664.hpExp1045907, ht := by decide },
  { original := ⟨81770, by norm_num⟩, p := 1045963, hp := Block81664.hp1045963, r := 397848, t := 211946, hrt := by decide, hc1 := Block81664.hc11045963, hpExp := Block81664.hpExp1045963, ht := by decide },
  { original := ⟨81771, by norm_num⟩, p := 1045987, hp := Block81664.hp1045987, r := 214765, t := 391160, hrt := by decide, hc1 := Block81664.hc11045987, hpExp := Block81664.hpExp1045987, ht := by decide },
  { original := ⟨81772, by norm_num⟩, p := 1045997, hp := Block81664.hp1045997, r := 14507, t := 948039, hrt := by decide, hc1 := Block81664.hc11045997, hpExp := Block81664.hpExp1045997, ht := by decide },
  { original := ⟨81773, by norm_num⟩, p := 1046047, hp := Block81664.hp1046047, r := 440718, t := 395641, hrt := by decide, hc1 := Block81664.hc11046047, hpExp := Block81664.hpExp1046047, ht := by decide },
  { original := ⟨81774, by norm_num⟩, p := 1046069, hp := Block81664.hp1046069, r := 425879, t := 339538, hrt := by decide, hc1 := Block81664.hc11046069, hpExp := Block81664.hpExp1046069, ht := by decide },
  { original := ⟨81775, by norm_num⟩, p := 1046077, hp := Block81664.hp1046077, r := 23687, t := 178893, hrt := by decide, hc1 := Block81664.hc11046077, hpExp := Block81664.hpExp1046077, ht := by decide },
  { original := ⟨81776, by norm_num⟩, p := 1046081, hp := Block81664.hp1046081, r := 565866, t := 597220, hrt := by decide, hc1 := Block81664.hc11046081, hpExp := Block81664.hpExp1046081, ht := by decide },
  { original := ⟨81777, by norm_num⟩, p := 1046113, hp := Block81664.hp1046113, r := 734538, t := 718520, hrt := by decide, hc1 := Block81664.hc11046113, hpExp := Block81664.hpExp1046113, ht := by decide },
  { original := ⟨81778, by norm_num⟩, p := 1046119, hp := Block81664.hp1046119, r := 955743, t := 306436, hrt := by decide, hc1 := Block81664.hc11046119, hpExp := Block81664.hpExp1046119, ht := by decide },
  { original := ⟨81779, by norm_num⟩, p := 1046179, hp := Block81664.hp1046179, r := 749022, t := 163935, hrt := by decide, hc1 := Block81664.hc11046179, hpExp := Block81664.hpExp1046179, ht := by decide },
  { original := ⟨81780, by norm_num⟩, p := 1046183, hp := Block81664.hp1046183, r := 869740, t := 693652, hrt := by decide, hc1 := Block81664.hc11046183, hpExp := Block81664.hpExp1046183, ht := by decide },
  { original := ⟨81781, by norm_num⟩, p := 1046189, hp := Block81664.hp1046189, r := 540114, t := 1015607, hrt := by decide, hc1 := Block81664.hc11046189, hpExp := Block81664.hpExp1046189, ht := by decide },
  { original := ⟨81782, by norm_num⟩, p := 1046191, hp := Block81664.hp1046191, r := 944673, t := 156615, hrt := by decide, hc1 := Block81664.hc11046191, hpExp := Block81664.hpExp1046191, ht := by decide },
  { original := ⟨81783, by norm_num⟩, p := 1046203, hp := Block81664.hp1046203, r := 519927, t := 278231, hrt := by decide, hc1 := Block81664.hc11046203, hpExp := Block81664.hpExp1046203, ht := by decide },
  { original := ⟨81784, by norm_num⟩, p := 1046203, hp := Block81664.hp1046203, r := 737374, t := 712805, hrt := by decide, hc1 := Block81664.hc11046203, hpExp := Block81664.hpExp1046203, ht := by decide },
  { original := ⟨81785, by norm_num⟩, p := 1046203, hp := Block81664.hp1046203, r := 771901, t := 55167, hrt := by decide, hc1 := Block81664.hc11046203, hpExp := Block81664.hpExp1046203, ht := by decide },
  { original := ⟨81786, by norm_num⟩, p := 1046207, hp := Block81664.hp1046207, r := 173275, t := 841374, hrt := by decide, hc1 := Block81664.hc11046207, hpExp := Block81664.hpExp1046207, ht := by decide },
  { original := ⟨81787, by norm_num⟩, p := 1046329, hp := Block81664.hp1046329, r := 972808, t := 186256, hrt := by decide, hc1 := Block81664.hc11046329, hpExp := Block81664.hpExp1046329, ht := by decide },
  { original := ⟨81788, by norm_num⟩, p := 1046371, hp := Block81664.hp1046371, r := 794414, t := 884572, hrt := by decide, hc1 := Block81664.hc11046371, hpExp := Block81664.hpExp1046371, ht := by decide },
  { original := ⟨81789, by norm_num⟩, p := 1046393, hp := Block81664.hp1046393, r := 722684, t := 984271, hrt := by decide, hc1 := Block81664.hc11046393, hpExp := Block81664.hpExp1046393, ht := by decide },
  { original := ⟨81790, by norm_num⟩, p := 1046413, hp := Block81664.hp1046413, r := 422754, t := 613979, hrt := by decide, hc1 := Block81664.hc11046413, hpExp := Block81664.hpExp1046413, ht := by decide },
  { original := ⟨81791, by norm_num⟩, p := 1046449, hp := Block81664.hp1046449, r := 1037479, t := 223907, hrt := by decide, hc1 := Block81664.hc11046449, hpExp := Block81664.hpExp1046449, ht := by decide },
  { original := ⟨81792, by norm_num⟩, p := 1046459, hp := Block81664.hp1046459, r := 941912, t := 498175, hrt := by decide, hc1 := Block81664.hc11046459, hpExp := Block81664.hpExp1046459, ht := by decide },
  { original := ⟨81793, by norm_num⟩, p := 1046497, hp := Block81664.hp1046497, r := 550289, t := 975634, hrt := by decide, hc1 := Block81664.hc11046497, hpExp := Block81664.hpExp1046497, ht := by decide },
  { original := ⟨81794, by norm_num⟩, p := 1046519, hp := Block81664.hp1046519, r := 347001, t := 276211, hrt := by decide, hc1 := Block81664.hc11046519, hpExp := Block81664.hpExp1046519, ht := by decide },
  { original := ⟨81795, by norm_num⟩, p := 1046519, hp := Block81664.hp1046519, r := 702065, t := 453619, hrt := by decide, hc1 := Block81664.hc11046519, hpExp := Block81664.hpExp1046519, ht := by decide },
  { original := ⟨81796, by norm_num⟩, p := 1046519, hp := Block81664.hp1046519, r := 910594, t := 316689, hrt := by decide, hc1 := Block81664.hc11046519, hpExp := Block81664.hpExp1046519, ht := by decide },
  { original := ⟨81797, by norm_num⟩, p := 1046557, hp := Block81664.hp1046557, r := 290880, t := 209644, hrt := by decide, hc1 := Block81664.hc11046557, hpExp := Block81664.hpExp1046557, ht := by decide },
  { original := ⟨81798, by norm_num⟩, p := 1046579, hp := Block81664.hp1046579, r := 295823, t := 273381, hrt := by decide, hc1 := Block81664.hc11046579, hpExp := Block81664.hpExp1046579, ht := by decide },
  { original := ⟨81799, by norm_num⟩, p := 1046597, hp := Block81664.hp1046597, r := 533929, t := 527905, hrt := by decide, hc1 := Block81664.hc11046597, hpExp := Block81664.hpExp1046597, ht := by decide },
  { original := ⟨81800, by norm_num⟩, p := 1046627, hp := Block81664.hp1046627, r := 164241, t := 677412, hrt := by decide, hc1 := Block81664.hc11046627, hpExp := Block81664.hpExp1046627, ht := by decide },
  { original := ⟨81801, by norm_num⟩, p := 1046657, hp := Block81664.hp1046657, r := 995710, t := 841744, hrt := by decide, hc1 := Block81664.hc11046657, hpExp := Block81664.hpExp1046657, ht := by decide },
  { original := ⟨81802, by norm_num⟩, p := 1046659, hp := Block81664.hp1046659, r := 308372, t := 319202, hrt := by decide, hc1 := Block81664.hc11046659, hpExp := Block81664.hpExp1046659, ht := by decide },
  { original := ⟨81803, by norm_num⟩, p := 1046677, hp := Block81664.hp1046677, r := 15549, t := 692612, hrt := by decide, hc1 := Block81664.hc11046677, hpExp := Block81664.hpExp1046677, ht := by decide },
  { original := ⟨81804, by norm_num⟩, p := 1046677, hp := Block81664.hp1046677, r := 309123, t := 830257, hrt := by decide, hc1 := Block81664.hc11046677, hpExp := Block81664.hpExp1046677, ht := by decide },
  { original := ⟨81805, by norm_num⟩, p := 1046677, hp := Block81664.hp1046677, r := 527383, t := 570485, hrt := by decide, hc1 := Block81664.hc11046677, hpExp := Block81664.hpExp1046677, ht := by decide },
  { original := ⟨81806, by norm_num⟩, p := 1046681, hp := Block81664.hp1046681, r := 521532, t := 842356, hrt := by decide, hc1 := Block81664.hc11046681, hpExp := Block81664.hpExp1046681, ht := by decide },
  { original := ⟨81807, by norm_num⟩, p := 1046701, hp := Block81664.hp1046701, r := 49612, t := 145403, hrt := by decide, hc1 := Block81664.hc11046701, hpExp := Block81664.hpExp1046701, ht := by decide },
  { original := ⟨81808, by norm_num⟩, p := 1046701, hp := Block81664.hp1046701, r := 137122, t := 877550, hrt := by decide, hc1 := Block81664.hc11046701, hpExp := Block81664.hpExp1046701, ht := by decide },
  { original := ⟨81809, by norm_num⟩, p := 1046701, hp := Block81664.hp1046701, r := 1029379, t := 23748, hrt := by decide, hc1 := Block81664.hc11046701, hpExp := Block81664.hpExp1046701, ht := by decide },
  { original := ⟨81810, by norm_num⟩, p := 1046711, hp := Block81664.hp1046711, r := 527457, t := 230910, hrt := by decide, hc1 := Block81664.hc11046711, hpExp := Block81664.hpExp1046711, ht := by decide },
  { original := ⟨81811, by norm_num⟩, p := 1046711, hp := Block81664.hp1046711, r := 664861, t := 295445, hrt := by decide, hc1 := Block81664.hc11046711, hpExp := Block81664.hpExp1046711, ht := by decide },
  { original := ⟨81812, by norm_num⟩, p := 1046711, hp := Block81664.hp1046711, r := 701120, t := 520356, hrt := by decide, hc1 := Block81664.hc11046711, hpExp := Block81664.hpExp1046711, ht := by decide },
  { original := ⟨81813, by norm_num⟩, p := 1046791, hp := Block81664.hp1046791, r := 940907, t := 698563, hrt := by decide, hc1 := Block81664.hc11046791, hpExp := Block81664.hpExp1046791, ht := by decide },
  { original := ⟨81814, by norm_num⟩, p := 1046797, hp := Block81664.hp1046797, r := 287433, t := 830974, hrt := by decide, hc1 := Block81664.hc11046797, hpExp := Block81664.hpExp1046797, ht := by decide },
  { original := ⟨81815, by norm_num⟩, p := 1046807, hp := Block81664.hp1046807, r := 321081, t := 515301, hrt := by decide, hc1 := Block81664.hc11046807, hpExp := Block81664.hpExp1046807, ht := by decide },
  { original := ⟨81816, by norm_num⟩, p := 1046807, hp := Block81664.hp1046807, r := 661928, t := 62953, hrt := by decide, hc1 := Block81664.hc11046807, hpExp := Block81664.hpExp1046807, ht := by decide },
  { original := ⟨81817, by norm_num⟩, p := 1046807, hp := Block81664.hp1046807, r := 947158, t := 468553, hrt := by decide, hc1 := Block81664.hc11046807, hpExp := Block81664.hpExp1046807, ht := by decide },
  { original := ⟨81818, by norm_num⟩, p := 1046849, hp := Block81664.hp1046849, r := 1006927, t := 326854, hrt := by decide, hc1 := Block81664.hc11046849, hpExp := Block81664.hpExp1046849, ht := by decide },
  { original := ⟨81819, by norm_num⟩, p := 1046863, hp := Block81664.hp1046863, r := 804853, t := 65660, hrt := by decide, hc1 := Block81664.hc11046863, hpExp := Block81664.hpExp1046863, ht := by decide },
  { original := ⟨81820, by norm_num⟩, p := 1046867, hp := Block81664.hp1046867, r := 210839, t := 381577, hrt := by decide, hc1 := Block81664.hc11046867, hpExp := Block81664.hpExp1046867, ht := by decide },
  { original := ⟨81821, by norm_num⟩, p := 1046897, hp := Block81664.hp1046897, r := 969968, t := 312029, hrt := by decide, hc1 := Block81664.hc11046897, hpExp := Block81664.hpExp1046897, ht := by decide },
  { original := ⟨81822, by norm_num⟩, p := 1046933, hp := Block81664.hp1046933, r := 211340, t := 1031564, hrt := by decide, hc1 := Block81664.hc11046933, hpExp := Block81664.hpExp1046933, ht := by decide },
  { original := ⟨81823, by norm_num⟩, p := 1046951, hp := Block81664.hp1046951, r := 209232, t := 309783, hrt := by decide, hc1 := Block81664.hc11046951, hpExp := Block81664.hpExp1046951, ht := by decide },
  { original := ⟨81824, by norm_num⟩, p := 1046951, hp := Block81664.hp1046951, r := 279348, t := 743084, hrt := by decide, hc1 := Block81664.hc11046951, hpExp := Block81664.hpExp1046951, ht := by decide },
  { original := ⟨81825, by norm_num⟩, p := 1046951, hp := Block81664.hp1046951, r := 899537, t := 1041035, hrt := by decide, hc1 := Block81664.hc11046951, hpExp := Block81664.hpExp1046951, ht := by decide },
  { original := ⟨81826, by norm_num⟩, p := 1046959, hp := Block81664.hp1046959, r := 490165, t := 403934, hrt := by decide, hc1 := Block81664.hc11046959, hpExp := Block81664.hpExp1046959, ht := by decide },
  { original := ⟨81827, by norm_num⟩, p := 1046977, hp := Block81664.hp1046977, r := 582297, t := 853677, hrt := by decide, hc1 := Block81664.hc11046977, hpExp := Block81664.hpExp1046977, ht := by decide },
  { original := ⟨81828, by norm_num⟩, p := 1047031, hp := Block81664.hp1047031, r := 451402, t := 448750, hrt := by decide, hc1 := Block81664.hc11047031, hpExp := Block81664.hpExp1047031, ht := by decide },
  { original := ⟨81829, by norm_num⟩, p := 1047043, hp := Block81664.hp1047043, r := 696541, t := 374948, hrt := by decide, hc1 := Block81664.hc11047043, hpExp := Block81664.hpExp1047043, ht := by decide },
  { original := ⟨81830, by norm_num⟩, p := 1047061, hp := Block81664.hp1047061, r := 922261, t := 525246, hrt := by decide, hc1 := Block81664.hc11047061, hpExp := Block81664.hpExp1047061, ht := by decide },
  { original := ⟨81831, by norm_num⟩, p := 1047077, hp := Block81664.hp1047077, r := 384479, t := 962164, hrt := by decide, hc1 := Block81664.hc11047077, hpExp := Block81664.hpExp1047077, ht := by decide },
  { original := ⟨81832, by norm_num⟩, p := 1047089, hp := Block81664.hp1047089, r := 842138, t := 297644, hrt := by decide, hc1 := Block81664.hc11047089, hpExp := Block81664.hpExp1047089, ht := by decide },
  { original := ⟨81833, by norm_num⟩, p := 1047107, hp := Block81664.hp1047107, r := 393366, t := 14823, hrt := by decide, hc1 := Block81664.hc11047107, hpExp := Block81664.hpExp1047107, ht := by decide },
  { original := ⟨81834, by norm_num⟩, p := 1047107, hp := Block81664.hp1047107, r := 487206, t := 675325, hrt := by decide, hc1 := Block81664.hc11047107, hpExp := Block81664.hpExp1047107, ht := by decide },
  { original := ⟨81835, by norm_num⟩, p := 1047107, hp := Block81664.hp1047107, r := 634388, t := 356959, hrt := by decide, hc1 := Block81664.hc11047107, hpExp := Block81664.hpExp1047107, ht := by decide },
  { original := ⟨81836, by norm_num⟩, p := 1047127, hp := Block81664.hp1047127, r := 676560, t := 569650, hrt := by decide, hc1 := Block81664.hc11047127, hpExp := Block81664.hpExp1047127, ht := by decide },
  { original := ⟨81837, by norm_num⟩, p := 1047127, hp := Block81664.hp1047127, r := 945788, t := 375964, hrt := by decide, hc1 := Block81664.hc11047127, hpExp := Block81664.hpExp1047127, ht := by decide },
  { original := ⟨81838, by norm_num⟩, p := 1047127, hp := Block81664.hp1047127, r := 988965, t := 101513, hrt := by decide, hc1 := Block81664.hc11047127, hpExp := Block81664.hpExp1047127, ht := by decide },
  { original := ⟨81839, by norm_num⟩, p := 1047133, hp := Block81664.hp1047133, r := 830690, t := 710999, hrt := by decide, hc1 := Block81664.hc11047133, hpExp := Block81664.hpExp1047133, ht := by decide },
  { original := ⟨81840, by norm_num⟩, p := 1047139, hp := Block81664.hp1047139, r := 32330, t := 992939, hrt := by decide, hc1 := Block81664.hc11047139, hpExp := Block81664.hpExp1047139, ht := by decide },
  { original := ⟨81841, by norm_num⟩, p := 1047139, hp := Block81664.hp1047139, r := 391319, t := 178622, hrt := by decide, hc1 := Block81664.hc11047139, hpExp := Block81664.hpExp1047139, ht := by decide },
  { original := ⟨81842, by norm_num⟩, p := 1047139, hp := Block81664.hp1047139, r := 996380, t := 922717, hrt := by decide, hc1 := Block81664.hc11047139, hpExp := Block81664.hpExp1047139, ht := by decide },
  { original := ⟨81843, by norm_num⟩, p := 1047157, hp := Block81664.hp1047157, r := 27639, t := 655846, hrt := by decide, hc1 := Block81664.hc11047157, hpExp := Block81664.hpExp1047157, ht := by decide },
  { original := ⟨81844, by norm_num⟩, p := 1047173, hp := Block81664.hp1047173, r := 556045, t := 875850, hrt := by decide, hc1 := Block81664.hc11047173, hpExp := Block81664.hpExp1047173, ht := by decide },
  { original := ⟨81845, by norm_num⟩, p := 1047197, hp := Block81664.hp1047197, r := 610788, t := 395122, hrt := by decide, hc1 := Block81664.hc11047197, hpExp := Block81664.hpExp1047197, ht := by decide },
  { original := ⟨81846, by norm_num⟩, p := 1047199, hp := Block81664.hp1047199, r := 507531, t := 852559, hrt := by decide, hc1 := Block81664.hc11047199, hpExp := Block81664.hpExp1047199, ht := by decide },
  { original := ⟨81847, by norm_num⟩, p := 1047199, hp := Block81664.hp1047199, r := 587113, t := 547533, hrt := by decide, hc1 := Block81664.hc11047199, hpExp := Block81664.hpExp1047199, ht := by decide },
  { original := ⟨81848, by norm_num⟩, p := 1047199, hp := Block81664.hp1047199, r := 901596, t := 694306, hrt := by decide, hc1 := Block81664.hc11047199, hpExp := Block81664.hpExp1047199, ht := by decide },
  { original := ⟨81849, by norm_num⟩, p := 1047247, hp := Block81664.hp1047247, r := 143661, t := 443524, hrt := by decide, hc1 := Block81664.hc11047247, hpExp := Block81664.hpExp1047247, ht := by decide },
  { original := ⟨81850, by norm_num⟩, p := 1047281, hp := Block81664.hp1047281, r := 164304, t := 607688, hrt := by decide, hc1 := Block81664.hc11047281, hpExp := Block81664.hpExp1047281, ht := by decide },
  { original := ⟨81851, by norm_num⟩, p := 1047289, hp := Block81664.hp1047289, r := 235993, t := 870988, hrt := by decide, hc1 := Block81664.hc11047289, hpExp := Block81664.hpExp1047289, ht := by decide },
  { original := ⟨81852, by norm_num⟩, p := 1047307, hp := Block81664.hp1047307, r := 651694, t := 223525, hrt := by decide, hc1 := Block81664.hc11047307, hpExp := Block81664.hpExp1047307, ht := by decide },
  { original := ⟨81853, by norm_num⟩, p := 1047313, hp := Block81664.hp1047313, r := 343544, t := 367926, hrt := by decide, hc1 := Block81664.hc11047313, hpExp := Block81664.hpExp1047313, ht := by decide },
  { original := ⟨81854, by norm_num⟩, p := 1047323, hp := Block81664.hp1047323, r := 961926, t := 168879, hrt := by decide, hc1 := Block81664.hc11047323, hpExp := Block81664.hpExp1047323, ht := by decide },
  { original := ⟨81855, by norm_num⟩, p := 1047341, hp := Block81664.hp1047341, r := 21149, t := 599023, hrt := by decide, hc1 := Block81664.hc11047341, hpExp := Block81664.hpExp1047341, ht := by decide },
  { original := ⟨81856, by norm_num⟩, p := 1047373, hp := Block81664.hp1047373, r := 56356, t := 252380, hrt := by decide, hc1 := Block81664.hc11047373, hpExp := Block81664.hpExp1047373, ht := by decide },
  { original := ⟨81857, by norm_num⟩, p := 1047373, hp := Block81664.hp1047373, r := 627370, t := 323932, hrt := by decide, hc1 := Block81664.hc11047373, hpExp := Block81664.hpExp1047373, ht := by decide },
  { original := ⟨81858, by norm_num⟩, p := 1047373, hp := Block81664.hp1047373, r := 1034521, t := 471061, hrt := by decide, hc1 := Block81664.hc11047373, hpExp := Block81664.hpExp1047373, ht := by decide },
  { original := ⟨81859, by norm_num⟩, p := 1047379, hp := Block81664.hp1047379, r := 260709, t := 470837, hrt := by decide, hc1 := Block81664.hc11047379, hpExp := Block81664.hpExp1047379, ht := by decide },
  { original := ⟨81860, by norm_num⟩, p := 1047467, hp := Block81664.hp1047467, r := 191795, t := 11413, hrt := by decide, hc1 := Block81664.hc11047467, hpExp := Block81664.hpExp1047467, ht := by decide },
  { original := ⟨81861, by norm_num⟩, p := 1047479, hp := Block81664.hp1047479, r := 26479, t := 438222, hrt := by decide, hc1 := Block81664.hc11047479, hpExp := Block81664.hpExp1047479, ht := by decide },
  { original := ⟨81862, by norm_num⟩, p := 1047479, hp := Block81664.hp1047479, r := 287622, t := 246928, hrt := by decide, hc1 := Block81664.hc11047479, hpExp := Block81664.hpExp1047479, ht := by decide },
  { original := ⟨81863, by norm_num⟩, p := 1047479, hp := Block81664.hp1047479, r := 337193, t := 362329, hrt := by decide, hc1 := Block81664.hc11047479, hpExp := Block81664.hpExp1047479, ht := by decide },
  { original := ⟨81864, by norm_num⟩, p := 1047491, hp := Block81664.hp1047491, r := 191458, t := 313785, hrt := by decide, hc1 := Block81664.hc11047491, hpExp := Block81664.hpExp1047491, ht := by decide },
  { original := ⟨81865, by norm_num⟩, p := 1047499, hp := Block81664.hp1047499, r := 720376, t := 995999, hrt := by decide, hc1 := Block81664.hc11047499, hpExp := Block81664.hpExp1047499, ht := by decide },
  { original := ⟨81866, by norm_num⟩, p := 1047511, hp := Block81664.hp1047511, r := 411755, t := 444776, hrt := by decide, hc1 := Block81664.hc11047511, hpExp := Block81664.hpExp1047511, ht := by decide },
  { original := ⟨81867, by norm_num⟩, p := 1047539, hp := Block81664.hp1047539, r := 985466, t := 656995, hrt := by decide, hc1 := Block81664.hc11047539, hpExp := Block81664.hpExp1047539, ht := by decide },
  { original := ⟨81868, by norm_num⟩, p := 1047551, hp := Block81664.hp1047551, r := 1025578, t := 554496, hrt := by decide, hc1 := Block81664.hc11047551, hpExp := Block81664.hpExp1047551, ht := by decide },
  { original := ⟨81869, by norm_num⟩, p := 1047589, hp := Block81664.hp1047589, r := 349042, t := 525806, hrt := by decide, hc1 := Block81664.hc11047589, hpExp := Block81664.hpExp1047589, ht := by decide },
  { original := ⟨81870, by norm_num⟩, p := 1047589, hp := Block81664.hp1047589, r := 700478, t := 499313, hrt := by decide, hc1 := Block81664.hc11047589, hpExp := Block81664.hpExp1047589, ht := by decide },
  { original := ⟨81871, by norm_num⟩, p := 1047589, hp := Block81664.hp1047589, r := 1015752, t := 22470, hrt := by decide, hc1 := Block81664.hc11047589, hpExp := Block81664.hpExp1047589, ht := by decide },
  { original := ⟨81872, by norm_num⟩, p := 1047647, hp := Block81664.hp1047647, r := 783984, t := 493835, hrt := by decide, hc1 := Block81664.hc11047647, hpExp := Block81664.hpExp1047647, ht := by decide },
  { original := ⟨81873, by norm_num⟩, p := 1047649, hp := Block81664.hp1047649, r := 124679, t := 867144, hrt := by decide, hc1 := Block81664.hc11047649, hpExp := Block81664.hpExp1047649, ht := by decide },
  { original := ⟨81874, by norm_num⟩, p := 1047649, hp := Block81664.hp1047649, r := 185067, t := 840739, hrt := by decide, hc1 := Block81664.hc11047649, hpExp := Block81664.hpExp1047649, ht := by decide },
  { original := ⟨81875, by norm_num⟩, p := 1047649, hp := Block81664.hp1047649, r := 570015, t := 387415, hrt := by decide, hc1 := Block81664.hc11047649, hpExp := Block81664.hpExp1047649, ht := by decide },
  { original := ⟨81876, by norm_num⟩, p := 1047653, hp := Block81664.hp1047653, r := 220205, t := 854244, hrt := by decide, hc1 := Block81664.hc11047653, hpExp := Block81664.hpExp1047653, ht := by decide },
  { original := ⟨81877, by norm_num⟩, p := 1047667, hp := Block81664.hp1047667, r := 974705, t := 587161, hrt := by decide, hc1 := Block81664.hc11047667, hpExp := Block81664.hpExp1047667, ht := by decide },
  { original := ⟨81878, by norm_num⟩, p := 1047671, hp := Block81664.hp1047671, r := 980924, t := 777164, hrt := by decide, hc1 := Block81664.hc11047671, hpExp := Block81664.hpExp1047671, ht := by decide },
  { original := ⟨81879, by norm_num⟩, p := 1047689, hp := Block81664.hp1047689, r := 417060, t := 308121, hrt := by decide, hc1 := Block81664.hc11047689, hpExp := Block81664.hpExp1047689, ht := by decide },
  { original := ⟨81880, by norm_num⟩, p := 1047689, hp := Block81664.hp1047689, r := 426977, t := 651796, hrt := by decide, hc1 := Block81664.hc11047689, hpExp := Block81664.hpExp1047689, ht := by decide },
  { original := ⟨81881, by norm_num⟩, p := 1047689, hp := Block81664.hp1047689, r := 504967, t := 87772, hrt := by decide, hc1 := Block81664.hc11047689, hpExp := Block81664.hpExp1047689, ht := by decide },
  { original := ⟨81882, by norm_num⟩, p := 1047713, hp := Block81664.hp1047713, r := 249122, t := 234017, hrt := by decide, hc1 := Block81664.hc11047713, hpExp := Block81664.hpExp1047713, ht := by decide },
  { original := ⟨81883, by norm_num⟩, p := 1047721, hp := Block81664.hp1047721, r := 765293, t := 202079, hrt := by decide, hc1 := Block81664.hc11047721, hpExp := Block81664.hpExp1047721, ht := by decide },
  { original := ⟨81884, by norm_num⟩, p := 1047737, hp := Block81664.hp1047737, r := 867853, t := 259866, hrt := by decide, hc1 := Block81664.hc11047737, hpExp := Block81664.hpExp1047737, ht := by decide },
  { original := ⟨81885, by norm_num⟩, p := 1047773, hp := Block81664.hp1047773, r := 608104, t := 744365, hrt := by decide, hc1 := Block81664.hc11047773, hpExp := Block81664.hpExp1047773, ht := by decide },
  { original := ⟨81886, by norm_num⟩, p := 1047841, hp := Block81664.hp1047841, r := 755714, t := 577676, hrt := by decide, hc1 := Block81664.hc11047841, hpExp := Block81664.hpExp1047841, ht := by decide },
  { original := ⟨81887, by norm_num⟩, p := 1047883, hp := Block81664.hp1047883, r := 118210, t := 763121, hrt := by decide, hc1 := Block81664.hc11047883, hpExp := Block81664.hpExp1047883, ht := by decide },
  { original := ⟨81888, by norm_num⟩, p := 1047887, hp := Block81664.hp1047887, r := 140279, t := 205058, hrt := by decide, hc1 := Block81664.hc11047887, hpExp := Block81664.hpExp1047887, ht := by decide },
  { original := ⟨81889, by norm_num⟩, p := 1047887, hp := Block81664.hp1047887, r := 236015, t := 139091, hrt := by decide, hc1 := Block81664.hc11047887, hpExp := Block81664.hpExp1047887, ht := by decide },
  { original := ⟨81890, by norm_num⟩, p := 1047887, hp := Block81664.hp1047887, r := 588111, t := 703738, hrt := by decide, hc1 := Block81664.hc11047887, hpExp := Block81664.hpExp1047887, ht := by decide },
  { original := ⟨81891, by norm_num⟩, p := 1047923, hp := Block81664.hp1047923, r := 729597, t := 520713, hrt := by decide, hc1 := Block81664.hc11047923, hpExp := Block81664.hpExp1047923, ht := by decide },
  { original := ⟨81892, by norm_num⟩, p := 1047929, hp := Block81664.hp1047929, r := 741157, t := 260923, hrt := by decide, hc1 := Block81664.hc11047929, hpExp := Block81664.hpExp1047929, ht := by decide },
  { original := ⟨81893, by norm_num⟩, p := 1047941, hp := Block81664.hp1047941, r := 425113, t := 642819, hrt := by decide, hc1 := Block81664.hc11047941, hpExp := Block81664.hpExp1047941, ht := by decide },
  { original := ⟨81894, by norm_num⟩, p := 1047941, hp := Block81664.hp1047941, r := 564369, t := 209389, hrt := by decide, hc1 := Block81664.hc11047941, hpExp := Block81664.hpExp1047941, ht := by decide },
  { original := ⟨81895, by norm_num⟩, p := 1047941, hp := Block81664.hp1047941, r := 599327, t := 195733, hrt := by decide, hc1 := Block81664.hc11047941, hpExp := Block81664.hpExp1047941, ht := by decide },
  { original := ⟨81896, by norm_num⟩, p := 1047971, hp := Block81664.hp1047971, r := 55957, t := 1016385, hrt := by decide, hc1 := Block81664.hc11047971, hpExp := Block81664.hpExp1047971, ht := by decide },
  { original := ⟨81897, by norm_num⟩, p := 1047971, hp := Block81664.hp1047971, r := 581388, t := 832646, hrt := by decide, hc1 := Block81664.hc11047971, hpExp := Block81664.hpExp1047971, ht := by decide },
  { original := ⟨81898, by norm_num⟩, p := 1047971, hp := Block81664.hp1047971, r := 690192, t := 246911, hrt := by decide, hc1 := Block81664.hc11047971, hpExp := Block81664.hpExp1047971, ht := by decide },
  { original := ⟨81899, by norm_num⟩, p := 1047979, hp := Block81664.hp1047979, r := 193976, t := 431956, hrt := by decide, hc1 := Block81664.hc11047979, hpExp := Block81664.hpExp1047979, ht := by decide },
  { original := ⟨81900, by norm_num⟩, p := 1047989, hp := Block81664.hp1047989, r := 943450, t := 633360, hrt := by decide, hc1 := Block81664.hc11047989, hpExp := Block81664.hpExp1047989, ht := by decide },
  { original := ⟨81901, by norm_num⟩, p := 1047997, hp := Block81664.hp1047997, r := 651174, t := 125209, hrt := by decide, hc1 := Block81664.hc11047997, hpExp := Block81664.hpExp1047997, ht := by decide },
  { original := ⟨81902, by norm_num⟩, p := 1048007, hp := Block81664.hp1048007, r := 453090, t := 731596, hrt := by decide, hc1 := Block81664.hc11048007, hpExp := Block81664.hpExp1048007, ht := by decide },
  { original := ⟨81903, by norm_num⟩, p := 1048009, hp := Block81664.hp1048009, r := 38963, t := 670117, hrt := by decide, hc1 := Block81664.hc11048009, hpExp := Block81664.hpExp1048009, ht := by decide },
  { original := ⟨81904, by norm_num⟩, p := 1048009, hp := Block81664.hp1048009, r := 780678, t := 344686, hrt := by decide, hc1 := Block81664.hc11048009, hpExp := Block81664.hpExp1048009, ht := by decide },
  { original := ⟨81905, by norm_num⟩, p := 1048009, hp := Block81664.hp1048009, r := 883176, t := 33206, hrt := by decide, hc1 := Block81664.hc11048009, hpExp := Block81664.hpExp1048009, ht := by decide },
  { original := ⟨81906, by norm_num⟩, p := 1048043, hp := Block81664.hp1048043, r := 453113, t := 524298, hrt := by decide, hc1 := Block81664.hc11048043, hpExp := Block81664.hpExp1048043, ht := by decide },
  { original := ⟨81907, by norm_num⟩, p := 1048043, hp := Block81664.hp1048043, r := 475862, t := 299532, hrt := by decide, hc1 := Block81664.hc11048043, hpExp := Block81664.hpExp1048043, ht := by decide },
  { original := ⟨81908, by norm_num⟩, p := 1048043, hp := Block81664.hp1048043, r := 734508, t := 224213, hrt := by decide, hc1 := Block81664.hc11048043, hpExp := Block81664.hpExp1048043, ht := by decide },
  { original := ⟨81909, by norm_num⟩, p := 1048051, hp := Block81664.hp1048051, r := 833, t := 115731, hrt := by decide, hc1 := Block81664.hc11048051, hpExp := Block81664.hpExp1048051, ht := by decide },
  { original := ⟨81910, by norm_num⟩, p := 1048051, hp := Block81664.hp1048051, r := 59656, t := 604541, hrt := by decide, hc1 := Block81664.hc11048051, hpExp := Block81664.hpExp1048051, ht := by decide },
  { original := ⟨81911, by norm_num⟩, p := 1048051, hp := Block81664.hp1048051, r := 890602, t := 327779, hrt := by decide, hc1 := Block81664.hc11048051, hpExp := Block81664.hpExp1048051, ht := by decide },
  { original := ⟨81912, by norm_num⟩, p := 1048063, hp := Block81664.hp1048063, r := 216432, t := 826855, hrt := by decide, hc1 := Block81664.hc11048063, hpExp := Block81664.hpExp1048063, ht := by decide },
  { original := ⟨81913, by norm_num⟩, p := 1048063, hp := Block81664.hp1048063, r := 477159, t := 831158, hrt := by decide, hc1 := Block81664.hc11048063, hpExp := Block81664.hpExp1048063, ht := by decide },
  { original := ⟨81914, by norm_num⟩, p := 1048063, hp := Block81664.hp1048063, r := 640362, t := 438113, hrt := by decide, hc1 := Block81664.hc11048063, hpExp := Block81664.hpExp1048063, ht := by decide },
  { original := ⟨81915, by norm_num⟩, p := 1048127, hp := Block81664.hp1048127, r := 625391, t := 76284, hrt := by decide, hc1 := Block81664.hc11048127, hpExp := Block81664.hpExp1048127, ht := by decide },
  { original := ⟨81916, by norm_num⟩, p := 1048127, hp := Block81664.hp1048127, r := 798025, t := 1037451, hrt := by decide, hc1 := Block81664.hc11048127, hpExp := Block81664.hpExp1048127, ht := by decide },
  { original := ⟨81917, by norm_num⟩, p := 1048127, hp := Block81664.hp1048127, r := 957892, t := 982519, hrt := by decide, hc1 := Block81664.hc11048127, hpExp := Block81664.hpExp1048127, ht := by decide },
  { original := ⟨81918, by norm_num⟩, p := 1048139, hp := Block81664.hp1048139, r := 446655, t := 644872, hrt := by decide, hc1 := Block81664.hc11048139, hpExp := Block81664.hpExp1048139, ht := by decide },
  { original := ⟨81919, by norm_num⟩, p := 1048139, hp := Block81664.hp1048139, r := 627349, t := 965016, hrt := by decide, hc1 := Block81664.hc11048139, hpExp := Block81664.hpExp1048139, ht := by decide },
  { original := ⟨81920, by norm_num⟩, p := 1048139, hp := Block81664.hp1048139, r := 675238, t := 486390, hrt := by decide, hc1 := Block81664.hc11048139, hpExp := Block81664.hpExp1048139, ht := by decide },
  { original := ⟨81921, by norm_num⟩, p := 1048189, hp := Block81664.hp1048189, r := 380948, t := 1027639, hrt := by decide, hc1 := Block81664.hc11048189, hpExp := Block81664.hpExp1048189, ht := by decide },
  { original := ⟨81922, by norm_num⟩, p := 1048193, hp := Block81664.hp1048193, r := 57521, t := 1019400, hrt := by decide, hc1 := Block81664.hc11048193, hpExp := Block81664.hpExp1048193, ht := by decide },
  { original := ⟨81923, by norm_num⟩, p := 1048193, hp := Block81664.hp1048193, r := 65300, t := 549784, hrt := by decide, hc1 := Block81664.hc11048193, hpExp := Block81664.hpExp1048193, ht := by decide },
  { original := ⟨81924, by norm_num⟩, p := 1048193, hp := Block81664.hp1048193, r := 1027653, t := 527202, hrt := by decide, hc1 := Block81664.hc11048193, hpExp := Block81664.hpExp1048193, ht := by decide },
  { original := ⟨81925, by norm_num⟩, p := 1048217, hp := Block81664.hp1048217, r := 38385, t := 135660, hrt := by decide, hc1 := Block81664.hc11048217, hpExp := Block81664.hpExp1048217, ht := by decide },
  { original := ⟨81926, by norm_num⟩, p := 1048261, hp := Block81664.hp1048261, r := 698162, t := 455029, hrt := by decide, hc1 := Block81664.hc11048261, hpExp := Block81664.hpExp1048261, ht := by decide },
  { original := ⟨81927, by norm_num⟩, p := 1048291, hp := Block81664.hp1048291, r := 482697, t := 781662, hrt := by decide, hc1 := Block81664.hc11048291, hpExp := Block81664.hpExp1048291, ht := by decide },
  { original := ⟨81928, by norm_num⟩, p := 1048309, hp := Block81664.hp1048309, r := 751825, t := 798646, hrt := by decide, hc1 := Block81664.hc11048309, hpExp := Block81664.hpExp1048309, ht := by decide },
  { original := ⟨81929, by norm_num⟩, p := 1048343, hp := Block81664.hp1048343, r := 219898, t := 683980, hrt := by decide, hc1 := Block81664.hc11048343, hpExp := Block81664.hpExp1048343, ht := by decide },
  { original := ⟨81930, by norm_num⟩, p := 1048343, hp := Block81664.hp1048343, r := 313368, t := 263106, hrt := by decide, hc1 := Block81664.hc11048343, hpExp := Block81664.hpExp1048343, ht := by decide },
  { original := ⟨81931, by norm_num⟩, p := 1048343, hp := Block81664.hp1048343, r := 351853, t := 101257, hrt := by decide, hc1 := Block81664.hc11048343, hpExp := Block81664.hpExp1048343, ht := by decide },
  { original := ⟨81932, by norm_num⟩, p := 1048357, hp := Block81664.hp1048357, r := 801466, t := 999708, hrt := by decide, hc1 := Block81664.hc11048357, hpExp := Block81664.hpExp1048357, ht := by decide },
  { original := ⟨81933, by norm_num⟩, p := 1048361, hp := Block81664.hp1048361, r := 34615, t := 63249, hrt := by decide, hc1 := Block81664.hc11048361, hpExp := Block81664.hpExp1048361, ht := by decide },
  { original := ⟨81934, by norm_num⟩, p := 1048361, hp := Block81664.hp1048361, r := 128134, t := 546447, hrt := by decide, hc1 := Block81664.hc11048361, hpExp := Block81664.hpExp1048361, ht := by decide },
  { original := ⟨81935, by norm_num⟩, p := 1048361, hp := Block81664.hp1048361, r := 307370, t := 438665, hrt := by decide, hc1 := Block81664.hc11048361, hpExp := Block81664.hpExp1048361, ht := by decide },
  { original := ⟨81936, by norm_num⟩, p := 1048387, hp := Block81664.hp1048387, r := 382689, t := 557214, hrt := by decide, hc1 := Block81664.hc11048387, hpExp := Block81664.hpExp1048387, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime81664 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert81664 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert81664_original : CertSeq 81664 cert81664 := by intro i; fin_cases i <;> rfl

theorem cert81664_rawRoot (i : Fin 256) : rawEval (cert81664 i).p (cert81664 i).r = 0 := by
  exact cert_rawRoot (cert81664 i)

@[simp] theorem prime81664_absNorm (i : Fin 256) :
    (prime81664 i).asIdeal.absNorm = (cert81664 i).p := by
  simp [prime81664]

@[simp] theorem prime81664_inertiaDeg (i : Fin 256) :
    (prime81664 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime81664]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert81664_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert81664_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81664_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81664_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
