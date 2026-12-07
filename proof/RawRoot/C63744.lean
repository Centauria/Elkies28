import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block63744
theorem hp799741 : Nat.Prime 799741 := by norm_num
theorem hc1799741 : (K28Cubic.c1 : ZMod 799741) ≠ 0 := by decide
theorem hpExp799741 : ¬ 799741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799789 : Nat.Prime 799789 := by norm_num
theorem hc1799789 : (K28Cubic.c1 : ZMod 799789) ≠ 0 := by decide
theorem hpExp799789 : ¬ 799789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799801 : Nat.Prime 799801 := by norm_num
theorem hc1799801 : (K28Cubic.c1 : ZMod 799801) ≠ 0 := by decide
theorem hpExp799801 : ¬ 799801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799807 : Nat.Prime 799807 := by norm_num
theorem hc1799807 : (K28Cubic.c1 : ZMod 799807) ≠ 0 := by decide
theorem hpExp799807 : ¬ 799807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799837 : Nat.Prime 799837 := by norm_num
theorem hc1799837 : (K28Cubic.c1 : ZMod 799837) ≠ 0 := by decide
theorem hpExp799837 : ¬ 799837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799853 : Nat.Prime 799853 := by norm_num
theorem hc1799853 : (K28Cubic.c1 : ZMod 799853) ≠ 0 := by decide
theorem hpExp799853 : ¬ 799853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799859 : Nat.Prime 799859 := by norm_num
theorem hc1799859 : (K28Cubic.c1 : ZMod 799859) ≠ 0 := by decide
theorem hpExp799859 : ¬ 799859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799891 : Nat.Prime 799891 := by norm_num
theorem hc1799891 : (K28Cubic.c1 : ZMod 799891) ≠ 0 := by decide
theorem hpExp799891 : ¬ 799891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799921 : Nat.Prime 799921 := by norm_num
theorem hc1799921 : (K28Cubic.c1 : ZMod 799921) ≠ 0 := by decide
theorem hpExp799921 : ¬ 799921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799961 : Nat.Prime 799961 := by norm_num
theorem hc1799961 : (K28Cubic.c1 : ZMod 799961) ≠ 0 := by decide
theorem hpExp799961 : ¬ 799961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799979 : Nat.Prime 799979 := by norm_num
theorem hc1799979 : (K28Cubic.c1 : ZMod 799979) ≠ 0 := by decide
theorem hpExp799979 : ¬ 799979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799993 : Nat.Prime 799993 := by norm_num
theorem hc1799993 : (K28Cubic.c1 : ZMod 799993) ≠ 0 := by decide
theorem hpExp799993 : ¬ 799993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799999 : Nat.Prime 799999 := by norm_num
theorem hc1799999 : (K28Cubic.c1 : ZMod 799999) ≠ 0 := by decide
theorem hpExp799999 : ¬ 799999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800053 : Nat.Prime 800053 := by norm_num
theorem hc1800053 : (K28Cubic.c1 : ZMod 800053) ≠ 0 := by decide
theorem hpExp800053 : ¬ 800053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800057 : Nat.Prime 800057 := by norm_num
theorem hc1800057 : (K28Cubic.c1 : ZMod 800057) ≠ 0 := by decide
theorem hpExp800057 : ¬ 800057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800077 : Nat.Prime 800077 := by norm_num
theorem hc1800077 : (K28Cubic.c1 : ZMod 800077) ≠ 0 := by decide
theorem hpExp800077 : ¬ 800077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800113 : Nat.Prime 800113 := by norm_num
theorem hc1800113 : (K28Cubic.c1 : ZMod 800113) ≠ 0 := by decide
theorem hpExp800113 : ¬ 800113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800119 : Nat.Prime 800119 := by norm_num
theorem hc1800119 : (K28Cubic.c1 : ZMod 800119) ≠ 0 := by decide
theorem hpExp800119 : ¬ 800119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800143 : Nat.Prime 800143 := by norm_num
theorem hc1800143 : (K28Cubic.c1 : ZMod 800143) ≠ 0 := by decide
theorem hpExp800143 : ¬ 800143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800159 : Nat.Prime 800159 := by norm_num
theorem hc1800159 : (K28Cubic.c1 : ZMod 800159) ≠ 0 := by decide
theorem hpExp800159 : ¬ 800159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800161 : Nat.Prime 800161 := by norm_num
theorem hc1800161 : (K28Cubic.c1 : ZMod 800161) ≠ 0 := by decide
theorem hpExp800161 : ¬ 800161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800171 : Nat.Prime 800171 := by norm_num
theorem hc1800171 : (K28Cubic.c1 : ZMod 800171) ≠ 0 := by decide
theorem hpExp800171 : ¬ 800171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800209 : Nat.Prime 800209 := by norm_num
theorem hc1800209 : (K28Cubic.c1 : ZMod 800209) ≠ 0 := by decide
theorem hpExp800209 : ¬ 800209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800213 : Nat.Prime 800213 := by norm_num
theorem hc1800213 : (K28Cubic.c1 : ZMod 800213) ≠ 0 := by decide
theorem hpExp800213 : ¬ 800213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800231 : Nat.Prime 800231 := by norm_num
theorem hc1800231 : (K28Cubic.c1 : ZMod 800231) ≠ 0 := by decide
theorem hpExp800231 : ¬ 800231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800237 : Nat.Prime 800237 := by norm_num
theorem hc1800237 : (K28Cubic.c1 : ZMod 800237) ≠ 0 := by decide
theorem hpExp800237 : ¬ 800237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800243 : Nat.Prime 800243 := by norm_num
theorem hc1800243 : (K28Cubic.c1 : ZMod 800243) ≠ 0 := by decide
theorem hpExp800243 : ¬ 800243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800281 : Nat.Prime 800281 := by norm_num
theorem hc1800281 : (K28Cubic.c1 : ZMod 800281) ≠ 0 := by decide
theorem hpExp800281 : ¬ 800281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800291 : Nat.Prime 800291 := by norm_num
theorem hc1800291 : (K28Cubic.c1 : ZMod 800291) ≠ 0 := by decide
theorem hpExp800291 : ¬ 800291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800311 : Nat.Prime 800311 := by norm_num
theorem hc1800311 : (K28Cubic.c1 : ZMod 800311) ≠ 0 := by decide
theorem hpExp800311 : ¬ 800311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800329 : Nat.Prime 800329 := by norm_num
theorem hc1800329 : (K28Cubic.c1 : ZMod 800329) ≠ 0 := by decide
theorem hpExp800329 : ¬ 800329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800351 : Nat.Prime 800351 := by norm_num
theorem hc1800351 : (K28Cubic.c1 : ZMod 800351) ≠ 0 := by decide
theorem hpExp800351 : ¬ 800351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800357 : Nat.Prime 800357 := by norm_num
theorem hc1800357 : (K28Cubic.c1 : ZMod 800357) ≠ 0 := by decide
theorem hpExp800357 : ¬ 800357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800417 : Nat.Prime 800417 := by norm_num
theorem hc1800417 : (K28Cubic.c1 : ZMod 800417) ≠ 0 := by decide
theorem hpExp800417 : ¬ 800417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800419 : Nat.Prime 800419 := by norm_num
theorem hc1800419 : (K28Cubic.c1 : ZMod 800419) ≠ 0 := by decide
theorem hpExp800419 : ¬ 800419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800441 : Nat.Prime 800441 := by norm_num
theorem hc1800441 : (K28Cubic.c1 : ZMod 800441) ≠ 0 := by decide
theorem hpExp800441 : ¬ 800441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800447 : Nat.Prime 800447 := by norm_num
theorem hc1800447 : (K28Cubic.c1 : ZMod 800447) ≠ 0 := by decide
theorem hpExp800447 : ¬ 800447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800477 : Nat.Prime 800477 := by norm_num
theorem hc1800477 : (K28Cubic.c1 : ZMod 800477) ≠ 0 := by decide
theorem hpExp800477 : ¬ 800477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800483 : Nat.Prime 800483 := by norm_num
theorem hc1800483 : (K28Cubic.c1 : ZMod 800483) ≠ 0 := by decide
theorem hpExp800483 : ¬ 800483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800497 : Nat.Prime 800497 := by norm_num
theorem hc1800497 : (K28Cubic.c1 : ZMod 800497) ≠ 0 := by decide
theorem hpExp800497 : ¬ 800497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800509 : Nat.Prime 800509 := by norm_num
theorem hc1800509 : (K28Cubic.c1 : ZMod 800509) ≠ 0 := by decide
theorem hpExp800509 : ¬ 800509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800519 : Nat.Prime 800519 := by norm_num
theorem hc1800519 : (K28Cubic.c1 : ZMod 800519) ≠ 0 := by decide
theorem hpExp800519 : ¬ 800519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800537 : Nat.Prime 800537 := by norm_num
theorem hc1800537 : (K28Cubic.c1 : ZMod 800537) ≠ 0 := by decide
theorem hpExp800537 : ¬ 800537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800539 : Nat.Prime 800539 := by norm_num
theorem hc1800539 : (K28Cubic.c1 : ZMod 800539) ≠ 0 := by decide
theorem hpExp800539 : ¬ 800539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800557 : Nat.Prime 800557 := by norm_num
theorem hc1800557 : (K28Cubic.c1 : ZMod 800557) ≠ 0 := by decide
theorem hpExp800557 : ¬ 800557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800573 : Nat.Prime 800573 := by norm_num
theorem hc1800573 : (K28Cubic.c1 : ZMod 800573) ≠ 0 := by decide
theorem hpExp800573 : ¬ 800573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800587 : Nat.Prime 800587 := by norm_num
theorem hc1800587 : (K28Cubic.c1 : ZMod 800587) ≠ 0 := by decide
theorem hpExp800587 : ¬ 800587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800599 : Nat.Prime 800599 := by norm_num
theorem hc1800599 : (K28Cubic.c1 : ZMod 800599) ≠ 0 := by decide
theorem hpExp800599 : ¬ 800599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800621 : Nat.Prime 800621 := by norm_num
theorem hc1800621 : (K28Cubic.c1 : ZMod 800621) ≠ 0 := by decide
theorem hpExp800621 : ¬ 800621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800623 : Nat.Prime 800623 := by norm_num
theorem hc1800623 : (K28Cubic.c1 : ZMod 800623) ≠ 0 := by decide
theorem hpExp800623 : ¬ 800623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800659 : Nat.Prime 800659 := by norm_num
theorem hc1800659 : (K28Cubic.c1 : ZMod 800659) ≠ 0 := by decide
theorem hpExp800659 : ¬ 800659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800663 : Nat.Prime 800663 := by norm_num
theorem hc1800663 : (K28Cubic.c1 : ZMod 800663) ≠ 0 := by decide
theorem hpExp800663 : ¬ 800663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800677 : Nat.Prime 800677 := by norm_num
theorem hc1800677 : (K28Cubic.c1 : ZMod 800677) ≠ 0 := by decide
theorem hpExp800677 : ¬ 800677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800687 : Nat.Prime 800687 := by norm_num
theorem hc1800687 : (K28Cubic.c1 : ZMod 800687) ≠ 0 := by decide
theorem hpExp800687 : ¬ 800687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800693 : Nat.Prime 800693 := by norm_num
theorem hc1800693 : (K28Cubic.c1 : ZMod 800693) ≠ 0 := by decide
theorem hpExp800693 : ¬ 800693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800707 : Nat.Prime 800707 := by norm_num
theorem hc1800707 : (K28Cubic.c1 : ZMod 800707) ≠ 0 := by decide
theorem hpExp800707 : ¬ 800707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800711 : Nat.Prime 800711 := by norm_num
theorem hc1800711 : (K28Cubic.c1 : ZMod 800711) ≠ 0 := by decide
theorem hpExp800711 : ¬ 800711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800729 : Nat.Prime 800729 := by norm_num
theorem hc1800729 : (K28Cubic.c1 : ZMod 800729) ≠ 0 := by decide
theorem hpExp800729 : ¬ 800729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800731 : Nat.Prime 800731 := by norm_num
theorem hc1800731 : (K28Cubic.c1 : ZMod 800731) ≠ 0 := by decide
theorem hpExp800731 : ¬ 800731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800759 : Nat.Prime 800759 := by norm_num
theorem hc1800759 : (K28Cubic.c1 : ZMod 800759) ≠ 0 := by decide
theorem hpExp800759 : ¬ 800759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800783 : Nat.Prime 800783 := by norm_num
theorem hc1800783 : (K28Cubic.c1 : ZMod 800783) ≠ 0 := by decide
theorem hpExp800783 : ¬ 800783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800801 : Nat.Prime 800801 := by norm_num
theorem hc1800801 : (K28Cubic.c1 : ZMod 800801) ≠ 0 := by decide
theorem hpExp800801 : ¬ 800801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800861 : Nat.Prime 800861 := by norm_num
theorem hc1800861 : (K28Cubic.c1 : ZMod 800861) ≠ 0 := by decide
theorem hpExp800861 : ¬ 800861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800903 : Nat.Prime 800903 := by norm_num
theorem hc1800903 : (K28Cubic.c1 : ZMod 800903) ≠ 0 := by decide
theorem hpExp800903 : ¬ 800903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800909 : Nat.Prime 800909 := by norm_num
theorem hc1800909 : (K28Cubic.c1 : ZMod 800909) ≠ 0 := by decide
theorem hpExp800909 : ¬ 800909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800953 : Nat.Prime 800953 := by norm_num
theorem hc1800953 : (K28Cubic.c1 : ZMod 800953) ≠ 0 := by decide
theorem hpExp800953 : ¬ 800953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800959 : Nat.Prime 800959 := by norm_num
theorem hc1800959 : (K28Cubic.c1 : ZMod 800959) ≠ 0 := by decide
theorem hpExp800959 : ¬ 800959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800971 : Nat.Prime 800971 := by norm_num
theorem hc1800971 : (K28Cubic.c1 : ZMod 800971) ≠ 0 := by decide
theorem hpExp800971 : ¬ 800971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800977 : Nat.Prime 800977 := by norm_num
theorem hc1800977 : (K28Cubic.c1 : ZMod 800977) ≠ 0 := by decide
theorem hpExp800977 : ¬ 800977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800993 : Nat.Prime 800993 := by norm_num
theorem hc1800993 : (K28Cubic.c1 : ZMod 800993) ≠ 0 := by decide
theorem hpExp800993 : ¬ 800993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp800999 : Nat.Prime 800999 := by norm_num
theorem hc1800999 : (K28Cubic.c1 : ZMod 800999) ≠ 0 := by decide
theorem hpExp800999 : ¬ 800999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 800999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801001 : Nat.Prime 801001 := by norm_num
theorem hc1801001 : (K28Cubic.c1 : ZMod 801001) ≠ 0 := by decide
theorem hpExp801001 : ¬ 801001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801011 : Nat.Prime 801011 := by norm_num
theorem hc1801011 : (K28Cubic.c1 : ZMod 801011) ≠ 0 := by decide
theorem hpExp801011 : ¬ 801011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801061 : Nat.Prime 801061 := by norm_num
theorem hc1801061 : (K28Cubic.c1 : ZMod 801061) ≠ 0 := by decide
theorem hpExp801061 : ¬ 801061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801077 : Nat.Prime 801077 := by norm_num
theorem hc1801077 : (K28Cubic.c1 : ZMod 801077) ≠ 0 := by decide
theorem hpExp801077 : ¬ 801077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801103 : Nat.Prime 801103 := by norm_num
theorem hc1801103 : (K28Cubic.c1 : ZMod 801103) ≠ 0 := by decide
theorem hpExp801103 : ¬ 801103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801107 : Nat.Prime 801107 := by norm_num
theorem hc1801107 : (K28Cubic.c1 : ZMod 801107) ≠ 0 := by decide
theorem hpExp801107 : ¬ 801107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801127 : Nat.Prime 801127 := by norm_num
theorem hc1801127 : (K28Cubic.c1 : ZMod 801127) ≠ 0 := by decide
theorem hpExp801127 : ¬ 801127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801179 : Nat.Prime 801179 := by norm_num
theorem hc1801179 : (K28Cubic.c1 : ZMod 801179) ≠ 0 := by decide
theorem hpExp801179 : ¬ 801179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801197 : Nat.Prime 801197 := by norm_num
theorem hc1801197 : (K28Cubic.c1 : ZMod 801197) ≠ 0 := by decide
theorem hpExp801197 : ¬ 801197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801277 : Nat.Prime 801277 := by norm_num
theorem hc1801277 : (K28Cubic.c1 : ZMod 801277) ≠ 0 := by decide
theorem hpExp801277 : ¬ 801277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801289 : Nat.Prime 801289 := by norm_num
theorem hc1801289 : (K28Cubic.c1 : ZMod 801289) ≠ 0 := by decide
theorem hpExp801289 : ¬ 801289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801293 : Nat.Prime 801293 := by norm_num
theorem hc1801293 : (K28Cubic.c1 : ZMod 801293) ≠ 0 := by decide
theorem hpExp801293 : ¬ 801293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801301 : Nat.Prime 801301 := by norm_num
theorem hc1801301 : (K28Cubic.c1 : ZMod 801301) ≠ 0 := by decide
theorem hpExp801301 : ¬ 801301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801331 : Nat.Prime 801331 := by norm_num
theorem hc1801331 : (K28Cubic.c1 : ZMod 801331) ≠ 0 := by decide
theorem hpExp801331 : ¬ 801331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801337 : Nat.Prime 801337 := by norm_num
theorem hc1801337 : (K28Cubic.c1 : ZMod 801337) ≠ 0 := by decide
theorem hpExp801337 : ¬ 801337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801341 : Nat.Prime 801341 := by norm_num
theorem hc1801341 : (K28Cubic.c1 : ZMod 801341) ≠ 0 := by decide
theorem hpExp801341 : ¬ 801341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801349 : Nat.Prime 801349 := by norm_num
theorem hc1801349 : (K28Cubic.c1 : ZMod 801349) ≠ 0 := by decide
theorem hpExp801349 : ¬ 801349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801371 : Nat.Prime 801371 := by norm_num
theorem hc1801371 : (K28Cubic.c1 : ZMod 801371) ≠ 0 := by decide
theorem hpExp801371 : ¬ 801371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801403 : Nat.Prime 801403 := by norm_num
theorem hc1801403 : (K28Cubic.c1 : ZMod 801403) ≠ 0 := by decide
theorem hpExp801403 : ¬ 801403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801407 : Nat.Prime 801407 := by norm_num
theorem hc1801407 : (K28Cubic.c1 : ZMod 801407) ≠ 0 := by decide
theorem hpExp801407 : ¬ 801407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801419 : Nat.Prime 801419 := by norm_num
theorem hc1801419 : (K28Cubic.c1 : ZMod 801419) ≠ 0 := by decide
theorem hpExp801419 : ¬ 801419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801461 : Nat.Prime 801461 := by norm_num
theorem hc1801461 : (K28Cubic.c1 : ZMod 801461) ≠ 0 := by decide
theorem hpExp801461 : ¬ 801461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801487 : Nat.Prime 801487 := by norm_num
theorem hc1801487 : (K28Cubic.c1 : ZMod 801487) ≠ 0 := by decide
theorem hpExp801487 : ¬ 801487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801503 : Nat.Prime 801503 := by norm_num
theorem hc1801503 : (K28Cubic.c1 : ZMod 801503) ≠ 0 := by decide
theorem hpExp801503 : ¬ 801503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801551 : Nat.Prime 801551 := by norm_num
theorem hc1801551 : (K28Cubic.c1 : ZMod 801551) ≠ 0 := by decide
theorem hpExp801551 : ¬ 801551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801557 : Nat.Prime 801557 := by norm_num
theorem hc1801557 : (K28Cubic.c1 : ZMod 801557) ≠ 0 := by decide
theorem hpExp801557 : ¬ 801557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801569 : Nat.Prime 801569 := by norm_num
theorem hc1801569 : (K28Cubic.c1 : ZMod 801569) ≠ 0 := by decide
theorem hpExp801569 : ¬ 801569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801677 : Nat.Prime 801677 := by norm_num
theorem hc1801677 : (K28Cubic.c1 : ZMod 801677) ≠ 0 := by decide
theorem hpExp801677 : ¬ 801677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801707 : Nat.Prime 801707 := by norm_num
theorem hc1801707 : (K28Cubic.c1 : ZMod 801707) ≠ 0 := by decide
theorem hpExp801707 : ¬ 801707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801709 : Nat.Prime 801709 := by norm_num
theorem hc1801709 : (K28Cubic.c1 : ZMod 801709) ≠ 0 := by decide
theorem hpExp801709 : ¬ 801709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801733 : Nat.Prime 801733 := by norm_num
theorem hc1801733 : (K28Cubic.c1 : ZMod 801733) ≠ 0 := by decide
theorem hpExp801733 : ¬ 801733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801809 : Nat.Prime 801809 := by norm_num
theorem hc1801809 : (K28Cubic.c1 : ZMod 801809) ≠ 0 := by decide
theorem hpExp801809 : ¬ 801809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801833 : Nat.Prime 801833 := by norm_num
theorem hc1801833 : (K28Cubic.c1 : ZMod 801833) ≠ 0 := by decide
theorem hpExp801833 : ¬ 801833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801841 : Nat.Prime 801841 := by norm_num
theorem hc1801841 : (K28Cubic.c1 : ZMod 801841) ≠ 0 := by decide
theorem hpExp801841 : ¬ 801841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801949 : Nat.Prime 801949 := by norm_num
theorem hc1801949 : (K28Cubic.c1 : ZMod 801949) ≠ 0 := by decide
theorem hpExp801949 : ¬ 801949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801959 : Nat.Prime 801959 := by norm_num
theorem hc1801959 : (K28Cubic.c1 : ZMod 801959) ≠ 0 := by decide
theorem hpExp801959 : ¬ 801959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp801973 : Nat.Prime 801973 := by norm_num
theorem hc1801973 : (K28Cubic.c1 : ZMod 801973) ≠ 0 := by decide
theorem hpExp801973 : ¬ 801973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 801973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802019 : Nat.Prime 802019 := by norm_num
theorem hc1802019 : (K28Cubic.c1 : ZMod 802019) ≠ 0 := by decide
theorem hpExp802019 : ¬ 802019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802027 : Nat.Prime 802027 := by norm_num
theorem hc1802027 : (K28Cubic.c1 : ZMod 802027) ≠ 0 := by decide
theorem hpExp802027 : ¬ 802027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802031 : Nat.Prime 802031 := by norm_num
theorem hc1802031 : (K28Cubic.c1 : ZMod 802031) ≠ 0 := by decide
theorem hpExp802031 : ¬ 802031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802037 : Nat.Prime 802037 := by norm_num
theorem hc1802037 : (K28Cubic.c1 : ZMod 802037) ≠ 0 := by decide
theorem hpExp802037 : ¬ 802037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802073 : Nat.Prime 802073 := by norm_num
theorem hc1802073 : (K28Cubic.c1 : ZMod 802073) ≠ 0 := by decide
theorem hpExp802073 : ¬ 802073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802103 : Nat.Prime 802103 := by norm_num
theorem hc1802103 : (K28Cubic.c1 : ZMod 802103) ≠ 0 := by decide
theorem hpExp802103 : ¬ 802103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802121 : Nat.Prime 802121 := by norm_num
theorem hc1802121 : (K28Cubic.c1 : ZMod 802121) ≠ 0 := by decide
theorem hpExp802121 : ¬ 802121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802127 : Nat.Prime 802127 := by norm_num
theorem hc1802127 : (K28Cubic.c1 : ZMod 802127) ≠ 0 := by decide
theorem hpExp802127 : ¬ 802127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802129 : Nat.Prime 802129 := by norm_num
theorem hc1802129 : (K28Cubic.c1 : ZMod 802129) ≠ 0 := by decide
theorem hpExp802129 : ¬ 802129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802133 : Nat.Prime 802133 := by norm_num
theorem hc1802133 : (K28Cubic.c1 : ZMod 802133) ≠ 0 := by decide
theorem hpExp802133 : ¬ 802133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802147 : Nat.Prime 802147 := by norm_num
theorem hc1802147 : (K28Cubic.c1 : ZMod 802147) ≠ 0 := by decide
theorem hpExp802147 : ¬ 802147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802163 : Nat.Prime 802163 := by norm_num
theorem hc1802163 : (K28Cubic.c1 : ZMod 802163) ≠ 0 := by decide
theorem hpExp802163 : ¬ 802163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802181 : Nat.Prime 802181 := by norm_num
theorem hc1802181 : (K28Cubic.c1 : ZMod 802181) ≠ 0 := by decide
theorem hpExp802181 : ¬ 802181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802183 : Nat.Prime 802183 := by norm_num
theorem hc1802183 : (K28Cubic.c1 : ZMod 802183) ≠ 0 := by decide
theorem hpExp802183 : ¬ 802183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802189 : Nat.Prime 802189 := by norm_num
theorem hc1802189 : (K28Cubic.c1 : ZMod 802189) ≠ 0 := by decide
theorem hpExp802189 : ¬ 802189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802231 : Nat.Prime 802231 := by norm_num
theorem hc1802231 : (K28Cubic.c1 : ZMod 802231) ≠ 0 := by decide
theorem hpExp802231 : ¬ 802231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802297 : Nat.Prime 802297 := by norm_num
theorem hc1802297 : (K28Cubic.c1 : ZMod 802297) ≠ 0 := by decide
theorem hpExp802297 : ¬ 802297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802339 : Nat.Prime 802339 := by norm_num
theorem hc1802339 : (K28Cubic.c1 : ZMod 802339) ≠ 0 := by decide
theorem hpExp802339 : ¬ 802339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802441 : Nat.Prime 802441 := by norm_num
theorem hc1802441 : (K28Cubic.c1 : ZMod 802441) ≠ 0 := by decide
theorem hpExp802441 : ¬ 802441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802453 : Nat.Prime 802453 := by norm_num
theorem hc1802453 : (K28Cubic.c1 : ZMod 802453) ≠ 0 := by decide
theorem hpExp802453 : ¬ 802453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802463 : Nat.Prime 802463 := by norm_num
theorem hc1802463 : (K28Cubic.c1 : ZMod 802463) ≠ 0 := by decide
theorem hpExp802463 : ¬ 802463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802499 : Nat.Prime 802499 := by norm_num
theorem hc1802499 : (K28Cubic.c1 : ZMod 802499) ≠ 0 := by decide
theorem hpExp802499 : ¬ 802499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802573 : Nat.Prime 802573 := by norm_num
theorem hc1802573 : (K28Cubic.c1 : ZMod 802573) ≠ 0 := by decide
theorem hpExp802573 : ¬ 802573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802609 : Nat.Prime 802609 := by norm_num
theorem hc1802609 : (K28Cubic.c1 : ZMod 802609) ≠ 0 := by decide
theorem hpExp802609 : ¬ 802609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802661 : Nat.Prime 802661 := by norm_num
theorem hc1802661 : (K28Cubic.c1 : ZMod 802661) ≠ 0 := by decide
theorem hpExp802661 : ¬ 802661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802709 : Nat.Prime 802709 := by norm_num
theorem hc1802709 : (K28Cubic.c1 : ZMod 802709) ≠ 0 := by decide
theorem hpExp802709 : ¬ 802709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802721 : Nat.Prime 802721 := by norm_num
theorem hc1802721 : (K28Cubic.c1 : ZMod 802721) ≠ 0 := by decide
theorem hpExp802721 : ¬ 802721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802733 : Nat.Prime 802733 := by norm_num
theorem hc1802733 : (K28Cubic.c1 : ZMod 802733) ≠ 0 := by decide
theorem hpExp802733 : ¬ 802733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802751 : Nat.Prime 802751 := by norm_num
theorem hc1802751 : (K28Cubic.c1 : ZMod 802751) ≠ 0 := by decide
theorem hpExp802751 : ¬ 802751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802793 : Nat.Prime 802793 := by norm_num
theorem hc1802793 : (K28Cubic.c1 : ZMod 802793) ≠ 0 := by decide
theorem hpExp802793 : ¬ 802793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802799 : Nat.Prime 802799 := by norm_num
theorem hc1802799 : (K28Cubic.c1 : ZMod 802799) ≠ 0 := by decide
theorem hpExp802799 : ¬ 802799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802811 : Nat.Prime 802811 := by norm_num
theorem hc1802811 : (K28Cubic.c1 : ZMod 802811) ≠ 0 := by decide
theorem hpExp802811 : ¬ 802811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802829 : Nat.Prime 802829 := by norm_num
theorem hc1802829 : (K28Cubic.c1 : ZMod 802829) ≠ 0 := by decide
theorem hpExp802829 : ¬ 802829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802831 : Nat.Prime 802831 := by norm_num
theorem hc1802831 : (K28Cubic.c1 : ZMod 802831) ≠ 0 := by decide
theorem hpExp802831 : ¬ 802831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802873 : Nat.Prime 802873 := by norm_num
theorem hc1802873 : (K28Cubic.c1 : ZMod 802873) ≠ 0 := by decide
theorem hpExp802873 : ¬ 802873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802909 : Nat.Prime 802909 := by norm_num
theorem hc1802909 : (K28Cubic.c1 : ZMod 802909) ≠ 0 := by decide
theorem hpExp802909 : ¬ 802909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802913 : Nat.Prime 802913 := by norm_num
theorem hc1802913 : (K28Cubic.c1 : ZMod 802913) ≠ 0 := by decide
theorem hpExp802913 : ¬ 802913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802933 : Nat.Prime 802933 := by norm_num
theorem hc1802933 : (K28Cubic.c1 : ZMod 802933) ≠ 0 := by decide
theorem hpExp802933 : ¬ 802933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802951 : Nat.Prime 802951 := by norm_num
theorem hc1802951 : (K28Cubic.c1 : ZMod 802951) ≠ 0 := by decide
theorem hpExp802951 : ¬ 802951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp802979 : Nat.Prime 802979 := by norm_num
theorem hc1802979 : (K28Cubic.c1 : ZMod 802979) ≠ 0 := by decide
theorem hpExp802979 : ¬ 802979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 802979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803027 : Nat.Prime 803027 := by norm_num
theorem hc1803027 : (K28Cubic.c1 : ZMod 803027) ≠ 0 := by decide
theorem hpExp803027 : ¬ 803027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803041 : Nat.Prime 803041 := by norm_num
theorem hc1803041 : (K28Cubic.c1 : ZMod 803041) ≠ 0 := by decide
theorem hpExp803041 : ¬ 803041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803053 : Nat.Prime 803053 := by norm_num
theorem hc1803053 : (K28Cubic.c1 : ZMod 803053) ≠ 0 := by decide
theorem hpExp803053 : ¬ 803053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803059 : Nat.Prime 803059 := by norm_num
theorem hc1803059 : (K28Cubic.c1 : ZMod 803059) ≠ 0 := by decide
theorem hpExp803059 : ¬ 803059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803119 : Nat.Prime 803119 := by norm_num
theorem hc1803119 : (K28Cubic.c1 : ZMod 803119) ≠ 0 := by decide
theorem hpExp803119 : ¬ 803119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803171 : Nat.Prime 803171 := by norm_num
theorem hc1803171 : (K28Cubic.c1 : ZMod 803171) ≠ 0 := by decide
theorem hpExp803171 : ¬ 803171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803189 : Nat.Prime 803189 := by norm_num
theorem hc1803189 : (K28Cubic.c1 : ZMod 803189) ≠ 0 := by decide
theorem hpExp803189 : ¬ 803189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803207 : Nat.Prime 803207 := by norm_num
theorem hc1803207 : (K28Cubic.c1 : ZMod 803207) ≠ 0 := by decide
theorem hpExp803207 : ¬ 803207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803227 : Nat.Prime 803227 := by norm_num
theorem hc1803227 : (K28Cubic.c1 : ZMod 803227) ≠ 0 := by decide
theorem hpExp803227 : ¬ 803227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803251 : Nat.Prime 803251 := by norm_num
theorem hc1803251 : (K28Cubic.c1 : ZMod 803251) ≠ 0 := by decide
theorem hpExp803251 : ¬ 803251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803269 : Nat.Prime 803269 := by norm_num
theorem hc1803269 : (K28Cubic.c1 : ZMod 803269) ≠ 0 := by decide
theorem hpExp803269 : ¬ 803269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803311 : Nat.Prime 803311 := by norm_num
theorem hc1803311 : (K28Cubic.c1 : ZMod 803311) ≠ 0 := by decide
theorem hpExp803311 : ¬ 803311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803323 : Nat.Prime 803323 := by norm_num
theorem hc1803323 : (K28Cubic.c1 : ZMod 803323) ≠ 0 := by decide
theorem hpExp803323 : ¬ 803323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803333 : Nat.Prime 803333 := by norm_num
theorem hc1803333 : (K28Cubic.c1 : ZMod 803333) ≠ 0 := by decide
theorem hpExp803333 : ¬ 803333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803347 : Nat.Prime 803347 := by norm_num
theorem hc1803347 : (K28Cubic.c1 : ZMod 803347) ≠ 0 := by decide
theorem hpExp803347 : ¬ 803347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803389 : Nat.Prime 803389 := by norm_num
theorem hc1803389 : (K28Cubic.c1 : ZMod 803389) ≠ 0 := by decide
theorem hpExp803389 : ¬ 803389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803393 : Nat.Prime 803393 := by norm_num
theorem hc1803393 : (K28Cubic.c1 : ZMod 803393) ≠ 0 := by decide
theorem hpExp803393 : ¬ 803393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803417 : Nat.Prime 803417 := by norm_num
theorem hc1803417 : (K28Cubic.c1 : ZMod 803417) ≠ 0 := by decide
theorem hpExp803417 : ¬ 803417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803441 : Nat.Prime 803441 := by norm_num
theorem hc1803441 : (K28Cubic.c1 : ZMod 803441) ≠ 0 := by decide
theorem hpExp803441 : ¬ 803441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803447 : Nat.Prime 803447 := by norm_num
theorem hc1803447 : (K28Cubic.c1 : ZMod 803447) ≠ 0 := by decide
theorem hpExp803447 : ¬ 803447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803449 : Nat.Prime 803449 := by norm_num
theorem hc1803449 : (K28Cubic.c1 : ZMod 803449) ≠ 0 := by decide
theorem hpExp803449 : ¬ 803449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803479 : Nat.Prime 803479 := by norm_num
theorem hc1803479 : (K28Cubic.c1 : ZMod 803479) ≠ 0 := by decide
theorem hpExp803479 : ¬ 803479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803497 : Nat.Prime 803497 := by norm_num
theorem hc1803497 : (K28Cubic.c1 : ZMod 803497) ≠ 0 := by decide
theorem hpExp803497 : ¬ 803497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803501 : Nat.Prime 803501 := by norm_num
theorem hc1803501 : (K28Cubic.c1 : ZMod 803501) ≠ 0 := by decide
theorem hpExp803501 : ¬ 803501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803513 : Nat.Prime 803513 := by norm_num
theorem hc1803513 : (K28Cubic.c1 : ZMod 803513) ≠ 0 := by decide
theorem hpExp803513 : ¬ 803513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803519 : Nat.Prime 803519 := by norm_num
theorem hc1803519 : (K28Cubic.c1 : ZMod 803519) ≠ 0 := by decide
theorem hpExp803519 : ¬ 803519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803549 : Nat.Prime 803549 := by norm_num
theorem hc1803549 : (K28Cubic.c1 : ZMod 803549) ≠ 0 := by decide
theorem hpExp803549 : ¬ 803549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803587 : Nat.Prime 803587 := by norm_num
theorem hc1803587 : (K28Cubic.c1 : ZMod 803587) ≠ 0 := by decide
theorem hpExp803587 : ¬ 803587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803591 : Nat.Prime 803591 := by norm_num
theorem hc1803591 : (K28Cubic.c1 : ZMod 803591) ≠ 0 := by decide
theorem hpExp803591 : ¬ 803591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803611 : Nat.Prime 803611 := by norm_num
theorem hc1803611 : (K28Cubic.c1 : ZMod 803611) ≠ 0 := by decide
theorem hpExp803611 : ¬ 803611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803623 : Nat.Prime 803623 := by norm_num
theorem hc1803623 : (K28Cubic.c1 : ZMod 803623) ≠ 0 := by decide
theorem hpExp803623 : ¬ 803623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803629 : Nat.Prime 803629 := by norm_num
theorem hc1803629 : (K28Cubic.c1 : ZMod 803629) ≠ 0 := by decide
theorem hpExp803629 : ¬ 803629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803651 : Nat.Prime 803651 := by norm_num
theorem hc1803651 : (K28Cubic.c1 : ZMod 803651) ≠ 0 := by decide
theorem hpExp803651 : ¬ 803651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803659 : Nat.Prime 803659 := by norm_num
theorem hc1803659 : (K28Cubic.c1 : ZMod 803659) ≠ 0 := by decide
theorem hpExp803659 : ¬ 803659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803669 : Nat.Prime 803669 := by norm_num
theorem hc1803669 : (K28Cubic.c1 : ZMod 803669) ≠ 0 := by decide
theorem hpExp803669 : ¬ 803669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp803687 : Nat.Prime 803687 := by norm_num
theorem hc1803687 : (K28Cubic.c1 : ZMod 803687) ≠ 0 := by decide
theorem hpExp803687 : ¬ 803687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 803687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block63744

/-- Raw-root certificates 63744 through 63999; original columns are stored explicitly. -/
def cert63744 : Fin 256 → RootCert := ![
  { original := ⟨63761, by norm_num⟩, p := 799741, hp := Block63744.hp799741, r := 60861, t := 116124, hrt := by decide, hc1 := Block63744.hc1799741, hpExp := Block63744.hpExp799741, ht := by decide },
  { original := ⟨63762, by norm_num⟩, p := 799789, hp := Block63744.hp799789, r := 339584, t := 594496, hrt := by decide, hc1 := Block63744.hc1799789, hpExp := Block63744.hpExp799789, ht := by decide },
  { original := ⟨63763, by norm_num⟩, p := 799801, hp := Block63744.hp799801, r := 753396, t := 243996, hrt := by decide, hc1 := Block63744.hc1799801, hpExp := Block63744.hpExp799801, ht := by decide },
  { original := ⟨63764, by norm_num⟩, p := 799807, hp := Block63744.hp799807, r := 313637, t := 62458, hrt := by decide, hc1 := Block63744.hc1799807, hpExp := Block63744.hpExp799807, ht := by decide },
  { original := ⟨63765, by norm_num⟩, p := 799837, hp := Block63744.hp799837, r := 728173, t := 454484, hrt := by decide, hc1 := Block63744.hc1799837, hpExp := Block63744.hpExp799837, ht := by decide },
  { original := ⟨63766, by norm_num⟩, p := 799853, hp := Block63744.hp799853, r := 537676, t := 766654, hrt := by decide, hc1 := Block63744.hc1799853, hpExp := Block63744.hpExp799853, ht := by decide },
  { original := ⟨63767, by norm_num⟩, p := 799859, hp := Block63744.hp799859, r := 690534, t := 606783, hrt := by decide, hc1 := Block63744.hc1799859, hpExp := Block63744.hpExp799859, ht := by decide },
  { original := ⟨63768, by norm_num⟩, p := 799891, hp := Block63744.hp799891, r := 475597, t := 573529, hrt := by decide, hc1 := Block63744.hc1799891, hpExp := Block63744.hpExp799891, ht := by decide },
  { original := ⟨63769, by norm_num⟩, p := 799921, hp := Block63744.hp799921, r := 529660, t := 734633, hrt := by decide, hc1 := Block63744.hc1799921, hpExp := Block63744.hpExp799921, ht := by decide },
  { original := ⟨63770, by norm_num⟩, p := 799961, hp := Block63744.hp799961, r := 262964, t := 485826, hrt := by decide, hc1 := Block63744.hc1799961, hpExp := Block63744.hpExp799961, ht := by decide },
  { original := ⟨63771, by norm_num⟩, p := 799979, hp := Block63744.hp799979, r := 423789, t := 96004, hrt := by decide, hc1 := Block63744.hc1799979, hpExp := Block63744.hpExp799979, ht := by decide },
  { original := ⟨63772, by norm_num⟩, p := 799993, hp := Block63744.hp799993, r := 537062, t := 686448, hrt := by decide, hc1 := Block63744.hc1799993, hpExp := Block63744.hpExp799993, ht := by decide },
  { original := ⟨63773, by norm_num⟩, p := 799999, hp := Block63744.hp799999, r := 568372, t := 650689, hrt := by decide, hc1 := Block63744.hc1799999, hpExp := Block63744.hpExp799999, ht := by decide },
  { original := ⟨63774, by norm_num⟩, p := 800053, hp := Block63744.hp800053, r := 250100, t := 485839, hrt := by decide, hc1 := Block63744.hc1800053, hpExp := Block63744.hpExp800053, ht := by decide },
  { original := ⟨63775, by norm_num⟩, p := 800057, hp := Block63744.hp800057, r := 230745, t := 272363, hrt := by decide, hc1 := Block63744.hc1800057, hpExp := Block63744.hpExp800057, ht := by decide },
  { original := ⟨63776, by norm_num⟩, p := 800077, hp := Block63744.hp800077, r := 170499, t := 384763, hrt := by decide, hc1 := Block63744.hc1800077, hpExp := Block63744.hpExp800077, ht := by decide },
  { original := ⟨63777, by norm_num⟩, p := 800113, hp := Block63744.hp800113, r := 681897, t := 102934, hrt := by decide, hc1 := Block63744.hc1800113, hpExp := Block63744.hpExp800113, ht := by decide },
  { original := ⟨63778, by norm_num⟩, p := 800119, hp := Block63744.hp800119, r := 157535, t := 193299, hrt := by decide, hc1 := Block63744.hc1800119, hpExp := Block63744.hpExp800119, ht := by decide },
  { original := ⟨63779, by norm_num⟩, p := 800119, hp := Block63744.hp800119, r := 486895, t := 621257, hrt := by decide, hc1 := Block63744.hc1800119, hpExp := Block63744.hpExp800119, ht := by decide },
  { original := ⟨63780, by norm_num⟩, p := 800119, hp := Block63744.hp800119, r := 493827, t := 785682, hrt := by decide, hc1 := Block63744.hc1800119, hpExp := Block63744.hpExp800119, ht := by decide },
  { original := ⟨63781, by norm_num⟩, p := 800143, hp := Block63744.hp800143, r := 577800, t := 67224, hrt := by decide, hc1 := Block63744.hc1800143, hpExp := Block63744.hpExp800143, ht := by decide },
  { original := ⟨63782, by norm_num⟩, p := 800159, hp := Block63744.hp800159, r := 571906, t := 160473, hrt := by decide, hc1 := Block63744.hc1800159, hpExp := Block63744.hpExp800159, ht := by decide },
  { original := ⟨63783, by norm_num⟩, p := 800161, hp := Block63744.hp800161, r := 122754, t := 481452, hrt := by decide, hc1 := Block63744.hc1800161, hpExp := Block63744.hpExp800161, ht := by decide },
  { original := ⟨63784, by norm_num⟩, p := 800171, hp := Block63744.hp800171, r := 127412, t := 292757, hrt := by decide, hc1 := Block63744.hc1800171, hpExp := Block63744.hpExp800171, ht := by decide },
  { original := ⟨63785, by norm_num⟩, p := 800209, hp := Block63744.hp800209, r := 521398, t := 266357, hrt := by decide, hc1 := Block63744.hc1800209, hpExp := Block63744.hpExp800209, ht := by decide },
  { original := ⟨63786, by norm_num⟩, p := 800213, hp := Block63744.hp800213, r := 651180, t := 318662, hrt := by decide, hc1 := Block63744.hc1800213, hpExp := Block63744.hpExp800213, ht := by decide },
  { original := ⟨63787, by norm_num⟩, p := 800231, hp := Block63744.hp800231, r := 738323, t := 777645, hrt := by decide, hc1 := Block63744.hc1800231, hpExp := Block63744.hpExp800231, ht := by decide },
  { original := ⟨63788, by norm_num⟩, p := 800237, hp := Block63744.hp800237, r := 219679, t := 281411, hrt := by decide, hc1 := Block63744.hc1800237, hpExp := Block63744.hpExp800237, ht := by decide },
  { original := ⟨63789, by norm_num⟩, p := 800237, hp := Block63744.hp800237, r := 392330, t := 509196, hrt := by decide, hc1 := Block63744.hc1800237, hpExp := Block63744.hpExp800237, ht := by decide },
  { original := ⟨63790, by norm_num⟩, p := 800237, hp := Block63744.hp800237, r := 445595, t := 9630, hrt := by decide, hc1 := Block63744.hc1800237, hpExp := Block63744.hpExp800237, ht := by decide },
  { original := ⟨63791, by norm_num⟩, p := 800243, hp := Block63744.hp800243, r := 530137, t := 74726, hrt := by decide, hc1 := Block63744.hc1800243, hpExp := Block63744.hpExp800243, ht := by decide },
  { original := ⟨63792, by norm_num⟩, p := 800281, hp := Block63744.hp800281, r := 720482, t := 622797, hrt := by decide, hc1 := Block63744.hc1800281, hpExp := Block63744.hpExp800281, ht := by decide },
  { original := ⟨63793, by norm_num⟩, p := 800291, hp := Block63744.hp800291, r := 201880, t := 177510, hrt := by decide, hc1 := Block63744.hc1800291, hpExp := Block63744.hpExp800291, ht := by decide },
  { original := ⟨63794, by norm_num⟩, p := 800291, hp := Block63744.hp800291, r := 316928, t := 217112, hrt := by decide, hc1 := Block63744.hc1800291, hpExp := Block63744.hpExp800291, ht := by decide },
  { original := ⟨63795, by norm_num⟩, p := 800291, hp := Block63744.hp800291, r := 473917, t := 405669, hrt := by decide, hc1 := Block63744.hc1800291, hpExp := Block63744.hpExp800291, ht := by decide },
  { original := ⟨63796, by norm_num⟩, p := 800311, hp := Block63744.hp800311, r := 464476, t := 79598, hrt := by decide, hc1 := Block63744.hc1800311, hpExp := Block63744.hpExp800311, ht := by decide },
  { original := ⟨63797, by norm_num⟩, p := 800311, hp := Block63744.hp800311, r := 536776, t := 232735, hrt := by decide, hc1 := Block63744.hc1800311, hpExp := Block63744.hpExp800311, ht := by decide },
  { original := ⟨63798, by norm_num⟩, p := 800311, hp := Block63744.hp800311, r := 791317, t := 487978, hrt := by decide, hc1 := Block63744.hc1800311, hpExp := Block63744.hpExp800311, ht := by decide },
  { original := ⟨63799, by norm_num⟩, p := 800329, hp := Block63744.hp800329, r := 462164, t := 450020, hrt := by decide, hc1 := Block63744.hc1800329, hpExp := Block63744.hpExp800329, ht := by decide },
  { original := ⟨63800, by norm_num⟩, p := 800351, hp := Block63744.hp800351, r := 199432, t := 719705, hrt := by decide, hc1 := Block63744.hc1800351, hpExp := Block63744.hpExp800351, ht := by decide },
  { original := ⟨63801, by norm_num⟩, p := 800351, hp := Block63744.hp800351, r := 628944, t := 416362, hrt := by decide, hc1 := Block63744.hc1800351, hpExp := Block63744.hpExp800351, ht := by decide },
  { original := ⟨63802, by norm_num⟩, p := 800351, hp := Block63744.hp800351, r := 781955, t := 464635, hrt := by decide, hc1 := Block63744.hc1800351, hpExp := Block63744.hpExp800351, ht := by decide },
  { original := ⟨63803, by norm_num⟩, p := 800357, hp := Block63744.hp800357, r := 487381, t := 217972, hrt := by decide, hc1 := Block63744.hc1800357, hpExp := Block63744.hpExp800357, ht := by decide },
  { original := ⟨63804, by norm_num⟩, p := 800417, hp := Block63744.hp800417, r := 767092, t := 35591, hrt := by decide, hc1 := Block63744.hc1800417, hpExp := Block63744.hpExp800417, ht := by decide },
  { original := ⟨63805, by norm_num⟩, p := 800419, hp := Block63744.hp800419, r := 110676, t := 36659, hrt := by decide, hc1 := Block63744.hc1800419, hpExp := Block63744.hpExp800419, ht := by decide },
  { original := ⟨63806, by norm_num⟩, p := 800419, hp := Block63744.hp800419, r := 438763, t := 302725, hrt := by decide, hc1 := Block63744.hc1800419, hpExp := Block63744.hpExp800419, ht := by decide },
  { original := ⟨63807, by norm_num⟩, p := 800419, hp := Block63744.hp800419, r := 577876, t := 461035, hrt := by decide, hc1 := Block63744.hc1800419, hpExp := Block63744.hpExp800419, ht := by decide },
  { original := ⟨63808, by norm_num⟩, p := 800441, hp := Block63744.hp800441, r := 112284, t := 223273, hrt := by decide, hc1 := Block63744.hc1800441, hpExp := Block63744.hpExp800441, ht := by decide },
  { original := ⟨63809, by norm_num⟩, p := 800441, hp := Block63744.hp800441, r := 120384, t := 606002, hrt := by decide, hc1 := Block63744.hc1800441, hpExp := Block63744.hpExp800441, ht := by decide },
  { original := ⟨63810, by norm_num⟩, p := 800441, hp := Block63744.hp800441, r := 369267, t := 771607, hrt := by decide, hc1 := Block63744.hc1800441, hpExp := Block63744.hpExp800441, ht := by decide },
  { original := ⟨63811, by norm_num⟩, p := 800447, hp := Block63744.hp800447, r := 148520, t := 637691, hrt := by decide, hc1 := Block63744.hc1800447, hpExp := Block63744.hpExp800447, ht := by decide },
  { original := ⟨63812, by norm_num⟩, p := 800477, hp := Block63744.hp800477, r := 145931, t := 566788, hrt := by decide, hc1 := Block63744.hc1800477, hpExp := Block63744.hpExp800477, ht := by decide },
  { original := ⟨63813, by norm_num⟩, p := 800483, hp := Block63744.hp800483, r := 8645, t := 441767, hrt := by decide, hc1 := Block63744.hc1800483, hpExp := Block63744.hpExp800483, ht := by decide },
  { original := ⟨63814, by norm_num⟩, p := 800483, hp := Block63744.hp800483, r := 339848, t := 33002, hrt := by decide, hc1 := Block63744.hc1800483, hpExp := Block63744.hpExp800483, ht := by decide },
  { original := ⟨63815, by norm_num⟩, p := 800483, hp := Block63744.hp800483, r := 434632, t := 325714, hrt := by decide, hc1 := Block63744.hc1800483, hpExp := Block63744.hpExp800483, ht := by decide },
  { original := ⟨63816, by norm_num⟩, p := 800497, hp := Block63744.hp800497, r := 717690, t := 659237, hrt := by decide, hc1 := Block63744.hc1800497, hpExp := Block63744.hpExp800497, ht := by decide },
  { original := ⟨63817, by norm_num⟩, p := 800509, hp := Block63744.hp800509, r := 270568, t := 269056, hrt := by decide, hc1 := Block63744.hc1800509, hpExp := Block63744.hpExp800509, ht := by decide },
  { original := ⟨63818, by norm_num⟩, p := 800519, hp := Block63744.hp800519, r := 625632, t := 720350, hrt := by decide, hc1 := Block63744.hc1800519, hpExp := Block63744.hpExp800519, ht := by decide },
  { original := ⟨63819, by norm_num⟩, p := 800537, hp := Block63744.hp800537, r := 756589, t := 63370, hrt := by decide, hc1 := Block63744.hc1800537, hpExp := Block63744.hpExp800537, ht := by decide },
  { original := ⟨63820, by norm_num⟩, p := 800539, hp := Block63744.hp800539, r := 582159, t := 485785, hrt := by decide, hc1 := Block63744.hc1800539, hpExp := Block63744.hpExp800539, ht := by decide },
  { original := ⟨63821, by norm_num⟩, p := 800557, hp := Block63744.hp800557, r := 45890, t := 576094, hrt := by decide, hc1 := Block63744.hc1800557, hpExp := Block63744.hpExp800557, ht := by decide },
  { original := ⟨63822, by norm_num⟩, p := 800573, hp := Block63744.hp800573, r := 404066, t := 681752, hrt := by decide, hc1 := Block63744.hc1800573, hpExp := Block63744.hpExp800573, ht := by decide },
  { original := ⟨63823, by norm_num⟩, p := 800587, hp := Block63744.hp800587, r := 321190, t := 204317, hrt := by decide, hc1 := Block63744.hc1800587, hpExp := Block63744.hpExp800587, ht := by decide },
  { original := ⟨63824, by norm_num⟩, p := 800599, hp := Block63744.hp800599, r := 512321, t := 281375, hrt := by decide, hc1 := Block63744.hc1800599, hpExp := Block63744.hpExp800599, ht := by decide },
  { original := ⟨63825, by norm_num⟩, p := 800599, hp := Block63744.hp800599, r := 651004, t := 12308, hrt := by decide, hc1 := Block63744.hc1800599, hpExp := Block63744.hpExp800599, ht := by decide },
  { original := ⟨63826, by norm_num⟩, p := 800599, hp := Block63744.hp800599, r := 651489, t := 506916, hrt := by decide, hc1 := Block63744.hc1800599, hpExp := Block63744.hpExp800599, ht := by decide },
  { original := ⟨63827, by norm_num⟩, p := 800621, hp := Block63744.hp800621, r := 390540, t := 503721, hrt := by decide, hc1 := Block63744.hc1800621, hpExp := Block63744.hpExp800621, ht := by decide },
  { original := ⟨63828, by norm_num⟩, p := 800623, hp := Block63744.hp800623, r := 231274, t := 386687, hrt := by decide, hc1 := Block63744.hc1800623, hpExp := Block63744.hpExp800623, ht := by decide },
  { original := ⟨63829, by norm_num⟩, p := 800659, hp := Block63744.hp800659, r := 62635, t := 336655, hrt := by decide, hc1 := Block63744.hc1800659, hpExp := Block63744.hpExp800659, ht := by decide },
  { original := ⟨63830, by norm_num⟩, p := 800663, hp := Block63744.hp800663, r := 175976, t := 725107, hrt := by decide, hc1 := Block63744.hc1800663, hpExp := Block63744.hpExp800663, ht := by decide },
  { original := ⟨63831, by norm_num⟩, p := 800677, hp := Block63744.hp800677, r := 411847, t := 477853, hrt := by decide, hc1 := Block63744.hc1800677, hpExp := Block63744.hpExp800677, ht := by decide },
  { original := ⟨63832, by norm_num⟩, p := 800687, hp := Block63744.hp800687, r := 253183, t := 368986, hrt := by decide, hc1 := Block63744.hc1800687, hpExp := Block63744.hpExp800687, ht := by decide },
  { original := ⟨63833, by norm_num⟩, p := 800687, hp := Block63744.hp800687, r := 354766, t := 417697, hrt := by decide, hc1 := Block63744.hc1800687, hpExp := Block63744.hpExp800687, ht := by decide },
  { original := ⟨63834, by norm_num⟩, p := 800687, hp := Block63744.hp800687, r := 791618, t := 14004, hrt := by decide, hc1 := Block63744.hc1800687, hpExp := Block63744.hpExp800687, ht := by decide },
  { original := ⟨63835, by norm_num⟩, p := 800693, hp := Block63744.hp800693, r := 259384, t := 781651, hrt := by decide, hc1 := Block63744.hc1800693, hpExp := Block63744.hpExp800693, ht := by decide },
  { original := ⟨63836, by norm_num⟩, p := 800707, hp := Block63744.hp800707, r := 479832, t := 120060, hrt := by decide, hc1 := Block63744.hc1800707, hpExp := Block63744.hpExp800707, ht := by decide },
  { original := ⟨63837, by norm_num⟩, p := 800711, hp := Block63744.hp800711, r := 165211, t := 621802, hrt := by decide, hc1 := Block63744.hc1800711, hpExp := Block63744.hpExp800711, ht := by decide },
  { original := ⟨63838, by norm_num⟩, p := 800729, hp := Block63744.hp800729, r := 766707, t := 462382, hrt := by decide, hc1 := Block63744.hc1800729, hpExp := Block63744.hpExp800729, ht := by decide },
  { original := ⟨63839, by norm_num⟩, p := 800731, hp := Block63744.hp800731, r := 34011, t := 222428, hrt := by decide, hc1 := Block63744.hc1800731, hpExp := Block63744.hpExp800731, ht := by decide },
  { original := ⟨63840, by norm_num⟩, p := 800759, hp := Block63744.hp800759, r := 158070, t := 104243, hrt := by decide, hc1 := Block63744.hc1800759, hpExp := Block63744.hpExp800759, ht := by decide },
  { original := ⟨63841, by norm_num⟩, p := 800759, hp := Block63744.hp800759, r := 244033, t := 310060, hrt := by decide, hc1 := Block63744.hc1800759, hpExp := Block63744.hpExp800759, ht := by decide },
  { original := ⟨63842, by norm_num⟩, p := 800759, hp := Block63744.hp800759, r := 324220, t := 386456, hrt := by decide, hc1 := Block63744.hc1800759, hpExp := Block63744.hpExp800759, ht := by decide },
  { original := ⟨63843, by norm_num⟩, p := 800783, hp := Block63744.hp800783, r := 200455, t := 416243, hrt := by decide, hc1 := Block63744.hc1800783, hpExp := Block63744.hpExp800783, ht := by decide },
  { original := ⟨63844, by norm_num⟩, p := 800801, hp := Block63744.hp800801, r := 774198, t := 399643, hrt := by decide, hc1 := Block63744.hc1800801, hpExp := Block63744.hpExp800801, ht := by decide },
  { original := ⟨63845, by norm_num⟩, p := 800861, hp := Block63744.hp800861, r := 310774, t := 35419, hrt := by decide, hc1 := Block63744.hc1800861, hpExp := Block63744.hpExp800861, ht := by decide },
  { original := ⟨63846, by norm_num⟩, p := 800903, hp := Block63744.hp800903, r := 72071, t := 74677, hrt := by decide, hc1 := Block63744.hc1800903, hpExp := Block63744.hpExp800903, ht := by decide },
  { original := ⟨63847, by norm_num⟩, p := 800903, hp := Block63744.hp800903, r := 388901, t := 594943, hrt := by decide, hc1 := Block63744.hc1800903, hpExp := Block63744.hpExp800903, ht := by decide },
  { original := ⟨63848, by norm_num⟩, p := 800903, hp := Block63744.hp800903, r := 598172, t := 131283, hrt := by decide, hc1 := Block63744.hc1800903, hpExp := Block63744.hpExp800903, ht := by decide },
  { original := ⟨63849, by norm_num⟩, p := 800909, hp := Block63744.hp800909, r := 774559, t := 436236, hrt := by decide, hc1 := Block63744.hc1800909, hpExp := Block63744.hpExp800909, ht := by decide },
  { original := ⟨63850, by norm_num⟩, p := 800953, hp := Block63744.hp800953, r := 713906, t := 7138, hrt := by decide, hc1 := Block63744.hc1800953, hpExp := Block63744.hpExp800953, ht := by decide },
  { original := ⟨63851, by norm_num⟩, p := 800959, hp := Block63744.hp800959, r := 212710, t := 269122, hrt := by decide, hc1 := Block63744.hc1800959, hpExp := Block63744.hpExp800959, ht := by decide },
  { original := ⟨63852, by norm_num⟩, p := 800959, hp := Block63744.hp800959, r := 614619, t := 591434, hrt := by decide, hc1 := Block63744.hc1800959, hpExp := Block63744.hpExp800959, ht := by decide },
  { original := ⟨63853, by norm_num⟩, p := 800959, hp := Block63744.hp800959, r := 645015, t := 741362, hrt := by decide, hc1 := Block63744.hc1800959, hpExp := Block63744.hpExp800959, ht := by decide },
  { original := ⟨63854, by norm_num⟩, p := 800971, hp := Block63744.hp800971, r := 92409, t := 566073, hrt := by decide, hc1 := Block63744.hc1800971, hpExp := Block63744.hpExp800971, ht := by decide },
  { original := ⟨63855, by norm_num⟩, p := 800971, hp := Block63744.hp800971, r := 181743, t := 428688, hrt := by decide, hc1 := Block63744.hc1800971, hpExp := Block63744.hpExp800971, ht := by decide },
  { original := ⟨63856, by norm_num⟩, p := 800971, hp := Block63744.hp800971, r := 349967, t := 607181, hrt := by decide, hc1 := Block63744.hc1800971, hpExp := Block63744.hpExp800971, ht := by decide },
  { original := ⟨63857, by norm_num⟩, p := 800977, hp := Block63744.hp800977, r := 482900, t := 361327, hrt := by decide, hc1 := Block63744.hc1800977, hpExp := Block63744.hpExp800977, ht := by decide },
  { original := ⟨63858, by norm_num⟩, p := 800993, hp := Block63744.hp800993, r := 483776, t := 556550, hrt := by decide, hc1 := Block63744.hc1800993, hpExp := Block63744.hpExp800993, ht := by decide },
  { original := ⟨63859, by norm_num⟩, p := 800999, hp := Block63744.hp800999, r := 738717, t := 386571, hrt := by decide, hc1 := Block63744.hc1800999, hpExp := Block63744.hpExp800999, ht := by decide },
  { original := ⟨63860, by norm_num⟩, p := 801001, hp := Block63744.hp801001, r := 177091, t := 216293, hrt := by decide, hc1 := Block63744.hc1801001, hpExp := Block63744.hpExp801001, ht := by decide },
  { original := ⟨63861, by norm_num⟩, p := 801001, hp := Block63744.hp801001, r := 341834, t := 724394, hrt := by decide, hc1 := Block63744.hc1801001, hpExp := Block63744.hpExp801001, ht := by decide },
  { original := ⟨63862, by norm_num⟩, p := 801001, hp := Block63744.hp801001, r := 703574, t := 661315, hrt := by decide, hc1 := Block63744.hc1801001, hpExp := Block63744.hpExp801001, ht := by decide },
  { original := ⟨63863, by norm_num⟩, p := 801011, hp := Block63744.hp801011, r := 371933, t := 597905, hrt := by decide, hc1 := Block63744.hc1801011, hpExp := Block63744.hpExp801011, ht := by decide },
  { original := ⟨63864, by norm_num⟩, p := 801061, hp := Block63744.hp801061, r := 162544, t := 665807, hrt := by decide, hc1 := Block63744.hc1801061, hpExp := Block63744.hpExp801061, ht := by decide },
  { original := ⟨63865, by norm_num⟩, p := 801077, hp := Block63744.hp801077, r := 544641, t := 194871, hrt := by decide, hc1 := Block63744.hc1801077, hpExp := Block63744.hpExp801077, ht := by decide },
  { original := ⟨63866, by norm_num⟩, p := 801077, hp := Block63744.hp801077, r := 674460, t := 367462, hrt := by decide, hc1 := Block63744.hc1801077, hpExp := Block63744.hpExp801077, ht := by decide },
  { original := ⟨63867, by norm_num⟩, p := 801077, hp := Block63744.hp801077, r := 782827, t := 238744, hrt := by decide, hc1 := Block63744.hc1801077, hpExp := Block63744.hpExp801077, ht := by decide },
  { original := ⟨63868, by norm_num⟩, p := 801103, hp := Block63744.hp801103, r := 384985, t := 723779, hrt := by decide, hc1 := Block63744.hc1801103, hpExp := Block63744.hpExp801103, ht := by decide },
  { original := ⟨63869, by norm_num⟩, p := 801107, hp := Block63744.hp801107, r := 158973, t := 800892, hrt := by decide, hc1 := Block63744.hc1801107, hpExp := Block63744.hpExp801107, ht := by decide },
  { original := ⟨63870, by norm_num⟩, p := 801127, hp := Block63744.hp801127, r := 192115, t := 138516, hrt := by decide, hc1 := Block63744.hc1801127, hpExp := Block63744.hpExp801127, ht := by decide },
  { original := ⟨63871, by norm_num⟩, p := 801179, hp := Block63744.hp801179, r := 703697, t := 765485, hrt := by decide, hc1 := Block63744.hc1801179, hpExp := Block63744.hpExp801179, ht := by decide },
  { original := ⟨63872, by norm_num⟩, p := 801197, hp := Block63744.hp801197, r := 426699, t := 11292, hrt := by decide, hc1 := Block63744.hc1801197, hpExp := Block63744.hpExp801197, ht := by decide },
  { original := ⟨63873, by norm_num⟩, p := 801277, hp := Block63744.hp801277, r := 188502, t := 678503, hrt := by decide, hc1 := Block63744.hc1801277, hpExp := Block63744.hpExp801277, ht := by decide },
  { original := ⟨63874, by norm_num⟩, p := 801289, hp := Block63744.hp801289, r := 66264, t := 744613, hrt := by decide, hc1 := Block63744.hc1801289, hpExp := Block63744.hpExp801289, ht := by decide },
  { original := ⟨63875, by norm_num⟩, p := 801289, hp := Block63744.hp801289, r := 158296, t := 766311, hrt := by decide, hc1 := Block63744.hc1801289, hpExp := Block63744.hpExp801289, ht := by decide },
  { original := ⟨63876, by norm_num⟩, p := 801289, hp := Block63744.hp801289, r := 173153, t := 91654, hrt := by decide, hc1 := Block63744.hc1801289, hpExp := Block63744.hpExp801289, ht := by decide },
  { original := ⟨63877, by norm_num⟩, p := 801293, hp := Block63744.hp801293, r := 260491, t := 362399, hrt := by decide, hc1 := Block63744.hc1801293, hpExp := Block63744.hpExp801293, ht := by decide },
  { original := ⟨63878, by norm_num⟩, p := 801301, hp := Block63744.hp801301, r := 140748, t := 397341, hrt := by decide, hc1 := Block63744.hc1801301, hpExp := Block63744.hpExp801301, ht := by decide },
  { original := ⟨63879, by norm_num⟩, p := 801301, hp := Block63744.hp801301, r := 645674, t := 311466, hrt := by decide, hc1 := Block63744.hc1801301, hpExp := Block63744.hpExp801301, ht := by decide },
  { original := ⟨63880, by norm_num⟩, p := 801301, hp := Block63744.hp801301, r := 735573, t := 92494, hrt := by decide, hc1 := Block63744.hc1801301, hpExp := Block63744.hpExp801301, ht := by decide },
  { original := ⟨63881, by norm_num⟩, p := 801331, hp := Block63744.hp801331, r := 139260, t := 159144, hrt := by decide, hc1 := Block63744.hc1801331, hpExp := Block63744.hpExp801331, ht := by decide },
  { original := ⟨63882, by norm_num⟩, p := 801337, hp := Block63744.hp801337, r := 35501, t := 40395, hrt := by decide, hc1 := Block63744.hc1801337, hpExp := Block63744.hpExp801337, ht := by decide },
  { original := ⟨63883, by norm_num⟩, p := 801341, hp := Block63744.hp801341, r := 648793, t := 416966, hrt := by decide, hc1 := Block63744.hc1801341, hpExp := Block63744.hpExp801341, ht := by decide },
  { original := ⟨63884, by norm_num⟩, p := 801349, hp := Block63744.hp801349, r := 198014, t := 676820, hrt := by decide, hc1 := Block63744.hc1801349, hpExp := Block63744.hpExp801349, ht := by decide },
  { original := ⟨63885, by norm_num⟩, p := 801349, hp := Block63744.hp801349, r := 299327, t := 317630, hrt := by decide, hc1 := Block63744.hc1801349, hpExp := Block63744.hpExp801349, ht := by decide },
  { original := ⟨63886, by norm_num⟩, p := 801349, hp := Block63744.hp801349, r := 417020, t := 608248, hrt := by decide, hc1 := Block63744.hc1801349, hpExp := Block63744.hpExp801349, ht := by decide },
  { original := ⟨63887, by norm_num⟩, p := 801371, hp := Block63744.hp801371, r := 662220, t := 117803, hrt := by decide, hc1 := Block63744.hc1801371, hpExp := Block63744.hpExp801371, ht := by decide },
  { original := ⟨63888, by norm_num⟩, p := 801403, hp := Block63744.hp801403, r := 664664, t := 427077, hrt := by decide, hc1 := Block63744.hc1801403, hpExp := Block63744.hpExp801403, ht := by decide },
  { original := ⟨63889, by norm_num⟩, p := 801407, hp := Block63744.hp801407, r := 22519, t := 206895, hrt := by decide, hc1 := Block63744.hc1801407, hpExp := Block63744.hpExp801407, ht := by decide },
  { original := ⟨63890, by norm_num⟩, p := 801419, hp := Block63744.hp801419, r := 267591, t := 430976, hrt := by decide, hc1 := Block63744.hc1801419, hpExp := Block63744.hpExp801419, ht := by decide },
  { original := ⟨63891, by norm_num⟩, p := 801461, hp := Block63744.hp801461, r := 391989, t := 417933, hrt := by decide, hc1 := Block63744.hc1801461, hpExp := Block63744.hpExp801461, ht := by decide },
  { original := ⟨63892, by norm_num⟩, p := 801487, hp := Block63744.hp801487, r := 225578, t := 730704, hrt := by decide, hc1 := Block63744.hc1801487, hpExp := Block63744.hpExp801487, ht := by decide },
  { original := ⟨63893, by norm_num⟩, p := 801503, hp := Block63744.hp801503, r := 611600, t := 211840, hrt := by decide, hc1 := Block63744.hc1801503, hpExp := Block63744.hpExp801503, ht := by decide },
  { original := ⟨63894, by norm_num⟩, p := 801551, hp := Block63744.hp801551, r := 708215, t := 384669, hrt := by decide, hc1 := Block63744.hc1801551, hpExp := Block63744.hpExp801551, ht := by decide },
  { original := ⟨63895, by norm_num⟩, p := 801557, hp := Block63744.hp801557, r := 114353, t := 209899, hrt := by decide, hc1 := Block63744.hc1801557, hpExp := Block63744.hpExp801557, ht := by decide },
  { original := ⟨63896, by norm_num⟩, p := 801569, hp := Block63744.hp801569, r := 332810, t := 505875, hrt := by decide, hc1 := Block63744.hc1801569, hpExp := Block63744.hpExp801569, ht := by decide },
  { original := ⟨63897, by norm_num⟩, p := 801677, hp := Block63744.hp801677, r := 135119, t := 369487, hrt := by decide, hc1 := Block63744.hc1801677, hpExp := Block63744.hpExp801677, ht := by decide },
  { original := ⟨63898, by norm_num⟩, p := 801707, hp := Block63744.hp801707, r := 257494, t := 164520, hrt := by decide, hc1 := Block63744.hc1801707, hpExp := Block63744.hpExp801707, ht := by decide },
  { original := ⟨63899, by norm_num⟩, p := 801709, hp := Block63744.hp801709, r := 680555, t := 276017, hrt := by decide, hc1 := Block63744.hc1801709, hpExp := Block63744.hpExp801709, ht := by decide },
  { original := ⟨63900, by norm_num⟩, p := 801733, hp := Block63744.hp801733, r := 300582, t := 95349, hrt := by decide, hc1 := Block63744.hc1801733, hpExp := Block63744.hpExp801733, ht := by decide },
  { original := ⟨63901, by norm_num⟩, p := 801809, hp := Block63744.hp801809, r := 645858, t := 419301, hrt := by decide, hc1 := Block63744.hc1801809, hpExp := Block63744.hpExp801809, ht := by decide },
  { original := ⟨63902, by norm_num⟩, p := 801833, hp := Block63744.hp801833, r := 153229, t := 253561, hrt := by decide, hc1 := Block63744.hc1801833, hpExp := Block63744.hpExp801833, ht := by decide },
  { original := ⟨63903, by norm_num⟩, p := 801841, hp := Block63744.hp801841, r := 537465, t := 272166, hrt := by decide, hc1 := Block63744.hc1801841, hpExp := Block63744.hpExp801841, ht := by decide },
  { original := ⟨63904, by norm_num⟩, p := 801949, hp := Block63744.hp801949, r := 422274, t := 594554, hrt := by decide, hc1 := Block63744.hc1801949, hpExp := Block63744.hpExp801949, ht := by decide },
  { original := ⟨63905, by norm_num⟩, p := 801959, hp := Block63744.hp801959, r := 245892, t := 339971, hrt := by decide, hc1 := Block63744.hc1801959, hpExp := Block63744.hpExp801959, ht := by decide },
  { original := ⟨63906, by norm_num⟩, p := 801973, hp := Block63744.hp801973, r := 787851, t := 766786, hrt := by decide, hc1 := Block63744.hc1801973, hpExp := Block63744.hpExp801973, ht := by decide },
  { original := ⟨63907, by norm_num⟩, p := 802019, hp := Block63744.hp802019, r := 483354, t := 330248, hrt := by decide, hc1 := Block63744.hc1802019, hpExp := Block63744.hpExp802019, ht := by decide },
  { original := ⟨63908, by norm_num⟩, p := 802027, hp := Block63744.hp802027, r := 329135, t := 776679, hrt := by decide, hc1 := Block63744.hc1802027, hpExp := Block63744.hpExp802027, ht := by decide },
  { original := ⟨63909, by norm_num⟩, p := 802031, hp := Block63744.hp802031, r := 15874, t := 270537, hrt := by decide, hc1 := Block63744.hc1802031, hpExp := Block63744.hpExp802031, ht := by decide },
  { original := ⟨63910, by norm_num⟩, p := 802031, hp := Block63744.hp802031, r := 379869, t := 347038, hrt := by decide, hc1 := Block63744.hc1802031, hpExp := Block63744.hpExp802031, ht := by decide },
  { original := ⟨63911, by norm_num⟩, p := 802031, hp := Block63744.hp802031, r := 499297, t := 184456, hrt := by decide, hc1 := Block63744.hc1802031, hpExp := Block63744.hpExp802031, ht := by decide },
  { original := ⟨63912, by norm_num⟩, p := 802037, hp := Block63744.hp802037, r := 250832, t := 235996, hrt := by decide, hc1 := Block63744.hc1802037, hpExp := Block63744.hpExp802037, ht := by decide },
  { original := ⟨63913, by norm_num⟩, p := 802037, hp := Block63744.hp802037, r := 353692, t := 446870, hrt := by decide, hc1 := Block63744.hc1802037, hpExp := Block63744.hpExp802037, ht := by decide },
  { original := ⟨63914, by norm_num⟩, p := 802037, hp := Block63744.hp802037, r := 569691, t := 119171, hrt := by decide, hc1 := Block63744.hc1802037, hpExp := Block63744.hpExp802037, ht := by decide },
  { original := ⟨63915, by norm_num⟩, p := 802073, hp := Block63744.hp802073, r := 109562, t := 634619, hrt := by decide, hc1 := Block63744.hc1802073, hpExp := Block63744.hpExp802073, ht := by decide },
  { original := ⟨63916, by norm_num⟩, p := 802103, hp := Block63744.hp802103, r := 618572, t := 682992, hrt := by decide, hc1 := Block63744.hc1802103, hpExp := Block63744.hpExp802103, ht := by decide },
  { original := ⟨63917, by norm_num⟩, p := 802121, hp := Block63744.hp802121, r := 792851, t := 716573, hrt := by decide, hc1 := Block63744.hc1802121, hpExp := Block63744.hpExp802121, ht := by decide },
  { original := ⟨63918, by norm_num⟩, p := 802127, hp := Block63744.hp802127, r := 615967, t := 206877, hrt := by decide, hc1 := Block63744.hc1802127, hpExp := Block63744.hpExp802127, ht := by decide },
  { original := ⟨63919, by norm_num⟩, p := 802129, hp := Block63744.hp802129, r := 506406, t := 372244, hrt := by decide, hc1 := Block63744.hc1802129, hpExp := Block63744.hpExp802129, ht := by decide },
  { original := ⟨63920, by norm_num⟩, p := 802133, hp := Block63744.hp802133, r := 54844, t := 434811, hrt := by decide, hc1 := Block63744.hc1802133, hpExp := Block63744.hpExp802133, ht := by decide },
  { original := ⟨63921, by norm_num⟩, p := 802147, hp := Block63744.hp802147, r := 16977, t := 441775, hrt := by decide, hc1 := Block63744.hc1802147, hpExp := Block63744.hpExp802147, ht := by decide },
  { original := ⟨63922, by norm_num⟩, p := 802163, hp := Block63744.hp802163, r := 229000, t := 216269, hrt := by decide, hc1 := Block63744.hc1802163, hpExp := Block63744.hpExp802163, ht := by decide },
  { original := ⟨63923, by norm_num⟩, p := 802163, hp := Block63744.hp802163, r := 322708, t := 778786, hrt := by decide, hc1 := Block63744.hc1802163, hpExp := Block63744.hpExp802163, ht := by decide },
  { original := ⟨63924, by norm_num⟩, p := 802163, hp := Block63744.hp802163, r := 600655, t := 609271, hrt := by decide, hc1 := Block63744.hc1802163, hpExp := Block63744.hpExp802163, ht := by decide },
  { original := ⟨63925, by norm_num⟩, p := 802181, hp := Block63744.hp802181, r := 492516, t := 55732, hrt := by decide, hc1 := Block63744.hc1802181, hpExp := Block63744.hpExp802181, ht := by decide },
  { original := ⟨63926, by norm_num⟩, p := 802181, hp := Block63744.hp802181, r := 532550, t := 575436, hrt := by decide, hc1 := Block63744.hc1802181, hpExp := Block63744.hpExp802181, ht := by decide },
  { original := ⟨63927, by norm_num⟩, p := 802181, hp := Block63744.hp802181, r := 728157, t := 171013, hrt := by decide, hc1 := Block63744.hc1802181, hpExp := Block63744.hpExp802181, ht := by decide },
  { original := ⟨63928, by norm_num⟩, p := 802183, hp := Block63744.hp802183, r := 415666, t := 71482, hrt := by decide, hc1 := Block63744.hc1802183, hpExp := Block63744.hpExp802183, ht := by decide },
  { original := ⟨63929, by norm_num⟩, p := 802189, hp := Block63744.hp802189, r := 278886, t := 296604, hrt := by decide, hc1 := Block63744.hc1802189, hpExp := Block63744.hpExp802189, ht := by decide },
  { original := ⟨63930, by norm_num⟩, p := 802231, hp := Block63744.hp802231, r := 575817, t := 312082, hrt := by decide, hc1 := Block63744.hc1802231, hpExp := Block63744.hpExp802231, ht := by decide },
  { original := ⟨63931, by norm_num⟩, p := 802297, hp := Block63744.hp802297, r := 771233, t := 118021, hrt := by decide, hc1 := Block63744.hc1802297, hpExp := Block63744.hpExp802297, ht := by decide },
  { original := ⟨63932, by norm_num⟩, p := 802339, hp := Block63744.hp802339, r := 461396, t := 217330, hrt := by decide, hc1 := Block63744.hc1802339, hpExp := Block63744.hpExp802339, ht := by decide },
  { original := ⟨63933, by norm_num⟩, p := 802441, hp := Block63744.hp802441, r := 506313, t := 509426, hrt := by decide, hc1 := Block63744.hc1802441, hpExp := Block63744.hpExp802441, ht := by decide },
  { original := ⟨63934, by norm_num⟩, p := 802453, hp := Block63744.hp802453, r := 108550, t := 733269, hrt := by decide, hc1 := Block63744.hc1802453, hpExp := Block63744.hpExp802453, ht := by decide },
  { original := ⟨63935, by norm_num⟩, p := 802463, hp := Block63744.hp802463, r := 563598, t := 772554, hrt := by decide, hc1 := Block63744.hc1802463, hpExp := Block63744.hpExp802463, ht := by decide },
  { original := ⟨63936, by norm_num⟩, p := 802499, hp := Block63744.hp802499, r := 414174, t := 446407, hrt := by decide, hc1 := Block63744.hc1802499, hpExp := Block63744.hpExp802499, ht := by decide },
  { original := ⟨63937, by norm_num⟩, p := 802499, hp := Block63744.hp802499, r := 561549, t := 516713, hrt := by decide, hc1 := Block63744.hc1802499, hpExp := Block63744.hpExp802499, ht := by decide },
  { original := ⟨63938, by norm_num⟩, p := 802499, hp := Block63744.hp802499, r := 581649, t := 641878, hrt := by decide, hc1 := Block63744.hc1802499, hpExp := Block63744.hpExp802499, ht := by decide },
  { original := ⟨63939, by norm_num⟩, p := 802573, hp := Block63744.hp802573, r := 269655, t := 396127, hrt := by decide, hc1 := Block63744.hc1802573, hpExp := Block63744.hpExp802573, ht := by decide },
  { original := ⟨63940, by norm_num⟩, p := 802609, hp := Block63744.hp802609, r := 120963, t := 759699, hrt := by decide, hc1 := Block63744.hc1802609, hpExp := Block63744.hpExp802609, ht := by decide },
  { original := ⟨63941, by norm_num⟩, p := 802661, hp := Block63744.hp802661, r := 255990, t := 596839, hrt := by decide, hc1 := Block63744.hc1802661, hpExp := Block63744.hpExp802661, ht := by decide },
  { original := ⟨63942, by norm_num⟩, p := 802709, hp := Block63744.hp802709, r := 747572, t := 782994, hrt := by decide, hc1 := Block63744.hc1802709, hpExp := Block63744.hpExp802709, ht := by decide },
  { original := ⟨63943, by norm_num⟩, p := 802721, hp := Block63744.hp802721, r := 231687, t := 103234, hrt := by decide, hc1 := Block63744.hc1802721, hpExp := Block63744.hpExp802721, ht := by decide },
  { original := ⟨63944, by norm_num⟩, p := 802733, hp := Block63744.hp802733, r := 434743, t := 747243, hrt := by decide, hc1 := Block63744.hc1802733, hpExp := Block63744.hpExp802733, ht := by decide },
  { original := ⟨63945, by norm_num⟩, p := 802751, hp := Block63744.hp802751, r := 216500, t := 220539, hrt := by decide, hc1 := Block63744.hc1802751, hpExp := Block63744.hpExp802751, ht := by decide },
  { original := ⟨63946, by norm_num⟩, p := 802793, hp := Block63744.hp802793, r := 205372, t := 55018, hrt := by decide, hc1 := Block63744.hc1802793, hpExp := Block63744.hpExp802793, ht := by decide },
  { original := ⟨63947, by norm_num⟩, p := 802799, hp := Block63744.hp802799, r := 608924, t := 245628, hrt := by decide, hc1 := Block63744.hc1802799, hpExp := Block63744.hpExp802799, ht := by decide },
  { original := ⟨63948, by norm_num⟩, p := 802811, hp := Block63744.hp802811, r := 441666, t := 438534, hrt := by decide, hc1 := Block63744.hc1802811, hpExp := Block63744.hpExp802811, ht := by decide },
  { original := ⟨63949, by norm_num⟩, p := 802829, hp := Block63744.hp802829, r := 225164, t := 297141, hrt := by decide, hc1 := Block63744.hc1802829, hpExp := Block63744.hpExp802829, ht := by decide },
  { original := ⟨63950, by norm_num⟩, p := 802831, hp := Block63744.hp802831, r := 357248, t := 430484, hrt := by decide, hc1 := Block63744.hc1802831, hpExp := Block63744.hpExp802831, ht := by decide },
  { original := ⟨63951, by norm_num⟩, p := 802873, hp := Block63744.hp802873, r := 608094, t := 292111, hrt := by decide, hc1 := Block63744.hc1802873, hpExp := Block63744.hpExp802873, ht := by decide },
  { original := ⟨63952, by norm_num⟩, p := 802909, hp := Block63744.hp802909, r := 282876, t := 68971, hrt := by decide, hc1 := Block63744.hc1802909, hpExp := Block63744.hpExp802909, ht := by decide },
  { original := ⟨63953, by norm_num⟩, p := 802913, hp := Block63744.hp802913, r := 508229, t := 237574, hrt := by decide, hc1 := Block63744.hc1802913, hpExp := Block63744.hpExp802913, ht := by decide },
  { original := ⟨63954, by norm_num⟩, p := 802933, hp := Block63744.hp802933, r := 771382, t := 494096, hrt := by decide, hc1 := Block63744.hc1802933, hpExp := Block63744.hpExp802933, ht := by decide },
  { original := ⟨63955, by norm_num⟩, p := 802951, hp := Block63744.hp802951, r := 342201, t := 50123, hrt := by decide, hc1 := Block63744.hc1802951, hpExp := Block63744.hpExp802951, ht := by decide },
  { original := ⟨63956, by norm_num⟩, p := 802979, hp := Block63744.hp802979, r := 256185, t := 590564, hrt := by decide, hc1 := Block63744.hc1802979, hpExp := Block63744.hpExp802979, ht := by decide },
  { original := ⟨63957, by norm_num⟩, p := 802979, hp := Block63744.hp802979, r := 457522, t := 497758, hrt := by decide, hc1 := Block63744.hc1802979, hpExp := Block63744.hpExp802979, ht := by decide },
  { original := ⟨63958, by norm_num⟩, p := 802979, hp := Block63744.hp802979, r := 732402, t := 517636, hrt := by decide, hc1 := Block63744.hc1802979, hpExp := Block63744.hpExp802979, ht := by decide },
  { original := ⟨63959, by norm_num⟩, p := 803027, hp := Block63744.hp803027, r := 236298, t := 411360, hrt := by decide, hc1 := Block63744.hc1803027, hpExp := Block63744.hpExp803027, ht := by decide },
  { original := ⟨63960, by norm_num⟩, p := 803027, hp := Block63744.hp803027, r := 541876, t := 92930, hrt := by decide, hc1 := Block63744.hc1803027, hpExp := Block63744.hpExp803027, ht := by decide },
  { original := ⟨63961, by norm_num⟩, p := 803027, hp := Block63744.hp803027, r := 634482, t := 298737, hrt := by decide, hc1 := Block63744.hc1803027, hpExp := Block63744.hpExp803027, ht := by decide },
  { original := ⟨63962, by norm_num⟩, p := 803041, hp := Block63744.hp803041, r := 752653, t := 540145, hrt := by decide, hc1 := Block63744.hc1803041, hpExp := Block63744.hpExp803041, ht := by decide },
  { original := ⟨63963, by norm_num⟩, p := 803053, hp := Block63744.hp803053, r := 402952, t := 757342, hrt := by decide, hc1 := Block63744.hc1803053, hpExp := Block63744.hpExp803053, ht := by decide },
  { original := ⟨63964, by norm_num⟩, p := 803059, hp := Block63744.hp803059, r := 214370, t := 361133, hrt := by decide, hc1 := Block63744.hc1803059, hpExp := Block63744.hpExp803059, ht := by decide },
  { original := ⟨63965, by norm_num⟩, p := 803119, hp := Block63744.hp803119, r := 276765, t := 739994, hrt := by decide, hc1 := Block63744.hc1803119, hpExp := Block63744.hpExp803119, ht := by decide },
  { original := ⟨63966, by norm_num⟩, p := 803119, hp := Block63744.hp803119, r := 315410, t := 84297, hrt := by decide, hc1 := Block63744.hc1803119, hpExp := Block63744.hpExp803119, ht := by decide },
  { original := ⟨63967, by norm_num⟩, p := 803119, hp := Block63744.hp803119, r := 606320, t := 781947, hrt := by decide, hc1 := Block63744.hc1803119, hpExp := Block63744.hpExp803119, ht := by decide },
  { original := ⟨63968, by norm_num⟩, p := 803171, hp := Block63744.hp803171, r := 197204, t := 220530, hrt := by decide, hc1 := Block63744.hc1803171, hpExp := Block63744.hpExp803171, ht := by decide },
  { original := ⟨63969, by norm_num⟩, p := 803189, hp := Block63744.hp803189, r := 316886, t := 507592, hrt := by decide, hc1 := Block63744.hc1803189, hpExp := Block63744.hpExp803189, ht := by decide },
  { original := ⟨63970, by norm_num⟩, p := 803207, hp := Block63744.hp803207, r := 278670, t := 145928, hrt := by decide, hc1 := Block63744.hc1803207, hpExp := Block63744.hpExp803207, ht := by decide },
  { original := ⟨63971, by norm_num⟩, p := 803207, hp := Block63744.hp803207, r := 360463, t := 602185, hrt := by decide, hc1 := Block63744.hc1803207, hpExp := Block63744.hpExp803207, ht := by decide },
  { original := ⟨63972, by norm_num⟩, p := 803207, hp := Block63744.hp803207, r := 392649, t := 55094, hrt := by decide, hc1 := Block63744.hc1803207, hpExp := Block63744.hpExp803207, ht := by decide },
  { original := ⟨63973, by norm_num⟩, p := 803227, hp := Block63744.hp803227, r := 557390, t := 24133, hrt := by decide, hc1 := Block63744.hc1803227, hpExp := Block63744.hpExp803227, ht := by decide },
  { original := ⟨63974, by norm_num⟩, p := 803251, hp := Block63744.hp803251, r := 137206, t := 526608, hrt := by decide, hc1 := Block63744.hc1803251, hpExp := Block63744.hpExp803251, ht := by decide },
  { original := ⟨63975, by norm_num⟩, p := 803269, hp := Block63744.hp803269, r := 312887, t := 532471, hrt := by decide, hc1 := Block63744.hc1803269, hpExp := Block63744.hpExp803269, ht := by decide },
  { original := ⟨63976, by norm_num⟩, p := 803311, hp := Block63744.hp803311, r := 384834, t := 446846, hrt := by decide, hc1 := Block63744.hc1803311, hpExp := Block63744.hpExp803311, ht := by decide },
  { original := ⟨63977, by norm_num⟩, p := 803323, hp := Block63744.hp803323, r := 129723, t := 752473, hrt := by decide, hc1 := Block63744.hc1803323, hpExp := Block63744.hpExp803323, ht := by decide },
  { original := ⟨63978, by norm_num⟩, p := 803323, hp := Block63744.hp803323, r := 270287, t := 637355, hrt := by decide, hc1 := Block63744.hc1803323, hpExp := Block63744.hpExp803323, ht := by decide },
  { original := ⟨63979, by norm_num⟩, p := 803323, hp := Block63744.hp803323, r := 472355, t := 216818, hrt := by decide, hc1 := Block63744.hc1803323, hpExp := Block63744.hpExp803323, ht := by decide },
  { original := ⟨63980, by norm_num⟩, p := 803333, hp := Block63744.hp803333, r := 261608, t := 722857, hrt := by decide, hc1 := Block63744.hc1803333, hpExp := Block63744.hpExp803333, ht := by decide },
  { original := ⟨63981, by norm_num⟩, p := 803333, hp := Block63744.hp803333, r := 311868, t := 196169, hrt := by decide, hc1 := Block63744.hc1803333, hpExp := Block63744.hpExp803333, ht := by decide },
  { original := ⟨63982, by norm_num⟩, p := 803333, hp := Block63744.hp803333, r := 540338, t := 687640, hrt := by decide, hc1 := Block63744.hc1803333, hpExp := Block63744.hpExp803333, ht := by decide },
  { original := ⟨63983, by norm_num⟩, p := 803347, hp := Block63744.hp803347, r := 244256, t := 292913, hrt := by decide, hc1 := Block63744.hc1803347, hpExp := Block63744.hpExp803347, ht := by decide },
  { original := ⟨63984, by norm_num⟩, p := 803389, hp := Block63744.hp803389, r := 148167, t := 515156, hrt := by decide, hc1 := Block63744.hc1803389, hpExp := Block63744.hpExp803389, ht := by decide },
  { original := ⟨63985, by norm_num⟩, p := 803393, hp := Block63744.hp803393, r := 121558, t := 756422, hrt := by decide, hc1 := Block63744.hc1803393, hpExp := Block63744.hpExp803393, ht := by decide },
  { original := ⟨63986, by norm_num⟩, p := 803417, hp := Block63744.hp803417, r := 725719, t := 78199, hrt := by decide, hc1 := Block63744.hc1803417, hpExp := Block63744.hpExp803417, ht := by decide },
  { original := ⟨63987, by norm_num⟩, p := 803441, hp := Block63744.hp803441, r := 557923, t := 715106, hrt := by decide, hc1 := Block63744.hc1803441, hpExp := Block63744.hpExp803441, ht := by decide },
  { original := ⟨63988, by norm_num⟩, p := 803447, hp := Block63744.hp803447, r := 19883, t := 357727, hrt := by decide, hc1 := Block63744.hc1803447, hpExp := Block63744.hpExp803447, ht := by decide },
  { original := ⟨63989, by norm_num⟩, p := 803449, hp := Block63744.hp803449, r := 438789, t := 577437, hrt := by decide, hc1 := Block63744.hc1803449, hpExp := Block63744.hpExp803449, ht := by decide },
  { original := ⟨63990, by norm_num⟩, p := 803449, hp := Block63744.hp803449, r := 641935, t := 678790, hrt := by decide, hc1 := Block63744.hc1803449, hpExp := Block63744.hpExp803449, ht := by decide },
  { original := ⟨63991, by norm_num⟩, p := 803449, hp := Block63744.hp803449, r := 754554, t := 350671, hrt := by decide, hc1 := Block63744.hc1803449, hpExp := Block63744.hpExp803449, ht := by decide },
  { original := ⟨63992, by norm_num⟩, p := 803479, hp := Block63744.hp803479, r := 207837, t := 786752, hrt := by decide, hc1 := Block63744.hc1803479, hpExp := Block63744.hpExp803479, ht := by decide },
  { original := ⟨63993, by norm_num⟩, p := 803497, hp := Block63744.hp803497, r := 222698, t := 76668, hrt := by decide, hc1 := Block63744.hc1803497, hpExp := Block63744.hpExp803497, ht := by decide },
  { original := ⟨63994, by norm_num⟩, p := 803501, hp := Block63744.hp803501, r := 451929, t := 173683, hrt := by decide, hc1 := Block63744.hc1803501, hpExp := Block63744.hpExp803501, ht := by decide },
  { original := ⟨63995, by norm_num⟩, p := 803513, hp := Block63744.hp803513, r := 638474, t := 31750, hrt := by decide, hc1 := Block63744.hc1803513, hpExp := Block63744.hpExp803513, ht := by decide },
  { original := ⟨63996, by norm_num⟩, p := 803519, hp := Block63744.hp803519, r := 169524, t := 106352, hrt := by decide, hc1 := Block63744.hc1803519, hpExp := Block63744.hpExp803519, ht := by decide },
  { original := ⟨63997, by norm_num⟩, p := 803519, hp := Block63744.hp803519, r := 622700, t := 250499, hrt := by decide, hc1 := Block63744.hc1803519, hpExp := Block63744.hpExp803519, ht := by decide },
  { original := ⟨63998, by norm_num⟩, p := 803519, hp := Block63744.hp803519, r := 626486, t := 446668, hrt := by decide, hc1 := Block63744.hc1803519, hpExp := Block63744.hpExp803519, ht := by decide },
  { original := ⟨63999, by norm_num⟩, p := 803549, hp := Block63744.hp803549, r := 642104, t := 156545, hrt := by decide, hc1 := Block63744.hc1803549, hpExp := Block63744.hpExp803549, ht := by decide },
  { original := ⟨64000, by norm_num⟩, p := 803587, hp := Block63744.hp803587, r := 628437, t := 343925, hrt := by decide, hc1 := Block63744.hc1803587, hpExp := Block63744.hpExp803587, ht := by decide },
  { original := ⟨64001, by norm_num⟩, p := 803591, hp := Block63744.hp803591, r := 142476, t := 583786, hrt := by decide, hc1 := Block63744.hc1803591, hpExp := Block63744.hpExp803591, ht := by decide },
  { original := ⟨64002, by norm_num⟩, p := 803591, hp := Block63744.hp803591, r := 444759, t := 78332, hrt := by decide, hc1 := Block63744.hc1803591, hpExp := Block63744.hpExp803591, ht := by decide },
  { original := ⟨64003, by norm_num⟩, p := 803591, hp := Block63744.hp803591, r := 613364, t := 141473, hrt := by decide, hc1 := Block63744.hc1803591, hpExp := Block63744.hpExp803591, ht := by decide },
  { original := ⟨64004, by norm_num⟩, p := 803611, hp := Block63744.hp803611, r := 320156, t := 659004, hrt := by decide, hc1 := Block63744.hc1803611, hpExp := Block63744.hpExp803611, ht := by decide },
  { original := ⟨64005, by norm_num⟩, p := 803611, hp := Block63744.hp803611, r := 549542, t := 488147, hrt := by decide, hc1 := Block63744.hc1803611, hpExp := Block63744.hpExp803611, ht := by decide },
  { original := ⟨64006, by norm_num⟩, p := 803611, hp := Block63744.hp803611, r := 665858, t := 460071, hrt := by decide, hc1 := Block63744.hc1803611, hpExp := Block63744.hpExp803611, ht := by decide },
  { original := ⟨64007, by norm_num⟩, p := 803623, hp := Block63744.hp803623, r := 427709, t := 277251, hrt := by decide, hc1 := Block63744.hc1803623, hpExp := Block63744.hpExp803623, ht := by decide },
  { original := ⟨64008, by norm_num⟩, p := 803623, hp := Block63744.hp803623, r := 662987, t := 247019, hrt := by decide, hc1 := Block63744.hc1803623, hpExp := Block63744.hpExp803623, ht := by decide },
  { original := ⟨64009, by norm_num⟩, p := 803623, hp := Block63744.hp803623, r := 720019, t := 279353, hrt := by decide, hc1 := Block63744.hc1803623, hpExp := Block63744.hpExp803623, ht := by decide },
  { original := ⟨64010, by norm_num⟩, p := 803629, hp := Block63744.hp803629, r := 545403, t := 222490, hrt := by decide, hc1 := Block63744.hc1803629, hpExp := Block63744.hpExp803629, ht := by decide },
  { original := ⟨64011, by norm_num⟩, p := 803651, hp := Block63744.hp803651, r := 117493, t := 48963, hrt := by decide, hc1 := Block63744.hc1803651, hpExp := Block63744.hpExp803651, ht := by decide },
  { original := ⟨64012, by norm_num⟩, p := 803651, hp := Block63744.hp803651, r := 666016, t := 79425, hrt := by decide, hc1 := Block63744.hc1803651, hpExp := Block63744.hpExp803651, ht := by decide },
  { original := ⟨64013, by norm_num⟩, p := 803651, hp := Block63744.hp803651, r := 722594, t := 675263, hrt := by decide, hc1 := Block63744.hc1803651, hpExp := Block63744.hpExp803651, ht := by decide },
  { original := ⟨64014, by norm_num⟩, p := 803659, hp := Block63744.hp803659, r := 223165, t := 208026, hrt := by decide, hc1 := Block63744.hc1803659, hpExp := Block63744.hpExp803659, ht := by decide },
  { original := ⟨64015, by norm_num⟩, p := 803669, hp := Block63744.hp803669, r := 759965, t := 275717, hrt := by decide, hc1 := Block63744.hc1803669, hpExp := Block63744.hpExp803669, ht := by decide },
  { original := ⟨64016, by norm_num⟩, p := 803687, hp := Block63744.hp803687, r := 48432, t := 644846, hrt := by decide, hc1 := Block63744.hc1803687, hpExp := Block63744.hpExp803687, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime63744 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert63744 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert63744_original : CertSeq 63744 cert63744 := by intro i; fin_cases i <;> rfl

theorem cert63744_rawRoot (i : Fin 256) : rawEval (cert63744 i).p (cert63744 i).r = 0 := by
  exact cert_rawRoot (cert63744 i)

@[simp] theorem prime63744_absNorm (i : Fin 256) :
    (prime63744 i).asIdeal.absNorm = (cert63744 i).p := by
  simp [prime63744]

@[simp] theorem prime63744_inertiaDeg (i : Fin 256) :
    (prime63744 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime63744]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert63744_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert63744_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime63744_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime63744_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
