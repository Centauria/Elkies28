import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block79616
theorem hp1016401 : Nat.Prime 1016401 := by norm_num
theorem hc11016401 : (K28Cubic.c1 : ZMod 1016401) ≠ 0 := by decide
theorem hpExp1016401 : ¬ 1016401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016453 : Nat.Prime 1016453 := by norm_num
theorem hc11016453 : (K28Cubic.c1 : ZMod 1016453) ≠ 0 := by decide
theorem hpExp1016453 : ¬ 1016453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016527 : Nat.Prime 1016527 := by norm_num
theorem hc11016527 : (K28Cubic.c1 : ZMod 1016527) ≠ 0 := by decide
theorem hpExp1016527 : ¬ 1016527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016567 : Nat.Prime 1016567 := by norm_num
theorem hc11016567 : (K28Cubic.c1 : ZMod 1016567) ≠ 0 := by decide
theorem hpExp1016567 : ¬ 1016567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016573 : Nat.Prime 1016573 := by norm_num
theorem hc11016573 : (K28Cubic.c1 : ZMod 1016573) ≠ 0 := by decide
theorem hpExp1016573 : ¬ 1016573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016597 : Nat.Prime 1016597 := by norm_num
theorem hc11016597 : (K28Cubic.c1 : ZMod 1016597) ≠ 0 := by decide
theorem hpExp1016597 : ¬ 1016597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016599 : Nat.Prime 1016599 := by norm_num
theorem hc11016599 : (K28Cubic.c1 : ZMod 1016599) ≠ 0 := by decide
theorem hpExp1016599 : ¬ 1016599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016611 : Nat.Prime 1016611 := by norm_num
theorem hc11016611 : (K28Cubic.c1 : ZMod 1016611) ≠ 0 := by decide
theorem hpExp1016611 : ¬ 1016611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016621 : Nat.Prime 1016621 := by norm_num
theorem hc11016621 : (K28Cubic.c1 : ZMod 1016621) ≠ 0 := by decide
theorem hpExp1016621 : ¬ 1016621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016641 : Nat.Prime 1016641 := by norm_num
theorem hc11016641 : (K28Cubic.c1 : ZMod 1016641) ≠ 0 := by decide
theorem hpExp1016641 : ¬ 1016641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016663 : Nat.Prime 1016663 := by norm_num
theorem hc11016663 : (K28Cubic.c1 : ZMod 1016663) ≠ 0 := by decide
theorem hpExp1016663 : ¬ 1016663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016689 : Nat.Prime 1016689 := by norm_num
theorem hc11016689 : (K28Cubic.c1 : ZMod 1016689) ≠ 0 := by decide
theorem hpExp1016689 : ¬ 1016689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016737 : Nat.Prime 1016737 := by norm_num
theorem hc11016737 : (K28Cubic.c1 : ZMod 1016737) ≠ 0 := by decide
theorem hpExp1016737 : ¬ 1016737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016749 : Nat.Prime 1016749 := by norm_num
theorem hc11016749 : (K28Cubic.c1 : ZMod 1016749) ≠ 0 := by decide
theorem hpExp1016749 : ¬ 1016749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016773 : Nat.Prime 1016773 := by norm_num
theorem hc11016773 : (K28Cubic.c1 : ZMod 1016773) ≠ 0 := by decide
theorem hpExp1016773 : ¬ 1016773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016839 : Nat.Prime 1016839 := by norm_num
theorem hc11016839 : (K28Cubic.c1 : ZMod 1016839) ≠ 0 := by decide
theorem hpExp1016839 : ¬ 1016839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016843 : Nat.Prime 1016843 := by norm_num
theorem hc11016843 : (K28Cubic.c1 : ZMod 1016843) ≠ 0 := by decide
theorem hpExp1016843 : ¬ 1016843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016849 : Nat.Prime 1016849 := by norm_num
theorem hc11016849 : (K28Cubic.c1 : ZMod 1016849) ≠ 0 := by decide
theorem hpExp1016849 : ¬ 1016849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016879 : Nat.Prime 1016879 := by norm_num
theorem hc11016879 : (K28Cubic.c1 : ZMod 1016879) ≠ 0 := by decide
theorem hpExp1016879 : ¬ 1016879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016881 : Nat.Prime 1016881 := by norm_num
theorem hc11016881 : (K28Cubic.c1 : ZMod 1016881) ≠ 0 := by decide
theorem hpExp1016881 : ¬ 1016881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016891 : Nat.Prime 1016891 := by norm_num
theorem hc11016891 : (K28Cubic.c1 : ZMod 1016891) ≠ 0 := by decide
theorem hpExp1016891 : ¬ 1016891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016929 : Nat.Prime 1016929 := by norm_num
theorem hc11016929 : (K28Cubic.c1 : ZMod 1016929) ≠ 0 := by decide
theorem hpExp1016929 : ¬ 1016929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016971 : Nat.Prime 1016971 := by norm_num
theorem hc11016971 : (K28Cubic.c1 : ZMod 1016971) ≠ 0 := by decide
theorem hpExp1016971 : ¬ 1016971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017007 : Nat.Prime 1017007 := by norm_num
theorem hc11017007 : (K28Cubic.c1 : ZMod 1017007) ≠ 0 := by decide
theorem hpExp1017007 : ¬ 1017007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017031 : Nat.Prime 1017031 := by norm_num
theorem hc11017031 : (K28Cubic.c1 : ZMod 1017031) ≠ 0 := by decide
theorem hpExp1017031 : ¬ 1017031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017041 : Nat.Prime 1017041 := by norm_num
theorem hc11017041 : (K28Cubic.c1 : ZMod 1017041) ≠ 0 := by decide
theorem hpExp1017041 : ¬ 1017041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017077 : Nat.Prime 1017077 := by norm_num
theorem hc11017077 : (K28Cubic.c1 : ZMod 1017077) ≠ 0 := by decide
theorem hpExp1017077 : ¬ 1017077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017097 : Nat.Prime 1017097 := by norm_num
theorem hc11017097 : (K28Cubic.c1 : ZMod 1017097) ≠ 0 := by decide
theorem hpExp1017097 : ¬ 1017097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017139 : Nat.Prime 1017139 := by norm_num
theorem hc11017139 : (K28Cubic.c1 : ZMod 1017139) ≠ 0 := by decide
theorem hpExp1017139 : ¬ 1017139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017173 : Nat.Prime 1017173 := by norm_num
theorem hc11017173 : (K28Cubic.c1 : ZMod 1017173) ≠ 0 := by decide
theorem hpExp1017173 : ¬ 1017173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017179 : Nat.Prime 1017179 := by norm_num
theorem hc11017179 : (K28Cubic.c1 : ZMod 1017179) ≠ 0 := by decide
theorem hpExp1017179 : ¬ 1017179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017209 : Nat.Prime 1017209 := by norm_num
theorem hc11017209 : (K28Cubic.c1 : ZMod 1017209) ≠ 0 := by decide
theorem hpExp1017209 : ¬ 1017209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017293 : Nat.Prime 1017293 := by norm_num
theorem hc11017293 : (K28Cubic.c1 : ZMod 1017293) ≠ 0 := by decide
theorem hpExp1017293 : ¬ 1017293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017299 : Nat.Prime 1017299 := by norm_num
theorem hc11017299 : (K28Cubic.c1 : ZMod 1017299) ≠ 0 := by decide
theorem hpExp1017299 : ¬ 1017299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017301 : Nat.Prime 1017301 := by norm_num
theorem hc11017301 : (K28Cubic.c1 : ZMod 1017301) ≠ 0 := by decide
theorem hpExp1017301 : ¬ 1017301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017307 : Nat.Prime 1017307 := by norm_num
theorem hc11017307 : (K28Cubic.c1 : ZMod 1017307) ≠ 0 := by decide
theorem hpExp1017307 : ¬ 1017307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017311 : Nat.Prime 1017311 := by norm_num
theorem hc11017311 : (K28Cubic.c1 : ZMod 1017311) ≠ 0 := by decide
theorem hpExp1017311 : ¬ 1017311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017323 : Nat.Prime 1017323 := by norm_num
theorem hc11017323 : (K28Cubic.c1 : ZMod 1017323) ≠ 0 := by decide
theorem hpExp1017323 : ¬ 1017323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017329 : Nat.Prime 1017329 := by norm_num
theorem hc11017329 : (K28Cubic.c1 : ZMod 1017329) ≠ 0 := by decide
theorem hpExp1017329 : ¬ 1017329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017353 : Nat.Prime 1017353 := by norm_num
theorem hc11017353 : (K28Cubic.c1 : ZMod 1017353) ≠ 0 := by decide
theorem hpExp1017353 : ¬ 1017353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017361 : Nat.Prime 1017361 := by norm_num
theorem hc11017361 : (K28Cubic.c1 : ZMod 1017361) ≠ 0 := by decide
theorem hpExp1017361 : ¬ 1017361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017437 : Nat.Prime 1017437 := by norm_num
theorem hc11017437 : (K28Cubic.c1 : ZMod 1017437) ≠ 0 := by decide
theorem hpExp1017437 : ¬ 1017437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017439 : Nat.Prime 1017439 := by norm_num
theorem hc11017439 : (K28Cubic.c1 : ZMod 1017439) ≠ 0 := by decide
theorem hpExp1017439 : ¬ 1017439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017449 : Nat.Prime 1017449 := by norm_num
theorem hc11017449 : (K28Cubic.c1 : ZMod 1017449) ≠ 0 := by decide
theorem hpExp1017449 : ¬ 1017449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017473 : Nat.Prime 1017473 := by norm_num
theorem hc11017473 : (K28Cubic.c1 : ZMod 1017473) ≠ 0 := by decide
theorem hpExp1017473 : ¬ 1017473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017479 : Nat.Prime 1017479 := by norm_num
theorem hc11017479 : (K28Cubic.c1 : ZMod 1017479) ≠ 0 := by decide
theorem hpExp1017479 : ¬ 1017479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017539 : Nat.Prime 1017539 := by norm_num
theorem hc11017539 : (K28Cubic.c1 : ZMod 1017539) ≠ 0 := by decide
theorem hpExp1017539 : ¬ 1017539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017551 : Nat.Prime 1017551 := by norm_num
theorem hc11017551 : (K28Cubic.c1 : ZMod 1017551) ≠ 0 := by decide
theorem hpExp1017551 : ¬ 1017551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017553 : Nat.Prime 1017553 := by norm_num
theorem hc11017553 : (K28Cubic.c1 : ZMod 1017553) ≠ 0 := by decide
theorem hpExp1017553 : ¬ 1017553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017559 : Nat.Prime 1017559 := by norm_num
theorem hc11017559 : (K28Cubic.c1 : ZMod 1017559) ≠ 0 := by decide
theorem hpExp1017559 : ¬ 1017559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017607 : Nat.Prime 1017607 := by norm_num
theorem hc11017607 : (K28Cubic.c1 : ZMod 1017607) ≠ 0 := by decide
theorem hpExp1017607 : ¬ 1017607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017623 : Nat.Prime 1017623 := by norm_num
theorem hc11017623 : (K28Cubic.c1 : ZMod 1017623) ≠ 0 := by decide
theorem hpExp1017623 : ¬ 1017623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017673 : Nat.Prime 1017673 := by norm_num
theorem hc11017673 : (K28Cubic.c1 : ZMod 1017673) ≠ 0 := by decide
theorem hpExp1017673 : ¬ 1017673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017703 : Nat.Prime 1017703 := by norm_num
theorem hc11017703 : (K28Cubic.c1 : ZMod 1017703) ≠ 0 := by decide
theorem hpExp1017703 : ¬ 1017703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017719 : Nat.Prime 1017719 := by norm_num
theorem hc11017719 : (K28Cubic.c1 : ZMod 1017719) ≠ 0 := by decide
theorem hpExp1017719 : ¬ 1017719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017721 : Nat.Prime 1017721 := by norm_num
theorem hc11017721 : (K28Cubic.c1 : ZMod 1017721) ≠ 0 := by decide
theorem hpExp1017721 : ¬ 1017721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017749 : Nat.Prime 1017749 := by norm_num
theorem hc11017749 : (K28Cubic.c1 : ZMod 1017749) ≠ 0 := by decide
theorem hpExp1017749 : ¬ 1017749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017781 : Nat.Prime 1017781 := by norm_num
theorem hc11017781 : (K28Cubic.c1 : ZMod 1017781) ≠ 0 := by decide
theorem hpExp1017781 : ¬ 1017781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017787 : Nat.Prime 1017787 := by norm_num
theorem hc11017787 : (K28Cubic.c1 : ZMod 1017787) ≠ 0 := by decide
theorem hpExp1017787 : ¬ 1017787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017799 : Nat.Prime 1017799 := by norm_num
theorem hc11017799 : (K28Cubic.c1 : ZMod 1017799) ≠ 0 := by decide
theorem hpExp1017799 : ¬ 1017799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017827 : Nat.Prime 1017827 := by norm_num
theorem hc11017827 : (K28Cubic.c1 : ZMod 1017827) ≠ 0 := by decide
theorem hpExp1017827 : ¬ 1017827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017851 : Nat.Prime 1017851 := by norm_num
theorem hc11017851 : (K28Cubic.c1 : ZMod 1017851) ≠ 0 := by decide
theorem hpExp1017851 : ¬ 1017851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017859 : Nat.Prime 1017859 := by norm_num
theorem hc11017859 : (K28Cubic.c1 : ZMod 1017859) ≠ 0 := by decide
theorem hpExp1017859 : ¬ 1017859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017881 : Nat.Prime 1017881 := by norm_num
theorem hc11017881 : (K28Cubic.c1 : ZMod 1017881) ≠ 0 := by decide
theorem hpExp1017881 : ¬ 1017881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017889 : Nat.Prime 1017889 := by norm_num
theorem hc11017889 : (K28Cubic.c1 : ZMod 1017889) ≠ 0 := by decide
theorem hpExp1017889 : ¬ 1017889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017923 : Nat.Prime 1017923 := by norm_num
theorem hc11017923 : (K28Cubic.c1 : ZMod 1017923) ≠ 0 := by decide
theorem hpExp1017923 : ¬ 1017923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017953 : Nat.Prime 1017953 := by norm_num
theorem hc11017953 : (K28Cubic.c1 : ZMod 1017953) ≠ 0 := by decide
theorem hpExp1017953 : ¬ 1017953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1017997 : Nat.Prime 1017997 := by norm_num
theorem hc11017997 : (K28Cubic.c1 : ZMod 1017997) ≠ 0 := by decide
theorem hpExp1017997 : ¬ 1017997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1017997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018057 : Nat.Prime 1018057 := by norm_num
theorem hc11018057 : (K28Cubic.c1 : ZMod 1018057) ≠ 0 := by decide
theorem hpExp1018057 : ¬ 1018057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018091 : Nat.Prime 1018091 := by norm_num
theorem hc11018091 : (K28Cubic.c1 : ZMod 1018091) ≠ 0 := by decide
theorem hpExp1018091 : ¬ 1018091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018097 : Nat.Prime 1018097 := by norm_num
theorem hc11018097 : (K28Cubic.c1 : ZMod 1018097) ≠ 0 := by decide
theorem hpExp1018097 : ¬ 1018097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018109 : Nat.Prime 1018109 := by norm_num
theorem hc11018109 : (K28Cubic.c1 : ZMod 1018109) ≠ 0 := by decide
theorem hpExp1018109 : ¬ 1018109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018123 : Nat.Prime 1018123 := by norm_num
theorem hc11018123 : (K28Cubic.c1 : ZMod 1018123) ≠ 0 := by decide
theorem hpExp1018123 : ¬ 1018123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018201 : Nat.Prime 1018201 := by norm_num
theorem hc11018201 : (K28Cubic.c1 : ZMod 1018201) ≠ 0 := by decide
theorem hpExp1018201 : ¬ 1018201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018253 : Nat.Prime 1018253 := by norm_num
theorem hc11018253 : (K28Cubic.c1 : ZMod 1018253) ≠ 0 := by decide
theorem hpExp1018253 : ¬ 1018253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018301 : Nat.Prime 1018301 := by norm_num
theorem hc11018301 : (K28Cubic.c1 : ZMod 1018301) ≠ 0 := by decide
theorem hpExp1018301 : ¬ 1018301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018313 : Nat.Prime 1018313 := by norm_num
theorem hc11018313 : (K28Cubic.c1 : ZMod 1018313) ≠ 0 := by decide
theorem hpExp1018313 : ¬ 1018313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018357 : Nat.Prime 1018357 := by norm_num
theorem hc11018357 : (K28Cubic.c1 : ZMod 1018357) ≠ 0 := by decide
theorem hpExp1018357 : ¬ 1018357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018411 : Nat.Prime 1018411 := by norm_num
theorem hc11018411 : (K28Cubic.c1 : ZMod 1018411) ≠ 0 := by decide
theorem hpExp1018411 : ¬ 1018411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018439 : Nat.Prime 1018439 := by norm_num
theorem hc11018439 : (K28Cubic.c1 : ZMod 1018439) ≠ 0 := by decide
theorem hpExp1018439 : ¬ 1018439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018447 : Nat.Prime 1018447 := by norm_num
theorem hc11018447 : (K28Cubic.c1 : ZMod 1018447) ≠ 0 := by decide
theorem hpExp1018447 : ¬ 1018447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018489 : Nat.Prime 1018489 := by norm_num
theorem hc11018489 : (K28Cubic.c1 : ZMod 1018489) ≠ 0 := by decide
theorem hpExp1018489 : ¬ 1018489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018513 : Nat.Prime 1018513 := by norm_num
theorem hc11018513 : (K28Cubic.c1 : ZMod 1018513) ≠ 0 := by decide
theorem hpExp1018513 : ¬ 1018513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018543 : Nat.Prime 1018543 := by norm_num
theorem hc11018543 : (K28Cubic.c1 : ZMod 1018543) ≠ 0 := by decide
theorem hpExp1018543 : ¬ 1018543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018559 : Nat.Prime 1018559 := by norm_num
theorem hc11018559 : (K28Cubic.c1 : ZMod 1018559) ≠ 0 := by decide
theorem hpExp1018559 : ¬ 1018559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018643 : Nat.Prime 1018643 := by norm_num
theorem hc11018643 : (K28Cubic.c1 : ZMod 1018643) ≠ 0 := by decide
theorem hpExp1018643 : ¬ 1018643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018649 : Nat.Prime 1018649 := by norm_num
theorem hc11018649 : (K28Cubic.c1 : ZMod 1018649) ≠ 0 := by decide
theorem hpExp1018649 : ¬ 1018649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018651 : Nat.Prime 1018651 := by norm_num
theorem hc11018651 : (K28Cubic.c1 : ZMod 1018651) ≠ 0 := by decide
theorem hpExp1018651 : ¬ 1018651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018679 : Nat.Prime 1018679 := by norm_num
theorem hc11018679 : (K28Cubic.c1 : ZMod 1018679) ≠ 0 := by decide
theorem hpExp1018679 : ¬ 1018679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018697 : Nat.Prime 1018697 := by norm_num
theorem hc11018697 : (K28Cubic.c1 : ZMod 1018697) ≠ 0 := by decide
theorem hpExp1018697 : ¬ 1018697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018711 : Nat.Prime 1018711 := by norm_num
theorem hc11018711 : (K28Cubic.c1 : ZMod 1018711) ≠ 0 := by decide
theorem hpExp1018711 : ¬ 1018711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018729 : Nat.Prime 1018729 := by norm_num
theorem hc11018729 : (K28Cubic.c1 : ZMod 1018729) ≠ 0 := by decide
theorem hpExp1018729 : ¬ 1018729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018733 : Nat.Prime 1018733 := by norm_num
theorem hc11018733 : (K28Cubic.c1 : ZMod 1018733) ≠ 0 := by decide
theorem hpExp1018733 : ¬ 1018733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018763 : Nat.Prime 1018763 := by norm_num
theorem hc11018763 : (K28Cubic.c1 : ZMod 1018763) ≠ 0 := by decide
theorem hpExp1018763 : ¬ 1018763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018769 : Nat.Prime 1018769 := by norm_num
theorem hc11018769 : (K28Cubic.c1 : ZMod 1018769) ≠ 0 := by decide
theorem hpExp1018769 : ¬ 1018769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018777 : Nat.Prime 1018777 := by norm_num
theorem hc11018777 : (K28Cubic.c1 : ZMod 1018777) ≠ 0 := by decide
theorem hpExp1018777 : ¬ 1018777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018789 : Nat.Prime 1018789 := by norm_num
theorem hc11018789 : (K28Cubic.c1 : ZMod 1018789) ≠ 0 := by decide
theorem hpExp1018789 : ¬ 1018789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018811 : Nat.Prime 1018811 := by norm_num
theorem hc11018811 : (K28Cubic.c1 : ZMod 1018811) ≠ 0 := by decide
theorem hpExp1018811 : ¬ 1018811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018817 : Nat.Prime 1018817 := by norm_num
theorem hc11018817 : (K28Cubic.c1 : ZMod 1018817) ≠ 0 := by decide
theorem hpExp1018817 : ¬ 1018817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018859 : Nat.Prime 1018859 := by norm_num
theorem hc11018859 : (K28Cubic.c1 : ZMod 1018859) ≠ 0 := by decide
theorem hpExp1018859 : ¬ 1018859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018873 : Nat.Prime 1018873 := by norm_num
theorem hc11018873 : (K28Cubic.c1 : ZMod 1018873) ≠ 0 := by decide
theorem hpExp1018873 : ¬ 1018873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018931 : Nat.Prime 1018931 := by norm_num
theorem hc11018931 : (K28Cubic.c1 : ZMod 1018931) ≠ 0 := by decide
theorem hpExp1018931 : ¬ 1018931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018957 : Nat.Prime 1018957 := by norm_num
theorem hc11018957 : (K28Cubic.c1 : ZMod 1018957) ≠ 0 := by decide
theorem hpExp1018957 : ¬ 1018957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018967 : Nat.Prime 1018967 := by norm_num
theorem hc11018967 : (K28Cubic.c1 : ZMod 1018967) ≠ 0 := by decide
theorem hpExp1018967 : ¬ 1018967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018981 : Nat.Prime 1018981 := by norm_num
theorem hc11018981 : (K28Cubic.c1 : ZMod 1018981) ≠ 0 := by decide
theorem hpExp1018981 : ¬ 1018981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018987 : Nat.Prime 1018987 := by norm_num
theorem hc11018987 : (K28Cubic.c1 : ZMod 1018987) ≠ 0 := by decide
theorem hpExp1018987 : ¬ 1018987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018993 : Nat.Prime 1018993 := by norm_num
theorem hc11018993 : (K28Cubic.c1 : ZMod 1018993) ≠ 0 := by decide
theorem hpExp1018993 : ¬ 1018993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1018999 : Nat.Prime 1018999 := by norm_num
theorem hc11018999 : (K28Cubic.c1 : ZMod 1018999) ≠ 0 := by decide
theorem hpExp1018999 : ¬ 1018999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1018999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019023 : Nat.Prime 1019023 := by norm_num
theorem hc11019023 : (K28Cubic.c1 : ZMod 1019023) ≠ 0 := by decide
theorem hpExp1019023 : ¬ 1019023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019033 : Nat.Prime 1019033 := by norm_num
theorem hc11019033 : (K28Cubic.c1 : ZMod 1019033) ≠ 0 := by decide
theorem hpExp1019033 : ¬ 1019033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019059 : Nat.Prime 1019059 := by norm_num
theorem hc11019059 : (K28Cubic.c1 : ZMod 1019059) ≠ 0 := by decide
theorem hpExp1019059 : ¬ 1019059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019069 : Nat.Prime 1019069 := by norm_num
theorem hc11019069 : (K28Cubic.c1 : ZMod 1019069) ≠ 0 := by decide
theorem hpExp1019069 : ¬ 1019069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019071 : Nat.Prime 1019071 := by norm_num
theorem hc11019071 : (K28Cubic.c1 : ZMod 1019071) ≠ 0 := by decide
theorem hpExp1019071 : ¬ 1019071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019119 : Nat.Prime 1019119 := by norm_num
theorem hc11019119 : (K28Cubic.c1 : ZMod 1019119) ≠ 0 := by decide
theorem hpExp1019119 : ¬ 1019119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019173 : Nat.Prime 1019173 := by norm_num
theorem hc11019173 : (K28Cubic.c1 : ZMod 1019173) ≠ 0 := by decide
theorem hpExp1019173 : ¬ 1019173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019177 : Nat.Prime 1019177 := by norm_num
theorem hc11019177 : (K28Cubic.c1 : ZMod 1019177) ≠ 0 := by decide
theorem hpExp1019177 : ¬ 1019177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019197 : Nat.Prime 1019197 := by norm_num
theorem hc11019197 : (K28Cubic.c1 : ZMod 1019197) ≠ 0 := by decide
theorem hpExp1019197 : ¬ 1019197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019209 : Nat.Prime 1019209 := by norm_num
theorem hc11019209 : (K28Cubic.c1 : ZMod 1019209) ≠ 0 := by decide
theorem hpExp1019209 : ¬ 1019209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019257 : Nat.Prime 1019257 := by norm_num
theorem hc11019257 : (K28Cubic.c1 : ZMod 1019257) ≠ 0 := by decide
theorem hpExp1019257 : ¬ 1019257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019261 : Nat.Prime 1019261 := by norm_num
theorem hc11019261 : (K28Cubic.c1 : ZMod 1019261) ≠ 0 := by decide
theorem hpExp1019261 : ¬ 1019261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019267 : Nat.Prime 1019267 := by norm_num
theorem hc11019267 : (K28Cubic.c1 : ZMod 1019267) ≠ 0 := by decide
theorem hpExp1019267 : ¬ 1019267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019273 : Nat.Prime 1019273 := by norm_num
theorem hc11019273 : (K28Cubic.c1 : ZMod 1019273) ≠ 0 := by decide
theorem hpExp1019273 : ¬ 1019273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019351 : Nat.Prime 1019351 := by norm_num
theorem hc11019351 : (K28Cubic.c1 : ZMod 1019351) ≠ 0 := by decide
theorem hpExp1019351 : ¬ 1019351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019353 : Nat.Prime 1019353 := by norm_num
theorem hc11019353 : (K28Cubic.c1 : ZMod 1019353) ≠ 0 := by decide
theorem hpExp1019353 : ¬ 1019353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019377 : Nat.Prime 1019377 := by norm_num
theorem hc11019377 : (K28Cubic.c1 : ZMod 1019377) ≠ 0 := by decide
theorem hpExp1019377 : ¬ 1019377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019399 : Nat.Prime 1019399 := by norm_num
theorem hc11019399 : (K28Cubic.c1 : ZMod 1019399) ≠ 0 := by decide
theorem hpExp1019399 : ¬ 1019399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019453 : Nat.Prime 1019453 := by norm_num
theorem hc11019453 : (K28Cubic.c1 : ZMod 1019453) ≠ 0 := by decide
theorem hpExp1019453 : ¬ 1019453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019471 : Nat.Prime 1019471 := by norm_num
theorem hc11019471 : (K28Cubic.c1 : ZMod 1019471) ≠ 0 := by decide
theorem hpExp1019471 : ¬ 1019471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019479 : Nat.Prime 1019479 := by norm_num
theorem hc11019479 : (K28Cubic.c1 : ZMod 1019479) ≠ 0 := by decide
theorem hpExp1019479 : ¬ 1019479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019503 : Nat.Prime 1019503 := by norm_num
theorem hc11019503 : (K28Cubic.c1 : ZMod 1019503) ≠ 0 := by decide
theorem hpExp1019503 : ¬ 1019503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019531 : Nat.Prime 1019531 := by norm_num
theorem hc11019531 : (K28Cubic.c1 : ZMod 1019531) ≠ 0 := by decide
theorem hpExp1019531 : ¬ 1019531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019533 : Nat.Prime 1019533 := by norm_num
theorem hc11019533 : (K28Cubic.c1 : ZMod 1019533) ≠ 0 := by decide
theorem hpExp1019533 : ¬ 1019533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019563 : Nat.Prime 1019563 := by norm_num
theorem hc11019563 : (K28Cubic.c1 : ZMod 1019563) ≠ 0 := by decide
theorem hpExp1019563 : ¬ 1019563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019639 : Nat.Prime 1019639 := by norm_num
theorem hc11019639 : (K28Cubic.c1 : ZMod 1019639) ≠ 0 := by decide
theorem hpExp1019639 : ¬ 1019639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019657 : Nat.Prime 1019657 := by norm_num
theorem hc11019657 : (K28Cubic.c1 : ZMod 1019657) ≠ 0 := by decide
theorem hpExp1019657 : ¬ 1019657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019663 : Nat.Prime 1019663 := by norm_num
theorem hc11019663 : (K28Cubic.c1 : ZMod 1019663) ≠ 0 := by decide
theorem hpExp1019663 : ¬ 1019663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019687 : Nat.Prime 1019687 := by norm_num
theorem hc11019687 : (K28Cubic.c1 : ZMod 1019687) ≠ 0 := by decide
theorem hpExp1019687 : ¬ 1019687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019693 : Nat.Prime 1019693 := by norm_num
theorem hc11019693 : (K28Cubic.c1 : ZMod 1019693) ≠ 0 := by decide
theorem hpExp1019693 : ¬ 1019693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019699 : Nat.Prime 1019699 := by norm_num
theorem hc11019699 : (K28Cubic.c1 : ZMod 1019699) ≠ 0 := by decide
theorem hpExp1019699 : ¬ 1019699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019717 : Nat.Prime 1019717 := by norm_num
theorem hc11019717 : (K28Cubic.c1 : ZMod 1019717) ≠ 0 := by decide
theorem hpExp1019717 : ¬ 1019717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019731 : Nat.Prime 1019731 := by norm_num
theorem hc11019731 : (K28Cubic.c1 : ZMod 1019731) ≠ 0 := by decide
theorem hpExp1019731 : ¬ 1019731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019741 : Nat.Prime 1019741 := by norm_num
theorem hc11019741 : (K28Cubic.c1 : ZMod 1019741) ≠ 0 := by decide
theorem hpExp1019741 : ¬ 1019741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019771 : Nat.Prime 1019771 := by norm_num
theorem hc11019771 : (K28Cubic.c1 : ZMod 1019771) ≠ 0 := by decide
theorem hpExp1019771 : ¬ 1019771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019783 : Nat.Prime 1019783 := by norm_num
theorem hc11019783 : (K28Cubic.c1 : ZMod 1019783) ≠ 0 := by decide
theorem hpExp1019783 : ¬ 1019783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019819 : Nat.Prime 1019819 := by norm_num
theorem hc11019819 : (K28Cubic.c1 : ZMod 1019819) ≠ 0 := by decide
theorem hpExp1019819 : ¬ 1019819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019827 : Nat.Prime 1019827 := by norm_num
theorem hc11019827 : (K28Cubic.c1 : ZMod 1019827) ≠ 0 := by decide
theorem hpExp1019827 : ¬ 1019827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019839 : Nat.Prime 1019839 := by norm_num
theorem hc11019839 : (K28Cubic.c1 : ZMod 1019839) ≠ 0 := by decide
theorem hpExp1019839 : ¬ 1019839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019849 : Nat.Prime 1019849 := by norm_num
theorem hc11019849 : (K28Cubic.c1 : ZMod 1019849) ≠ 0 := by decide
theorem hpExp1019849 : ¬ 1019849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019857 : Nat.Prime 1019857 := by norm_num
theorem hc11019857 : (K28Cubic.c1 : ZMod 1019857) ≠ 0 := by decide
theorem hpExp1019857 : ¬ 1019857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019861 : Nat.Prime 1019861 := by norm_num
theorem hc11019861 : (K28Cubic.c1 : ZMod 1019861) ≠ 0 := by decide
theorem hpExp1019861 : ¬ 1019861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019873 : Nat.Prime 1019873 := by norm_num
theorem hc11019873 : (K28Cubic.c1 : ZMod 1019873) ≠ 0 := by decide
theorem hpExp1019873 : ¬ 1019873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019903 : Nat.Prime 1019903 := by norm_num
theorem hc11019903 : (K28Cubic.c1 : ZMod 1019903) ≠ 0 := by decide
theorem hpExp1019903 : ¬ 1019903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1019971 : Nat.Prime 1019971 := by norm_num
theorem hc11019971 : (K28Cubic.c1 : ZMod 1019971) ≠ 0 := by decide
theorem hpExp1019971 : ¬ 1019971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020001 : Nat.Prime 1020001 := by norm_num
theorem hc11020001 : (K28Cubic.c1 : ZMod 1020001) ≠ 0 := by decide
theorem hpExp1020001 : ¬ 1020001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020011 : Nat.Prime 1020011 := by norm_num
theorem hc11020011 : (K28Cubic.c1 : ZMod 1020011) ≠ 0 := by decide
theorem hpExp1020011 : ¬ 1020011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020013 : Nat.Prime 1020013 := by norm_num
theorem hc11020013 : (K28Cubic.c1 : ZMod 1020013) ≠ 0 := by decide
theorem hpExp1020013 : ¬ 1020013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020023 : Nat.Prime 1020023 := by norm_num
theorem hc11020023 : (K28Cubic.c1 : ZMod 1020023) ≠ 0 := by decide
theorem hpExp1020023 : ¬ 1020023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020043 : Nat.Prime 1020043 := by norm_num
theorem hc11020043 : (K28Cubic.c1 : ZMod 1020043) ≠ 0 := by decide
theorem hpExp1020043 : ¬ 1020043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020059 : Nat.Prime 1020059 := by norm_num
theorem hc11020059 : (K28Cubic.c1 : ZMod 1020059) ≠ 0 := by decide
theorem hpExp1020059 : ¬ 1020059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020077 : Nat.Prime 1020077 := by norm_num
theorem hc11020077 : (K28Cubic.c1 : ZMod 1020077) ≠ 0 := by decide
theorem hpExp1020077 : ¬ 1020077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020079 : Nat.Prime 1020079 := by norm_num
theorem hc11020079 : (K28Cubic.c1 : ZMod 1020079) ≠ 0 := by decide
theorem hpExp1020079 : ¬ 1020079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020101 : Nat.Prime 1020101 := by norm_num
theorem hc11020101 : (K28Cubic.c1 : ZMod 1020101) ≠ 0 := by decide
theorem hpExp1020101 : ¬ 1020101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020109 : Nat.Prime 1020109 := by norm_num
theorem hc11020109 : (K28Cubic.c1 : ZMod 1020109) ≠ 0 := by decide
theorem hpExp1020109 : ¬ 1020109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020113 : Nat.Prime 1020113 := by norm_num
theorem hc11020113 : (K28Cubic.c1 : ZMod 1020113) ≠ 0 := by decide
theorem hpExp1020113 : ¬ 1020113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020137 : Nat.Prime 1020137 := by norm_num
theorem hc11020137 : (K28Cubic.c1 : ZMod 1020137) ≠ 0 := by decide
theorem hpExp1020137 : ¬ 1020137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020157 : Nat.Prime 1020157 := by norm_num
theorem hc11020157 : (K28Cubic.c1 : ZMod 1020157) ≠ 0 := by decide
theorem hpExp1020157 : ¬ 1020157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020223 : Nat.Prime 1020223 := by norm_num
theorem hc11020223 : (K28Cubic.c1 : ZMod 1020223) ≠ 0 := by decide
theorem hpExp1020223 : ¬ 1020223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020233 : Nat.Prime 1020233 := by norm_num
theorem hc11020233 : (K28Cubic.c1 : ZMod 1020233) ≠ 0 := by decide
theorem hpExp1020233 : ¬ 1020233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020329 : Nat.Prime 1020329 := by norm_num
theorem hc11020329 : (K28Cubic.c1 : ZMod 1020329) ≠ 0 := by decide
theorem hpExp1020329 : ¬ 1020329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1020337 : Nat.Prime 1020337 := by norm_num
theorem hc11020337 : (K28Cubic.c1 : ZMod 1020337) ≠ 0 := by decide
theorem hpExp1020337 : ¬ 1020337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1020337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block79616

/-- Raw-root certificates 79616 through 79871; original columns are stored explicitly. -/
def cert79616 : Fin 256 → RootCert := ![
  { original := ⟨79633, by norm_num⟩, p := 1016401, hp := Block79616.hp1016401, r := 652336, t := 924608, hrt := by decide, hc1 := Block79616.hc11016401, hpExp := Block79616.hpExp1016401, ht := by decide },
  { original := ⟨79634, by norm_num⟩, p := 1016401, hp := Block79616.hp1016401, r := 742992, t := 527492, hrt := by decide, hc1 := Block79616.hc11016401, hpExp := Block79616.hpExp1016401, ht := by decide },
  { original := ⟨79635, by norm_num⟩, p := 1016401, hp := Block79616.hp1016401, r := 930892, t := 580702, hrt := by decide, hc1 := Block79616.hc11016401, hpExp := Block79616.hpExp1016401, ht := by decide },
  { original := ⟨79636, by norm_num⟩, p := 1016453, hp := Block79616.hp1016453, r := 791342, t := 854385, hrt := by decide, hc1 := Block79616.hc11016453, hpExp := Block79616.hpExp1016453, ht := by decide },
  { original := ⟨79637, by norm_num⟩, p := 1016527, hp := Block79616.hp1016527, r := 242671, t := 381705, hrt := by decide, hc1 := Block79616.hc11016527, hpExp := Block79616.hpExp1016527, ht := by decide },
  { original := ⟨79638, by norm_num⟩, p := 1016527, hp := Block79616.hp1016527, r := 815983, t := 711007, hrt := by decide, hc1 := Block79616.hc11016527, hpExp := Block79616.hpExp1016527, ht := by decide },
  { original := ⟨79639, by norm_num⟩, p := 1016527, hp := Block79616.hp1016527, r := 875915, t := 940342, hrt := by decide, hc1 := Block79616.hc11016527, hpExp := Block79616.hpExp1016527, ht := by decide },
  { original := ⟨79640, by norm_num⟩, p := 1016567, hp := Block79616.hp1016567, r := 216368, t := 871849, hrt := by decide, hc1 := Block79616.hc11016567, hpExp := Block79616.hpExp1016567, ht := by decide },
  { original := ⟨79641, by norm_num⟩, p := 1016573, hp := Block79616.hp1016573, r := 1012269, t := 975383, hrt := by decide, hc1 := Block79616.hc11016573, hpExp := Block79616.hpExp1016573, ht := by decide },
  { original := ⟨79642, by norm_num⟩, p := 1016597, hp := Block79616.hp1016597, r := 177113, t := 557972, hrt := by decide, hc1 := Block79616.hc11016597, hpExp := Block79616.hpExp1016597, ht := by decide },
  { original := ⟨79643, by norm_num⟩, p := 1016599, hp := Block79616.hp1016599, r := 508554, t := 291977, hrt := by decide, hc1 := Block79616.hc11016599, hpExp := Block79616.hpExp1016599, ht := by decide },
  { original := ⟨79644, by norm_num⟩, p := 1016611, hp := Block79616.hp1016611, r := 322232, t := 180089, hrt := by decide, hc1 := Block79616.hc11016611, hpExp := Block79616.hpExp1016611, ht := by decide },
  { original := ⟨79645, by norm_num⟩, p := 1016611, hp := Block79616.hp1016611, r := 765034, t := 118108, hrt := by decide, hc1 := Block79616.hc11016611, hpExp := Block79616.hpExp1016611, ht := by decide },
  { original := ⟨79646, by norm_num⟩, p := 1016611, hp := Block79616.hp1016611, r := 932197, t := 718414, hrt := by decide, hc1 := Block79616.hc11016611, hpExp := Block79616.hpExp1016611, ht := by decide },
  { original := ⟨79647, by norm_num⟩, p := 1016621, hp := Block79616.hp1016621, r := 694946, t := 698940, hrt := by decide, hc1 := Block79616.hc11016621, hpExp := Block79616.hpExp1016621, ht := by decide },
  { original := ⟨79648, by norm_num⟩, p := 1016641, hp := Block79616.hp1016641, r := 966765, t := 201319, hrt := by decide, hc1 := Block79616.hc11016641, hpExp := Block79616.hpExp1016641, ht := by decide },
  { original := ⟨79649, by norm_num⟩, p := 1016663, hp := Block79616.hp1016663, r := 789892, t := 542706, hrt := by decide, hc1 := Block79616.hc11016663, hpExp := Block79616.hpExp1016663, ht := by decide },
  { original := ⟨79650, by norm_num⟩, p := 1016689, hp := Block79616.hp1016689, r := 68228, t := 923040, hrt := by decide, hc1 := Block79616.hc11016689, hpExp := Block79616.hpExp1016689, ht := by decide },
  { original := ⟨79651, by norm_num⟩, p := 1016689, hp := Block79616.hp1016689, r := 750066, t := 555687, hrt := by decide, hc1 := Block79616.hc11016689, hpExp := Block79616.hpExp1016689, ht := by decide },
  { original := ⟨79652, by norm_num⟩, p := 1016689, hp := Block79616.hp1016689, r := 861874, t := 554651, hrt := by decide, hc1 := Block79616.hc11016689, hpExp := Block79616.hpExp1016689, ht := by decide },
  { original := ⟨79653, by norm_num⟩, p := 1016737, hp := Block79616.hp1016737, r := 920737, t := 949397, hrt := by decide, hc1 := Block79616.hc11016737, hpExp := Block79616.hpExp1016737, ht := by decide },
  { original := ⟨79654, by norm_num⟩, p := 1016749, hp := Block79616.hp1016749, r := 245735, t := 26335, hrt := by decide, hc1 := Block79616.hc11016749, hpExp := Block79616.hpExp1016749, ht := by decide },
  { original := ⟨79655, by norm_num⟩, p := 1016749, hp := Block79616.hp1016749, r := 679397, t := 504643, hrt := by decide, hc1 := Block79616.hc11016749, hpExp := Block79616.hpExp1016749, ht := by decide },
  { original := ⟨79656, by norm_num⟩, p := 1016749, hp := Block79616.hp1016749, r := 901226, t := 485771, hrt := by decide, hc1 := Block79616.hc11016749, hpExp := Block79616.hpExp1016749, ht := by decide },
  { original := ⟨79657, by norm_num⟩, p := 1016773, hp := Block79616.hp1016773, r := 106277, t := 147808, hrt := by decide, hc1 := Block79616.hc11016773, hpExp := Block79616.hpExp1016773, ht := by decide },
  { original := ⟨79658, by norm_num⟩, p := 1016839, hp := Block79616.hp1016839, r := 146098, t := 935446, hrt := by decide, hc1 := Block79616.hc11016839, hpExp := Block79616.hpExp1016839, ht := by decide },
  { original := ⟨79659, by norm_num⟩, p := 1016839, hp := Block79616.hp1016839, r := 458158, t := 510722, hrt := by decide, hc1 := Block79616.hc11016839, hpExp := Block79616.hpExp1016839, ht := by decide },
  { original := ⟨79660, by norm_num⟩, p := 1016839, hp := Block79616.hp1016839, r := 509867, t := 587510, hrt := by decide, hc1 := Block79616.hc11016839, hpExp := Block79616.hpExp1016839, ht := by decide },
  { original := ⟨79661, by norm_num⟩, p := 1016843, hp := Block79616.hp1016843, r := 272736, t := 831669, hrt := by decide, hc1 := Block79616.hc11016843, hpExp := Block79616.hpExp1016843, ht := by decide },
  { original := ⟨79662, by norm_num⟩, p := 1016849, hp := Block79616.hp1016849, r := 80776, t := 26778, hrt := by decide, hc1 := Block79616.hc11016849, hpExp := Block79616.hpExp1016849, ht := by decide },
  { original := ⟨79663, by norm_num⟩, p := 1016879, hp := Block79616.hp1016879, r := 598295, t := 288880, hrt := by decide, hc1 := Block79616.hc11016879, hpExp := Block79616.hpExp1016879, ht := by decide },
  { original := ⟨79664, by norm_num⟩, p := 1016881, hp := Block79616.hp1016881, r := 511135, t := 1016315, hrt := by decide, hc1 := Block79616.hc11016881, hpExp := Block79616.hpExp1016881, ht := by decide },
  { original := ⟨79665, by norm_num⟩, p := 1016881, hp := Block79616.hp1016881, r := 687712, t := 101382, hrt := by decide, hc1 := Block79616.hc11016881, hpExp := Block79616.hpExp1016881, ht := by decide },
  { original := ⟨79666, by norm_num⟩, p := 1016881, hp := Block79616.hp1016881, r := 787050, t := 916065, hrt := by decide, hc1 := Block79616.hc11016881, hpExp := Block79616.hpExp1016881, ht := by decide },
  { original := ⟨79667, by norm_num⟩, p := 1016891, hp := Block79616.hp1016891, r := 174981, t := 608734, hrt := by decide, hc1 := Block79616.hc11016891, hpExp := Block79616.hpExp1016891, ht := by decide },
  { original := ⟨79668, by norm_num⟩, p := 1016929, hp := Block79616.hp1016929, r := 30317, t := 842789, hrt := by decide, hc1 := Block79616.hc11016929, hpExp := Block79616.hpExp1016929, ht := by decide },
  { original := ⟨79669, by norm_num⟩, p := 1016929, hp := Block79616.hp1016929, r := 362420, t := 488203, hrt := by decide, hc1 := Block79616.hc11016929, hpExp := Block79616.hpExp1016929, ht := by decide },
  { original := ⟨79670, by norm_num⟩, p := 1016929, hp := Block79616.hp1016929, r := 526671, t := 702866, hrt := by decide, hc1 := Block79616.hc11016929, hpExp := Block79616.hpExp1016929, ht := by decide },
  { original := ⟨79671, by norm_num⟩, p := 1016971, hp := Block79616.hp1016971, r := 370764, t := 645430, hrt := by decide, hc1 := Block79616.hc11016971, hpExp := Block79616.hpExp1016971, ht := by decide },
  { original := ⟨79672, by norm_num⟩, p := 1016971, hp := Block79616.hp1016971, r := 557915, t := 870431, hrt := by decide, hc1 := Block79616.hc11016971, hpExp := Block79616.hpExp1016971, ht := by decide },
  { original := ⟨79673, by norm_num⟩, p := 1016971, hp := Block79616.hp1016971, r := 998943, t := 518081, hrt := by decide, hc1 := Block79616.hc11016971, hpExp := Block79616.hpExp1016971, ht := by decide },
  { original := ⟨79674, by norm_num⟩, p := 1017007, hp := Block79616.hp1017007, r := 525995, t := 85803, hrt := by decide, hc1 := Block79616.hc11017007, hpExp := Block79616.hpExp1017007, ht := by decide },
  { original := ⟨79675, by norm_num⟩, p := 1017031, hp := Block79616.hp1017031, r := 501994, t := 792412, hrt := by decide, hc1 := Block79616.hc11017031, hpExp := Block79616.hpExp1017031, ht := by decide },
  { original := ⟨79676, by norm_num⟩, p := 1017041, hp := Block79616.hp1017041, r := 83743, t := 706381, hrt := by decide, hc1 := Block79616.hc11017041, hpExp := Block79616.hpExp1017041, ht := by decide },
  { original := ⟨79677, by norm_num⟩, p := 1017077, hp := Block79616.hp1017077, r := 248716, t := 26927, hrt := by decide, hc1 := Block79616.hc11017077, hpExp := Block79616.hpExp1017077, ht := by decide },
  { original := ⟨79678, by norm_num⟩, p := 1017077, hp := Block79616.hp1017077, r := 402504, t := 994140, hrt := by decide, hc1 := Block79616.hc11017077, hpExp := Block79616.hpExp1017077, ht := by decide },
  { original := ⟨79679, by norm_num⟩, p := 1017077, hp := Block79616.hp1017077, r := 890464, t := 1013087, hrt := by decide, hc1 := Block79616.hc11017077, hpExp := Block79616.hpExp1017077, ht := by decide },
  { original := ⟨79680, by norm_num⟩, p := 1017097, hp := Block79616.hp1017097, r := 551215, t := 654470, hrt := by decide, hc1 := Block79616.hc11017097, hpExp := Block79616.hpExp1017097, ht := by decide },
  { original := ⟨79681, by norm_num⟩, p := 1017139, hp := Block79616.hp1017139, r := 166731, t := 742886, hrt := by decide, hc1 := Block79616.hc11017139, hpExp := Block79616.hpExp1017139, ht := by decide },
  { original := ⟨79682, by norm_num⟩, p := 1017173, hp := Block79616.hp1017173, r := 344523, t := 568239, hrt := by decide, hc1 := Block79616.hc11017173, hpExp := Block79616.hpExp1017173, ht := by decide },
  { original := ⟨79683, by norm_num⟩, p := 1017179, hp := Block79616.hp1017179, r := 540176, t := 695984, hrt := by decide, hc1 := Block79616.hc11017179, hpExp := Block79616.hpExp1017179, ht := by decide },
  { original := ⟨79684, by norm_num⟩, p := 1017209, hp := Block79616.hp1017209, r := 11519, t := 590792, hrt := by decide, hc1 := Block79616.hc11017209, hpExp := Block79616.hpExp1017209, ht := by decide },
  { original := ⟨79685, by norm_num⟩, p := 1017209, hp := Block79616.hp1017209, r := 493599, t := 124888, hrt := by decide, hc1 := Block79616.hc11017209, hpExp := Block79616.hpExp1017209, ht := by decide },
  { original := ⟨79686, by norm_num⟩, p := 1017209, hp := Block79616.hp1017209, r := 920368, t := 301529, hrt := by decide, hc1 := Block79616.hc11017209, hpExp := Block79616.hpExp1017209, ht := by decide },
  { original := ⟨79687, by norm_num⟩, p := 1017293, hp := Block79616.hp1017293, r := 795058, t := 428604, hrt := by decide, hc1 := Block79616.hc11017293, hpExp := Block79616.hpExp1017293, ht := by decide },
  { original := ⟨79688, by norm_num⟩, p := 1017299, hp := Block79616.hp1017299, r := 183876, t := 838956, hrt := by decide, hc1 := Block79616.hc11017299, hpExp := Block79616.hpExp1017299, ht := by decide },
  { original := ⟨79689, by norm_num⟩, p := 1017301, hp := Block79616.hp1017301, r := 767142, t := 670798, hrt := by decide, hc1 := Block79616.hc11017301, hpExp := Block79616.hpExp1017301, ht := by decide },
  { original := ⟨79690, by norm_num⟩, p := 1017307, hp := Block79616.hp1017307, r := 780458, t := 467989, hrt := by decide, hc1 := Block79616.hc11017307, hpExp := Block79616.hpExp1017307, ht := by decide },
  { original := ⟨79691, by norm_num⟩, p := 1017311, hp := Block79616.hp1017311, r := 504608, t := 933737, hrt := by decide, hc1 := Block79616.hc11017311, hpExp := Block79616.hpExp1017311, ht := by decide },
  { original := ⟨79692, by norm_num⟩, p := 1017311, hp := Block79616.hp1017311, r := 598848, t := 741392, hrt := by decide, hc1 := Block79616.hc11017311, hpExp := Block79616.hpExp1017311, ht := by decide },
  { original := ⟨79693, by norm_num⟩, p := 1017311, hp := Block79616.hp1017311, r := 941880, t := 359493, hrt := by decide, hc1 := Block79616.hc11017311, hpExp := Block79616.hpExp1017311, ht := by decide },
  { original := ⟨79694, by norm_num⟩, p := 1017323, hp := Block79616.hp1017323, r := 855131, t := 67476, hrt := by decide, hc1 := Block79616.hc11017323, hpExp := Block79616.hpExp1017323, ht := by decide },
  { original := ⟨79695, by norm_num⟩, p := 1017329, hp := Block79616.hp1017329, r := 220625, t := 273787, hrt := by decide, hc1 := Block79616.hc11017329, hpExp := Block79616.hpExp1017329, ht := by decide },
  { original := ⟨79696, by norm_num⟩, p := 1017353, hp := Block79616.hp1017353, r := 303774, t := 865895, hrt := by decide, hc1 := Block79616.hc11017353, hpExp := Block79616.hpExp1017353, ht := by decide },
  { original := ⟨79697, by norm_num⟩, p := 1017353, hp := Block79616.hp1017353, r := 694159, t := 670494, hrt := by decide, hc1 := Block79616.hc11017353, hpExp := Block79616.hpExp1017353, ht := by decide },
  { original := ⟨79698, by norm_num⟩, p := 1017353, hp := Block79616.hp1017353, r := 845266, t := 498317, hrt := by decide, hc1 := Block79616.hc11017353, hpExp := Block79616.hpExp1017353, ht := by decide },
  { original := ⟨79699, by norm_num⟩, p := 1017361, hp := Block79616.hp1017361, r := 400584, t := 459373, hrt := by decide, hc1 := Block79616.hc11017361, hpExp := Block79616.hpExp1017361, ht := by decide },
  { original := ⟨79700, by norm_num⟩, p := 1017437, hp := Block79616.hp1017437, r := 161412, t := 153345, hrt := by decide, hc1 := Block79616.hc11017437, hpExp := Block79616.hpExp1017437, ht := by decide },
  { original := ⟨79701, by norm_num⟩, p := 1017439, hp := Block79616.hp1017439, r := 810646, t := 968524, hrt := by decide, hc1 := Block79616.hc11017439, hpExp := Block79616.hpExp1017439, ht := by decide },
  { original := ⟨79702, by norm_num⟩, p := 1017449, hp := Block79616.hp1017449, r := 220612, t := 852931, hrt := by decide, hc1 := Block79616.hc11017449, hpExp := Block79616.hpExp1017449, ht := by decide },
  { original := ⟨79703, by norm_num⟩, p := 1017473, hp := Block79616.hp1017473, r := 679760, t := 372808, hrt := by decide, hc1 := Block79616.hc11017473, hpExp := Block79616.hpExp1017473, ht := by decide },
  { original := ⟨79704, by norm_num⟩, p := 1017479, hp := Block79616.hp1017479, r := 410141, t := 683245, hrt := by decide, hc1 := Block79616.hc11017479, hpExp := Block79616.hpExp1017479, ht := by decide },
  { original := ⟨79705, by norm_num⟩, p := 1017539, hp := Block79616.hp1017539, r := 948983, t := 778773, hrt := by decide, hc1 := Block79616.hc11017539, hpExp := Block79616.hpExp1017539, ht := by decide },
  { original := ⟨79706, by norm_num⟩, p := 1017551, hp := Block79616.hp1017551, r := 514754, t := 987039, hrt := by decide, hc1 := Block79616.hc11017551, hpExp := Block79616.hpExp1017551, ht := by decide },
  { original := ⟨79707, by norm_num⟩, p := 1017553, hp := Block79616.hp1017553, r := 519368, t := 56348, hrt := by decide, hc1 := Block79616.hc11017553, hpExp := Block79616.hpExp1017553, ht := by decide },
  { original := ⟨79708, by norm_num⟩, p := 1017559, hp := Block79616.hp1017559, r := 123221, t := 541367, hrt := by decide, hc1 := Block79616.hc11017559, hpExp := Block79616.hpExp1017559, ht := by decide },
  { original := ⟨79709, by norm_num⟩, p := 1017607, hp := Block79616.hp1017607, r := 236466, t := 440164, hrt := by decide, hc1 := Block79616.hc11017607, hpExp := Block79616.hpExp1017607, ht := by decide },
  { original := ⟨79710, by norm_num⟩, p := 1017607, hp := Block79616.hp1017607, r := 475211, t := 40469, hrt := by decide, hc1 := Block79616.hc11017607, hpExp := Block79616.hpExp1017607, ht := by decide },
  { original := ⟨79711, by norm_num⟩, p := 1017607, hp := Block79616.hp1017607, r := 955208, t := 536974, hrt := by decide, hc1 := Block79616.hc11017607, hpExp := Block79616.hpExp1017607, ht := by decide },
  { original := ⟨79712, by norm_num⟩, p := 1017623, hp := Block79616.hp1017623, r := 158857, t := 339018, hrt := by decide, hc1 := Block79616.hc11017623, hpExp := Block79616.hpExp1017623, ht := by decide },
  { original := ⟨79713, by norm_num⟩, p := 1017673, hp := Block79616.hp1017673, r := 731808, t := 716892, hrt := by decide, hc1 := Block79616.hc11017673, hpExp := Block79616.hpExp1017673, ht := by decide },
  { original := ⟨79714, by norm_num⟩, p := 1017703, hp := Block79616.hp1017703, r := 476480, t := 122986, hrt := by decide, hc1 := Block79616.hc11017703, hpExp := Block79616.hpExp1017703, ht := by decide },
  { original := ⟨79715, by norm_num⟩, p := 1017719, hp := Block79616.hp1017719, r := 140521, t := 61135, hrt := by decide, hc1 := Block79616.hc11017719, hpExp := Block79616.hpExp1017719, ht := by decide },
  { original := ⟨79716, by norm_num⟩, p := 1017719, hp := Block79616.hp1017719, r := 245580, t := 255694, hrt := by decide, hc1 := Block79616.hc11017719, hpExp := Block79616.hpExp1017719, ht := by decide },
  { original := ⟨79717, by norm_num⟩, p := 1017719, hp := Block79616.hp1017719, r := 538100, t := 700890, hrt := by decide, hc1 := Block79616.hc11017719, hpExp := Block79616.hpExp1017719, ht := by decide },
  { original := ⟨79718, by norm_num⟩, p := 1017721, hp := Block79616.hp1017721, r := 101221, t := 550205, hrt := by decide, hc1 := Block79616.hc11017721, hpExp := Block79616.hpExp1017721, ht := by decide },
  { original := ⟨79719, by norm_num⟩, p := 1017721, hp := Block79616.hp1017721, r := 504783, t := 984644, hrt := by decide, hc1 := Block79616.hc11017721, hpExp := Block79616.hpExp1017721, ht := by decide },
  { original := ⟨79720, by norm_num⟩, p := 1017721, hp := Block79616.hp1017721, r := 879223, t := 500593, hrt := by decide, hc1 := Block79616.hc11017721, hpExp := Block79616.hpExp1017721, ht := by decide },
  { original := ⟨79721, by norm_num⟩, p := 1017749, hp := Block79616.hp1017749, r := 1014838, t := 194477, hrt := by decide, hc1 := Block79616.hc11017749, hpExp := Block79616.hpExp1017749, ht := by decide },
  { original := ⟨79722, by norm_num⟩, p := 1017781, hp := Block79616.hp1017781, r := 889989, t := 280477, hrt := by decide, hc1 := Block79616.hc11017781, hpExp := Block79616.hpExp1017781, ht := by decide },
  { original := ⟨79723, by norm_num⟩, p := 1017787, hp := Block79616.hp1017787, r := 100445, t := 360225, hrt := by decide, hc1 := Block79616.hc11017787, hpExp := Block79616.hpExp1017787, ht := by decide },
  { original := ⟨79724, by norm_num⟩, p := 1017787, hp := Block79616.hp1017787, r := 637878, t := 978364, hrt := by decide, hc1 := Block79616.hc11017787, hpExp := Block79616.hpExp1017787, ht := by decide },
  { original := ⟨79725, by norm_num⟩, p := 1017787, hp := Block79616.hp1017787, r := 986967, t := 696985, hrt := by decide, hc1 := Block79616.hc11017787, hpExp := Block79616.hpExp1017787, ht := by decide },
  { original := ⟨79726, by norm_num⟩, p := 1017799, hp := Block79616.hp1017799, r := 535216, t := 689962, hrt := by decide, hc1 := Block79616.hc11017799, hpExp := Block79616.hpExp1017799, ht := by decide },
  { original := ⟨79727, by norm_num⟩, p := 1017827, hp := Block79616.hp1017827, r := 578995, t := 91766, hrt := by decide, hc1 := Block79616.hc11017827, hpExp := Block79616.hpExp1017827, ht := by decide },
  { original := ⟨79728, by norm_num⟩, p := 1017827, hp := Block79616.hp1017827, r := 749526, t := 714714, hrt := by decide, hc1 := Block79616.hc11017827, hpExp := Block79616.hpExp1017827, ht := by decide },
  { original := ⟨79729, by norm_num⟩, p := 1017827, hp := Block79616.hp1017827, r := 979229, t := 211347, hrt := by decide, hc1 := Block79616.hc11017827, hpExp := Block79616.hpExp1017827, ht := by decide },
  { original := ⟨79730, by norm_num⟩, p := 1017851, hp := Block79616.hp1017851, r := 75818, t := 957047, hrt := by decide, hc1 := Block79616.hc11017851, hpExp := Block79616.hpExp1017851, ht := by decide },
  { original := ⟨79731, by norm_num⟩, p := 1017859, hp := Block79616.hp1017859, r := 940046, t := 145499, hrt := by decide, hc1 := Block79616.hc11017859, hpExp := Block79616.hpExp1017859, ht := by decide },
  { original := ⟨79732, by norm_num⟩, p := 1017881, hp := Block79616.hp1017881, r := 717449, t := 435113, hrt := by decide, hc1 := Block79616.hc11017881, hpExp := Block79616.hpExp1017881, ht := by decide },
  { original := ⟨79733, by norm_num⟩, p := 1017889, hp := Block79616.hp1017889, r := 692597, t := 754051, hrt := by decide, hc1 := Block79616.hc11017889, hpExp := Block79616.hpExp1017889, ht := by decide },
  { original := ⟨79734, by norm_num⟩, p := 1017923, hp := Block79616.hp1017923, r := 718980, t := 528361, hrt := by decide, hc1 := Block79616.hc11017923, hpExp := Block79616.hpExp1017923, ht := by decide },
  { original := ⟨79735, by norm_num⟩, p := 1017953, hp := Block79616.hp1017953, r := 169324, t := 288908, hrt := by decide, hc1 := Block79616.hc11017953, hpExp := Block79616.hpExp1017953, ht := by decide },
  { original := ⟨79736, by norm_num⟩, p := 1017953, hp := Block79616.hp1017953, r := 206349, t := 212309, hrt := by decide, hc1 := Block79616.hc11017953, hpExp := Block79616.hpExp1017953, ht := by decide },
  { original := ⟨79737, by norm_num⟩, p := 1017953, hp := Block79616.hp1017953, r := 954227, t := 516736, hrt := by decide, hc1 := Block79616.hc11017953, hpExp := Block79616.hpExp1017953, ht := by decide },
  { original := ⟨79738, by norm_num⟩, p := 1017997, hp := Block79616.hp1017997, r := 33556, t := 159746, hrt := by decide, hc1 := Block79616.hc11017997, hpExp := Block79616.hpExp1017997, ht := by decide },
  { original := ⟨79739, by norm_num⟩, p := 1018057, hp := Block79616.hp1018057, r := 543999, t := 820052, hrt := by decide, hc1 := Block79616.hc11018057, hpExp := Block79616.hpExp1018057, ht := by decide },
  { original := ⟨79740, by norm_num⟩, p := 1018091, hp := Block79616.hp1018091, r := 748147, t := 746194, hrt := by decide, hc1 := Block79616.hc11018091, hpExp := Block79616.hpExp1018091, ht := by decide },
  { original := ⟨79741, by norm_num⟩, p := 1018097, hp := Block79616.hp1018097, r := 1009567, t := 654617, hrt := by decide, hc1 := Block79616.hc11018097, hpExp := Block79616.hpExp1018097, ht := by decide },
  { original := ⟨79742, by norm_num⟩, p := 1018109, hp := Block79616.hp1018109, r := 259288, t := 749046, hrt := by decide, hc1 := Block79616.hc11018109, hpExp := Block79616.hpExp1018109, ht := by decide },
  { original := ⟨79743, by norm_num⟩, p := 1018123, hp := Block79616.hp1018123, r := 173218, t := 638299, hrt := by decide, hc1 := Block79616.hc11018123, hpExp := Block79616.hpExp1018123, ht := by decide },
  { original := ⟨79744, by norm_num⟩, p := 1018123, hp := Block79616.hp1018123, r := 688667, t := 214456, hrt := by decide, hc1 := Block79616.hc11018123, hpExp := Block79616.hpExp1018123, ht := by decide },
  { original := ⟨79745, by norm_num⟩, p := 1018123, hp := Block79616.hp1018123, r := 703010, t := 165368, hrt := by decide, hc1 := Block79616.hc11018123, hpExp := Block79616.hpExp1018123, ht := by decide },
  { original := ⟨79746, by norm_num⟩, p := 1018201, hp := Block79616.hp1018201, r := 547653, t := 54335, hrt := by decide, hc1 := Block79616.hc11018201, hpExp := Block79616.hpExp1018201, ht := by decide },
  { original := ⟨79747, by norm_num⟩, p := 1018253, hp := Block79616.hp1018253, r := 96209, t := 212389, hrt := by decide, hc1 := Block79616.hc11018253, hpExp := Block79616.hpExp1018253, ht := by decide },
  { original := ⟨79748, by norm_num⟩, p := 1018301, hp := Block79616.hp1018301, r := 77665, t := 286023, hrt := by decide, hc1 := Block79616.hc11018301, hpExp := Block79616.hpExp1018301, ht := by decide },
  { original := ⟨79749, by norm_num⟩, p := 1018301, hp := Block79616.hp1018301, r := 179008, t := 184447, hrt := by decide, hc1 := Block79616.hc11018301, hpExp := Block79616.hpExp1018301, ht := by decide },
  { original := ⟨79750, by norm_num⟩, p := 1018301, hp := Block79616.hp1018301, r := 231413, t := 547831, hrt := by decide, hc1 := Block79616.hc11018301, hpExp := Block79616.hpExp1018301, ht := by decide },
  { original := ⟨79751, by norm_num⟩, p := 1018313, hp := Block79616.hp1018313, r := 318038, t := 586029, hrt := by decide, hc1 := Block79616.hc11018313, hpExp := Block79616.hpExp1018313, ht := by decide },
  { original := ⟨79752, by norm_num⟩, p := 1018357, hp := Block79616.hp1018357, r := 278661, t := 127465, hrt := by decide, hc1 := Block79616.hc11018357, hpExp := Block79616.hpExp1018357, ht := by decide },
  { original := ⟨79753, by norm_num⟩, p := 1018411, hp := Block79616.hp1018411, r := 129726, t := 594174, hrt := by decide, hc1 := Block79616.hc11018411, hpExp := Block79616.hpExp1018411, ht := by decide },
  { original := ⟨79754, by norm_num⟩, p := 1018439, hp := Block79616.hp1018439, r := 166389, t := 538002, hrt := by decide, hc1 := Block79616.hc11018439, hpExp := Block79616.hpExp1018439, ht := by decide },
  { original := ⟨79755, by norm_num⟩, p := 1018439, hp := Block79616.hp1018439, r := 186401, t := 649290, hrt := by decide, hc1 := Block79616.hc11018439, hpExp := Block79616.hpExp1018439, ht := by decide },
  { original := ⟨79756, by norm_num⟩, p := 1018439, hp := Block79616.hp1018439, r := 819894, t := 849586, hrt := by decide, hc1 := Block79616.hc11018439, hpExp := Block79616.hpExp1018439, ht := by decide },
  { original := ⟨79757, by norm_num⟩, p := 1018447, hp := Block79616.hp1018447, r := 215675, t := 609828, hrt := by decide, hc1 := Block79616.hc11018447, hpExp := Block79616.hpExp1018447, ht := by decide },
  { original := ⟨79758, by norm_num⟩, p := 1018447, hp := Block79616.hp1018447, r := 269765, t := 264335, hrt := by decide, hc1 := Block79616.hc11018447, hpExp := Block79616.hpExp1018447, ht := by decide },
  { original := ⟨79759, by norm_num⟩, p := 1018447, hp := Block79616.hp1018447, r := 450604, t := 144284, hrt := by decide, hc1 := Block79616.hc11018447, hpExp := Block79616.hpExp1018447, ht := by decide },
  { original := ⟨79760, by norm_num⟩, p := 1018489, hp := Block79616.hp1018489, r := 595798, t := 890640, hrt := by decide, hc1 := Block79616.hc11018489, hpExp := Block79616.hpExp1018489, ht := by decide },
  { original := ⟨79761, by norm_num⟩, p := 1018513, hp := Block79616.hp1018513, r := 407881, t := 195489, hrt := by decide, hc1 := Block79616.hc11018513, hpExp := Block79616.hpExp1018513, ht := by decide },
  { original := ⟨79762, by norm_num⟩, p := 1018543, hp := Block79616.hp1018543, r := 376480, t := 403397, hrt := by decide, hc1 := Block79616.hc11018543, hpExp := Block79616.hpExp1018543, ht := by decide },
  { original := ⟨79763, by norm_num⟩, p := 1018559, hp := Block79616.hp1018559, r := 657200, t := 135648, hrt := by decide, hc1 := Block79616.hc11018559, hpExp := Block79616.hpExp1018559, ht := by decide },
  { original := ⟨79764, by norm_num⟩, p := 1018643, hp := Block79616.hp1018643, r := 791346, t := 387762, hrt := by decide, hc1 := Block79616.hc11018643, hpExp := Block79616.hpExp1018643, ht := by decide },
  { original := ⟨79765, by norm_num⟩, p := 1018649, hp := Block79616.hp1018649, r := 492384, t := 181704, hrt := by decide, hc1 := Block79616.hc11018649, hpExp := Block79616.hpExp1018649, ht := by decide },
  { original := ⟨79766, by norm_num⟩, p := 1018651, hp := Block79616.hp1018651, r := 981411, t := 587373, hrt := by decide, hc1 := Block79616.hc11018651, hpExp := Block79616.hpExp1018651, ht := by decide },
  { original := ⟨79767, by norm_num⟩, p := 1018679, hp := Block79616.hp1018679, r := 859029, t := 578339, hrt := by decide, hc1 := Block79616.hc11018679, hpExp := Block79616.hpExp1018679, ht := by decide },
  { original := ⟨79768, by norm_num⟩, p := 1018697, hp := Block79616.hp1018697, r := 806473, t := 675526, hrt := by decide, hc1 := Block79616.hc11018697, hpExp := Block79616.hpExp1018697, ht := by decide },
  { original := ⟨79769, by norm_num⟩, p := 1018711, hp := Block79616.hp1018711, r := 400082, t := 663372, hrt := by decide, hc1 := Block79616.hc11018711, hpExp := Block79616.hpExp1018711, ht := by decide },
  { original := ⟨79770, by norm_num⟩, p := 1018729, hp := Block79616.hp1018729, r := 119074, t := 942098, hrt := by decide, hc1 := Block79616.hc11018729, hpExp := Block79616.hpExp1018729, ht := by decide },
  { original := ⟨79771, by norm_num⟩, p := 1018733, hp := Block79616.hp1018733, r := 800991, t := 964417, hrt := by decide, hc1 := Block79616.hc11018733, hpExp := Block79616.hpExp1018733, ht := by decide },
  { original := ⟨79772, by norm_num⟩, p := 1018763, hp := Block79616.hp1018763, r := 67068, t := 905360, hrt := by decide, hc1 := Block79616.hc11018763, hpExp := Block79616.hpExp1018763, ht := by decide },
  { original := ⟨79773, by norm_num⟩, p := 1018763, hp := Block79616.hp1018763, r := 635081, t := 649175, hrt := by decide, hc1 := Block79616.hc11018763, hpExp := Block79616.hpExp1018763, ht := by decide },
  { original := ⟨79774, by norm_num⟩, p := 1018763, hp := Block79616.hp1018763, r := 778369, t := 482991, hrt := by decide, hc1 := Block79616.hc11018763, hpExp := Block79616.hpExp1018763, ht := by decide },
  { original := ⟨79775, by norm_num⟩, p := 1018769, hp := Block79616.hp1018769, r := 219392, t := 677483, hrt := by decide, hc1 := Block79616.hc11018769, hpExp := Block79616.hpExp1018769, ht := by decide },
  { original := ⟨79776, by norm_num⟩, p := 1018777, hp := Block79616.hp1018777, r := 625494, t := 408899, hrt := by decide, hc1 := Block79616.hc11018777, hpExp := Block79616.hpExp1018777, ht := by decide },
  { original := ⟨79777, by norm_num⟩, p := 1018789, hp := Block79616.hp1018789, r := 44664, t := 936467, hrt := by decide, hc1 := Block79616.hc11018789, hpExp := Block79616.hpExp1018789, ht := by decide },
  { original := ⟨79778, by norm_num⟩, p := 1018789, hp := Block79616.hp1018789, r := 440157, t := 529141, hrt := by decide, hc1 := Block79616.hc11018789, hpExp := Block79616.hpExp1018789, ht := by decide },
  { original := ⟨79779, by norm_num⟩, p := 1018789, hp := Block79616.hp1018789, r := 579759, t := 571970, hrt := by decide, hc1 := Block79616.hc11018789, hpExp := Block79616.hpExp1018789, ht := by decide },
  { original := ⟨79780, by norm_num⟩, p := 1018811, hp := Block79616.hp1018811, r := 107217, t := 635755, hrt := by decide, hc1 := Block79616.hc11018811, hpExp := Block79616.hpExp1018811, ht := by decide },
  { original := ⟨79781, by norm_num⟩, p := 1018811, hp := Block79616.hp1018811, r := 443314, t := 13057, hrt := by decide, hc1 := Block79616.hc11018811, hpExp := Block79616.hpExp1018811, ht := by decide },
  { original := ⟨79782, by norm_num⟩, p := 1018811, hp := Block79616.hp1018811, r := 705110, t := 369999, hrt := by decide, hc1 := Block79616.hc11018811, hpExp := Block79616.hpExp1018811, ht := by decide },
  { original := ⟨79783, by norm_num⟩, p := 1018817, hp := Block79616.hp1018817, r := 914701, t := 475771, hrt := by decide, hc1 := Block79616.hc11018817, hpExp := Block79616.hpExp1018817, ht := by decide },
  { original := ⟨79784, by norm_num⟩, p := 1018859, hp := Block79616.hp1018859, r := 871599, t := 928914, hrt := by decide, hc1 := Block79616.hc11018859, hpExp := Block79616.hpExp1018859, ht := by decide },
  { original := ⟨79785, by norm_num⟩, p := 1018873, hp := Block79616.hp1018873, r := 50538, t := 542792, hrt := by decide, hc1 := Block79616.hc11018873, hpExp := Block79616.hpExp1018873, ht := by decide },
  { original := ⟨79786, by norm_num⟩, p := 1018931, hp := Block79616.hp1018931, r := 283426, t := 542950, hrt := by decide, hc1 := Block79616.hc11018931, hpExp := Block79616.hpExp1018931, ht := by decide },
  { original := ⟨79787, by norm_num⟩, p := 1018957, hp := Block79616.hp1018957, r := 31869, t := 172497, hrt := by decide, hc1 := Block79616.hc11018957, hpExp := Block79616.hpExp1018957, ht := by decide },
  { original := ⟨79788, by norm_num⟩, p := 1018957, hp := Block79616.hp1018957, r := 215937, t := 875340, hrt := by decide, hc1 := Block79616.hc11018957, hpExp := Block79616.hpExp1018957, ht := by decide },
  { original := ⟨79789, by norm_num⟩, p := 1018957, hp := Block79616.hp1018957, r := 947244, t := 990077, hrt := by decide, hc1 := Block79616.hc11018957, hpExp := Block79616.hpExp1018957, ht := by decide },
  { original := ⟨79790, by norm_num⟩, p := 1018967, hp := Block79616.hp1018967, r := 88240, t := 345866, hrt := by decide, hc1 := Block79616.hc11018967, hpExp := Block79616.hpExp1018967, ht := by decide },
  { original := ⟨79791, by norm_num⟩, p := 1018967, hp := Block79616.hp1018967, r := 542349, t := 642665, hrt := by decide, hc1 := Block79616.hc11018967, hpExp := Block79616.hpExp1018967, ht := by decide },
  { original := ⟨79792, by norm_num⟩, p := 1018967, hp := Block79616.hp1018967, r := 823954, t := 30436, hrt := by decide, hc1 := Block79616.hc11018967, hpExp := Block79616.hpExp1018967, ht := by decide },
  { original := ⟨79793, by norm_num⟩, p := 1018981, hp := Block79616.hp1018981, r := 364483, t := 792818, hrt := by decide, hc1 := Block79616.hc11018981, hpExp := Block79616.hpExp1018981, ht := by decide },
  { original := ⟨79794, by norm_num⟩, p := 1018987, hp := Block79616.hp1018987, r := 907784, t := 564772, hrt := by decide, hc1 := Block79616.hc11018987, hpExp := Block79616.hpExp1018987, ht := by decide },
  { original := ⟨79795, by norm_num⟩, p := 1018993, hp := Block79616.hp1018993, r := 950945, t := 709464, hrt := by decide, hc1 := Block79616.hc11018993, hpExp := Block79616.hpExp1018993, ht := by decide },
  { original := ⟨79796, by norm_num⟩, p := 1018999, hp := Block79616.hp1018999, r := 472269, t := 669128, hrt := by decide, hc1 := Block79616.hc11018999, hpExp := Block79616.hpExp1018999, ht := by decide },
  { original := ⟨79797, by norm_num⟩, p := 1019023, hp := Block79616.hp1019023, r := 507745, t := 645965, hrt := by decide, hc1 := Block79616.hc11019023, hpExp := Block79616.hpExp1019023, ht := by decide },
  { original := ⟨79798, by norm_num⟩, p := 1019033, hp := Block79616.hp1019033, r := 97037, t := 838490, hrt := by decide, hc1 := Block79616.hc11019033, hpExp := Block79616.hpExp1019033, ht := by decide },
  { original := ⟨79799, by norm_num⟩, p := 1019033, hp := Block79616.hp1019033, r := 908133, t := 26444, hrt := by decide, hc1 := Block79616.hc11019033, hpExp := Block79616.hpExp1019033, ht := by decide },
  { original := ⟨79800, by norm_num⟩, p := 1019033, hp := Block79616.hp1019033, r := 946256, t := 154099, hrt := by decide, hc1 := Block79616.hc11019033, hpExp := Block79616.hpExp1019033, ht := by decide },
  { original := ⟨79801, by norm_num⟩, p := 1019059, hp := Block79616.hp1019059, r := 946898, t := 96422, hrt := by decide, hc1 := Block79616.hc11019059, hpExp := Block79616.hpExp1019059, ht := by decide },
  { original := ⟨79802, by norm_num⟩, p := 1019069, hp := Block79616.hp1019069, r := 368369, t := 342963, hrt := by decide, hc1 := Block79616.hc11019069, hpExp := Block79616.hpExp1019069, ht := by decide },
  { original := ⟨79803, by norm_num⟩, p := 1019071, hp := Block79616.hp1019071, r := 38626, t := 954600, hrt := by decide, hc1 := Block79616.hc11019071, hpExp := Block79616.hpExp1019071, ht := by decide },
  { original := ⟨79804, by norm_num⟩, p := 1019119, hp := Block79616.hp1019119, r := 690245, t := 962580, hrt := by decide, hc1 := Block79616.hc11019119, hpExp := Block79616.hpExp1019119, ht := by decide },
  { original := ⟨79805, by norm_num⟩, p := 1019173, hp := Block79616.hp1019173, r := 379565, t := 780510, hrt := by decide, hc1 := Block79616.hc11019173, hpExp := Block79616.hpExp1019173, ht := by decide },
  { original := ⟨79806, by norm_num⟩, p := 1019177, hp := Block79616.hp1019177, r := 525451, t := 475486, hrt := by decide, hc1 := Block79616.hc11019177, hpExp := Block79616.hpExp1019177, ht := by decide },
  { original := ⟨79807, by norm_num⟩, p := 1019177, hp := Block79616.hp1019177, r := 528796, t := 804324, hrt := by decide, hc1 := Block79616.hc11019177, hpExp := Block79616.hpExp1019177, ht := by decide },
  { original := ⟨79808, by norm_num⟩, p := 1019177, hp := Block79616.hp1019177, r := 998765, t := 758544, hrt := by decide, hc1 := Block79616.hc11019177, hpExp := Block79616.hpExp1019177, ht := by decide },
  { original := ⟨79809, by norm_num⟩, p := 1019197, hp := Block79616.hp1019197, r := 251969, t := 649173, hrt := by decide, hc1 := Block79616.hc11019197, hpExp := Block79616.hpExp1019197, ht := by decide },
  { original := ⟨79810, by norm_num⟩, p := 1019209, hp := Block79616.hp1019209, r := 689082, t := 623586, hrt := by decide, hc1 := Block79616.hc11019209, hpExp := Block79616.hpExp1019209, ht := by decide },
  { original := ⟨79811, by norm_num⟩, p := 1019257, hp := Block79616.hp1019257, r := 3746, t := 555641, hrt := by decide, hc1 := Block79616.hc11019257, hpExp := Block79616.hpExp1019257, ht := by decide },
  { original := ⟨79812, by norm_num⟩, p := 1019261, hp := Block79616.hp1019261, r := 11698, t := 451171, hrt := by decide, hc1 := Block79616.hc11019261, hpExp := Block79616.hpExp1019261, ht := by decide },
  { original := ⟨79813, by norm_num⟩, p := 1019267, hp := Block79616.hp1019267, r := 482232, t := 251542, hrt := by decide, hc1 := Block79616.hc11019267, hpExp := Block79616.hpExp1019267, ht := by decide },
  { original := ⟨79814, by norm_num⟩, p := 1019273, hp := Block79616.hp1019273, r := 816213, t := 982685, hrt := by decide, hc1 := Block79616.hc11019273, hpExp := Block79616.hpExp1019273, ht := by decide },
  { original := ⟨79815, by norm_num⟩, p := 1019351, hp := Block79616.hp1019351, r := 806096, t := 99734, hrt := by decide, hc1 := Block79616.hc11019351, hpExp := Block79616.hpExp1019351, ht := by decide },
  { original := ⟨79816, by norm_num⟩, p := 1019353, hp := Block79616.hp1019353, r := 31039, t := 408743, hrt := by decide, hc1 := Block79616.hc11019353, hpExp := Block79616.hpExp1019353, ht := by decide },
  { original := ⟨79817, by norm_num⟩, p := 1019353, hp := Block79616.hp1019353, r := 455481, t := 294374, hrt := by decide, hc1 := Block79616.hc11019353, hpExp := Block79616.hpExp1019353, ht := by decide },
  { original := ⟨79818, by norm_num⟩, p := 1019353, hp := Block79616.hp1019353, r := 995956, t := 316236, hrt := by decide, hc1 := Block79616.hc11019353, hpExp := Block79616.hpExp1019353, ht := by decide },
  { original := ⟨79819, by norm_num⟩, p := 1019377, hp := Block79616.hp1019377, r := 337801, t := 58899, hrt := by decide, hc1 := Block79616.hc11019377, hpExp := Block79616.hpExp1019377, ht := by decide },
  { original := ⟨79820, by norm_num⟩, p := 1019399, hp := Block79616.hp1019399, r := 674944, t := 908364, hrt := by decide, hc1 := Block79616.hc11019399, hpExp := Block79616.hpExp1019399, ht := by decide },
  { original := ⟨79821, by norm_num⟩, p := 1019453, hp := Block79616.hp1019453, r := 289631, t := 726868, hrt := by decide, hc1 := Block79616.hc11019453, hpExp := Block79616.hpExp1019453, ht := by decide },
  { original := ⟨79822, by norm_num⟩, p := 1019471, hp := Block79616.hp1019471, r := 376511, t := 683721, hrt := by decide, hc1 := Block79616.hc11019471, hpExp := Block79616.hpExp1019471, ht := by decide },
  { original := ⟨79823, by norm_num⟩, p := 1019471, hp := Block79616.hp1019471, r := 581964, t := 146065, hrt := by decide, hc1 := Block79616.hc11019471, hpExp := Block79616.hpExp1019471, ht := by decide },
  { original := ⟨79824, by norm_num⟩, p := 1019471, hp := Block79616.hp1019471, r := 805309, t := 189685, hrt := by decide, hc1 := Block79616.hc11019471, hpExp := Block79616.hpExp1019471, ht := by decide },
  { original := ⟨79825, by norm_num⟩, p := 1019479, hp := Block79616.hp1019479, r := 337118, t := 45243, hrt := by decide, hc1 := Block79616.hc11019479, hpExp := Block79616.hpExp1019479, ht := by decide },
  { original := ⟨79826, by norm_num⟩, p := 1019503, hp := Block79616.hp1019503, r := 230799, t := 534932, hrt := by decide, hc1 := Block79616.hc11019503, hpExp := Block79616.hpExp1019503, ht := by decide },
  { original := ⟨79827, by norm_num⟩, p := 1019531, hp := Block79616.hp1019531, r := 404025, t := 706828, hrt := by decide, hc1 := Block79616.hc11019531, hpExp := Block79616.hpExp1019531, ht := by decide },
  { original := ⟨79828, by norm_num⟩, p := 1019533, hp := Block79616.hp1019533, r := 163917, t := 311307, hrt := by decide, hc1 := Block79616.hc11019533, hpExp := Block79616.hpExp1019533, ht := by decide },
  { original := ⟨79829, by norm_num⟩, p := 1019533, hp := Block79616.hp1019533, r := 179817, t := 698915, hrt := by decide, hc1 := Block79616.hc11019533, hpExp := Block79616.hpExp1019533, ht := by decide },
  { original := ⟨79830, by norm_num⟩, p := 1019533, hp := Block79616.hp1019533, r := 821061, t := 9311, hrt := by decide, hc1 := Block79616.hc11019533, hpExp := Block79616.hpExp1019533, ht := by decide },
  { original := ⟨79831, by norm_num⟩, p := 1019563, hp := Block79616.hp1019563, r := 946452, t := 170782, hrt := by decide, hc1 := Block79616.hc11019563, hpExp := Block79616.hpExp1019563, ht := by decide },
  { original := ⟨79832, by norm_num⟩, p := 1019639, hp := Block79616.hp1019639, r := 61196, t := 95119, hrt := by decide, hc1 := Block79616.hc11019639, hpExp := Block79616.hpExp1019639, ht := by decide },
  { original := ⟨79833, by norm_num⟩, p := 1019639, hp := Block79616.hp1019639, r := 709885, t := 1010129, hrt := by decide, hc1 := Block79616.hc11019639, hpExp := Block79616.hpExp1019639, ht := by decide },
  { original := ⟨79834, by norm_num⟩, p := 1019639, hp := Block79616.hp1019639, r := 878525, t := 934030, hrt := by decide, hc1 := Block79616.hc11019639, hpExp := Block79616.hpExp1019639, ht := by decide },
  { original := ⟨79835, by norm_num⟩, p := 1019657, hp := Block79616.hp1019657, r := 13753, t := 837769, hrt := by decide, hc1 := Block79616.hc11019657, hpExp := Block79616.hpExp1019657, ht := by decide },
  { original := ⟨79836, by norm_num⟩, p := 1019663, hp := Block79616.hp1019663, r := 102737, t := 281098, hrt := by decide, hc1 := Block79616.hc11019663, hpExp := Block79616.hpExp1019663, ht := by decide },
  { original := ⟨79837, by norm_num⟩, p := 1019663, hp := Block79616.hp1019663, r := 141889, t := 975484, hrt := by decide, hc1 := Block79616.hc11019663, hpExp := Block79616.hpExp1019663, ht := by decide },
  { original := ⟨79838, by norm_num⟩, p := 1019663, hp := Block79616.hp1019663, r := 997550, t := 782744, hrt := by decide, hc1 := Block79616.hc11019663, hpExp := Block79616.hpExp1019663, ht := by decide },
  { original := ⟨79839, by norm_num⟩, p := 1019687, hp := Block79616.hp1019687, r := 215287, t := 317991, hrt := by decide, hc1 := Block79616.hc11019687, hpExp := Block79616.hpExp1019687, ht := by decide },
  { original := ⟨79840, by norm_num⟩, p := 1019687, hp := Block79616.hp1019687, r := 799414, t := 201816, hrt := by decide, hc1 := Block79616.hc11019687, hpExp := Block79616.hpExp1019687, ht := by decide },
  { original := ⟨79841, by norm_num⟩, p := 1019687, hp := Block79616.hp1019687, r := 861497, t := 499880, hrt := by decide, hc1 := Block79616.hc11019687, hpExp := Block79616.hpExp1019687, ht := by decide },
  { original := ⟨79842, by norm_num⟩, p := 1019693, hp := Block79616.hp1019693, r := 48144, t := 491056, hrt := by decide, hc1 := Block79616.hc11019693, hpExp := Block79616.hpExp1019693, ht := by decide },
  { original := ⟨79843, by norm_num⟩, p := 1019699, hp := Block79616.hp1019699, r := 860964, t := 523376, hrt := by decide, hc1 := Block79616.hc11019699, hpExp := Block79616.hpExp1019699, ht := by decide },
  { original := ⟨79844, by norm_num⟩, p := 1019717, hp := Block79616.hp1019717, r := 435860, t := 751902, hrt := by decide, hc1 := Block79616.hc11019717, hpExp := Block79616.hpExp1019717, ht := by decide },
  { original := ⟨79845, by norm_num⟩, p := 1019717, hp := Block79616.hp1019717, r := 806255, t := 643747, hrt := by decide, hc1 := Block79616.hc11019717, hpExp := Block79616.hpExp1019717, ht := by decide },
  { original := ⟨79846, by norm_num⟩, p := 1019717, hp := Block79616.hp1019717, r := 975457, t := 643785, hrt := by decide, hc1 := Block79616.hc11019717, hpExp := Block79616.hpExp1019717, ht := by decide },
  { original := ⟨79847, by norm_num⟩, p := 1019731, hp := Block79616.hp1019731, r := 263153, t := 989462, hrt := by decide, hc1 := Block79616.hc11019731, hpExp := Block79616.hpExp1019731, ht := by decide },
  { original := ⟨79848, by norm_num⟩, p := 1019731, hp := Block79616.hp1019731, r := 578770, t := 156159, hrt := by decide, hc1 := Block79616.hc11019731, hpExp := Block79616.hpExp1019731, ht := by decide },
  { original := ⟨79849, by norm_num⟩, p := 1019731, hp := Block79616.hp1019731, r := 996961, t := 893841, hrt := by decide, hc1 := Block79616.hc11019731, hpExp := Block79616.hpExp1019731, ht := by decide },
  { original := ⟨79850, by norm_num⟩, p := 1019741, hp := Block79616.hp1019741, r := 792756, t := 27276, hrt := by decide, hc1 := Block79616.hc11019741, hpExp := Block79616.hpExp1019741, ht := by decide },
  { original := ⟨79851, by norm_num⟩, p := 1019771, hp := Block79616.hp1019771, r := 34802, t := 931510, hrt := by decide, hc1 := Block79616.hc11019771, hpExp := Block79616.hpExp1019771, ht := by decide },
  { original := ⟨79852, by norm_num⟩, p := 1019783, hp := Block79616.hp1019783, r := 62373, t := 545681, hrt := by decide, hc1 := Block79616.hc11019783, hpExp := Block79616.hpExp1019783, ht := by decide },
  { original := ⟨79853, by norm_num⟩, p := 1019819, hp := Block79616.hp1019819, r := 200129, t := 105809, hrt := by decide, hc1 := Block79616.hc11019819, hpExp := Block79616.hpExp1019819, ht := by decide },
  { original := ⟨79854, by norm_num⟩, p := 1019827, hp := Block79616.hp1019827, r := 149781, t := 848763, hrt := by decide, hc1 := Block79616.hc11019827, hpExp := Block79616.hpExp1019827, ht := by decide },
  { original := ⟨79855, by norm_num⟩, p := 1019839, hp := Block79616.hp1019839, r := 378941, t := 749407, hrt := by decide, hc1 := Block79616.hc11019839, hpExp := Block79616.hpExp1019839, ht := by decide },
  { original := ⟨79856, by norm_num⟩, p := 1019849, hp := Block79616.hp1019849, r := 36109, t := 548907, hrt := by decide, hc1 := Block79616.hc11019849, hpExp := Block79616.hpExp1019849, ht := by decide },
  { original := ⟨79857, by norm_num⟩, p := 1019857, hp := Block79616.hp1019857, r := 604274, t := 614442, hrt := by decide, hc1 := Block79616.hc11019857, hpExp := Block79616.hpExp1019857, ht := by decide },
  { original := ⟨79858, by norm_num⟩, p := 1019861, hp := Block79616.hp1019861, r := 435021, t := 8451, hrt := by decide, hc1 := Block79616.hc11019861, hpExp := Block79616.hpExp1019861, ht := by decide },
  { original := ⟨79859, by norm_num⟩, p := 1019861, hp := Block79616.hp1019861, r := 811415, t := 472520, hrt := by decide, hc1 := Block79616.hc11019861, hpExp := Block79616.hpExp1019861, ht := by decide },
  { original := ⟨79860, by norm_num⟩, p := 1019861, hp := Block79616.hp1019861, r := 876221, t := 538890, hrt := by decide, hc1 := Block79616.hc11019861, hpExp := Block79616.hpExp1019861, ht := by decide },
  { original := ⟨79861, by norm_num⟩, p := 1019873, hp := Block79616.hp1019873, r := 783648, t := 104352, hrt := by decide, hc1 := Block79616.hc11019873, hpExp := Block79616.hpExp1019873, ht := by decide },
  { original := ⟨79862, by norm_num⟩, p := 1019903, hp := Block79616.hp1019903, r := 389098, t := 893507, hrt := by decide, hc1 := Block79616.hc11019903, hpExp := Block79616.hpExp1019903, ht := by decide },
  { original := ⟨79863, by norm_num⟩, p := 1019971, hp := Block79616.hp1019971, r := 31614, t := 823693, hrt := by decide, hc1 := Block79616.hc11019971, hpExp := Block79616.hpExp1019971, ht := by decide },
  { original := ⟨79864, by norm_num⟩, p := 1020001, hp := Block79616.hp1020001, r := 324612, t := 153299, hrt := by decide, hc1 := Block79616.hc11020001, hpExp := Block79616.hpExp1020001, ht := by decide },
  { original := ⟨79865, by norm_num⟩, p := 1020011, hp := Block79616.hp1020011, r := 859588, t := 106684, hrt := by decide, hc1 := Block79616.hc11020011, hpExp := Block79616.hpExp1020011, ht := by decide },
  { original := ⟨79866, by norm_num⟩, p := 1020013, hp := Block79616.hp1020013, r := 764624, t := 349111, hrt := by decide, hc1 := Block79616.hc11020013, hpExp := Block79616.hpExp1020013, ht := by decide },
  { original := ⟨79867, by norm_num⟩, p := 1020023, hp := Block79616.hp1020023, r := 969910, t := 992444, hrt := by decide, hc1 := Block79616.hc11020023, hpExp := Block79616.hpExp1020023, ht := by decide },
  { original := ⟨79868, by norm_num⟩, p := 1020043, hp := Block79616.hp1020043, r := 505603, t := 625870, hrt := by decide, hc1 := Block79616.hc11020043, hpExp := Block79616.hpExp1020043, ht := by decide },
  { original := ⟨79869, by norm_num⟩, p := 1020059, hp := Block79616.hp1020059, r := 782498, t := 921547, hrt := by decide, hc1 := Block79616.hc11020059, hpExp := Block79616.hpExp1020059, ht := by decide },
  { original := ⟨79870, by norm_num⟩, p := 1020077, hp := Block79616.hp1020077, r := 19663, t := 679829, hrt := by decide, hc1 := Block79616.hc11020077, hpExp := Block79616.hpExp1020077, ht := by decide },
  { original := ⟨79871, by norm_num⟩, p := 1020079, hp := Block79616.hp1020079, r := 370384, t := 103454, hrt := by decide, hc1 := Block79616.hc11020079, hpExp := Block79616.hpExp1020079, ht := by decide },
  { original := ⟨79872, by norm_num⟩, p := 1020079, hp := Block79616.hp1020079, r := 714275, t := 930015, hrt := by decide, hc1 := Block79616.hc11020079, hpExp := Block79616.hpExp1020079, ht := by decide },
  { original := ⟨79873, by norm_num⟩, p := 1020079, hp := Block79616.hp1020079, r := 852674, t := 1006689, hrt := by decide, hc1 := Block79616.hc11020079, hpExp := Block79616.hpExp1020079, ht := by decide },
  { original := ⟨79874, by norm_num⟩, p := 1020101, hp := Block79616.hp1020101, r := 248321, t := 31234, hrt := by decide, hc1 := Block79616.hc11020101, hpExp := Block79616.hpExp1020101, ht := by decide },
  { original := ⟨79875, by norm_num⟩, p := 1020101, hp := Block79616.hp1020101, r := 492504, t := 330674, hrt := by decide, hc1 := Block79616.hc11020101, hpExp := Block79616.hpExp1020101, ht := by decide },
  { original := ⟨79876, by norm_num⟩, p := 1020101, hp := Block79616.hp1020101, r := 851848, t := 658193, hrt := by decide, hc1 := Block79616.hc11020101, hpExp := Block79616.hpExp1020101, ht := by decide },
  { original := ⟨79877, by norm_num⟩, p := 1020109, hp := Block79616.hp1020109, r := 56405, t := 319716, hrt := by decide, hc1 := Block79616.hc11020109, hpExp := Block79616.hpExp1020109, ht := by decide },
  { original := ⟨79878, by norm_num⟩, p := 1020113, hp := Block79616.hp1020113, r := 248681, t := 411764, hrt := by decide, hc1 := Block79616.hc11020113, hpExp := Block79616.hpExp1020113, ht := by decide },
  { original := ⟨79879, by norm_num⟩, p := 1020113, hp := Block79616.hp1020113, r := 452897, t := 807244, hrt := by decide, hc1 := Block79616.hc11020113, hpExp := Block79616.hpExp1020113, ht := by decide },
  { original := ⟨79880, by norm_num⟩, p := 1020113, hp := Block79616.hp1020113, r := 557801, t := 821218, hrt := by decide, hc1 := Block79616.hc11020113, hpExp := Block79616.hpExp1020113, ht := by decide },
  { original := ⟨79881, by norm_num⟩, p := 1020137, hp := Block79616.hp1020137, r := 517118, t := 678443, hrt := by decide, hc1 := Block79616.hc11020137, hpExp := Block79616.hpExp1020137, ht := by decide },
  { original := ⟨79882, by norm_num⟩, p := 1020157, hp := Block79616.hp1020157, r := 745424, t := 999835, hrt := by decide, hc1 := Block79616.hc11020157, hpExp := Block79616.hpExp1020157, ht := by decide },
  { original := ⟨79883, by norm_num⟩, p := 1020223, hp := Block79616.hp1020223, r := 249612, t := 438742, hrt := by decide, hc1 := Block79616.hc11020223, hpExp := Block79616.hpExp1020223, ht := by decide },
  { original := ⟨79884, by norm_num⟩, p := 1020233, hp := Block79616.hp1020233, r := 162845, t := 126501, hrt := by decide, hc1 := Block79616.hc11020233, hpExp := Block79616.hpExp1020233, ht := by decide },
  { original := ⟨79885, by norm_num⟩, p := 1020233, hp := Block79616.hp1020233, r := 737561, t := 459766, hrt := by decide, hc1 := Block79616.hc11020233, hpExp := Block79616.hpExp1020233, ht := by decide },
  { original := ⟨79886, by norm_num⟩, p := 1020233, hp := Block79616.hp1020233, r := 768852, t := 433966, hrt := by decide, hc1 := Block79616.hc11020233, hpExp := Block79616.hpExp1020233, ht := by decide },
  { original := ⟨79887, by norm_num⟩, p := 1020329, hp := Block79616.hp1020329, r := 662264, t := 395858, hrt := by decide, hc1 := Block79616.hc11020329, hpExp := Block79616.hpExp1020329, ht := by decide },
  { original := ⟨79888, by norm_num⟩, p := 1020337, hp := Block79616.hp1020337, r := 803013, t := 419323, hrt := by decide, hc1 := Block79616.hc11020337, hpExp := Block79616.hpExp1020337, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime79616 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert79616 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert79616_original : CertSeq 79616 cert79616 := by intro i; fin_cases i <;> rfl

theorem cert79616_rawRoot (i : Fin 256) : rawEval (cert79616 i).p (cert79616 i).r = 0 := by
  exact cert_rawRoot (cert79616 i)

@[simp] theorem prime79616_absNorm (i : Fin 256) :
    (prime79616 i).asIdeal.absNorm = (cert79616 i).p := by
  simp [prime79616]

@[simp] theorem prime79616_inertiaDeg (i : Fin 256) :
    (prime79616 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime79616]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert79616_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert79616_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79616_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79616_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
