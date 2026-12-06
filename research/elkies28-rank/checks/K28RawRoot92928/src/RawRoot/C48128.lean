import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block48128
theorem hp587753 : Nat.Prime 587753 := by norm_num
theorem hc1587753 : (K28Cubic.c1 : ZMod 587753) ≠ 0 := by decide
theorem hpExp587753 : ¬ 587753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587771 : Nat.Prime 587771 := by norm_num
theorem hc1587771 : (K28Cubic.c1 : ZMod 587771) ≠ 0 := by decide
theorem hpExp587771 : ¬ 587771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587773 : Nat.Prime 587773 := by norm_num
theorem hc1587773 : (K28Cubic.c1 : ZMod 587773) ≠ 0 := by decide
theorem hpExp587773 : ¬ 587773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587789 : Nat.Prime 587789 := by norm_num
theorem hc1587789 : (K28Cubic.c1 : ZMod 587789) ≠ 0 := by decide
theorem hpExp587789 : ¬ 587789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587813 : Nat.Prime 587813 := by norm_num
theorem hc1587813 : (K28Cubic.c1 : ZMod 587813) ≠ 0 := by decide
theorem hpExp587813 : ¬ 587813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587833 : Nat.Prime 587833 := by norm_num
theorem hc1587833 : (K28Cubic.c1 : ZMod 587833) ≠ 0 := by decide
theorem hpExp587833 : ¬ 587833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587849 : Nat.Prime 587849 := by norm_num
theorem hc1587849 : (K28Cubic.c1 : ZMod 587849) ≠ 0 := by decide
theorem hpExp587849 : ¬ 587849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587863 : Nat.Prime 587863 := by norm_num
theorem hc1587863 : (K28Cubic.c1 : ZMod 587863) ≠ 0 := by decide
theorem hpExp587863 : ¬ 587863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587887 : Nat.Prime 587887 := by norm_num
theorem hc1587887 : (K28Cubic.c1 : ZMod 587887) ≠ 0 := by decide
theorem hpExp587887 : ¬ 587887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587891 : Nat.Prime 587891 := by norm_num
theorem hc1587891 : (K28Cubic.c1 : ZMod 587891) ≠ 0 := by decide
theorem hpExp587891 : ¬ 587891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587897 : Nat.Prime 587897 := by norm_num
theorem hc1587897 : (K28Cubic.c1 : ZMod 587897) ≠ 0 := by decide
theorem hpExp587897 : ¬ 587897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587947 : Nat.Prime 587947 := by norm_num
theorem hc1587947 : (K28Cubic.c1 : ZMod 587947) ≠ 0 := by decide
theorem hpExp587947 : ¬ 587947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587959 : Nat.Prime 587959 := by norm_num
theorem hc1587959 : (K28Cubic.c1 : ZMod 587959) ≠ 0 := by decide
theorem hpExp587959 : ¬ 587959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587969 : Nat.Prime 587969 := by norm_num
theorem hc1587969 : (K28Cubic.c1 : ZMod 587969) ≠ 0 := by decide
theorem hpExp587969 : ¬ 587969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587971 : Nat.Prime 587971 := by norm_num
theorem hc1587971 : (K28Cubic.c1 : ZMod 587971) ≠ 0 := by decide
theorem hpExp587971 : ¬ 587971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587987 : Nat.Prime 587987 := by norm_num
theorem hc1587987 : (K28Cubic.c1 : ZMod 587987) ≠ 0 := by decide
theorem hpExp587987 : ¬ 587987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587989 : Nat.Prime 587989 := by norm_num
theorem hc1587989 : (K28Cubic.c1 : ZMod 587989) ≠ 0 := by decide
theorem hpExp587989 : ¬ 587989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587999 : Nat.Prime 587999 := by norm_num
theorem hc1587999 : (K28Cubic.c1 : ZMod 587999) ≠ 0 := by decide
theorem hpExp587999 : ¬ 587999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588037 : Nat.Prime 588037 := by norm_num
theorem hc1588037 : (K28Cubic.c1 : ZMod 588037) ≠ 0 := by decide
theorem hpExp588037 : ¬ 588037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588043 : Nat.Prime 588043 := by norm_num
theorem hc1588043 : (K28Cubic.c1 : ZMod 588043) ≠ 0 := by decide
theorem hpExp588043 : ¬ 588043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588079 : Nat.Prime 588079 := by norm_num
theorem hc1588079 : (K28Cubic.c1 : ZMod 588079) ≠ 0 := by decide
theorem hpExp588079 : ¬ 588079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588113 : Nat.Prime 588113 := by norm_num
theorem hc1588113 : (K28Cubic.c1 : ZMod 588113) ≠ 0 := by decide
theorem hpExp588113 : ¬ 588113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588131 : Nat.Prime 588131 := by norm_num
theorem hc1588131 : (K28Cubic.c1 : ZMod 588131) ≠ 0 := by decide
theorem hpExp588131 : ¬ 588131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588151 : Nat.Prime 588151 := by norm_num
theorem hc1588151 : (K28Cubic.c1 : ZMod 588151) ≠ 0 := by decide
theorem hpExp588151 : ¬ 588151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588169 : Nat.Prime 588169 := by norm_num
theorem hc1588169 : (K28Cubic.c1 : ZMod 588169) ≠ 0 := by decide
theorem hpExp588169 : ¬ 588169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588173 : Nat.Prime 588173 := by norm_num
theorem hc1588173 : (K28Cubic.c1 : ZMod 588173) ≠ 0 := by decide
theorem hpExp588173 : ¬ 588173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588199 : Nat.Prime 588199 := by norm_num
theorem hc1588199 : (K28Cubic.c1 : ZMod 588199) ≠ 0 := by decide
theorem hpExp588199 : ¬ 588199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588229 : Nat.Prime 588229 := by norm_num
theorem hc1588229 : (K28Cubic.c1 : ZMod 588229) ≠ 0 := by decide
theorem hpExp588229 : ¬ 588229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588239 : Nat.Prime 588239 := by norm_num
theorem hc1588239 : (K28Cubic.c1 : ZMod 588239) ≠ 0 := by decide
theorem hpExp588239 : ¬ 588239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588241 : Nat.Prime 588241 := by norm_num
theorem hc1588241 : (K28Cubic.c1 : ZMod 588241) ≠ 0 := by decide
theorem hpExp588241 : ¬ 588241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588257 : Nat.Prime 588257 := by norm_num
theorem hc1588257 : (K28Cubic.c1 : ZMod 588257) ≠ 0 := by decide
theorem hpExp588257 : ¬ 588257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588277 : Nat.Prime 588277 := by norm_num
theorem hc1588277 : (K28Cubic.c1 : ZMod 588277) ≠ 0 := by decide
theorem hpExp588277 : ¬ 588277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588293 : Nat.Prime 588293 := by norm_num
theorem hc1588293 : (K28Cubic.c1 : ZMod 588293) ≠ 0 := by decide
theorem hpExp588293 : ¬ 588293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588359 : Nat.Prime 588359 := by norm_num
theorem hc1588359 : (K28Cubic.c1 : ZMod 588359) ≠ 0 := by decide
theorem hpExp588359 : ¬ 588359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588361 : Nat.Prime 588361 := by norm_num
theorem hc1588361 : (K28Cubic.c1 : ZMod 588361) ≠ 0 := by decide
theorem hpExp588361 : ¬ 588361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588383 : Nat.Prime 588383 := by norm_num
theorem hc1588383 : (K28Cubic.c1 : ZMod 588383) ≠ 0 := by decide
theorem hpExp588383 : ¬ 588383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588389 : Nat.Prime 588389 := by norm_num
theorem hc1588389 : (K28Cubic.c1 : ZMod 588389) ≠ 0 := by decide
theorem hpExp588389 : ¬ 588389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588397 : Nat.Prime 588397 := by norm_num
theorem hc1588397 : (K28Cubic.c1 : ZMod 588397) ≠ 0 := by decide
theorem hpExp588397 : ¬ 588397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588433 : Nat.Prime 588433 := by norm_num
theorem hc1588433 : (K28Cubic.c1 : ZMod 588433) ≠ 0 := by decide
theorem hpExp588433 : ¬ 588433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588437 : Nat.Prime 588437 := by norm_num
theorem hc1588437 : (K28Cubic.c1 : ZMod 588437) ≠ 0 := by decide
theorem hpExp588437 : ¬ 588437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588463 : Nat.Prime 588463 := by norm_num
theorem hc1588463 : (K28Cubic.c1 : ZMod 588463) ≠ 0 := by decide
theorem hpExp588463 : ¬ 588463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588493 : Nat.Prime 588493 := by norm_num
theorem hc1588493 : (K28Cubic.c1 : ZMod 588493) ≠ 0 := by decide
theorem hpExp588493 : ¬ 588493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588503 : Nat.Prime 588503 := by norm_num
theorem hc1588503 : (K28Cubic.c1 : ZMod 588503) ≠ 0 := by decide
theorem hpExp588503 : ¬ 588503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588509 : Nat.Prime 588509 := by norm_num
theorem hc1588509 : (K28Cubic.c1 : ZMod 588509) ≠ 0 := by decide
theorem hpExp588509 : ¬ 588509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588517 : Nat.Prime 588517 := by norm_num
theorem hc1588517 : (K28Cubic.c1 : ZMod 588517) ≠ 0 := by decide
theorem hpExp588517 : ¬ 588517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588521 : Nat.Prime 588521 := by norm_num
theorem hc1588521 : (K28Cubic.c1 : ZMod 588521) ≠ 0 := by decide
theorem hpExp588521 : ¬ 588521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588569 : Nat.Prime 588569 := by norm_num
theorem hc1588569 : (K28Cubic.c1 : ZMod 588569) ≠ 0 := by decide
theorem hpExp588569 : ¬ 588569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588571 : Nat.Prime 588571 := by norm_num
theorem hc1588571 : (K28Cubic.c1 : ZMod 588571) ≠ 0 := by decide
theorem hpExp588571 : ¬ 588571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588619 : Nat.Prime 588619 := by norm_num
theorem hc1588619 : (K28Cubic.c1 : ZMod 588619) ≠ 0 := by decide
theorem hpExp588619 : ¬ 588619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588631 : Nat.Prime 588631 := by norm_num
theorem hc1588631 : (K28Cubic.c1 : ZMod 588631) ≠ 0 := by decide
theorem hpExp588631 : ¬ 588631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588649 : Nat.Prime 588649 := by norm_num
theorem hc1588649 : (K28Cubic.c1 : ZMod 588649) ≠ 0 := by decide
theorem hpExp588649 : ¬ 588649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588667 : Nat.Prime 588667 := by norm_num
theorem hc1588667 : (K28Cubic.c1 : ZMod 588667) ≠ 0 := by decide
theorem hpExp588667 : ¬ 588667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588737 : Nat.Prime 588737 := by norm_num
theorem hc1588737 : (K28Cubic.c1 : ZMod 588737) ≠ 0 := by decide
theorem hpExp588737 : ¬ 588737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588743 : Nat.Prime 588743 := by norm_num
theorem hc1588743 : (K28Cubic.c1 : ZMod 588743) ≠ 0 := by decide
theorem hpExp588743 : ¬ 588743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588767 : Nat.Prime 588767 := by norm_num
theorem hc1588767 : (K28Cubic.c1 : ZMod 588767) ≠ 0 := by decide
theorem hpExp588767 : ¬ 588767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588773 : Nat.Prime 588773 := by norm_num
theorem hc1588773 : (K28Cubic.c1 : ZMod 588773) ≠ 0 := by decide
theorem hpExp588773 : ¬ 588773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588779 : Nat.Prime 588779 := by norm_num
theorem hc1588779 : (K28Cubic.c1 : ZMod 588779) ≠ 0 := by decide
theorem hpExp588779 : ¬ 588779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588811 : Nat.Prime 588811 := by norm_num
theorem hc1588811 : (K28Cubic.c1 : ZMod 588811) ≠ 0 := by decide
theorem hpExp588811 : ¬ 588811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588827 : Nat.Prime 588827 := by norm_num
theorem hc1588827 : (K28Cubic.c1 : ZMod 588827) ≠ 0 := by decide
theorem hpExp588827 : ¬ 588827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588839 : Nat.Prime 588839 := by norm_num
theorem hc1588839 : (K28Cubic.c1 : ZMod 588839) ≠ 0 := by decide
theorem hpExp588839 : ¬ 588839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588871 : Nat.Prime 588871 := by norm_num
theorem hc1588871 : (K28Cubic.c1 : ZMod 588871) ≠ 0 := by decide
theorem hpExp588871 : ¬ 588871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588877 : Nat.Prime 588877 := by norm_num
theorem hc1588877 : (K28Cubic.c1 : ZMod 588877) ≠ 0 := by decide
theorem hpExp588877 : ¬ 588877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588881 : Nat.Prime 588881 := by norm_num
theorem hc1588881 : (K28Cubic.c1 : ZMod 588881) ≠ 0 := by decide
theorem hpExp588881 : ¬ 588881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588911 : Nat.Prime 588911 := by norm_num
theorem hc1588911 : (K28Cubic.c1 : ZMod 588911) ≠ 0 := by decide
theorem hpExp588911 : ¬ 588911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588937 : Nat.Prime 588937 := by norm_num
theorem hc1588937 : (K28Cubic.c1 : ZMod 588937) ≠ 0 := by decide
theorem hpExp588937 : ¬ 588937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588941 : Nat.Prime 588941 := by norm_num
theorem hc1588941 : (K28Cubic.c1 : ZMod 588941) ≠ 0 := by decide
theorem hpExp588941 : ¬ 588941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588947 : Nat.Prime 588947 := by norm_num
theorem hc1588947 : (K28Cubic.c1 : ZMod 588947) ≠ 0 := by decide
theorem hpExp588947 : ¬ 588947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588949 : Nat.Prime 588949 := by norm_num
theorem hc1588949 : (K28Cubic.c1 : ZMod 588949) ≠ 0 := by decide
theorem hpExp588949 : ¬ 588949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp588977 : Nat.Prime 588977 := by norm_num
theorem hc1588977 : (K28Cubic.c1 : ZMod 588977) ≠ 0 := by decide
theorem hpExp588977 : ¬ 588977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 588977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589027 : Nat.Prime 589027 := by norm_num
theorem hc1589027 : (K28Cubic.c1 : ZMod 589027) ≠ 0 := by decide
theorem hpExp589027 : ¬ 589027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589063 : Nat.Prime 589063 := by norm_num
theorem hc1589063 : (K28Cubic.c1 : ZMod 589063) ≠ 0 := by decide
theorem hpExp589063 : ¬ 589063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589109 : Nat.Prime 589109 := by norm_num
theorem hc1589109 : (K28Cubic.c1 : ZMod 589109) ≠ 0 := by decide
theorem hpExp589109 : ¬ 589109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589111 : Nat.Prime 589111 := by norm_num
theorem hc1589111 : (K28Cubic.c1 : ZMod 589111) ≠ 0 := by decide
theorem hpExp589111 : ¬ 589111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589123 : Nat.Prime 589123 := by norm_num
theorem hc1589123 : (K28Cubic.c1 : ZMod 589123) ≠ 0 := by decide
theorem hpExp589123 : ¬ 589123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589187 : Nat.Prime 589187 := by norm_num
theorem hc1589187 : (K28Cubic.c1 : ZMod 589187) ≠ 0 := by decide
theorem hpExp589187 : ¬ 589187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589189 : Nat.Prime 589189 := by norm_num
theorem hc1589189 : (K28Cubic.c1 : ZMod 589189) ≠ 0 := by decide
theorem hpExp589189 : ¬ 589189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589213 : Nat.Prime 589213 := by norm_num
theorem hc1589213 : (K28Cubic.c1 : ZMod 589213) ≠ 0 := by decide
theorem hpExp589213 : ¬ 589213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589219 : Nat.Prime 589219 := by norm_num
theorem hc1589219 : (K28Cubic.c1 : ZMod 589219) ≠ 0 := by decide
theorem hpExp589219 : ¬ 589219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589231 : Nat.Prime 589231 := by norm_num
theorem hc1589231 : (K28Cubic.c1 : ZMod 589231) ≠ 0 := by decide
theorem hpExp589231 : ¬ 589231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589243 : Nat.Prime 589243 := by norm_num
theorem hc1589243 : (K28Cubic.c1 : ZMod 589243) ≠ 0 := by decide
theorem hpExp589243 : ¬ 589243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589273 : Nat.Prime 589273 := by norm_num
theorem hc1589273 : (K28Cubic.c1 : ZMod 589273) ≠ 0 := by decide
theorem hpExp589273 : ¬ 589273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589289 : Nat.Prime 589289 := by norm_num
theorem hc1589289 : (K28Cubic.c1 : ZMod 589289) ≠ 0 := by decide
theorem hpExp589289 : ¬ 589289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589291 : Nat.Prime 589291 := by norm_num
theorem hc1589291 : (K28Cubic.c1 : ZMod 589291) ≠ 0 := by decide
theorem hpExp589291 : ¬ 589291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589331 : Nat.Prime 589331 := by norm_num
theorem hc1589331 : (K28Cubic.c1 : ZMod 589331) ≠ 0 := by decide
theorem hpExp589331 : ¬ 589331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589349 : Nat.Prime 589349 := by norm_num
theorem hc1589349 : (K28Cubic.c1 : ZMod 589349) ≠ 0 := by decide
theorem hpExp589349 : ¬ 589349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589357 : Nat.Prime 589357 := by norm_num
theorem hc1589357 : (K28Cubic.c1 : ZMod 589357) ≠ 0 := by decide
theorem hpExp589357 : ¬ 589357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589387 : Nat.Prime 589387 := by norm_num
theorem hc1589387 : (K28Cubic.c1 : ZMod 589387) ≠ 0 := by decide
theorem hpExp589387 : ¬ 589387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589439 : Nat.Prime 589439 := by norm_num
theorem hc1589439 : (K28Cubic.c1 : ZMod 589439) ≠ 0 := by decide
theorem hpExp589439 : ¬ 589439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589453 : Nat.Prime 589453 := by norm_num
theorem hc1589453 : (K28Cubic.c1 : ZMod 589453) ≠ 0 := by decide
theorem hpExp589453 : ¬ 589453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589471 : Nat.Prime 589471 := by norm_num
theorem hc1589471 : (K28Cubic.c1 : ZMod 589471) ≠ 0 := by decide
theorem hpExp589471 : ¬ 589471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589481 : Nat.Prime 589481 := by norm_num
theorem hc1589481 : (K28Cubic.c1 : ZMod 589481) ≠ 0 := by decide
theorem hpExp589481 : ¬ 589481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589493 : Nat.Prime 589493 := by norm_num
theorem hc1589493 : (K28Cubic.c1 : ZMod 589493) ≠ 0 := by decide
theorem hpExp589493 : ¬ 589493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589507 : Nat.Prime 589507 := by norm_num
theorem hc1589507 : (K28Cubic.c1 : ZMod 589507) ≠ 0 := by decide
theorem hpExp589507 : ¬ 589507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589531 : Nat.Prime 589531 := by norm_num
theorem hc1589531 : (K28Cubic.c1 : ZMod 589531) ≠ 0 := by decide
theorem hpExp589531 : ¬ 589531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589601 : Nat.Prime 589601 := by norm_num
theorem hc1589601 : (K28Cubic.c1 : ZMod 589601) ≠ 0 := by decide
theorem hpExp589601 : ¬ 589601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589607 : Nat.Prime 589607 := by norm_num
theorem hc1589607 : (K28Cubic.c1 : ZMod 589607) ≠ 0 := by decide
theorem hpExp589607 : ¬ 589607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589609 : Nat.Prime 589609 := by norm_num
theorem hc1589609 : (K28Cubic.c1 : ZMod 589609) ≠ 0 := by decide
theorem hpExp589609 : ¬ 589609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589639 : Nat.Prime 589639 := by norm_num
theorem hc1589639 : (K28Cubic.c1 : ZMod 589639) ≠ 0 := by decide
theorem hpExp589639 : ¬ 589639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589643 : Nat.Prime 589643 := by norm_num
theorem hc1589643 : (K28Cubic.c1 : ZMod 589643) ≠ 0 := by decide
theorem hpExp589643 : ¬ 589643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589681 : Nat.Prime 589681 := by norm_num
theorem hc1589681 : (K28Cubic.c1 : ZMod 589681) ≠ 0 := by decide
theorem hpExp589681 : ¬ 589681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589751 : Nat.Prime 589751 := by norm_num
theorem hc1589751 : (K28Cubic.c1 : ZMod 589751) ≠ 0 := by decide
theorem hpExp589751 : ¬ 589751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589753 : Nat.Prime 589753 := by norm_num
theorem hc1589753 : (K28Cubic.c1 : ZMod 589753) ≠ 0 := by decide
theorem hpExp589753 : ¬ 589753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589759 : Nat.Prime 589759 := by norm_num
theorem hc1589759 : (K28Cubic.c1 : ZMod 589759) ≠ 0 := by decide
theorem hpExp589759 : ¬ 589759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589783 : Nat.Prime 589783 := by norm_num
theorem hc1589783 : (K28Cubic.c1 : ZMod 589783) ≠ 0 := by decide
theorem hpExp589783 : ¬ 589783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589793 : Nat.Prime 589793 := by norm_num
theorem hc1589793 : (K28Cubic.c1 : ZMod 589793) ≠ 0 := by decide
theorem hpExp589793 : ¬ 589793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589807 : Nat.Prime 589807 := by norm_num
theorem hc1589807 : (K28Cubic.c1 : ZMod 589807) ≠ 0 := by decide
theorem hpExp589807 : ¬ 589807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589811 : Nat.Prime 589811 := by norm_num
theorem hc1589811 : (K28Cubic.c1 : ZMod 589811) ≠ 0 := by decide
theorem hpExp589811 : ¬ 589811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589829 : Nat.Prime 589829 := by norm_num
theorem hc1589829 : (K28Cubic.c1 : ZMod 589829) ≠ 0 := by decide
theorem hpExp589829 : ¬ 589829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589847 : Nat.Prime 589847 := by norm_num
theorem hc1589847 : (K28Cubic.c1 : ZMod 589847) ≠ 0 := by decide
theorem hpExp589847 : ¬ 589847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589859 : Nat.Prime 589859 := by norm_num
theorem hc1589859 : (K28Cubic.c1 : ZMod 589859) ≠ 0 := by decide
theorem hpExp589859 : ¬ 589859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589861 : Nat.Prime 589861 := by norm_num
theorem hc1589861 : (K28Cubic.c1 : ZMod 589861) ≠ 0 := by decide
theorem hpExp589861 : ¬ 589861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589877 : Nat.Prime 589877 := by norm_num
theorem hc1589877 : (K28Cubic.c1 : ZMod 589877) ≠ 0 := by decide
theorem hpExp589877 : ¬ 589877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589903 : Nat.Prime 589903 := by norm_num
theorem hc1589903 : (K28Cubic.c1 : ZMod 589903) ≠ 0 := by decide
theorem hpExp589903 : ¬ 589903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589921 : Nat.Prime 589921 := by norm_num
theorem hc1589921 : (K28Cubic.c1 : ZMod 589921) ≠ 0 := by decide
theorem hpExp589921 : ¬ 589921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589933 : Nat.Prime 589933 := by norm_num
theorem hc1589933 : (K28Cubic.c1 : ZMod 589933) ≠ 0 := by decide
theorem hpExp589933 : ¬ 589933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp589997 : Nat.Prime 589997 := by norm_num
theorem hc1589997 : (K28Cubic.c1 : ZMod 589997) ≠ 0 := by decide
theorem hpExp589997 : ¬ 589997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 589997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590033 : Nat.Prime 590033 := by norm_num
theorem hc1590033 : (K28Cubic.c1 : ZMod 590033) ≠ 0 := by decide
theorem hpExp590033 : ¬ 590033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590041 : Nat.Prime 590041 := by norm_num
theorem hc1590041 : (K28Cubic.c1 : ZMod 590041) ≠ 0 := by decide
theorem hpExp590041 : ¬ 590041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590071 : Nat.Prime 590071 := by norm_num
theorem hc1590071 : (K28Cubic.c1 : ZMod 590071) ≠ 0 := by decide
theorem hpExp590071 : ¬ 590071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590077 : Nat.Prime 590077 := by norm_num
theorem hc1590077 : (K28Cubic.c1 : ZMod 590077) ≠ 0 := by decide
theorem hpExp590077 : ¬ 590077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590119 : Nat.Prime 590119 := by norm_num
theorem hc1590119 : (K28Cubic.c1 : ZMod 590119) ≠ 0 := by decide
theorem hpExp590119 : ¬ 590119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590123 : Nat.Prime 590123 := by norm_num
theorem hc1590123 : (K28Cubic.c1 : ZMod 590123) ≠ 0 := by decide
theorem hpExp590123 : ¬ 590123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590129 : Nat.Prime 590129 := by norm_num
theorem hc1590129 : (K28Cubic.c1 : ZMod 590129) ≠ 0 := by decide
theorem hpExp590129 : ¬ 590129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590131 : Nat.Prime 590131 := by norm_num
theorem hc1590131 : (K28Cubic.c1 : ZMod 590131) ≠ 0 := by decide
theorem hpExp590131 : ¬ 590131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590137 : Nat.Prime 590137 := by norm_num
theorem hc1590137 : (K28Cubic.c1 : ZMod 590137) ≠ 0 := by decide
theorem hpExp590137 : ¬ 590137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590141 : Nat.Prime 590141 := by norm_num
theorem hc1590141 : (K28Cubic.c1 : ZMod 590141) ≠ 0 := by decide
theorem hpExp590141 : ¬ 590141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590153 : Nat.Prime 590153 := by norm_num
theorem hc1590153 : (K28Cubic.c1 : ZMod 590153) ≠ 0 := by decide
theorem hpExp590153 : ¬ 590153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590171 : Nat.Prime 590171 := by norm_num
theorem hc1590171 : (K28Cubic.c1 : ZMod 590171) ≠ 0 := by decide
theorem hpExp590171 : ¬ 590171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590201 : Nat.Prime 590201 := by norm_num
theorem hc1590201 : (K28Cubic.c1 : ZMod 590201) ≠ 0 := by decide
theorem hpExp590201 : ¬ 590201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590207 : Nat.Prime 590207 := by norm_num
theorem hc1590207 : (K28Cubic.c1 : ZMod 590207) ≠ 0 := by decide
theorem hpExp590207 : ¬ 590207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590243 : Nat.Prime 590243 := by norm_num
theorem hc1590243 : (K28Cubic.c1 : ZMod 590243) ≠ 0 := by decide
theorem hpExp590243 : ¬ 590243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590251 : Nat.Prime 590251 := by norm_num
theorem hc1590251 : (K28Cubic.c1 : ZMod 590251) ≠ 0 := by decide
theorem hpExp590251 : ¬ 590251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590269 : Nat.Prime 590269 := by norm_num
theorem hc1590269 : (K28Cubic.c1 : ZMod 590269) ≠ 0 := by decide
theorem hpExp590269 : ¬ 590269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590279 : Nat.Prime 590279 := by norm_num
theorem hc1590279 : (K28Cubic.c1 : ZMod 590279) ≠ 0 := by decide
theorem hpExp590279 : ¬ 590279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590309 : Nat.Prime 590309 := by norm_num
theorem hc1590309 : (K28Cubic.c1 : ZMod 590309) ≠ 0 := by decide
theorem hpExp590309 : ¬ 590309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590321 : Nat.Prime 590321 := by norm_num
theorem hc1590321 : (K28Cubic.c1 : ZMod 590321) ≠ 0 := by decide
theorem hpExp590321 : ¬ 590321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590363 : Nat.Prime 590363 := by norm_num
theorem hc1590363 : (K28Cubic.c1 : ZMod 590363) ≠ 0 := by decide
theorem hpExp590363 : ¬ 590363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590383 : Nat.Prime 590383 := by norm_num
theorem hc1590383 : (K28Cubic.c1 : ZMod 590383) ≠ 0 := by decide
theorem hpExp590383 : ¬ 590383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590389 : Nat.Prime 590389 := by norm_num
theorem hc1590389 : (K28Cubic.c1 : ZMod 590389) ≠ 0 := by decide
theorem hpExp590389 : ¬ 590389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590399 : Nat.Prime 590399 := by norm_num
theorem hc1590399 : (K28Cubic.c1 : ZMod 590399) ≠ 0 := by decide
theorem hpExp590399 : ¬ 590399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590431 : Nat.Prime 590431 := by norm_num
theorem hc1590431 : (K28Cubic.c1 : ZMod 590431) ≠ 0 := by decide
theorem hpExp590431 : ¬ 590431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590537 : Nat.Prime 590537 := by norm_num
theorem hc1590537 : (K28Cubic.c1 : ZMod 590537) ≠ 0 := by decide
theorem hpExp590537 : ¬ 590537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590573 : Nat.Prime 590573 := by norm_num
theorem hc1590573 : (K28Cubic.c1 : ZMod 590573) ≠ 0 := by decide
theorem hpExp590573 : ¬ 590573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590593 : Nat.Prime 590593 := by norm_num
theorem hc1590593 : (K28Cubic.c1 : ZMod 590593) ≠ 0 := by decide
theorem hpExp590593 : ¬ 590593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590599 : Nat.Prime 590599 := by norm_num
theorem hc1590599 : (K28Cubic.c1 : ZMod 590599) ≠ 0 := by decide
theorem hpExp590599 : ¬ 590599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590609 : Nat.Prime 590609 := by norm_num
theorem hc1590609 : (K28Cubic.c1 : ZMod 590609) ≠ 0 := by decide
theorem hpExp590609 : ¬ 590609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590627 : Nat.Prime 590627 := by norm_num
theorem hc1590627 : (K28Cubic.c1 : ZMod 590627) ≠ 0 := by decide
theorem hpExp590627 : ¬ 590627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590641 : Nat.Prime 590641 := by norm_num
theorem hc1590641 : (K28Cubic.c1 : ZMod 590641) ≠ 0 := by decide
theorem hpExp590641 : ¬ 590641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590647 : Nat.Prime 590647 := by norm_num
theorem hc1590647 : (K28Cubic.c1 : ZMod 590647) ≠ 0 := by decide
theorem hpExp590647 : ¬ 590647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590659 : Nat.Prime 590659 := by norm_num
theorem hc1590659 : (K28Cubic.c1 : ZMod 590659) ≠ 0 := by decide
theorem hpExp590659 : ¬ 590659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590669 : Nat.Prime 590669 := by norm_num
theorem hc1590669 : (K28Cubic.c1 : ZMod 590669) ≠ 0 := by decide
theorem hpExp590669 : ¬ 590669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590717 : Nat.Prime 590717 := by norm_num
theorem hc1590717 : (K28Cubic.c1 : ZMod 590717) ≠ 0 := by decide
theorem hpExp590717 : ¬ 590717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590741 : Nat.Prime 590741 := by norm_num
theorem hc1590741 : (K28Cubic.c1 : ZMod 590741) ≠ 0 := by decide
theorem hpExp590741 : ¬ 590741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590771 : Nat.Prime 590771 := by norm_num
theorem hc1590771 : (K28Cubic.c1 : ZMod 590771) ≠ 0 := by decide
theorem hpExp590771 : ¬ 590771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590809 : Nat.Prime 590809 := by norm_num
theorem hc1590809 : (K28Cubic.c1 : ZMod 590809) ≠ 0 := by decide
theorem hpExp590809 : ¬ 590809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590833 : Nat.Prime 590833 := by norm_num
theorem hc1590833 : (K28Cubic.c1 : ZMod 590833) ≠ 0 := by decide
theorem hpExp590833 : ¬ 590833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590839 : Nat.Prime 590839 := by norm_num
theorem hc1590839 : (K28Cubic.c1 : ZMod 590839) ≠ 0 := by decide
theorem hpExp590839 : ¬ 590839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590867 : Nat.Prime 590867 := by norm_num
theorem hc1590867 : (K28Cubic.c1 : ZMod 590867) ≠ 0 := by decide
theorem hpExp590867 : ¬ 590867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590899 : Nat.Prime 590899 := by norm_num
theorem hc1590899 : (K28Cubic.c1 : ZMod 590899) ≠ 0 := by decide
theorem hpExp590899 : ¬ 590899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590921 : Nat.Prime 590921 := by norm_num
theorem hc1590921 : (K28Cubic.c1 : ZMod 590921) ≠ 0 := by decide
theorem hpExp590921 : ¬ 590921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590923 : Nat.Prime 590923 := by norm_num
theorem hc1590923 : (K28Cubic.c1 : ZMod 590923) ≠ 0 := by decide
theorem hpExp590923 : ¬ 590923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590929 : Nat.Prime 590929 := by norm_num
theorem hc1590929 : (K28Cubic.c1 : ZMod 590929) ≠ 0 := by decide
theorem hpExp590929 : ¬ 590929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590959 : Nat.Prime 590959 := by norm_num
theorem hc1590959 : (K28Cubic.c1 : ZMod 590959) ≠ 0 := by decide
theorem hpExp590959 : ¬ 590959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590963 : Nat.Prime 590963 := by norm_num
theorem hc1590963 : (K28Cubic.c1 : ZMod 590963) ≠ 0 := by decide
theorem hpExp590963 : ¬ 590963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590983 : Nat.Prime 590983 := by norm_num
theorem hc1590983 : (K28Cubic.c1 : ZMod 590983) ≠ 0 := by decide
theorem hpExp590983 : ¬ 590983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp590987 : Nat.Prime 590987 := by norm_num
theorem hc1590987 : (K28Cubic.c1 : ZMod 590987) ≠ 0 := by decide
theorem hpExp590987 : ¬ 590987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 590987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591023 : Nat.Prime 591023 := by norm_num
theorem hc1591023 : (K28Cubic.c1 : ZMod 591023) ≠ 0 := by decide
theorem hpExp591023 : ¬ 591023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591061 : Nat.Prime 591061 := by norm_num
theorem hc1591061 : (K28Cubic.c1 : ZMod 591061) ≠ 0 := by decide
theorem hpExp591061 : ¬ 591061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591067 : Nat.Prime 591067 := by norm_num
theorem hc1591067 : (K28Cubic.c1 : ZMod 591067) ≠ 0 := by decide
theorem hpExp591067 : ¬ 591067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block48128

/-- Raw-root certificates 48128 through 48383; original columns are stored explicitly. -/
def cert48128 : Fin 256 → RootCert := ![
  { original := ⟨48145, by norm_num⟩, p := 587753, hp := Block48128.hp587753, r := 97344, t := 433038, hrt := by decide, hc1 := Block48128.hc1587753, hpExp := Block48128.hpExp587753, ht := by decide },
  { original := ⟨48146, by norm_num⟩, p := 587753, hp := Block48128.hp587753, r := 206139, t := 78031, hrt := by decide, hc1 := Block48128.hc1587753, hpExp := Block48128.hpExp587753, ht := by decide },
  { original := ⟨48147, by norm_num⟩, p := 587771, hp := Block48128.hp587771, r := 93536, t := 19007, hrt := by decide, hc1 := Block48128.hc1587771, hpExp := Block48128.hpExp587771, ht := by decide },
  { original := ⟨48148, by norm_num⟩, p := 587773, hp := Block48128.hp587773, r := 320765, t := 217705, hrt := by decide, hc1 := Block48128.hc1587773, hpExp := Block48128.hpExp587773, ht := by decide },
  { original := ⟨48149, by norm_num⟩, p := 587789, hp := Block48128.hp587789, r := 523596, t := 547144, hrt := by decide, hc1 := Block48128.hc1587789, hpExp := Block48128.hpExp587789, ht := by decide },
  { original := ⟨48150, by norm_num⟩, p := 587813, hp := Block48128.hp587813, r := 426716, t := 405808, hrt := by decide, hc1 := Block48128.hc1587813, hpExp := Block48128.hpExp587813, ht := by decide },
  { original := ⟨48151, by norm_num⟩, p := 587833, hp := Block48128.hp587833, r := 75880, t := 583424, hrt := by decide, hc1 := Block48128.hc1587833, hpExp := Block48128.hpExp587833, ht := by decide },
  { original := ⟨48152, by norm_num⟩, p := 587833, hp := Block48128.hp587833, r := 171572, t := 325410, hrt := by decide, hc1 := Block48128.hc1587833, hpExp := Block48128.hpExp587833, ht := by decide },
  { original := ⟨48153, by norm_num⟩, p := 587833, hp := Block48128.hp587833, r := 580877, t := 266832, hrt := by decide, hc1 := Block48128.hc1587833, hpExp := Block48128.hpExp587833, ht := by decide },
  { original := ⟨48154, by norm_num⟩, p := 587849, hp := Block48128.hp587849, r := 359019, t := 408547, hrt := by decide, hc1 := Block48128.hc1587849, hpExp := Block48128.hpExp587849, ht := by decide },
  { original := ⟨48155, by norm_num⟩, p := 587863, hp := Block48128.hp587863, r := 300922, t := 94692, hrt := by decide, hc1 := Block48128.hc1587863, hpExp := Block48128.hpExp587863, ht := by decide },
  { original := ⟨48156, by norm_num⟩, p := 587887, hp := Block48128.hp587887, r := 19768, t := 125937, hrt := by decide, hc1 := Block48128.hc1587887, hpExp := Block48128.hpExp587887, ht := by decide },
  { original := ⟨48157, by norm_num⟩, p := 587891, hp := Block48128.hp587891, r := 40928, t := 14385, hrt := by decide, hc1 := Block48128.hc1587891, hpExp := Block48128.hpExp587891, ht := by decide },
  { original := ⟨48158, by norm_num⟩, p := 587891, hp := Block48128.hp587891, r := 202173, t := 32652, hrt := by decide, hc1 := Block48128.hc1587891, hpExp := Block48128.hpExp587891, ht := by decide },
  { original := ⟨48159, by norm_num⟩, p := 587891, hp := Block48128.hp587891, r := 294318, t := 540854, hrt := by decide, hc1 := Block48128.hc1587891, hpExp := Block48128.hpExp587891, ht := by decide },
  { original := ⟨48160, by norm_num⟩, p := 587897, hp := Block48128.hp587897, r := 394420, t := 327391, hrt := by decide, hc1 := Block48128.hc1587897, hpExp := Block48128.hpExp587897, ht := by decide },
  { original := ⟨48161, by norm_num⟩, p := 587897, hp := Block48128.hp587897, r := 404930, t := 374641, hrt := by decide, hc1 := Block48128.hc1587897, hpExp := Block48128.hpExp587897, ht := by decide },
  { original := ⟨48162, by norm_num⟩, p := 587897, hp := Block48128.hp587897, r := 577156, t := 473762, hrt := by decide, hc1 := Block48128.hc1587897, hpExp := Block48128.hpExp587897, ht := by decide },
  { original := ⟨48163, by norm_num⟩, p := 587947, hp := Block48128.hp587947, r := 197162, t := 456643, hrt := by decide, hc1 := Block48128.hc1587947, hpExp := Block48128.hpExp587947, ht := by decide },
  { original := ⟨48164, by norm_num⟩, p := 587947, hp := Block48128.hp587947, r := 337606, t := 283440, hrt := by decide, hc1 := Block48128.hc1587947, hpExp := Block48128.hpExp587947, ht := by decide },
  { original := ⟨48165, by norm_num⟩, p := 587947, hp := Block48128.hp587947, r := 579532, t := 435811, hrt := by decide, hc1 := Block48128.hc1587947, hpExp := Block48128.hpExp587947, ht := by decide },
  { original := ⟨48166, by norm_num⟩, p := 587959, hp := Block48128.hp587959, r := 388822, t := 299599, hrt := by decide, hc1 := Block48128.hc1587959, hpExp := Block48128.hpExp587959, ht := by decide },
  { original := ⟨48167, by norm_num⟩, p := 587969, hp := Block48128.hp587969, r := 402569, t := 474907, hrt := by decide, hc1 := Block48128.hc1587969, hpExp := Block48128.hpExp587969, ht := by decide },
  { original := ⟨48168, by norm_num⟩, p := 587971, hp := Block48128.hp587971, r := 8341, t := 263730, hrt := by decide, hc1 := Block48128.hc1587971, hpExp := Block48128.hpExp587971, ht := by decide },
  { original := ⟨48169, by norm_num⟩, p := 587971, hp := Block48128.hp587971, r := 97034, t := 432901, hrt := by decide, hc1 := Block48128.hc1587971, hpExp := Block48128.hpExp587971, ht := by decide },
  { original := ⟨48170, by norm_num⟩, p := 587971, hp := Block48128.hp587971, r := 355962, t := 479311, hrt := by decide, hc1 := Block48128.hc1587971, hpExp := Block48128.hpExp587971, ht := by decide },
  { original := ⟨48171, by norm_num⟩, p := 587987, hp := Block48128.hp587987, r := 366632, t := 312175, hrt := by decide, hc1 := Block48128.hc1587987, hpExp := Block48128.hpExp587987, ht := by decide },
  { original := ⟨48172, by norm_num⟩, p := 587989, hp := Block48128.hp587989, r := 185047, t := 415963, hrt := by decide, hc1 := Block48128.hc1587989, hpExp := Block48128.hpExp587989, ht := by decide },
  { original := ⟨48173, by norm_num⟩, p := 587989, hp := Block48128.hp587989, r := 473162, t := 148200, hrt := by decide, hc1 := Block48128.hc1587989, hpExp := Block48128.hpExp587989, ht := by decide },
  { original := ⟨48174, by norm_num⟩, p := 587989, hp := Block48128.hp587989, r := 556349, t := 23826, hrt := by decide, hc1 := Block48128.hc1587989, hpExp := Block48128.hpExp587989, ht := by decide },
  { original := ⟨48175, by norm_num⟩, p := 587999, hp := Block48128.hp587999, r := 507307, t := 98618, hrt := by decide, hc1 := Block48128.hc1587999, hpExp := Block48128.hpExp587999, ht := by decide },
  { original := ⟨48176, by norm_num⟩, p := 588037, hp := Block48128.hp588037, r := 365562, t := 184799, hrt := by decide, hc1 := Block48128.hc1588037, hpExp := Block48128.hpExp588037, ht := by decide },
  { original := ⟨48177, by norm_num⟩, p := 588043, hp := Block48128.hp588043, r := 327953, t := 258884, hrt := by decide, hc1 := Block48128.hc1588043, hpExp := Block48128.hpExp588043, ht := by decide },
  { original := ⟨48178, by norm_num⟩, p := 588079, hp := Block48128.hp588079, r := 505168, t := 538611, hrt := by decide, hc1 := Block48128.hc1588079, hpExp := Block48128.hpExp588079, ht := by decide },
  { original := ⟨48179, by norm_num⟩, p := 588113, hp := Block48128.hp588113, r := 50608, t := 410862, hrt := by decide, hc1 := Block48128.hc1588113, hpExp := Block48128.hpExp588113, ht := by decide },
  { original := ⟨48180, by norm_num⟩, p := 588131, hp := Block48128.hp588131, r := 99281, t := 314345, hrt := by decide, hc1 := Block48128.hc1588131, hpExp := Block48128.hpExp588131, ht := by decide },
  { original := ⟨48181, by norm_num⟩, p := 588131, hp := Block48128.hp588131, r := 338200, t := 193351, hrt := by decide, hc1 := Block48128.hc1588131, hpExp := Block48128.hpExp588131, ht := by decide },
  { original := ⟨48182, by norm_num⟩, p := 588131, hp := Block48128.hp588131, r := 364003, t := 80435, hrt := by decide, hc1 := Block48128.hc1588131, hpExp := Block48128.hpExp588131, ht := by decide },
  { original := ⟨48183, by norm_num⟩, p := 588151, hp := Block48128.hp588151, r := 386585, t := 109203, hrt := by decide, hc1 := Block48128.hc1588151, hpExp := Block48128.hpExp588151, ht := by decide },
  { original := ⟨48184, by norm_num⟩, p := 588169, hp := Block48128.hp588169, r := 510364, t := 73734, hrt := by decide, hc1 := Block48128.hc1588169, hpExp := Block48128.hpExp588169, ht := by decide },
  { original := ⟨48185, by norm_num⟩, p := 588173, hp := Block48128.hp588173, r := 562786, t := 438961, hrt := by decide, hc1 := Block48128.hc1588173, hpExp := Block48128.hpExp588173, ht := by decide },
  { original := ⟨48186, by norm_num⟩, p := 588199, hp := Block48128.hp588199, r := 319361, t := 500986, hrt := by decide, hc1 := Block48128.hc1588199, hpExp := Block48128.hpExp588199, ht := by decide },
  { original := ⟨48187, by norm_num⟩, p := 588229, hp := Block48128.hp588229, r := 273676, t := 130082, hrt := by decide, hc1 := Block48128.hc1588229, hpExp := Block48128.hpExp588229, ht := by decide },
  { original := ⟨48188, by norm_num⟩, p := 588239, hp := Block48128.hp588239, r := 363273, t := 295513, hrt := by decide, hc1 := Block48128.hc1588239, hpExp := Block48128.hpExp588239, ht := by decide },
  { original := ⟨48189, by norm_num⟩, p := 588241, hp := Block48128.hp588241, r := 138973, t := 292796, hrt := by decide, hc1 := Block48128.hc1588241, hpExp := Block48128.hpExp588241, ht := by decide },
  { original := ⟨48190, by norm_num⟩, p := 588257, hp := Block48128.hp588257, r := 403117, t := 126516, hrt := by decide, hc1 := Block48128.hc1588257, hpExp := Block48128.hpExp588257, ht := by decide },
  { original := ⟨48191, by norm_num⟩, p := 588277, hp := Block48128.hp588277, r := 242084, t := 79055, hrt := by decide, hc1 := Block48128.hc1588277, hpExp := Block48128.hpExp588277, ht := by decide },
  { original := ⟨48192, by norm_num⟩, p := 588293, hp := Block48128.hp588293, r := 27377, t := 573515, hrt := by decide, hc1 := Block48128.hc1588293, hpExp := Block48128.hpExp588293, ht := by decide },
  { original := ⟨48193, by norm_num⟩, p := 588359, hp := Block48128.hp588359, r := 419763, t := 356096, hrt := by decide, hc1 := Block48128.hc1588359, hpExp := Block48128.hpExp588359, ht := by decide },
  { original := ⟨48194, by norm_num⟩, p := 588361, hp := Block48128.hp588361, r := 246831, t := 566191, hrt := by decide, hc1 := Block48128.hc1588361, hpExp := Block48128.hpExp588361, ht := by decide },
  { original := ⟨48195, by norm_num⟩, p := 588383, hp := Block48128.hp588383, r := 159074, t := 431430, hrt := by decide, hc1 := Block48128.hc1588383, hpExp := Block48128.hpExp588383, ht := by decide },
  { original := ⟨48196, by norm_num⟩, p := 588383, hp := Block48128.hp588383, r := 177123, t := 541272, hrt := by decide, hc1 := Block48128.hc1588383, hpExp := Block48128.hpExp588383, ht := by decide },
  { original := ⟨48197, by norm_num⟩, p := 588383, hp := Block48128.hp588383, r := 523386, t := 204064, hrt := by decide, hc1 := Block48128.hc1588383, hpExp := Block48128.hpExp588383, ht := by decide },
  { original := ⟨48198, by norm_num⟩, p := 588389, hp := Block48128.hp588389, r := 93540, t := 523777, hrt := by decide, hc1 := Block48128.hc1588389, hpExp := Block48128.hpExp588389, ht := by decide },
  { original := ⟨48199, by norm_num⟩, p := 588397, hp := Block48128.hp588397, r := 326731, t := 373257, hrt := by decide, hc1 := Block48128.hc1588397, hpExp := Block48128.hpExp588397, ht := by decide },
  { original := ⟨48200, by norm_num⟩, p := 588433, hp := Block48128.hp588433, r := 379499, t := 166717, hrt := by decide, hc1 := Block48128.hc1588433, hpExp := Block48128.hpExp588433, ht := by decide },
  { original := ⟨48201, by norm_num⟩, p := 588437, hp := Block48128.hp588437, r := 370822, t := 458631, hrt := by decide, hc1 := Block48128.hc1588437, hpExp := Block48128.hpExp588437, ht := by decide },
  { original := ⟨48202, by norm_num⟩, p := 588463, hp := Block48128.hp588463, r := 276622, t := 245055, hrt := by decide, hc1 := Block48128.hc1588463, hpExp := Block48128.hpExp588463, ht := by decide },
  { original := ⟨48203, by norm_num⟩, p := 588463, hp := Block48128.hp588463, r := 461158, t := 181808, hrt := by decide, hc1 := Block48128.hc1588463, hpExp := Block48128.hpExp588463, ht := by decide },
  { original := ⟨48204, by norm_num⟩, p := 588463, hp := Block48128.hp588463, r := 489015, t := 161600, hrt := by decide, hc1 := Block48128.hc1588463, hpExp := Block48128.hpExp588463, ht := by decide },
  { original := ⟨48205, by norm_num⟩, p := 588493, hp := Block48128.hp588493, r := 223662, t := 63245, hrt := by decide, hc1 := Block48128.hc1588493, hpExp := Block48128.hpExp588493, ht := by decide },
  { original := ⟨48206, by norm_num⟩, p := 588493, hp := Block48128.hp588493, r := 497394, t := 500787, hrt := by decide, hc1 := Block48128.hc1588493, hpExp := Block48128.hpExp588493, ht := by decide },
  { original := ⟨48207, by norm_num⟩, p := 588493, hp := Block48128.hp588493, r := 545450, t := 24461, hrt := by decide, hc1 := Block48128.hc1588493, hpExp := Block48128.hpExp588493, ht := by decide },
  { original := ⟨48208, by norm_num⟩, p := 588503, hp := Block48128.hp588503, r := 230611, t := 568161, hrt := by decide, hc1 := Block48128.hc1588503, hpExp := Block48128.hpExp588503, ht := by decide },
  { original := ⟨48209, by norm_num⟩, p := 588503, hp := Block48128.hp588503, r := 325899, t := 562298, hrt := by decide, hc1 := Block48128.hc1588503, hpExp := Block48128.hpExp588503, ht := by decide },
  { original := ⟨48210, by norm_num⟩, p := 588503, hp := Block48128.hp588503, r := 380834, t := 46547, hrt := by decide, hc1 := Block48128.hc1588503, hpExp := Block48128.hpExp588503, ht := by decide },
  { original := ⟨48211, by norm_num⟩, p := 588509, hp := Block48128.hp588509, r := 455700, t := 197564, hrt := by decide, hc1 := Block48128.hc1588509, hpExp := Block48128.hpExp588509, ht := by decide },
  { original := ⟨48212, by norm_num⟩, p := 588517, hp := Block48128.hp588517, r := 62725, t := 118201, hrt := by decide, hc1 := Block48128.hc1588517, hpExp := Block48128.hpExp588517, ht := by decide },
  { original := ⟨48213, by norm_num⟩, p := 588521, hp := Block48128.hp588521, r := 37555, t := 315266, hrt := by decide, hc1 := Block48128.hc1588521, hpExp := Block48128.hpExp588521, ht := by decide },
  { original := ⟨48214, by norm_num⟩, p := 588521, hp := Block48128.hp588521, r := 302774, t := 363569, hrt := by decide, hc1 := Block48128.hc1588521, hpExp := Block48128.hpExp588521, ht := by decide },
  { original := ⟨48215, by norm_num⟩, p := 588521, hp := Block48128.hp588521, r := 557663, t := 498207, hrt := by decide, hc1 := Block48128.hc1588521, hpExp := Block48128.hpExp588521, ht := by decide },
  { original := ⟨48216, by norm_num⟩, p := 588569, hp := Block48128.hp588569, r := 184370, t := 574826, hrt := by decide, hc1 := Block48128.hc1588569, hpExp := Block48128.hpExp588569, ht := by decide },
  { original := ⟨48217, by norm_num⟩, p := 588571, hp := Block48128.hp588571, r := 236355, t := 52247, hrt := by decide, hc1 := Block48128.hc1588571, hpExp := Block48128.hpExp588571, ht := by decide },
  { original := ⟨48218, by norm_num⟩, p := 588619, hp := Block48128.hp588619, r := 399859, t := 272868, hrt := by decide, hc1 := Block48128.hc1588619, hpExp := Block48128.hpExp588619, ht := by decide },
  { original := ⟨48219, by norm_num⟩, p := 588631, hp := Block48128.hp588631, r := 204610, t := 384740, hrt := by decide, hc1 := Block48128.hc1588631, hpExp := Block48128.hpExp588631, ht := by decide },
  { original := ⟨48220, by norm_num⟩, p := 588631, hp := Block48128.hp588631, r := 492024, t := 583767, hrt := by decide, hc1 := Block48128.hc1588631, hpExp := Block48128.hpExp588631, ht := by decide },
  { original := ⟨48221, by norm_num⟩, p := 588631, hp := Block48128.hp588631, r := 569115, t := 208755, hrt := by decide, hc1 := Block48128.hc1588631, hpExp := Block48128.hpExp588631, ht := by decide },
  { original := ⟨48222, by norm_num⟩, p := 588649, hp := Block48128.hp588649, r := 257979, t := 431694, hrt := by decide, hc1 := Block48128.hc1588649, hpExp := Block48128.hpExp588649, ht := by decide },
  { original := ⟨48223, by norm_num⟩, p := 588667, hp := Block48128.hp588667, r := 465603, t := 359211, hrt := by decide, hc1 := Block48128.hc1588667, hpExp := Block48128.hpExp588667, ht := by decide },
  { original := ⟨48224, by norm_num⟩, p := 588737, hp := Block48128.hp588737, r := 67812, t := 536864, hrt := by decide, hc1 := Block48128.hc1588737, hpExp := Block48128.hpExp588737, ht := by decide },
  { original := ⟨48225, by norm_num⟩, p := 588743, hp := Block48128.hp588743, r := 436777, t := 563707, hrt := by decide, hc1 := Block48128.hc1588743, hpExp := Block48128.hpExp588743, ht := by decide },
  { original := ⟨48226, by norm_num⟩, p := 588767, hp := Block48128.hp588767, r := 474635, t := 44314, hrt := by decide, hc1 := Block48128.hc1588767, hpExp := Block48128.hpExp588767, ht := by decide },
  { original := ⟨48227, by norm_num⟩, p := 588773, hp := Block48128.hp588773, r := 14709, t := 402367, hrt := by decide, hc1 := Block48128.hc1588773, hpExp := Block48128.hpExp588773, ht := by decide },
  { original := ⟨48228, by norm_num⟩, p := 588773, hp := Block48128.hp588773, r := 170985, t := 385880, hrt := by decide, hc1 := Block48128.hc1588773, hpExp := Block48128.hpExp588773, ht := by decide },
  { original := ⟨48229, by norm_num⟩, p := 588773, hp := Block48128.hp588773, r := 231141, t := 389299, hrt := by decide, hc1 := Block48128.hc1588773, hpExp := Block48128.hpExp588773, ht := by decide },
  { original := ⟨48230, by norm_num⟩, p := 588779, hp := Block48128.hp588779, r := 28731, t := 453837, hrt := by decide, hc1 := Block48128.hc1588779, hpExp := Block48128.hpExp588779, ht := by decide },
  { original := ⟨48231, by norm_num⟩, p := 588811, hp := Block48128.hp588811, r := 581956, t := 42427, hrt := by decide, hc1 := Block48128.hc1588811, hpExp := Block48128.hpExp588811, ht := by decide },
  { original := ⟨48232, by norm_num⟩, p := 588827, hp := Block48128.hp588827, r := 554878, t := 18737, hrt := by decide, hc1 := Block48128.hc1588827, hpExp := Block48128.hpExp588827, ht := by decide },
  { original := ⟨48233, by norm_num⟩, p := 588839, hp := Block48128.hp588839, r := 257592, t := 275826, hrt := by decide, hc1 := Block48128.hc1588839, hpExp := Block48128.hpExp588839, ht := by decide },
  { original := ⟨48234, by norm_num⟩, p := 588871, hp := Block48128.hp588871, r := 112555, t := 571378, hrt := by decide, hc1 := Block48128.hc1588871, hpExp := Block48128.hpExp588871, ht := by decide },
  { original := ⟨48235, by norm_num⟩, p := 588877, hp := Block48128.hp588877, r := 115177, t := 324362, hrt := by decide, hc1 := Block48128.hc1588877, hpExp := Block48128.hpExp588877, ht := by decide },
  { original := ⟨48236, by norm_num⟩, p := 588877, hp := Block48128.hp588877, r := 209940, t := 545799, hrt := by decide, hc1 := Block48128.hc1588877, hpExp := Block48128.hpExp588877, ht := by decide },
  { original := ⟨48237, by norm_num⟩, p := 588877, hp := Block48128.hp588877, r := 375427, t := 307593, hrt := by decide, hc1 := Block48128.hc1588877, hpExp := Block48128.hpExp588877, ht := by decide },
  { original := ⟨48238, by norm_num⟩, p := 588881, hp := Block48128.hp588881, r := 1141, t := 9897, hrt := by decide, hc1 := Block48128.hc1588881, hpExp := Block48128.hpExp588881, ht := by decide },
  { original := ⟨48239, by norm_num⟩, p := 588911, hp := Block48128.hp588911, r := 11160, t := 184365, hrt := by decide, hc1 := Block48128.hc1588911, hpExp := Block48128.hpExp588911, ht := by decide },
  { original := ⟨48240, by norm_num⟩, p := 588911, hp := Block48128.hp588911, r := 186114, t := 381950, hrt := by decide, hc1 := Block48128.hc1588911, hpExp := Block48128.hpExp588911, ht := by decide },
  { original := ⟨48241, by norm_num⟩, p := 588911, hp := Block48128.hp588911, r := 343722, t := 22596, hrt := by decide, hc1 := Block48128.hc1588911, hpExp := Block48128.hpExp588911, ht := by decide },
  { original := ⟨48242, by norm_num⟩, p := 588937, hp := Block48128.hp588937, r := 465284, t := 526134, hrt := by decide, hc1 := Block48128.hc1588937, hpExp := Block48128.hpExp588937, ht := by decide },
  { original := ⟨48243, by norm_num⟩, p := 588941, hp := Block48128.hp588941, r := 202498, t := 396515, hrt := by decide, hc1 := Block48128.hc1588941, hpExp := Block48128.hpExp588941, ht := by decide },
  { original := ⟨48244, by norm_num⟩, p := 588941, hp := Block48128.hp588941, r := 393486, t := 519178, hrt := by decide, hc1 := Block48128.hc1588941, hpExp := Block48128.hpExp588941, ht := by decide },
  { original := ⟨48245, by norm_num⟩, p := 588941, hp := Block48128.hp588941, r := 564666, t := 262189, hrt := by decide, hc1 := Block48128.hc1588941, hpExp := Block48128.hpExp588941, ht := by decide },
  { original := ⟨48246, by norm_num⟩, p := 588947, hp := Block48128.hp588947, r := 468564, t := 404785, hrt := by decide, hc1 := Block48128.hc1588947, hpExp := Block48128.hpExp588947, ht := by decide },
  { original := ⟨48247, by norm_num⟩, p := 588949, hp := Block48128.hp588949, r := 251219, t := 587260, hrt := by decide, hc1 := Block48128.hc1588949, hpExp := Block48128.hpExp588949, ht := by decide },
  { original := ⟨48248, by norm_num⟩, p := 588977, hp := Block48128.hp588977, r := 273074, t := 315158, hrt := by decide, hc1 := Block48128.hc1588977, hpExp := Block48128.hpExp588977, ht := by decide },
  { original := ⟨48249, by norm_num⟩, p := 589027, hp := Block48128.hp589027, r := 124039, t := 581338, hrt := by decide, hc1 := Block48128.hc1589027, hpExp := Block48128.hpExp589027, ht := by decide },
  { original := ⟨48250, by norm_num⟩, p := 589027, hp := Block48128.hp589027, r := 202197, t := 273041, hrt := by decide, hc1 := Block48128.hc1589027, hpExp := Block48128.hpExp589027, ht := by decide },
  { original := ⟨48251, by norm_num⟩, p := 589027, hp := Block48128.hp589027, r := 308728, t := 323675, hrt := by decide, hc1 := Block48128.hc1589027, hpExp := Block48128.hpExp589027, ht := by decide },
  { original := ⟨48252, by norm_num⟩, p := 589063, hp := Block48128.hp589063, r := 561409, t := 477075, hrt := by decide, hc1 := Block48128.hc1589063, hpExp := Block48128.hpExp589063, ht := by decide },
  { original := ⟨48253, by norm_num⟩, p := 589109, hp := Block48128.hp589109, r := 409841, t := 438279, hrt := by decide, hc1 := Block48128.hc1589109, hpExp := Block48128.hpExp589109, ht := by decide },
  { original := ⟨48254, by norm_num⟩, p := 589111, hp := Block48128.hp589111, r := 10053, t := 560059, hrt := by decide, hc1 := Block48128.hc1589111, hpExp := Block48128.hpExp589111, ht := by decide },
  { original := ⟨48255, by norm_num⟩, p := 589111, hp := Block48128.hp589111, r := 434254, t := 456747, hrt := by decide, hc1 := Block48128.hc1589111, hpExp := Block48128.hpExp589111, ht := by decide },
  { original := ⟨48256, by norm_num⟩, p := 589111, hp := Block48128.hp589111, r := 579353, t := 161416, hrt := by decide, hc1 := Block48128.hc1589111, hpExp := Block48128.hpExp589111, ht := by decide },
  { original := ⟨48257, by norm_num⟩, p := 589123, hp := Block48128.hp589123, r := 376182, t := 297623, hrt := by decide, hc1 := Block48128.hc1589123, hpExp := Block48128.hpExp589123, ht := by decide },
  { original := ⟨48258, by norm_num⟩, p := 589187, hp := Block48128.hp589187, r := 446894, t := 5917, hrt := by decide, hc1 := Block48128.hc1589187, hpExp := Block48128.hpExp589187, ht := by decide },
  { original := ⟨48259, by norm_num⟩, p := 589189, hp := Block48128.hp589189, r := 411811, t := 41078, hrt := by decide, hc1 := Block48128.hc1589189, hpExp := Block48128.hpExp589189, ht := by decide },
  { original := ⟨48260, by norm_num⟩, p := 589213, hp := Block48128.hp589213, r := 294847, t := 72418, hrt := by decide, hc1 := Block48128.hc1589213, hpExp := Block48128.hpExp589213, ht := by decide },
  { original := ⟨48261, by norm_num⟩, p := 589219, hp := Block48128.hp589219, r := 425345, t := 514278, hrt := by decide, hc1 := Block48128.hc1589219, hpExp := Block48128.hpExp589219, ht := by decide },
  { original := ⟨48262, by norm_num⟩, p := 589231, hp := Block48128.hp589231, r := 147437, t := 460909, hrt := by decide, hc1 := Block48128.hc1589231, hpExp := Block48128.hpExp589231, ht := by decide },
  { original := ⟨48263, by norm_num⟩, p := 589243, hp := Block48128.hp589243, r := 549263, t := 550021, hrt := by decide, hc1 := Block48128.hc1589243, hpExp := Block48128.hpExp589243, ht := by decide },
  { original := ⟨48264, by norm_num⟩, p := 589273, hp := Block48128.hp589273, r := 321569, t := 279333, hrt := by decide, hc1 := Block48128.hc1589273, hpExp := Block48128.hpExp589273, ht := by decide },
  { original := ⟨48265, by norm_num⟩, p := 589289, hp := Block48128.hp589289, r := 112424, t := 351353, hrt := by decide, hc1 := Block48128.hc1589289, hpExp := Block48128.hpExp589289, ht := by decide },
  { original := ⟨48266, by norm_num⟩, p := 589291, hp := Block48128.hp589291, r := 261215, t := 390770, hrt := by decide, hc1 := Block48128.hc1589291, hpExp := Block48128.hpExp589291, ht := by decide },
  { original := ⟨48267, by norm_num⟩, p := 589291, hp := Block48128.hp589291, r := 289638, t := 163224, hrt := by decide, hc1 := Block48128.hc1589291, hpExp := Block48128.hpExp589291, ht := by decide },
  { original := ⟨48268, by norm_num⟩, p := 589291, hp := Block48128.hp589291, r := 392341, t := 35297, hrt := by decide, hc1 := Block48128.hc1589291, hpExp := Block48128.hpExp589291, ht := by decide },
  { original := ⟨48269, by norm_num⟩, p := 589331, hp := Block48128.hp589331, r := 390875, t := 328976, hrt := by decide, hc1 := Block48128.hc1589331, hpExp := Block48128.hpExp589331, ht := by decide },
  { original := ⟨48270, by norm_num⟩, p := 589349, hp := Block48128.hp589349, r := 259326, t := 123760, hrt := by decide, hc1 := Block48128.hc1589349, hpExp := Block48128.hpExp589349, ht := by decide },
  { original := ⟨48271, by norm_num⟩, p := 589357, hp := Block48128.hp589357, r := 101545, t := 69810, hrt := by decide, hc1 := Block48128.hc1589357, hpExp := Block48128.hpExp589357, ht := by decide },
  { original := ⟨48272, by norm_num⟩, p := 589387, hp := Block48128.hp589387, r := 185472, t := 276181, hrt := by decide, hc1 := Block48128.hc1589387, hpExp := Block48128.hpExp589387, ht := by decide },
  { original := ⟨48273, by norm_num⟩, p := 589439, hp := Block48128.hp589439, r := 159337, t := 564672, hrt := by decide, hc1 := Block48128.hc1589439, hpExp := Block48128.hpExp589439, ht := by decide },
  { original := ⟨48274, by norm_num⟩, p := 589453, hp := Block48128.hp589453, r := 329124, t := 574268, hrt := by decide, hc1 := Block48128.hc1589453, hpExp := Block48128.hpExp589453, ht := by decide },
  { original := ⟨48275, by norm_num⟩, p := 589471, hp := Block48128.hp589471, r := 82111, t := 273389, hrt := by decide, hc1 := Block48128.hc1589471, hpExp := Block48128.hpExp589471, ht := by decide },
  { original := ⟨48276, by norm_num⟩, p := 589471, hp := Block48128.hp589471, r := 142520, t := 492551, hrt := by decide, hc1 := Block48128.hc1589471, hpExp := Block48128.hpExp589471, ht := by decide },
  { original := ⟨48277, by norm_num⟩, p := 589471, hp := Block48128.hp589471, r := 226687, t := 413002, hrt := by decide, hc1 := Block48128.hc1589471, hpExp := Block48128.hpExp589471, ht := by decide },
  { original := ⟨48278, by norm_num⟩, p := 589481, hp := Block48128.hp589481, r := 565084, t := 410812, hrt := by decide, hc1 := Block48128.hc1589481, hpExp := Block48128.hpExp589481, ht := by decide },
  { original := ⟨48279, by norm_num⟩, p := 589493, hp := Block48128.hp589493, r := 12556, t := 24628, hrt := by decide, hc1 := Block48128.hc1589493, hpExp := Block48128.hpExp589493, ht := by decide },
  { original := ⟨48280, by norm_num⟩, p := 589507, hp := Block48128.hp589507, r := 505641, t := 37939, hrt := by decide, hc1 := Block48128.hc1589507, hpExp := Block48128.hpExp589507, ht := by decide },
  { original := ⟨48281, by norm_num⟩, p := 589531, hp := Block48128.hp589531, r := 490064, t := 424065, hrt := by decide, hc1 := Block48128.hc1589531, hpExp := Block48128.hpExp589531, ht := by decide },
  { original := ⟨48282, by norm_num⟩, p := 589601, hp := Block48128.hp589601, r := 150417, t := 71365, hrt := by decide, hc1 := Block48128.hc1589601, hpExp := Block48128.hpExp589601, ht := by decide },
  { original := ⟨48283, by norm_num⟩, p := 589607, hp := Block48128.hp589607, r := 585254, t := 177627, hrt := by decide, hc1 := Block48128.hc1589607, hpExp := Block48128.hpExp589607, ht := by decide },
  { original := ⟨48284, by norm_num⟩, p := 589609, hp := Block48128.hp589609, r := 103083, t := 281101, hrt := by decide, hc1 := Block48128.hc1589609, hpExp := Block48128.hpExp589609, ht := by decide },
  { original := ⟨48285, by norm_num⟩, p := 589639, hp := Block48128.hp589639, r := 175931, t := 349649, hrt := by decide, hc1 := Block48128.hc1589639, hpExp := Block48128.hpExp589639, ht := by decide },
  { original := ⟨48286, by norm_num⟩, p := 589643, hp := Block48128.hp589643, r := 194681, t := 442956, hrt := by decide, hc1 := Block48128.hc1589643, hpExp := Block48128.hpExp589643, ht := by decide },
  { original := ⟨48287, by norm_num⟩, p := 589681, hp := Block48128.hp589681, r := 33166, t := 461782, hrt := by decide, hc1 := Block48128.hc1589681, hpExp := Block48128.hpExp589681, ht := by decide },
  { original := ⟨48288, by norm_num⟩, p := 589681, hp := Block48128.hp589681, r := 140323, t := 177076, hrt := by decide, hc1 := Block48128.hc1589681, hpExp := Block48128.hpExp589681, ht := by decide },
  { original := ⟨48289, by norm_num⟩, p := 589681, hp := Block48128.hp589681, r := 152265, t := 540504, hrt := by decide, hc1 := Block48128.hc1589681, hpExp := Block48128.hpExp589681, ht := by decide },
  { original := ⟨48290, by norm_num⟩, p := 589751, hp := Block48128.hp589751, r := 227842, t := 181964, hrt := by decide, hc1 := Block48128.hc1589751, hpExp := Block48128.hpExp589751, ht := by decide },
  { original := ⟨48291, by norm_num⟩, p := 589753, hp := Block48128.hp589753, r := 41562, t := 276895, hrt := by decide, hc1 := Block48128.hc1589753, hpExp := Block48128.hpExp589753, ht := by decide },
  { original := ⟨48292, by norm_num⟩, p := 589759, hp := Block48128.hp589759, r := 62878, t := 164528, hrt := by decide, hc1 := Block48128.hc1589759, hpExp := Block48128.hpExp589759, ht := by decide },
  { original := ⟨48293, by norm_num⟩, p := 589783, hp := Block48128.hp589783, r := 251714, t := 97064, hrt := by decide, hc1 := Block48128.hc1589783, hpExp := Block48128.hpExp589783, ht := by decide },
  { original := ⟨48294, by norm_num⟩, p := 589783, hp := Block48128.hp589783, r := 297296, t := 41447, hrt := by decide, hc1 := Block48128.hc1589783, hpExp := Block48128.hpExp589783, ht := by decide },
  { original := ⟨48295, by norm_num⟩, p := 589783, hp := Block48128.hp589783, r := 432886, t := 451272, hrt := by decide, hc1 := Block48128.hc1589783, hpExp := Block48128.hpExp589783, ht := by decide },
  { original := ⟨48296, by norm_num⟩, p := 589793, hp := Block48128.hp589793, r := 113970, t := 580692, hrt := by decide, hc1 := Block48128.hc1589793, hpExp := Block48128.hpExp589793, ht := by decide },
  { original := ⟨48297, by norm_num⟩, p := 589807, hp := Block48128.hp589807, r := 79200, t := 97029, hrt := by decide, hc1 := Block48128.hc1589807, hpExp := Block48128.hpExp589807, ht := by decide },
  { original := ⟨48298, by norm_num⟩, p := 589807, hp := Block48128.hp589807, r := 218368, t := 284064, hrt := by decide, hc1 := Block48128.hc1589807, hpExp := Block48128.hpExp589807, ht := by decide },
  { original := ⟨48299, by norm_num⟩, p := 589807, hp := Block48128.hp589807, r := 525738, t := 208714, hrt := by decide, hc1 := Block48128.hc1589807, hpExp := Block48128.hpExp589807, ht := by decide },
  { original := ⟨48300, by norm_num⟩, p := 589811, hp := Block48128.hp589811, r := 242239, t := 358352, hrt := by decide, hc1 := Block48128.hc1589811, hpExp := Block48128.hpExp589811, ht := by decide },
  { original := ⟨48301, by norm_num⟩, p := 589829, hp := Block48128.hp589829, r := 566957, t := 191031, hrt := by decide, hc1 := Block48128.hc1589829, hpExp := Block48128.hpExp589829, ht := by decide },
  { original := ⟨48302, by norm_num⟩, p := 589847, hp := Block48128.hp589847, r := 232876, t := 517782, hrt := by decide, hc1 := Block48128.hc1589847, hpExp := Block48128.hpExp589847, ht := by decide },
  { original := ⟨48303, by norm_num⟩, p := 589847, hp := Block48128.hp589847, r := 234889, t := 325680, hrt := by decide, hc1 := Block48128.hc1589847, hpExp := Block48128.hpExp589847, ht := by decide },
  { original := ⟨48304, by norm_num⟩, p := 589847, hp := Block48128.hp589847, r := 483967, t := 336232, hrt := by decide, hc1 := Block48128.hc1589847, hpExp := Block48128.hpExp589847, ht := by decide },
  { original := ⟨48305, by norm_num⟩, p := 589859, hp := Block48128.hp589859, r := 552658, t := 155746, hrt := by decide, hc1 := Block48128.hc1589859, hpExp := Block48128.hpExp589859, ht := by decide },
  { original := ⟨48306, by norm_num⟩, p := 589861, hp := Block48128.hp589861, r := 236882, t := 5441, hrt := by decide, hc1 := Block48128.hc1589861, hpExp := Block48128.hpExp589861, ht := by decide },
  { original := ⟨48307, by norm_num⟩, p := 589861, hp := Block48128.hp589861, r := 364060, t := 331723, hrt := by decide, hc1 := Block48128.hc1589861, hpExp := Block48128.hpExp589861, ht := by decide },
  { original := ⟨48308, by norm_num⟩, p := 589861, hp := Block48128.hp589861, r := 424115, t := 252697, hrt := by decide, hc1 := Block48128.hc1589861, hpExp := Block48128.hpExp589861, ht := by decide },
  { original := ⟨48309, by norm_num⟩, p := 589877, hp := Block48128.hp589877, r := 382107, t := 472082, hrt := by decide, hc1 := Block48128.hc1589877, hpExp := Block48128.hpExp589877, ht := by decide },
  { original := ⟨48310, by norm_num⟩, p := 589903, hp := Block48128.hp589903, r := 46101, t := 193992, hrt := by decide, hc1 := Block48128.hc1589903, hpExp := Block48128.hpExp589903, ht := by decide },
  { original := ⟨48311, by norm_num⟩, p := 589903, hp := Block48128.hp589903, r := 396180, t := 246403, hrt := by decide, hc1 := Block48128.hc1589903, hpExp := Block48128.hpExp589903, ht := by decide },
  { original := ⟨48312, by norm_num⟩, p := 589903, hp := Block48128.hp589903, r := 400969, t := 149508, hrt := by decide, hc1 := Block48128.hc1589903, hpExp := Block48128.hpExp589903, ht := by decide },
  { original := ⟨48313, by norm_num⟩, p := 589921, hp := Block48128.hp589921, r := 321223, t := 380898, hrt := by decide, hc1 := Block48128.hc1589921, hpExp := Block48128.hpExp589921, ht := by decide },
  { original := ⟨48314, by norm_num⟩, p := 589933, hp := Block48128.hp589933, r := 564803, t := 101164, hrt := by decide, hc1 := Block48128.hc1589933, hpExp := Block48128.hpExp589933, ht := by decide },
  { original := ⟨48315, by norm_num⟩, p := 589997, hp := Block48128.hp589997, r := 213971, t := 99263, hrt := by decide, hc1 := Block48128.hc1589997, hpExp := Block48128.hpExp589997, ht := by decide },
  { original := ⟨48316, by norm_num⟩, p := 590033, hp := Block48128.hp590033, r := 23431, t := 516460, hrt := by decide, hc1 := Block48128.hc1590033, hpExp := Block48128.hpExp590033, ht := by decide },
  { original := ⟨48317, by norm_num⟩, p := 590033, hp := Block48128.hp590033, r := 226678, t := 230368, hrt := by decide, hc1 := Block48128.hc1590033, hpExp := Block48128.hpExp590033, ht := by decide },
  { original := ⟨48318, by norm_num⟩, p := 590033, hp := Block48128.hp590033, r := 442907, t := 433238, hrt := by decide, hc1 := Block48128.hc1590033, hpExp := Block48128.hpExp590033, ht := by decide },
  { original := ⟨48319, by norm_num⟩, p := 590041, hp := Block48128.hp590041, r := 395362, t := 308662, hrt := by decide, hc1 := Block48128.hc1590041, hpExp := Block48128.hpExp590041, ht := by decide },
  { original := ⟨48320, by norm_num⟩, p := 590041, hp := Block48128.hp590041, r := 401020, t := 144053, hrt := by decide, hc1 := Block48128.hc1590041, hpExp := Block48128.hpExp590041, ht := by decide },
  { original := ⟨48321, by norm_num⟩, p := 590041, hp := Block48128.hp590041, r := 485297, t := 137326, hrt := by decide, hc1 := Block48128.hc1590041, hpExp := Block48128.hpExp590041, ht := by decide },
  { original := ⟨48322, by norm_num⟩, p := 590071, hp := Block48128.hp590071, r := 375051, t := 346185, hrt := by decide, hc1 := Block48128.hc1590071, hpExp := Block48128.hpExp590071, ht := by decide },
  { original := ⟨48323, by norm_num⟩, p := 590077, hp := Block48128.hp590077, r := 185605, t := 517763, hrt := by decide, hc1 := Block48128.hc1590077, hpExp := Block48128.hpExp590077, ht := by decide },
  { original := ⟨48324, by norm_num⟩, p := 590119, hp := Block48128.hp590119, r := 242371, t := 210727, hrt := by decide, hc1 := Block48128.hc1590119, hpExp := Block48128.hpExp590119, ht := by decide },
  { original := ⟨48325, by norm_num⟩, p := 590123, hp := Block48128.hp590123, r := 490041, t := 289005, hrt := by decide, hc1 := Block48128.hc1590123, hpExp := Block48128.hpExp590123, ht := by decide },
  { original := ⟨48326, by norm_num⟩, p := 590129, hp := Block48128.hp590129, r := 336589, t := 468631, hrt := by decide, hc1 := Block48128.hc1590129, hpExp := Block48128.hpExp590129, ht := by decide },
  { original := ⟨48327, by norm_num⟩, p := 590131, hp := Block48128.hp590131, r := 224467, t := 555801, hrt := by decide, hc1 := Block48128.hc1590131, hpExp := Block48128.hpExp590131, ht := by decide },
  { original := ⟨48328, by norm_num⟩, p := 590137, hp := Block48128.hp590137, r := 209766, t := 199837, hrt := by decide, hc1 := Block48128.hc1590137, hpExp := Block48128.hpExp590137, ht := by decide },
  { original := ⟨48329, by norm_num⟩, p := 590137, hp := Block48128.hp590137, r := 292403, t := 214386, hrt := by decide, hc1 := Block48128.hc1590137, hpExp := Block48128.hpExp590137, ht := by decide },
  { original := ⟨48330, by norm_num⟩, p := 590137, hp := Block48128.hp590137, r := 336403, t := 175914, hrt := by decide, hc1 := Block48128.hc1590137, hpExp := Block48128.hpExp590137, ht := by decide },
  { original := ⟨48331, by norm_num⟩, p := 590141, hp := Block48128.hp590141, r := 437744, t := 41977, hrt := by decide, hc1 := Block48128.hc1590141, hpExp := Block48128.hpExp590141, ht := by decide },
  { original := ⟨48332, by norm_num⟩, p := 590153, hp := Block48128.hp590153, r := 180061, t := 357993, hrt := by decide, hc1 := Block48128.hc1590153, hpExp := Block48128.hpExp590153, ht := by decide },
  { original := ⟨48333, by norm_num⟩, p := 590171, hp := Block48128.hp590171, r := 271222, t := 457997, hrt := by decide, hc1 := Block48128.hc1590171, hpExp := Block48128.hpExp590171, ht := by decide },
  { original := ⟨48334, by norm_num⟩, p := 590201, hp := Block48128.hp590201, r := 104493, t := 465268, hrt := by decide, hc1 := Block48128.hc1590201, hpExp := Block48128.hpExp590201, ht := by decide },
  { original := ⟨48335, by norm_num⟩, p := 590201, hp := Block48128.hp590201, r := 445282, t := 364836, hrt := by decide, hc1 := Block48128.hc1590201, hpExp := Block48128.hpExp590201, ht := by decide },
  { original := ⟨48336, by norm_num⟩, p := 590201, hp := Block48128.hp590201, r := 548760, t := 350298, hrt := by decide, hc1 := Block48128.hc1590201, hpExp := Block48128.hpExp590201, ht := by decide },
  { original := ⟨48337, by norm_num⟩, p := 590207, hp := Block48128.hp590207, r := 292390, t := 428063, hrt := by decide, hc1 := Block48128.hc1590207, hpExp := Block48128.hpExp590207, ht := by decide },
  { original := ⟨48338, by norm_num⟩, p := 590207, hp := Block48128.hp590207, r := 411752, t := 18896, hrt := by decide, hc1 := Block48128.hc1590207, hpExp := Block48128.hpExp590207, ht := by decide },
  { original := ⟨48339, by norm_num⟩, p := 590207, hp := Block48128.hp590207, r := 445646, t := 143248, hrt := by decide, hc1 := Block48128.hc1590207, hpExp := Block48128.hpExp590207, ht := by decide },
  { original := ⟨48340, by norm_num⟩, p := 590243, hp := Block48128.hp590243, r := 411029, t := 584038, hrt := by decide, hc1 := Block48128.hc1590243, hpExp := Block48128.hpExp590243, ht := by decide },
  { original := ⟨48341, by norm_num⟩, p := 590251, hp := Block48128.hp590251, r := 138567, t := 16882, hrt := by decide, hc1 := Block48128.hc1590251, hpExp := Block48128.hpExp590251, ht := by decide },
  { original := ⟨48342, by norm_num⟩, p := 590269, hp := Block48128.hp590269, r := 169758, t := 404554, hrt := by decide, hc1 := Block48128.hc1590269, hpExp := Block48128.hpExp590269, ht := by decide },
  { original := ⟨48343, by norm_num⟩, p := 590269, hp := Block48128.hp590269, r := 450872, t := 169334, hrt := by decide, hc1 := Block48128.hc1590269, hpExp := Block48128.hpExp590269, ht := by decide },
  { original := ⟨48344, by norm_num⟩, p := 590269, hp := Block48128.hp590269, r := 585040, t := 16381, hrt := by decide, hc1 := Block48128.hc1590269, hpExp := Block48128.hpExp590269, ht := by decide },
  { original := ⟨48345, by norm_num⟩, p := 590279, hp := Block48128.hp590279, r := 539445, t := 106282, hrt := by decide, hc1 := Block48128.hc1590279, hpExp := Block48128.hpExp590279, ht := by decide },
  { original := ⟨48346, by norm_num⟩, p := 590309, hp := Block48128.hp590309, r := 48380, t := 72349, hrt := by decide, hc1 := Block48128.hc1590309, hpExp := Block48128.hpExp590309, ht := by decide },
  { original := ⟨48347, by norm_num⟩, p := 590309, hp := Block48128.hp590309, r := 187991, t := 18251, hrt := by decide, hc1 := Block48128.hc1590309, hpExp := Block48128.hpExp590309, ht := by decide },
  { original := ⟨48348, by norm_num⟩, p := 590309, hp := Block48128.hp590309, r := 383911, t := 499709, hrt := by decide, hc1 := Block48128.hc1590309, hpExp := Block48128.hpExp590309, ht := by decide },
  { original := ⟨48349, by norm_num⟩, p := 590321, hp := Block48128.hp590321, r := 34746, t := 567219, hrt := by decide, hc1 := Block48128.hc1590321, hpExp := Block48128.hpExp590321, ht := by decide },
  { original := ⟨48350, by norm_num⟩, p := 590363, hp := Block48128.hp590363, r := 1112, t := 180842, hrt := by decide, hc1 := Block48128.hc1590363, hpExp := Block48128.hpExp590363, ht := by decide },
  { original := ⟨48351, by norm_num⟩, p := 590383, hp := Block48128.hp590383, r := 259636, t := 335743, hrt := by decide, hc1 := Block48128.hc1590383, hpExp := Block48128.hpExp590383, ht := by decide },
  { original := ⟨48352, by norm_num⟩, p := 590389, hp := Block48128.hp590389, r := 452896, t := 485547, hrt := by decide, hc1 := Block48128.hc1590389, hpExp := Block48128.hpExp590389, ht := by decide },
  { original := ⟨48353, by norm_num⟩, p := 590399, hp := Block48128.hp590399, r := 277432, t := 449164, hrt := by decide, hc1 := Block48128.hc1590399, hpExp := Block48128.hpExp590399, ht := by decide },
  { original := ⟨48354, by norm_num⟩, p := 590399, hp := Block48128.hp590399, r := 297868, t := 391124, hrt := by decide, hc1 := Block48128.hc1590399, hpExp := Block48128.hpExp590399, ht := by decide },
  { original := ⟨48355, by norm_num⟩, p := 590399, hp := Block48128.hp590399, r := 523041, t := 340510, hrt := by decide, hc1 := Block48128.hc1590399, hpExp := Block48128.hpExp590399, ht := by decide },
  { original := ⟨48356, by norm_num⟩, p := 590431, hp := Block48128.hp590431, r := 417897, t := 90546, hrt := by decide, hc1 := Block48128.hc1590431, hpExp := Block48128.hpExp590431, ht := by decide },
  { original := ⟨48357, by norm_num⟩, p := 590537, hp := Block48128.hp590537, r := 411836, t := 103175, hrt := by decide, hc1 := Block48128.hc1590537, hpExp := Block48128.hpExp590537, ht := by decide },
  { original := ⟨48358, by norm_num⟩, p := 590573, hp := Block48128.hp590573, r := 143966, t := 214404, hrt := by decide, hc1 := Block48128.hc1590573, hpExp := Block48128.hpExp590573, ht := by decide },
  { original := ⟨48359, by norm_num⟩, p := 590573, hp := Block48128.hp590573, r := 313926, t := 476494, hrt := by decide, hc1 := Block48128.hc1590573, hpExp := Block48128.hpExp590573, ht := by decide },
  { original := ⟨48360, by norm_num⟩, p := 590573, hp := Block48128.hp590573, r := 496396, t := 490248, hrt := by decide, hc1 := Block48128.hc1590573, hpExp := Block48128.hpExp590573, ht := by decide },
  { original := ⟨48361, by norm_num⟩, p := 590593, hp := Block48128.hp590593, r := 182120, t := 586665, hrt := by decide, hc1 := Block48128.hc1590593, hpExp := Block48128.hpExp590593, ht := by decide },
  { original := ⟨48362, by norm_num⟩, p := 590599, hp := Block48128.hp590599, r := 429675, t := 402250, hrt := by decide, hc1 := Block48128.hc1590599, hpExp := Block48128.hpExp590599, ht := by decide },
  { original := ⟨48363, by norm_num⟩, p := 590609, hp := Block48128.hp590609, r := 61502, t := 413533, hrt := by decide, hc1 := Block48128.hc1590609, hpExp := Block48128.hpExp590609, ht := by decide },
  { original := ⟨48364, by norm_num⟩, p := 590627, hp := Block48128.hp590627, r := 547121, t := 429477, hrt := by decide, hc1 := Block48128.hc1590627, hpExp := Block48128.hpExp590627, ht := by decide },
  { original := ⟨48365, by norm_num⟩, p := 590627, hp := Block48128.hp590627, r := 549928, t := 22645, hrt := by decide, hc1 := Block48128.hc1590627, hpExp := Block48128.hpExp590627, ht := by decide },
  { original := ⟨48366, by norm_num⟩, p := 590627, hp := Block48128.hp590627, r := 590597, t := 138505, hrt := by decide, hc1 := Block48128.hc1590627, hpExp := Block48128.hpExp590627, ht := by decide },
  { original := ⟨48367, by norm_num⟩, p := 590641, hp := Block48128.hp590641, r := 76924, t := 155948, hrt := by decide, hc1 := Block48128.hc1590641, hpExp := Block48128.hpExp590641, ht := by decide },
  { original := ⟨48368, by norm_num⟩, p := 590641, hp := Block48128.hp590641, r := 276640, t := 3360, hrt := by decide, hc1 := Block48128.hc1590641, hpExp := Block48128.hpExp590641, ht := by decide },
  { original := ⟨48369, by norm_num⟩, p := 590641, hp := Block48128.hp590641, r := 427740, t := 431333, hrt := by decide, hc1 := Block48128.hc1590641, hpExp := Block48128.hpExp590641, ht := by decide },
  { original := ⟨48370, by norm_num⟩, p := 590647, hp := Block48128.hp590647, r := 355349, t := 290931, hrt := by decide, hc1 := Block48128.hc1590647, hpExp := Block48128.hpExp590647, ht := by decide },
  { original := ⟨48371, by norm_num⟩, p := 590659, hp := Block48128.hp590659, r := 474522, t := 280917, hrt := by decide, hc1 := Block48128.hc1590659, hpExp := Block48128.hpExp590659, ht := by decide },
  { original := ⟨48372, by norm_num⟩, p := 590669, hp := Block48128.hp590669, r := 39519, t := 320415, hrt := by decide, hc1 := Block48128.hc1590669, hpExp := Block48128.hpExp590669, ht := by decide },
  { original := ⟨48373, by norm_num⟩, p := 590669, hp := Block48128.hp590669, r := 418321, t := 107072, hrt := by decide, hc1 := Block48128.hc1590669, hpExp := Block48128.hpExp590669, ht := by decide },
  { original := ⟨48374, by norm_num⟩, p := 590669, hp := Block48128.hp590669, r := 448815, t := 163182, hrt := by decide, hc1 := Block48128.hc1590669, hpExp := Block48128.hpExp590669, ht := by decide },
  { original := ⟨48375, by norm_num⟩, p := 590717, hp := Block48128.hp590717, r := 289690, t := 584892, hrt := by decide, hc1 := Block48128.hc1590717, hpExp := Block48128.hpExp590717, ht := by decide },
  { original := ⟨48376, by norm_num⟩, p := 590741, hp := Block48128.hp590741, r := 236839, t := 150155, hrt := by decide, hc1 := Block48128.hc1590741, hpExp := Block48128.hpExp590741, ht := by decide },
  { original := ⟨48377, by norm_num⟩, p := 590771, hp := Block48128.hp590771, r := 200309, t := 205451, hrt := by decide, hc1 := Block48128.hc1590771, hpExp := Block48128.hpExp590771, ht := by decide },
  { original := ⟨48378, by norm_num⟩, p := 590809, hp := Block48128.hp590809, r := 246367, t := 538898, hrt := by decide, hc1 := Block48128.hc1590809, hpExp := Block48128.hpExp590809, ht := by decide },
  { original := ⟨48379, by norm_num⟩, p := 590809, hp := Block48128.hp590809, r := 345883, t := 492951, hrt := by decide, hc1 := Block48128.hc1590809, hpExp := Block48128.hpExp590809, ht := by decide },
  { original := ⟨48380, by norm_num⟩, p := 590809, hp := Block48128.hp590809, r := 576817, t := 149769, hrt := by decide, hc1 := Block48128.hc1590809, hpExp := Block48128.hpExp590809, ht := by decide },
  { original := ⟨48381, by norm_num⟩, p := 590833, hp := Block48128.hp590833, r := 296795, t := 226534, hrt := by decide, hc1 := Block48128.hc1590833, hpExp := Block48128.hpExp590833, ht := by decide },
  { original := ⟨48382, by norm_num⟩, p := 590839, hp := Block48128.hp590839, r := 541844, t := 5577, hrt := by decide, hc1 := Block48128.hc1590839, hpExp := Block48128.hpExp590839, ht := by decide },
  { original := ⟨48383, by norm_num⟩, p := 590867, hp := Block48128.hp590867, r := 54773, t := 302464, hrt := by decide, hc1 := Block48128.hc1590867, hpExp := Block48128.hpExp590867, ht := by decide },
  { original := ⟨48384, by norm_num⟩, p := 590899, hp := Block48128.hp590899, r := 224310, t := 338095, hrt := by decide, hc1 := Block48128.hc1590899, hpExp := Block48128.hpExp590899, ht := by decide },
  { original := ⟨48385, by norm_num⟩, p := 590921, hp := Block48128.hp590921, r := 515515, t := 158530, hrt := by decide, hc1 := Block48128.hc1590921, hpExp := Block48128.hpExp590921, ht := by decide },
  { original := ⟨48386, by norm_num⟩, p := 590923, hp := Block48128.hp590923, r := 18149, t := 451327, hrt := by decide, hc1 := Block48128.hc1590923, hpExp := Block48128.hpExp590923, ht := by decide },
  { original := ⟨48387, by norm_num⟩, p := 590923, hp := Block48128.hp590923, r := 169172, t := 49717, hrt := by decide, hc1 := Block48128.hc1590923, hpExp := Block48128.hpExp590923, ht := by decide },
  { original := ⟨48388, by norm_num⟩, p := 590923, hp := Block48128.hp590923, r := 172803, t := 89879, hrt := by decide, hc1 := Block48128.hc1590923, hpExp := Block48128.hpExp590923, ht := by decide },
  { original := ⟨48389, by norm_num⟩, p := 590929, hp := Block48128.hp590929, r := 492177, t := 49582, hrt := by decide, hc1 := Block48128.hc1590929, hpExp := Block48128.hpExp590929, ht := by decide },
  { original := ⟨48390, by norm_num⟩, p := 590959, hp := Block48128.hp590959, r := 258956, t := 564347, hrt := by decide, hc1 := Block48128.hc1590959, hpExp := Block48128.hpExp590959, ht := by decide },
  { original := ⟨48391, by norm_num⟩, p := 590959, hp := Block48128.hp590959, r := 409701, t := 124052, hrt := by decide, hc1 := Block48128.hc1590959, hpExp := Block48128.hpExp590959, ht := by decide },
  { original := ⟨48392, by norm_num⟩, p := 590959, hp := Block48128.hp590959, r := 527343, t := 493519, hrt := by decide, hc1 := Block48128.hc1590959, hpExp := Block48128.hpExp590959, ht := by decide },
  { original := ⟨48393, by norm_num⟩, p := 590963, hp := Block48128.hp590963, r := 292689, t := 219114, hrt := by decide, hc1 := Block48128.hc1590963, hpExp := Block48128.hpExp590963, ht := by decide },
  { original := ⟨48394, by norm_num⟩, p := 590983, hp := Block48128.hp590983, r := 448276, t := 22018, hrt := by decide, hc1 := Block48128.hc1590983, hpExp := Block48128.hpExp590983, ht := by decide },
  { original := ⟨48395, by norm_num⟩, p := 590987, hp := Block48128.hp590987, r := 220770, t := 367926, hrt := by decide, hc1 := Block48128.hc1590987, hpExp := Block48128.hpExp590987, ht := by decide },
  { original := ⟨48396, by norm_num⟩, p := 591023, hp := Block48128.hp591023, r := 3346, t := 231399, hrt := by decide, hc1 := Block48128.hc1591023, hpExp := Block48128.hpExp591023, ht := by decide },
  { original := ⟨48397, by norm_num⟩, p := 591023, hp := Block48128.hp591023, r := 323109, t := 8117, hrt := by decide, hc1 := Block48128.hc1591023, hpExp := Block48128.hpExp591023, ht := by decide },
  { original := ⟨48398, by norm_num⟩, p := 591023, hp := Block48128.hp591023, r := 546717, t := 351507, hrt := by decide, hc1 := Block48128.hc1591023, hpExp := Block48128.hpExp591023, ht := by decide },
  { original := ⟨48399, by norm_num⟩, p := 591061, hp := Block48128.hp591061, r := 513826, t := 35183, hrt := by decide, hc1 := Block48128.hc1591061, hpExp := Block48128.hpExp591061, ht := by decide },
  { original := ⟨48400, by norm_num⟩, p := 591067, hp := Block48128.hp591067, r := 257729, t := 560474, hrt := by decide, hc1 := Block48128.hc1591067, hpExp := Block48128.hpExp591067, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime48128 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert48128 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert48128_original : CertSeq 48128 cert48128 := by intro i; fin_cases i <;> rfl

theorem cert48128_rawRoot (i : Fin 256) : rawEval (cert48128 i).p (cert48128 i).r = 0 := by
  exact cert_rawRoot (cert48128 i)

@[simp] theorem prime48128_absNorm (i : Fin 256) :
    (prime48128 i).asIdeal.absNorm = (cert48128 i).p := by
  simp [prime48128]

@[simp] theorem prime48128_inertiaDeg (i : Fin 256) :
    (prime48128 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime48128]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert48128_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert48128_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48128_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48128_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
