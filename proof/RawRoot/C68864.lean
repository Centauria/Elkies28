import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block68864
theorem hp869707 : Nat.Prime 869707 := by norm_num
theorem hc1869707 : (K28Cubic.c1 : ZMod 869707) ≠ 0 := by decide
theorem hpExp869707 : ¬ 869707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869717 : Nat.Prime 869717 := by norm_num
theorem hc1869717 : (K28Cubic.c1 : ZMod 869717) ≠ 0 := by decide
theorem hpExp869717 : ¬ 869717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869753 : Nat.Prime 869753 := by norm_num
theorem hc1869753 : (K28Cubic.c1 : ZMod 869753) ≠ 0 := by decide
theorem hpExp869753 : ¬ 869753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869773 : Nat.Prime 869773 := by norm_num
theorem hc1869773 : (K28Cubic.c1 : ZMod 869773) ≠ 0 := by decide
theorem hpExp869773 : ¬ 869773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869777 : Nat.Prime 869777 := by norm_num
theorem hc1869777 : (K28Cubic.c1 : ZMod 869777) ≠ 0 := by decide
theorem hpExp869777 : ¬ 869777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869779 : Nat.Prime 869779 := by norm_num
theorem hc1869779 : (K28Cubic.c1 : ZMod 869779) ≠ 0 := by decide
theorem hpExp869779 : ¬ 869779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869807 : Nat.Prime 869807 := by norm_num
theorem hc1869807 : (K28Cubic.c1 : ZMod 869807) ≠ 0 := by decide
theorem hpExp869807 : ¬ 869807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869819 : Nat.Prime 869819 := by norm_num
theorem hc1869819 : (K28Cubic.c1 : ZMod 869819) ≠ 0 := by decide
theorem hpExp869819 : ¬ 869819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869849 : Nat.Prime 869849 := by norm_num
theorem hc1869849 : (K28Cubic.c1 : ZMod 869849) ≠ 0 := by decide
theorem hpExp869849 : ¬ 869849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869863 : Nat.Prime 869863 := by norm_num
theorem hc1869863 : (K28Cubic.c1 : ZMod 869863) ≠ 0 := by decide
theorem hpExp869863 : ¬ 869863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869879 : Nat.Prime 869879 := by norm_num
theorem hc1869879 : (K28Cubic.c1 : ZMod 869879) ≠ 0 := by decide
theorem hpExp869879 : ¬ 869879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869887 : Nat.Prime 869887 := by norm_num
theorem hc1869887 : (K28Cubic.c1 : ZMod 869887) ≠ 0 := by decide
theorem hpExp869887 : ¬ 869887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869893 : Nat.Prime 869893 := by norm_num
theorem hc1869893 : (K28Cubic.c1 : ZMod 869893) ≠ 0 := by decide
theorem hpExp869893 : ¬ 869893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869899 : Nat.Prime 869899 := by norm_num
theorem hc1869899 : (K28Cubic.c1 : ZMod 869899) ≠ 0 := by decide
theorem hpExp869899 : ¬ 869899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869909 : Nat.Prime 869909 := by norm_num
theorem hc1869909 : (K28Cubic.c1 : ZMod 869909) ≠ 0 := by decide
theorem hpExp869909 : ¬ 869909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869927 : Nat.Prime 869927 := by norm_num
theorem hc1869927 : (K28Cubic.c1 : ZMod 869927) ≠ 0 := by decide
theorem hpExp869927 : ¬ 869927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp869989 : Nat.Prime 869989 := by norm_num
theorem hc1869989 : (K28Cubic.c1 : ZMod 869989) ≠ 0 := by decide
theorem hpExp869989 : ¬ 869989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 869989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870013 : Nat.Prime 870013 := by norm_num
theorem hc1870013 : (K28Cubic.c1 : ZMod 870013) ≠ 0 := by decide
theorem hpExp870013 : ¬ 870013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870031 : Nat.Prime 870031 := by norm_num
theorem hc1870031 : (K28Cubic.c1 : ZMod 870031) ≠ 0 := by decide
theorem hpExp870031 : ¬ 870031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870047 : Nat.Prime 870047 := by norm_num
theorem hc1870047 : (K28Cubic.c1 : ZMod 870047) ≠ 0 := by decide
theorem hpExp870047 : ¬ 870047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870049 : Nat.Prime 870049 := by norm_num
theorem hc1870049 : (K28Cubic.c1 : ZMod 870049) ≠ 0 := by decide
theorem hpExp870049 : ¬ 870049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870059 : Nat.Prime 870059 := by norm_num
theorem hc1870059 : (K28Cubic.c1 : ZMod 870059) ≠ 0 := by decide
theorem hpExp870059 : ¬ 870059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870083 : Nat.Prime 870083 := by norm_num
theorem hc1870083 : (K28Cubic.c1 : ZMod 870083) ≠ 0 := by decide
theorem hpExp870083 : ¬ 870083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870097 : Nat.Prime 870097 := by norm_num
theorem hc1870097 : (K28Cubic.c1 : ZMod 870097) ≠ 0 := by decide
theorem hpExp870097 : ¬ 870097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870109 : Nat.Prime 870109 := by norm_num
theorem hc1870109 : (K28Cubic.c1 : ZMod 870109) ≠ 0 := by decide
theorem hpExp870109 : ¬ 870109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870127 : Nat.Prime 870127 := by norm_num
theorem hc1870127 : (K28Cubic.c1 : ZMod 870127) ≠ 0 := by decide
theorem hpExp870127 : ¬ 870127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870131 : Nat.Prime 870131 := by norm_num
theorem hc1870131 : (K28Cubic.c1 : ZMod 870131) ≠ 0 := by decide
theorem hpExp870131 : ¬ 870131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870137 : Nat.Prime 870137 := by norm_num
theorem hc1870137 : (K28Cubic.c1 : ZMod 870137) ≠ 0 := by decide
theorem hpExp870137 : ¬ 870137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870151 : Nat.Prime 870151 := by norm_num
theorem hc1870151 : (K28Cubic.c1 : ZMod 870151) ≠ 0 := by decide
theorem hpExp870151 : ¬ 870151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870161 : Nat.Prime 870161 := by norm_num
theorem hc1870161 : (K28Cubic.c1 : ZMod 870161) ≠ 0 := by decide
theorem hpExp870161 : ¬ 870161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870169 : Nat.Prime 870169 := by norm_num
theorem hc1870169 : (K28Cubic.c1 : ZMod 870169) ≠ 0 := by decide
theorem hpExp870169 : ¬ 870169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870173 : Nat.Prime 870173 := by norm_num
theorem hc1870173 : (K28Cubic.c1 : ZMod 870173) ≠ 0 := by decide
theorem hpExp870173 : ¬ 870173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870197 : Nat.Prime 870197 := by norm_num
theorem hc1870197 : (K28Cubic.c1 : ZMod 870197) ≠ 0 := by decide
theorem hpExp870197 : ¬ 870197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870211 : Nat.Prime 870211 := by norm_num
theorem hc1870211 : (K28Cubic.c1 : ZMod 870211) ≠ 0 := by decide
theorem hpExp870211 : ¬ 870211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870223 : Nat.Prime 870223 := by norm_num
theorem hc1870223 : (K28Cubic.c1 : ZMod 870223) ≠ 0 := by decide
theorem hpExp870223 : ¬ 870223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870229 : Nat.Prime 870229 := by norm_num
theorem hc1870229 : (K28Cubic.c1 : ZMod 870229) ≠ 0 := by decide
theorem hpExp870229 : ¬ 870229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870239 : Nat.Prime 870239 := by norm_num
theorem hc1870239 : (K28Cubic.c1 : ZMod 870239) ≠ 0 := by decide
theorem hpExp870239 : ¬ 870239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870241 : Nat.Prime 870241 := by norm_num
theorem hc1870241 : (K28Cubic.c1 : ZMod 870241) ≠ 0 := by decide
theorem hpExp870241 : ¬ 870241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870323 : Nat.Prime 870323 := by norm_num
theorem hc1870323 : (K28Cubic.c1 : ZMod 870323) ≠ 0 := by decide
theorem hpExp870323 : ¬ 870323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870391 : Nat.Prime 870391 := by norm_num
theorem hc1870391 : (K28Cubic.c1 : ZMod 870391) ≠ 0 := by decide
theorem hpExp870391 : ¬ 870391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870403 : Nat.Prime 870403 := by norm_num
theorem hc1870403 : (K28Cubic.c1 : ZMod 870403) ≠ 0 := by decide
theorem hpExp870403 : ¬ 870403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870407 : Nat.Prime 870407 := by norm_num
theorem hc1870407 : (K28Cubic.c1 : ZMod 870407) ≠ 0 := by decide
theorem hpExp870407 : ¬ 870407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870413 : Nat.Prime 870413 := by norm_num
theorem hc1870413 : (K28Cubic.c1 : ZMod 870413) ≠ 0 := by decide
theorem hpExp870413 : ¬ 870413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870431 : Nat.Prime 870431 := by norm_num
theorem hc1870431 : (K28Cubic.c1 : ZMod 870431) ≠ 0 := by decide
theorem hpExp870431 : ¬ 870431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870437 : Nat.Prime 870437 := by norm_num
theorem hc1870437 : (K28Cubic.c1 : ZMod 870437) ≠ 0 := by decide
theorem hpExp870437 : ¬ 870437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870461 : Nat.Prime 870461 := by norm_num
theorem hc1870461 : (K28Cubic.c1 : ZMod 870461) ≠ 0 := by decide
theorem hpExp870461 : ¬ 870461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870491 : Nat.Prime 870491 := by norm_num
theorem hc1870491 : (K28Cubic.c1 : ZMod 870491) ≠ 0 := by decide
theorem hpExp870491 : ¬ 870491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870497 : Nat.Prime 870497 := by norm_num
theorem hc1870497 : (K28Cubic.c1 : ZMod 870497) ≠ 0 := by decide
theorem hpExp870497 : ¬ 870497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870517 : Nat.Prime 870517 := by norm_num
theorem hc1870517 : (K28Cubic.c1 : ZMod 870517) ≠ 0 := by decide
theorem hpExp870517 : ¬ 870517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870533 : Nat.Prime 870533 := by norm_num
theorem hc1870533 : (K28Cubic.c1 : ZMod 870533) ≠ 0 := by decide
theorem hpExp870533 : ¬ 870533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870547 : Nat.Prime 870547 := by norm_num
theorem hc1870547 : (K28Cubic.c1 : ZMod 870547) ≠ 0 := by decide
theorem hpExp870547 : ¬ 870547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870577 : Nat.Prime 870577 := by norm_num
theorem hc1870577 : (K28Cubic.c1 : ZMod 870577) ≠ 0 := by decide
theorem hpExp870577 : ¬ 870577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870589 : Nat.Prime 870589 := by norm_num
theorem hc1870589 : (K28Cubic.c1 : ZMod 870589) ≠ 0 := by decide
theorem hpExp870589 : ¬ 870589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870601 : Nat.Prime 870601 := by norm_num
theorem hc1870601 : (K28Cubic.c1 : ZMod 870601) ≠ 0 := by decide
theorem hpExp870601 : ¬ 870601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870613 : Nat.Prime 870613 := by norm_num
theorem hc1870613 : (K28Cubic.c1 : ZMod 870613) ≠ 0 := by decide
theorem hpExp870613 : ¬ 870613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870629 : Nat.Prime 870629 := by norm_num
theorem hc1870629 : (K28Cubic.c1 : ZMod 870629) ≠ 0 := by decide
theorem hpExp870629 : ¬ 870629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870641 : Nat.Prime 870641 := by norm_num
theorem hc1870641 : (K28Cubic.c1 : ZMod 870641) ≠ 0 := by decide
theorem hpExp870641 : ¬ 870641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870643 : Nat.Prime 870643 := by norm_num
theorem hc1870643 : (K28Cubic.c1 : ZMod 870643) ≠ 0 := by decide
theorem hpExp870643 : ¬ 870643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870679 : Nat.Prime 870679 := by norm_num
theorem hc1870679 : (K28Cubic.c1 : ZMod 870679) ≠ 0 := by decide
theorem hpExp870679 : ¬ 870679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870703 : Nat.Prime 870703 := by norm_num
theorem hc1870703 : (K28Cubic.c1 : ZMod 870703) ≠ 0 := by decide
theorem hpExp870703 : ¬ 870703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870731 : Nat.Prime 870731 := by norm_num
theorem hc1870731 : (K28Cubic.c1 : ZMod 870731) ≠ 0 := by decide
theorem hpExp870731 : ¬ 870731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870743 : Nat.Prime 870743 := by norm_num
theorem hc1870743 : (K28Cubic.c1 : ZMod 870743) ≠ 0 := by decide
theorem hpExp870743 : ¬ 870743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870787 : Nat.Prime 870787 := by norm_num
theorem hc1870787 : (K28Cubic.c1 : ZMod 870787) ≠ 0 := by decide
theorem hpExp870787 : ¬ 870787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870809 : Nat.Prime 870809 := by norm_num
theorem hc1870809 : (K28Cubic.c1 : ZMod 870809) ≠ 0 := by decide
theorem hpExp870809 : ¬ 870809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870811 : Nat.Prime 870811 := by norm_num
theorem hc1870811 : (K28Cubic.c1 : ZMod 870811) ≠ 0 := by decide
theorem hpExp870811 : ¬ 870811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870823 : Nat.Prime 870823 := by norm_num
theorem hc1870823 : (K28Cubic.c1 : ZMod 870823) ≠ 0 := by decide
theorem hpExp870823 : ¬ 870823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870833 : Nat.Prime 870833 := by norm_num
theorem hc1870833 : (K28Cubic.c1 : ZMod 870833) ≠ 0 := by decide
theorem hpExp870833 : ¬ 870833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870853 : Nat.Prime 870853 := by norm_num
theorem hc1870853 : (K28Cubic.c1 : ZMod 870853) ≠ 0 := by decide
theorem hpExp870853 : ¬ 870853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870871 : Nat.Prime 870871 := by norm_num
theorem hc1870871 : (K28Cubic.c1 : ZMod 870871) ≠ 0 := by decide
theorem hpExp870871 : ¬ 870871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870889 : Nat.Prime 870889 := by norm_num
theorem hc1870889 : (K28Cubic.c1 : ZMod 870889) ≠ 0 := by decide
theorem hpExp870889 : ¬ 870889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870911 : Nat.Prime 870911 := by norm_num
theorem hc1870911 : (K28Cubic.c1 : ZMod 870911) ≠ 0 := by decide
theorem hpExp870911 : ¬ 870911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870931 : Nat.Prime 870931 := by norm_num
theorem hc1870931 : (K28Cubic.c1 : ZMod 870931) ≠ 0 := by decide
theorem hpExp870931 : ¬ 870931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870953 : Nat.Prime 870953 := by norm_num
theorem hc1870953 : (K28Cubic.c1 : ZMod 870953) ≠ 0 := by decide
theorem hpExp870953 : ¬ 870953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870967 : Nat.Prime 870967 := by norm_num
theorem hc1870967 : (K28Cubic.c1 : ZMod 870967) ≠ 0 := by decide
theorem hpExp870967 : ¬ 870967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870983 : Nat.Prime 870983 := by norm_num
theorem hc1870983 : (K28Cubic.c1 : ZMod 870983) ≠ 0 := by decide
theorem hpExp870983 : ¬ 870983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp870997 : Nat.Prime 870997 := by norm_num
theorem hc1870997 : (K28Cubic.c1 : ZMod 870997) ≠ 0 := by decide
theorem hpExp870997 : ¬ 870997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 870997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871027 : Nat.Prime 871027 := by norm_num
theorem hc1871027 : (K28Cubic.c1 : ZMod 871027) ≠ 0 := by decide
theorem hpExp871027 : ¬ 871027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871037 : Nat.Prime 871037 := by norm_num
theorem hc1871037 : (K28Cubic.c1 : ZMod 871037) ≠ 0 := by decide
theorem hpExp871037 : ¬ 871037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871061 : Nat.Prime 871061 := by norm_num
theorem hc1871061 : (K28Cubic.c1 : ZMod 871061) ≠ 0 := by decide
theorem hpExp871061 : ¬ 871061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871103 : Nat.Prime 871103 := by norm_num
theorem hc1871103 : (K28Cubic.c1 : ZMod 871103) ≠ 0 := by decide
theorem hpExp871103 : ¬ 871103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871159 : Nat.Prime 871159 := by norm_num
theorem hc1871159 : (K28Cubic.c1 : ZMod 871159) ≠ 0 := by decide
theorem hpExp871159 : ¬ 871159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871163 : Nat.Prime 871163 := by norm_num
theorem hc1871163 : (K28Cubic.c1 : ZMod 871163) ≠ 0 := by decide
theorem hpExp871163 : ¬ 871163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871177 : Nat.Prime 871177 := by norm_num
theorem hc1871177 : (K28Cubic.c1 : ZMod 871177) ≠ 0 := by decide
theorem hpExp871177 : ¬ 871177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871181 : Nat.Prime 871181 := by norm_num
theorem hc1871181 : (K28Cubic.c1 : ZMod 871181) ≠ 0 := by decide
theorem hpExp871181 : ¬ 871181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871229 : Nat.Prime 871229 := by norm_num
theorem hc1871229 : (K28Cubic.c1 : ZMod 871229) ≠ 0 := by decide
theorem hpExp871229 : ¬ 871229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871231 : Nat.Prime 871231 := by norm_num
theorem hc1871231 : (K28Cubic.c1 : ZMod 871231) ≠ 0 := by decide
theorem hpExp871231 : ¬ 871231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871259 : Nat.Prime 871259 := by norm_num
theorem hc1871259 : (K28Cubic.c1 : ZMod 871259) ≠ 0 := by decide
theorem hpExp871259 : ¬ 871259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871271 : Nat.Prime 871271 := by norm_num
theorem hc1871271 : (K28Cubic.c1 : ZMod 871271) ≠ 0 := by decide
theorem hpExp871271 : ¬ 871271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871303 : Nat.Prime 871303 := by norm_num
theorem hc1871303 : (K28Cubic.c1 : ZMod 871303) ≠ 0 := by decide
theorem hpExp871303 : ¬ 871303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871337 : Nat.Prime 871337 := by norm_num
theorem hc1871337 : (K28Cubic.c1 : ZMod 871337) ≠ 0 := by decide
theorem hpExp871337 : ¬ 871337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871349 : Nat.Prime 871349 := by norm_num
theorem hc1871349 : (K28Cubic.c1 : ZMod 871349) ≠ 0 := by decide
theorem hpExp871349 : ¬ 871349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871393 : Nat.Prime 871393 := by norm_num
theorem hc1871393 : (K28Cubic.c1 : ZMod 871393) ≠ 0 := by decide
theorem hpExp871393 : ¬ 871393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871439 : Nat.Prime 871439 := by norm_num
theorem hc1871439 : (K28Cubic.c1 : ZMod 871439) ≠ 0 := by decide
theorem hpExp871439 : ¬ 871439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871459 : Nat.Prime 871459 := by norm_num
theorem hc1871459 : (K28Cubic.c1 : ZMod 871459) ≠ 0 := by decide
theorem hpExp871459 : ¬ 871459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871463 : Nat.Prime 871463 := by norm_num
theorem hc1871463 : (K28Cubic.c1 : ZMod 871463) ≠ 0 := by decide
theorem hpExp871463 : ¬ 871463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871477 : Nat.Prime 871477 := by norm_num
theorem hc1871477 : (K28Cubic.c1 : ZMod 871477) ≠ 0 := by decide
theorem hpExp871477 : ¬ 871477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871513 : Nat.Prime 871513 := by norm_num
theorem hc1871513 : (K28Cubic.c1 : ZMod 871513) ≠ 0 := by decide
theorem hpExp871513 : ¬ 871513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871517 : Nat.Prime 871517 := by norm_num
theorem hc1871517 : (K28Cubic.c1 : ZMod 871517) ≠ 0 := by decide
theorem hpExp871517 : ¬ 871517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871531 : Nat.Prime 871531 := by norm_num
theorem hc1871531 : (K28Cubic.c1 : ZMod 871531) ≠ 0 := by decide
theorem hpExp871531 : ¬ 871531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871553 : Nat.Prime 871553 := by norm_num
theorem hc1871553 : (K28Cubic.c1 : ZMod 871553) ≠ 0 := by decide
theorem hpExp871553 : ¬ 871553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871571 : Nat.Prime 871571 := by norm_num
theorem hc1871571 : (K28Cubic.c1 : ZMod 871571) ≠ 0 := by decide
theorem hpExp871571 : ¬ 871571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871589 : Nat.Prime 871589 := by norm_num
theorem hc1871589 : (K28Cubic.c1 : ZMod 871589) ≠ 0 := by decide
theorem hpExp871589 : ¬ 871589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871643 : Nat.Prime 871643 := by norm_num
theorem hc1871643 : (K28Cubic.c1 : ZMod 871643) ≠ 0 := by decide
theorem hpExp871643 : ¬ 871643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871649 : Nat.Prime 871649 := by norm_num
theorem hc1871649 : (K28Cubic.c1 : ZMod 871649) ≠ 0 := by decide
theorem hpExp871649 : ¬ 871649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871657 : Nat.Prime 871657 := by norm_num
theorem hc1871657 : (K28Cubic.c1 : ZMod 871657) ≠ 0 := by decide
theorem hpExp871657 : ¬ 871657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871679 : Nat.Prime 871679 := by norm_num
theorem hc1871679 : (K28Cubic.c1 : ZMod 871679) ≠ 0 := by decide
theorem hpExp871679 : ¬ 871679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871681 : Nat.Prime 871681 := by norm_num
theorem hc1871681 : (K28Cubic.c1 : ZMod 871681) ≠ 0 := by decide
theorem hpExp871681 : ¬ 871681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871687 : Nat.Prime 871687 := by norm_num
theorem hc1871687 : (K28Cubic.c1 : ZMod 871687) ≠ 0 := by decide
theorem hpExp871687 : ¬ 871687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871763 : Nat.Prime 871763 := by norm_num
theorem hc1871763 : (K28Cubic.c1 : ZMod 871763) ≠ 0 := by decide
theorem hpExp871763 : ¬ 871763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871771 : Nat.Prime 871771 := by norm_num
theorem hc1871771 : (K28Cubic.c1 : ZMod 871771) ≠ 0 := by decide
theorem hpExp871771 : ¬ 871771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871789 : Nat.Prime 871789 := by norm_num
theorem hc1871789 : (K28Cubic.c1 : ZMod 871789) ≠ 0 := by decide
theorem hpExp871789 : ¬ 871789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871817 : Nat.Prime 871817 := by norm_num
theorem hc1871817 : (K28Cubic.c1 : ZMod 871817) ≠ 0 := by decide
theorem hpExp871817 : ¬ 871817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871823 : Nat.Prime 871823 := by norm_num
theorem hc1871823 : (K28Cubic.c1 : ZMod 871823) ≠ 0 := by decide
theorem hpExp871823 : ¬ 871823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871837 : Nat.Prime 871837 := by norm_num
theorem hc1871837 : (K28Cubic.c1 : ZMod 871837) ≠ 0 := by decide
theorem hpExp871837 : ¬ 871837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871883 : Nat.Prime 871883 := by norm_num
theorem hc1871883 : (K28Cubic.c1 : ZMod 871883) ≠ 0 := by decide
theorem hpExp871883 : ¬ 871883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871901 : Nat.Prime 871901 := by norm_num
theorem hc1871901 : (K28Cubic.c1 : ZMod 871901) ≠ 0 := by decide
theorem hpExp871901 : ¬ 871901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871931 : Nat.Prime 871931 := by norm_num
theorem hc1871931 : (K28Cubic.c1 : ZMod 871931) ≠ 0 := by decide
theorem hpExp871931 : ¬ 871931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871957 : Nat.Prime 871957 := by norm_num
theorem hc1871957 : (K28Cubic.c1 : ZMod 871957) ≠ 0 := by decide
theorem hpExp871957 : ¬ 871957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871963 : Nat.Prime 871963 := by norm_num
theorem hc1871963 : (K28Cubic.c1 : ZMod 871963) ≠ 0 := by decide
theorem hpExp871963 : ¬ 871963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871973 : Nat.Prime 871973 := by norm_num
theorem hc1871973 : (K28Cubic.c1 : ZMod 871973) ≠ 0 := by decide
theorem hpExp871973 : ¬ 871973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp871993 : Nat.Prime 871993 := by norm_num
theorem hc1871993 : (K28Cubic.c1 : ZMod 871993) ≠ 0 := by decide
theorem hpExp871993 : ¬ 871993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 871993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872017 : Nat.Prime 872017 := by norm_num
theorem hc1872017 : (K28Cubic.c1 : ZMod 872017) ≠ 0 := by decide
theorem hpExp872017 : ¬ 872017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872023 : Nat.Prime 872023 := by norm_num
theorem hc1872023 : (K28Cubic.c1 : ZMod 872023) ≠ 0 := by decide
theorem hpExp872023 : ¬ 872023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872041 : Nat.Prime 872041 := by norm_num
theorem hc1872041 : (K28Cubic.c1 : ZMod 872041) ≠ 0 := by decide
theorem hpExp872041 : ¬ 872041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872057 : Nat.Prime 872057 := by norm_num
theorem hc1872057 : (K28Cubic.c1 : ZMod 872057) ≠ 0 := by decide
theorem hpExp872057 : ¬ 872057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872071 : Nat.Prime 872071 := by norm_num
theorem hc1872071 : (K28Cubic.c1 : ZMod 872071) ≠ 0 := by decide
theorem hpExp872071 : ¬ 872071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872077 : Nat.Prime 872077 := by norm_num
theorem hc1872077 : (K28Cubic.c1 : ZMod 872077) ≠ 0 := by decide
theorem hpExp872077 : ¬ 872077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872099 : Nat.Prime 872099 := by norm_num
theorem hc1872099 : (K28Cubic.c1 : ZMod 872099) ≠ 0 := by decide
theorem hpExp872099 : ¬ 872099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872129 : Nat.Prime 872129 := by norm_num
theorem hc1872129 : (K28Cubic.c1 : ZMod 872129) ≠ 0 := by decide
theorem hpExp872129 : ¬ 872129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872141 : Nat.Prime 872141 := by norm_num
theorem hc1872141 : (K28Cubic.c1 : ZMod 872141) ≠ 0 := by decide
theorem hpExp872141 : ¬ 872141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872149 : Nat.Prime 872149 := by norm_num
theorem hc1872149 : (K28Cubic.c1 : ZMod 872149) ≠ 0 := by decide
theorem hpExp872149 : ¬ 872149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872159 : Nat.Prime 872159 := by norm_num
theorem hc1872159 : (K28Cubic.c1 : ZMod 872159) ≠ 0 := by decide
theorem hpExp872159 : ¬ 872159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872161 : Nat.Prime 872161 := by norm_num
theorem hc1872161 : (K28Cubic.c1 : ZMod 872161) ≠ 0 := by decide
theorem hpExp872161 : ¬ 872161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872173 : Nat.Prime 872173 := by norm_num
theorem hc1872173 : (K28Cubic.c1 : ZMod 872173) ≠ 0 := by decide
theorem hpExp872173 : ¬ 872173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872177 : Nat.Prime 872177 := by norm_num
theorem hc1872177 : (K28Cubic.c1 : ZMod 872177) ≠ 0 := by decide
theorem hpExp872177 : ¬ 872177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872189 : Nat.Prime 872189 := by norm_num
theorem hc1872189 : (K28Cubic.c1 : ZMod 872189) ≠ 0 := by decide
theorem hpExp872189 : ¬ 872189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872203 : Nat.Prime 872203 := by norm_num
theorem hc1872203 : (K28Cubic.c1 : ZMod 872203) ≠ 0 := by decide
theorem hpExp872203 : ¬ 872203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872231 : Nat.Prime 872231 := by norm_num
theorem hc1872231 : (K28Cubic.c1 : ZMod 872231) ≠ 0 := by decide
theorem hpExp872231 : ¬ 872231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872237 : Nat.Prime 872237 := by norm_num
theorem hc1872237 : (K28Cubic.c1 : ZMod 872237) ≠ 0 := by decide
theorem hpExp872237 : ¬ 872237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872243 : Nat.Prime 872243 := by norm_num
theorem hc1872243 : (K28Cubic.c1 : ZMod 872243) ≠ 0 := by decide
theorem hpExp872243 : ¬ 872243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872251 : Nat.Prime 872251 := by norm_num
theorem hc1872251 : (K28Cubic.c1 : ZMod 872251) ≠ 0 := by decide
theorem hpExp872251 : ¬ 872251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872257 : Nat.Prime 872257 := by norm_num
theorem hc1872257 : (K28Cubic.c1 : ZMod 872257) ≠ 0 := by decide
theorem hpExp872257 : ¬ 872257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872269 : Nat.Prime 872269 := by norm_num
theorem hc1872269 : (K28Cubic.c1 : ZMod 872269) ≠ 0 := by decide
theorem hpExp872269 : ¬ 872269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872281 : Nat.Prime 872281 := by norm_num
theorem hc1872281 : (K28Cubic.c1 : ZMod 872281) ≠ 0 := by decide
theorem hpExp872281 : ¬ 872281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872317 : Nat.Prime 872317 := by norm_num
theorem hc1872317 : (K28Cubic.c1 : ZMod 872317) ≠ 0 := by decide
theorem hpExp872317 : ¬ 872317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872323 : Nat.Prime 872323 := by norm_num
theorem hc1872323 : (K28Cubic.c1 : ZMod 872323) ≠ 0 := by decide
theorem hpExp872323 : ¬ 872323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872351 : Nat.Prime 872351 := by norm_num
theorem hc1872351 : (K28Cubic.c1 : ZMod 872351) ≠ 0 := by decide
theorem hpExp872351 : ¬ 872351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872353 : Nat.Prime 872353 := by norm_num
theorem hc1872353 : (K28Cubic.c1 : ZMod 872353) ≠ 0 := by decide
theorem hpExp872353 : ¬ 872353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872369 : Nat.Prime 872369 := by norm_num
theorem hc1872369 : (K28Cubic.c1 : ZMod 872369) ≠ 0 := by decide
theorem hpExp872369 : ¬ 872369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872381 : Nat.Prime 872381 := by norm_num
theorem hc1872381 : (K28Cubic.c1 : ZMod 872381) ≠ 0 := by decide
theorem hpExp872381 : ¬ 872381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872411 : Nat.Prime 872411 := by norm_num
theorem hc1872411 : (K28Cubic.c1 : ZMod 872411) ≠ 0 := by decide
theorem hpExp872411 : ¬ 872411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872419 : Nat.Prime 872419 := by norm_num
theorem hc1872419 : (K28Cubic.c1 : ZMod 872419) ≠ 0 := by decide
theorem hpExp872419 : ¬ 872419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872437 : Nat.Prime 872437 := by norm_num
theorem hc1872437 : (K28Cubic.c1 : ZMod 872437) ≠ 0 := by decide
theorem hpExp872437 : ¬ 872437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872453 : Nat.Prime 872453 := by norm_num
theorem hc1872453 : (K28Cubic.c1 : ZMod 872453) ≠ 0 := by decide
theorem hpExp872453 : ¬ 872453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872477 : Nat.Prime 872477 := by norm_num
theorem hc1872477 : (K28Cubic.c1 : ZMod 872477) ≠ 0 := by decide
theorem hpExp872477 : ¬ 872477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872533 : Nat.Prime 872533 := by norm_num
theorem hc1872533 : (K28Cubic.c1 : ZMod 872533) ≠ 0 := by decide
theorem hpExp872533 : ¬ 872533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp872561 : Nat.Prime 872561 := by norm_num
theorem hc1872561 : (K28Cubic.c1 : ZMod 872561) ≠ 0 := by decide
theorem hpExp872561 : ¬ 872561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 872561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block68864

/-- Raw-root certificates 68864 through 69119; original columns are stored explicitly. -/
def cert68864 : Fin 256 → RootCert := ![
  { original := ⟨68881, by norm_num⟩, p := 869707, hp := Block68864.hp869707, r := 706869, t := 732558, hrt := by decide, hc1 := Block68864.hc1869707, hpExp := Block68864.hpExp869707, ht := by decide },
  { original := ⟨68882, by norm_num⟩, p := 869707, hp := Block68864.hp869707, r := 863112, t := 679857, hrt := by decide, hc1 := Block68864.hc1869707, hpExp := Block68864.hpExp869707, ht := by decide },
  { original := ⟨68883, by norm_num⟩, p := 869717, hp := Block68864.hp869717, r := 432295, t := 528970, hrt := by decide, hc1 := Block68864.hc1869717, hpExp := Block68864.hpExp869717, ht := by decide },
  { original := ⟨68884, by norm_num⟩, p := 869717, hp := Block68864.hp869717, r := 566771, t := 398832, hrt := by decide, hc1 := Block68864.hc1869717, hpExp := Block68864.hpExp869717, ht := by decide },
  { original := ⟨68885, by norm_num⟩, p := 869717, hp := Block68864.hp869717, r := 747779, t := 811632, hrt := by decide, hc1 := Block68864.hc1869717, hpExp := Block68864.hpExp869717, ht := by decide },
  { original := ⟨68886, by norm_num⟩, p := 869753, hp := Block68864.hp869753, r := 251198, t := 221119, hrt := by decide, hc1 := Block68864.hc1869753, hpExp := Block68864.hpExp869753, ht := by decide },
  { original := ⟨68887, by norm_num⟩, p := 869773, hp := Block68864.hp869773, r := 133849, t := 169718, hrt := by decide, hc1 := Block68864.hc1869773, hpExp := Block68864.hpExp869773, ht := by decide },
  { original := ⟨68888, by norm_num⟩, p := 869773, hp := Block68864.hp869773, r := 270122, t := 65887, hrt := by decide, hc1 := Block68864.hc1869773, hpExp := Block68864.hpExp869773, ht := by decide },
  { original := ⟨68889, by norm_num⟩, p := 869773, hp := Block68864.hp869773, r := 623973, t := 634168, hrt := by decide, hc1 := Block68864.hc1869773, hpExp := Block68864.hpExp869773, ht := by decide },
  { original := ⟨68890, by norm_num⟩, p := 869777, hp := Block68864.hp869777, r := 749310, t := 138806, hrt := by decide, hc1 := Block68864.hc1869777, hpExp := Block68864.hpExp869777, ht := by decide },
  { original := ⟨68891, by norm_num⟩, p := 869779, hp := Block68864.hp869779, r := 570874, t := 644759, hrt := by decide, hc1 := Block68864.hc1869779, hpExp := Block68864.hpExp869779, ht := by decide },
  { original := ⟨68892, by norm_num⟩, p := 869779, hp := Block68864.hp869779, r := 608480, t := 663523, hrt := by decide, hc1 := Block68864.hc1869779, hpExp := Block68864.hpExp869779, ht := by decide },
  { original := ⟨68893, by norm_num⟩, p := 869779, hp := Block68864.hp869779, r := 638726, t := 431276, hrt := by decide, hc1 := Block68864.hc1869779, hpExp := Block68864.hpExp869779, ht := by decide },
  { original := ⟨68894, by norm_num⟩, p := 869807, hp := Block68864.hp869807, r := 278362, t := 442265, hrt := by decide, hc1 := Block68864.hc1869807, hpExp := Block68864.hpExp869807, ht := by decide },
  { original := ⟨68895, by norm_num⟩, p := 869807, hp := Block68864.hp869807, r := 432046, t := 474494, hrt := by decide, hc1 := Block68864.hc1869807, hpExp := Block68864.hpExp869807, ht := by decide },
  { original := ⟨68896, by norm_num⟩, p := 869807, hp := Block68864.hp869807, r := 454393, t := 822855, hrt := by decide, hc1 := Block68864.hc1869807, hpExp := Block68864.hpExp869807, ht := by decide },
  { original := ⟨68897, by norm_num⟩, p := 869819, hp := Block68864.hp869819, r := 147213, t := 783150, hrt := by decide, hc1 := Block68864.hc1869819, hpExp := Block68864.hpExp869819, ht := by decide },
  { original := ⟨68898, by norm_num⟩, p := 869849, hp := Block68864.hp869849, r := 107216, t := 260734, hrt := by decide, hc1 := Block68864.hc1869849, hpExp := Block68864.hpExp869849, ht := by decide },
  { original := ⟨68899, by norm_num⟩, p := 869849, hp := Block68864.hp869849, r := 661269, t := 280654, hrt := by decide, hc1 := Block68864.hc1869849, hpExp := Block68864.hpExp869849, ht := by decide },
  { original := ⟨68900, by norm_num⟩, p := 869849, hp := Block68864.hp869849, r := 858287, t := 328461, hrt := by decide, hc1 := Block68864.hc1869849, hpExp := Block68864.hpExp869849, ht := by decide },
  { original := ⟨68901, by norm_num⟩, p := 869863, hp := Block68864.hp869863, r := 848966, t := 18229, hrt := by decide, hc1 := Block68864.hc1869863, hpExp := Block68864.hpExp869863, ht := by decide },
  { original := ⟨68902, by norm_num⟩, p := 869879, hp := Block68864.hp869879, r := 661029, t := 103482, hrt := by decide, hc1 := Block68864.hc1869879, hpExp := Block68864.hpExp869879, ht := by decide },
  { original := ⟨68903, by norm_num⟩, p := 869887, hp := Block68864.hp869887, r := 59123, t := 30505, hrt := by decide, hc1 := Block68864.hc1869887, hpExp := Block68864.hpExp869887, ht := by decide },
  { original := ⟨68904, by norm_num⟩, p := 869887, hp := Block68864.hp869887, r := 713153, t := 575229, hrt := by decide, hc1 := Block68864.hc1869887, hpExp := Block68864.hpExp869887, ht := by decide },
  { original := ⟨68905, by norm_num⟩, p := 869887, hp := Block68864.hp869887, r := 723922, t := 264153, hrt := by decide, hc1 := Block68864.hc1869887, hpExp := Block68864.hpExp869887, ht := by decide },
  { original := ⟨68906, by norm_num⟩, p := 869893, hp := Block68864.hp869893, r := 70516, t := 76616, hrt := by decide, hc1 := Block68864.hc1869893, hpExp := Block68864.hpExp869893, ht := by decide },
  { original := ⟨68907, by norm_num⟩, p := 869893, hp := Block68864.hp869893, r := 698113, t := 740271, hrt := by decide, hc1 := Block68864.hc1869893, hpExp := Block68864.hpExp869893, ht := by decide },
  { original := ⟨68908, by norm_num⟩, p := 869893, hp := Block68864.hp869893, r := 713957, t := 53006, hrt := by decide, hc1 := Block68864.hc1869893, hpExp := Block68864.hpExp869893, ht := by decide },
  { original := ⟨68909, by norm_num⟩, p := 869899, hp := Block68864.hp869899, r := 389974, t := 13462, hrt := by decide, hc1 := Block68864.hc1869899, hpExp := Block68864.hpExp869899, ht := by decide },
  { original := ⟨68910, by norm_num⟩, p := 869909, hp := Block68864.hp869909, r := 123813, t := 363304, hrt := by decide, hc1 := Block68864.hc1869909, hpExp := Block68864.hpExp869909, ht := by decide },
  { original := ⟨68911, by norm_num⟩, p := 869927, hp := Block68864.hp869927, r := 10168, t := 531641, hrt := by decide, hc1 := Block68864.hc1869927, hpExp := Block68864.hpExp869927, ht := by decide },
  { original := ⟨68912, by norm_num⟩, p := 869989, hp := Block68864.hp869989, r := 416277, t := 577407, hrt := by decide, hc1 := Block68864.hc1869989, hpExp := Block68864.hpExp869989, ht := by decide },
  { original := ⟨68913, by norm_num⟩, p := 870013, hp := Block68864.hp870013, r := 47296, t := 783947, hrt := by decide, hc1 := Block68864.hc1870013, hpExp := Block68864.hpExp870013, ht := by decide },
  { original := ⟨68914, by norm_num⟩, p := 870013, hp := Block68864.hp870013, r := 172796, t := 424772, hrt := by decide, hc1 := Block68864.hc1870013, hpExp := Block68864.hpExp870013, ht := by decide },
  { original := ⟨68915, by norm_num⟩, p := 870013, hp := Block68864.hp870013, r := 198005, t := 531307, hrt := by decide, hc1 := Block68864.hc1870013, hpExp := Block68864.hpExp870013, ht := by decide },
  { original := ⟨68916, by norm_num⟩, p := 870031, hp := Block68864.hp870031, r := 402708, t := 183917, hrt := by decide, hc1 := Block68864.hc1870031, hpExp := Block68864.hpExp870031, ht := by decide },
  { original := ⟨68917, by norm_num⟩, p := 870047, hp := Block68864.hp870047, r := 220007, t := 462908, hrt := by decide, hc1 := Block68864.hc1870047, hpExp := Block68864.hpExp870047, ht := by decide },
  { original := ⟨68918, by norm_num⟩, p := 870047, hp := Block68864.hp870047, r := 310955, t := 411818, hrt := by decide, hc1 := Block68864.hc1870047, hpExp := Block68864.hpExp870047, ht := by decide },
  { original := ⟨68919, by norm_num⟩, p := 870047, hp := Block68864.hp870047, r := 559578, t := 865368, hrt := by decide, hc1 := Block68864.hc1870047, hpExp := Block68864.hpExp870047, ht := by decide },
  { original := ⟨68920, by norm_num⟩, p := 870049, hp := Block68864.hp870049, r := 116869, t := 369297, hrt := by decide, hc1 := Block68864.hc1870049, hpExp := Block68864.hpExp870049, ht := by decide },
  { original := ⟨68921, by norm_num⟩, p := 870049, hp := Block68864.hp870049, r := 577983, t := 64920, hrt := by decide, hc1 := Block68864.hc1870049, hpExp := Block68864.hpExp870049, ht := by decide },
  { original := ⟨68922, by norm_num⟩, p := 870049, hp := Block68864.hp870049, r := 643521, t := 435832, hrt := by decide, hc1 := Block68864.hc1870049, hpExp := Block68864.hpExp870049, ht := by decide },
  { original := ⟨68923, by norm_num⟩, p := 870059, hp := Block68864.hp870059, r := 384254, t := 479836, hrt := by decide, hc1 := Block68864.hc1870059, hpExp := Block68864.hpExp870059, ht := by decide },
  { original := ⟨68924, by norm_num⟩, p := 870083, hp := Block68864.hp870083, r := 580000, t := 432600, hrt := by decide, hc1 := Block68864.hc1870083, hpExp := Block68864.hpExp870083, ht := by decide },
  { original := ⟨68925, by norm_num⟩, p := 870097, hp := Block68864.hp870097, r := 62400, t := 355165, hrt := by decide, hc1 := Block68864.hc1870097, hpExp := Block68864.hpExp870097, ht := by decide },
  { original := ⟨68926, by norm_num⟩, p := 870109, hp := Block68864.hp870109, r := 42643, t := 513717, hrt := by decide, hc1 := Block68864.hc1870109, hpExp := Block68864.hpExp870109, ht := by decide },
  { original := ⟨68927, by norm_num⟩, p := 870109, hp := Block68864.hp870109, r := 89214, t := 783838, hrt := by decide, hc1 := Block68864.hc1870109, hpExp := Block68864.hpExp870109, ht := by decide },
  { original := ⟨68928, by norm_num⟩, p := 870109, hp := Block68864.hp870109, r := 354463, t := 442663, hrt := by decide, hc1 := Block68864.hc1870109, hpExp := Block68864.hpExp870109, ht := by decide },
  { original := ⟨68929, by norm_num⟩, p := 870127, hp := Block68864.hp870127, r := 204223, t := 567633, hrt := by decide, hc1 := Block68864.hc1870127, hpExp := Block68864.hpExp870127, ht := by decide },
  { original := ⟨68930, by norm_num⟩, p := 870127, hp := Block68864.hp870127, r := 349678, t := 492994, hrt := by decide, hc1 := Block68864.hc1870127, hpExp := Block68864.hpExp870127, ht := by decide },
  { original := ⟨68931, by norm_num⟩, p := 870127, hp := Block68864.hp870127, r := 776697, t := 679627, hrt := by decide, hc1 := Block68864.hc1870127, hpExp := Block68864.hpExp870127, ht := by decide },
  { original := ⟨68932, by norm_num⟩, p := 870131, hp := Block68864.hp870131, r := 15523, t := 54777, hrt := by decide, hc1 := Block68864.hc1870131, hpExp := Block68864.hpExp870131, ht := by decide },
  { original := ⟨68933, by norm_num⟩, p := 870137, hp := Block68864.hp870137, r := 654705, t := 770908, hrt := by decide, hc1 := Block68864.hc1870137, hpExp := Block68864.hpExp870137, ht := by decide },
  { original := ⟨68934, by norm_num⟩, p := 870151, hp := Block68864.hp870151, r := 54739, t := 493828, hrt := by decide, hc1 := Block68864.hc1870151, hpExp := Block68864.hpExp870151, ht := by decide },
  { original := ⟨68935, by norm_num⟩, p := 870151, hp := Block68864.hp870151, r := 180319, t := 369029, hrt := by decide, hc1 := Block68864.hc1870151, hpExp := Block68864.hpExp870151, ht := by decide },
  { original := ⟨68936, by norm_num⟩, p := 870151, hp := Block68864.hp870151, r := 492938, t := 7294, hrt := by decide, hc1 := Block68864.hc1870151, hpExp := Block68864.hpExp870151, ht := by decide },
  { original := ⟨68937, by norm_num⟩, p := 870161, hp := Block68864.hp870161, r := 101113, t := 128108, hrt := by decide, hc1 := Block68864.hc1870161, hpExp := Block68864.hpExp870161, ht := by decide },
  { original := ⟨68938, by norm_num⟩, p := 870169, hp := Block68864.hp870169, r := 129290, t := 446934, hrt := by decide, hc1 := Block68864.hc1870169, hpExp := Block68864.hpExp870169, ht := by decide },
  { original := ⟨68939, by norm_num⟩, p := 870169, hp := Block68864.hp870169, r := 197907, t := 304721, hrt := by decide, hc1 := Block68864.hc1870169, hpExp := Block68864.hpExp870169, ht := by decide },
  { original := ⟨68940, by norm_num⟩, p := 870169, hp := Block68864.hp870169, r := 522571, t := 118514, hrt := by decide, hc1 := Block68864.hc1870169, hpExp := Block68864.hpExp870169, ht := by decide },
  { original := ⟨68941, by norm_num⟩, p := 870173, hp := Block68864.hp870173, r := 372880, t := 275395, hrt := by decide, hc1 := Block68864.hc1870173, hpExp := Block68864.hpExp870173, ht := by decide },
  { original := ⟨68942, by norm_num⟩, p := 870197, hp := Block68864.hp870197, r := 400343, t := 608539, hrt := by decide, hc1 := Block68864.hc1870197, hpExp := Block68864.hpExp870197, ht := by decide },
  { original := ⟨68943, by norm_num⟩, p := 870211, hp := Block68864.hp870211, r := 730306, t := 19475, hrt := by decide, hc1 := Block68864.hc1870211, hpExp := Block68864.hpExp870211, ht := by decide },
  { original := ⟨68944, by norm_num⟩, p := 870223, hp := Block68864.hp870223, r := 480247, t := 367914, hrt := by decide, hc1 := Block68864.hc1870223, hpExp := Block68864.hpExp870223, ht := by decide },
  { original := ⟨68945, by norm_num⟩, p := 870229, hp := Block68864.hp870229, r := 143783, t := 423674, hrt := by decide, hc1 := Block68864.hc1870229, hpExp := Block68864.hpExp870229, ht := by decide },
  { original := ⟨68946, by norm_num⟩, p := 870239, hp := Block68864.hp870239, r := 150624, t := 201409, hrt := by decide, hc1 := Block68864.hc1870239, hpExp := Block68864.hpExp870239, ht := by decide },
  { original := ⟨68947, by norm_num⟩, p := 870241, hp := Block68864.hp870241, r := 505957, t := 78366, hrt := by decide, hc1 := Block68864.hc1870241, hpExp := Block68864.hpExp870241, ht := by decide },
  { original := ⟨68948, by norm_num⟩, p := 870241, hp := Block68864.hp870241, r := 566087, t := 824421, hrt := by decide, hc1 := Block68864.hc1870241, hpExp := Block68864.hpExp870241, ht := by decide },
  { original := ⟨68949, by norm_num⟩, p := 870241, hp := Block68864.hp870241, r := 656210, t := 837695, hrt := by decide, hc1 := Block68864.hc1870241, hpExp := Block68864.hpExp870241, ht := by decide },
  { original := ⟨68950, by norm_num⟩, p := 870323, hp := Block68864.hp870323, r := 269966, t := 515894, hrt := by decide, hc1 := Block68864.hc1870323, hpExp := Block68864.hpExp870323, ht := by decide },
  { original := ⟨68951, by norm_num⟩, p := 870391, hp := Block68864.hp870391, r := 126098, t := 152141, hrt := by decide, hc1 := Block68864.hc1870391, hpExp := Block68864.hpExp870391, ht := by decide },
  { original := ⟨68952, by norm_num⟩, p := 870391, hp := Block68864.hp870391, r := 287655, t := 145061, hrt := by decide, hc1 := Block68864.hc1870391, hpExp := Block68864.hpExp870391, ht := by decide },
  { original := ⟨68953, by norm_num⟩, p := 870391, hp := Block68864.hp870391, r := 773172, t := 573189, hrt := by decide, hc1 := Block68864.hc1870391, hpExp := Block68864.hpExp870391, ht := by decide },
  { original := ⟨68954, by norm_num⟩, p := 870403, hp := Block68864.hp870403, r := 794613, t := 813321, hrt := by decide, hc1 := Block68864.hc1870403, hpExp := Block68864.hpExp870403, ht := by decide },
  { original := ⟨68955, by norm_num⟩, p := 870407, hp := Block68864.hp870407, r := 204497, t := 107862, hrt := by decide, hc1 := Block68864.hc1870407, hpExp := Block68864.hpExp870407, ht := by decide },
  { original := ⟨68956, by norm_num⟩, p := 870413, hp := Block68864.hp870413, r := 645835, t := 853536, hrt := by decide, hc1 := Block68864.hc1870413, hpExp := Block68864.hpExp870413, ht := by decide },
  { original := ⟨68957, by norm_num⟩, p := 870431, hp := Block68864.hp870431, r := 727804, t := 742517, hrt := by decide, hc1 := Block68864.hc1870431, hpExp := Block68864.hpExp870431, ht := by decide },
  { original := ⟨68958, by norm_num⟩, p := 870437, hp := Block68864.hp870437, r := 695900, t := 624356, hrt := by decide, hc1 := Block68864.hc1870437, hpExp := Block68864.hpExp870437, ht := by decide },
  { original := ⟨68959, by norm_num⟩, p := 870461, hp := Block68864.hp870461, r := 255632, t := 711416, hrt := by decide, hc1 := Block68864.hc1870461, hpExp := Block68864.hpExp870461, ht := by decide },
  { original := ⟨68960, by norm_num⟩, p := 870491, hp := Block68864.hp870491, r := 808572, t := 557244, hrt := by decide, hc1 := Block68864.hc1870491, hpExp := Block68864.hpExp870491, ht := by decide },
  { original := ⟨68961, by norm_num⟩, p := 870497, hp := Block68864.hp870497, r := 683710, t := 318011, hrt := by decide, hc1 := Block68864.hc1870497, hpExp := Block68864.hpExp870497, ht := by decide },
  { original := ⟨68962, by norm_num⟩, p := 870517, hp := Block68864.hp870517, r := 573330, t := 159497, hrt := by decide, hc1 := Block68864.hc1870517, hpExp := Block68864.hpExp870517, ht := by decide },
  { original := ⟨68963, by norm_num⟩, p := 870517, hp := Block68864.hp870517, r := 598641, t := 454932, hrt := by decide, hc1 := Block68864.hc1870517, hpExp := Block68864.hpExp870517, ht := by decide },
  { original := ⟨68964, by norm_num⟩, p := 870517, hp := Block68864.hp870517, r := 852680, t := 256088, hrt := by decide, hc1 := Block68864.hc1870517, hpExp := Block68864.hpExp870517, ht := by decide },
  { original := ⟨68965, by norm_num⟩, p := 870533, hp := Block68864.hp870533, r := 25994, t := 375263, hrt := by decide, hc1 := Block68864.hc1870533, hpExp := Block68864.hpExp870533, ht := by decide },
  { original := ⟨68966, by norm_num⟩, p := 870533, hp := Block68864.hp870533, r := 299345, t := 439352, hrt := by decide, hc1 := Block68864.hc1870533, hpExp := Block68864.hpExp870533, ht := by decide },
  { original := ⟨68967, by norm_num⟩, p := 870533, hp := Block68864.hp870533, r := 517547, t := 55918, hrt := by decide, hc1 := Block68864.hc1870533, hpExp := Block68864.hpExp870533, ht := by decide },
  { original := ⟨68968, by norm_num⟩, p := 870547, hp := Block68864.hp870547, r := 384676, t := 85051, hrt := by decide, hc1 := Block68864.hc1870547, hpExp := Block68864.hpExp870547, ht := by decide },
  { original := ⟨68969, by norm_num⟩, p := 870577, hp := Block68864.hp870577, r := 168534, t := 415851, hrt := by decide, hc1 := Block68864.hc1870577, hpExp := Block68864.hpExp870577, ht := by decide },
  { original := ⟨68970, by norm_num⟩, p := 870589, hp := Block68864.hp870589, r := 85093, t := 751391, hrt := by decide, hc1 := Block68864.hc1870589, hpExp := Block68864.hpExp870589, ht := by decide },
  { original := ⟨68971, by norm_num⟩, p := 870589, hp := Block68864.hp870589, r := 269064, t := 239995, hrt := by decide, hc1 := Block68864.hc1870589, hpExp := Block68864.hpExp870589, ht := by decide },
  { original := ⟨68972, by norm_num⟩, p := 870589, hp := Block68864.hp870589, r := 865798, t := 749792, hrt := by decide, hc1 := Block68864.hc1870589, hpExp := Block68864.hpExp870589, ht := by decide },
  { original := ⟨68973, by norm_num⟩, p := 870601, hp := Block68864.hp870601, r := 164961, t := 384401, hrt := by decide, hc1 := Block68864.hc1870601, hpExp := Block68864.hpExp870601, ht := by decide },
  { original := ⟨68974, by norm_num⟩, p := 870601, hp := Block68864.hp870601, r := 168853, t := 611825, hrt := by decide, hc1 := Block68864.hc1870601, hpExp := Block68864.hpExp870601, ht := by decide },
  { original := ⟨68975, by norm_num⟩, p := 870601, hp := Block68864.hp870601, r := 402854, t := 744976, hrt := by decide, hc1 := Block68864.hc1870601, hpExp := Block68864.hpExp870601, ht := by decide },
  { original := ⟨68976, by norm_num⟩, p := 870613, hp := Block68864.hp870613, r := 216681, t := 326649, hrt := by decide, hc1 := Block68864.hc1870613, hpExp := Block68864.hpExp870613, ht := by decide },
  { original := ⟨68977, by norm_num⟩, p := 870629, hp := Block68864.hp870629, r := 837049, t := 298089, hrt := by decide, hc1 := Block68864.hc1870629, hpExp := Block68864.hpExp870629, ht := by decide },
  { original := ⟨68978, by norm_num⟩, p := 870641, hp := Block68864.hp870641, r := 2643, t := 257132, hrt := by decide, hc1 := Block68864.hc1870641, hpExp := Block68864.hpExp870641, ht := by decide },
  { original := ⟨68979, by norm_num⟩, p := 870641, hp := Block68864.hp870641, r := 177146, t := 257886, hrt := by decide, hc1 := Block68864.hc1870641, hpExp := Block68864.hpExp870641, ht := by decide },
  { original := ⟨68980, by norm_num⟩, p := 870641, hp := Block68864.hp870641, r := 725020, t := 355623, hrt := by decide, hc1 := Block68864.hc1870641, hpExp := Block68864.hpExp870641, ht := by decide },
  { original := ⟨68981, by norm_num⟩, p := 870643, hp := Block68864.hp870643, r := 55131, t := 433512, hrt := by decide, hc1 := Block68864.hc1870643, hpExp := Block68864.hpExp870643, ht := by decide },
  { original := ⟨68982, by norm_num⟩, p := 870679, hp := Block68864.hp870679, r := 808549, t := 847675, hrt := by decide, hc1 := Block68864.hc1870679, hpExp := Block68864.hpExp870679, ht := by decide },
  { original := ⟨68983, by norm_num⟩, p := 870703, hp := Block68864.hp870703, r := 755631, t := 599952, hrt := by decide, hc1 := Block68864.hc1870703, hpExp := Block68864.hpExp870703, ht := by decide },
  { original := ⟨68984, by norm_num⟩, p := 870731, hp := Block68864.hp870731, r := 49209, t := 288555, hrt := by decide, hc1 := Block68864.hc1870731, hpExp := Block68864.hpExp870731, ht := by decide },
  { original := ⟨68985, by norm_num⟩, p := 870743, hp := Block68864.hp870743, r := 324136, t := 59484, hrt := by decide, hc1 := Block68864.hc1870743, hpExp := Block68864.hpExp870743, ht := by decide },
  { original := ⟨68986, by norm_num⟩, p := 870743, hp := Block68864.hp870743, r := 686970, t := 116270, hrt := by decide, hc1 := Block68864.hc1870743, hpExp := Block68864.hpExp870743, ht := by decide },
  { original := ⟨68987, by norm_num⟩, p := 870743, hp := Block68864.hp870743, r := 762675, t := 694989, hrt := by decide, hc1 := Block68864.hc1870743, hpExp := Block68864.hpExp870743, ht := by decide },
  { original := ⟨68988, by norm_num⟩, p := 870787, hp := Block68864.hp870787, r := 400444, t := 843457, hrt := by decide, hc1 := Block68864.hc1870787, hpExp := Block68864.hpExp870787, ht := by decide },
  { original := ⟨68989, by norm_num⟩, p := 870809, hp := Block68864.hp870809, r := 114643, t := 388637, hrt := by decide, hc1 := Block68864.hc1870809, hpExp := Block68864.hpExp870809, ht := by decide },
  { original := ⟨68990, by norm_num⟩, p := 870811, hp := Block68864.hp870811, r := 320237, t := 362368, hrt := by decide, hc1 := Block68864.hc1870811, hpExp := Block68864.hpExp870811, ht := by decide },
  { original := ⟨68991, by norm_num⟩, p := 870823, hp := Block68864.hp870823, r := 740741, t := 177892, hrt := by decide, hc1 := Block68864.hc1870823, hpExp := Block68864.hpExp870823, ht := by decide },
  { original := ⟨68992, by norm_num⟩, p := 870833, hp := Block68864.hp870833, r := 762626, t := 655165, hrt := by decide, hc1 := Block68864.hc1870833, hpExp := Block68864.hpExp870833, ht := by decide },
  { original := ⟨68993, by norm_num⟩, p := 870853, hp := Block68864.hp870853, r := 594788, t := 182684, hrt := by decide, hc1 := Block68864.hc1870853, hpExp := Block68864.hpExp870853, ht := by decide },
  { original := ⟨68994, by norm_num⟩, p := 870871, hp := Block68864.hp870871, r := 33001, t := 322057, hrt := by decide, hc1 := Block68864.hc1870871, hpExp := Block68864.hpExp870871, ht := by decide },
  { original := ⟨68995, by norm_num⟩, p := 870871, hp := Block68864.hp870871, r := 217269, t := 181432, hrt := by decide, hc1 := Block68864.hc1870871, hpExp := Block68864.hpExp870871, ht := by decide },
  { original := ⟨68996, by norm_num⟩, p := 870871, hp := Block68864.hp870871, r := 674796, t := 367382, hrt := by decide, hc1 := Block68864.hc1870871, hpExp := Block68864.hpExp870871, ht := by decide },
  { original := ⟨68997, by norm_num⟩, p := 870889, hp := Block68864.hp870889, r := 254949, t := 507833, hrt := by decide, hc1 := Block68864.hc1870889, hpExp := Block68864.hpExp870889, ht := by decide },
  { original := ⟨68998, by norm_num⟩, p := 870911, hp := Block68864.hp870911, r := 266189, t := 403254, hrt := by decide, hc1 := Block68864.hc1870911, hpExp := Block68864.hpExp870911, ht := by decide },
  { original := ⟨68999, by norm_num⟩, p := 870931, hp := Block68864.hp870931, r := 230996, t := 619866, hrt := by decide, hc1 := Block68864.hc1870931, hpExp := Block68864.hpExp870931, ht := by decide },
  { original := ⟨69000, by norm_num⟩, p := 870953, hp := Block68864.hp870953, r := 21761, t := 586175, hrt := by decide, hc1 := Block68864.hc1870953, hpExp := Block68864.hpExp870953, ht := by decide },
  { original := ⟨69001, by norm_num⟩, p := 870967, hp := Block68864.hp870967, r := 224906, t := 256822, hrt := by decide, hc1 := Block68864.hc1870967, hpExp := Block68864.hpExp870967, ht := by decide },
  { original := ⟨69002, by norm_num⟩, p := 870983, hp := Block68864.hp870983, r := 84418, t := 860744, hrt := by decide, hc1 := Block68864.hc1870983, hpExp := Block68864.hpExp870983, ht := by decide },
  { original := ⟨69003, by norm_num⟩, p := 870983, hp := Block68864.hp870983, r := 209710, t := 3350, hrt := by decide, hc1 := Block68864.hc1870983, hpExp := Block68864.hpExp870983, ht := by decide },
  { original := ⟨69004, by norm_num⟩, p := 870983, hp := Block68864.hp870983, r := 368927, t := 6889, hrt := by decide, hc1 := Block68864.hc1870983, hpExp := Block68864.hpExp870983, ht := by decide },
  { original := ⟨69005, by norm_num⟩, p := 870997, hp := Block68864.hp870997, r := 533261, t := 808941, hrt := by decide, hc1 := Block68864.hc1870997, hpExp := Block68864.hpExp870997, ht := by decide },
  { original := ⟨69006, by norm_num⟩, p := 871027, hp := Block68864.hp871027, r := 452177, t := 185834, hrt := by decide, hc1 := Block68864.hc1871027, hpExp := Block68864.hpExp871027, ht := by decide },
  { original := ⟨69007, by norm_num⟩, p := 871037, hp := Block68864.hp871037, r := 148624, t := 854494, hrt := by decide, hc1 := Block68864.hc1871037, hpExp := Block68864.hpExp871037, ht := by decide },
  { original := ⟨69008, by norm_num⟩, p := 871061, hp := Block68864.hp871061, r := 824393, t := 362967, hrt := by decide, hc1 := Block68864.hc1871061, hpExp := Block68864.hpExp871061, ht := by decide },
  { original := ⟨69009, by norm_num⟩, p := 871103, hp := Block68864.hp871103, r := 471677, t := 530080, hrt := by decide, hc1 := Block68864.hc1871103, hpExp := Block68864.hpExp871103, ht := by decide },
  { original := ⟨69010, by norm_num⟩, p := 871159, hp := Block68864.hp871159, r := 72452, t := 557680, hrt := by decide, hc1 := Block68864.hc1871159, hpExp := Block68864.hpExp871159, ht := by decide },
  { original := ⟨69011, by norm_num⟩, p := 871163, hp := Block68864.hp871163, r := 190405, t := 628926, hrt := by decide, hc1 := Block68864.hc1871163, hpExp := Block68864.hpExp871163, ht := by decide },
  { original := ⟨69012, by norm_num⟩, p := 871163, hp := Block68864.hp871163, r := 276959, t := 341988, hrt := by decide, hc1 := Block68864.hc1871163, hpExp := Block68864.hpExp871163, ht := by decide },
  { original := ⟨69013, by norm_num⟩, p := 871163, hp := Block68864.hp871163, r := 632333, t := 771412, hrt := by decide, hc1 := Block68864.hc1871163, hpExp := Block68864.hpExp871163, ht := by decide },
  { original := ⟨69014, by norm_num⟩, p := 871177, hp := Block68864.hp871177, r := 420479, t := 747382, hrt := by decide, hc1 := Block68864.hc1871177, hpExp := Block68864.hpExp871177, ht := by decide },
  { original := ⟨69015, by norm_num⟩, p := 871181, hp := Block68864.hp871181, r := 396810, t := 854818, hrt := by decide, hc1 := Block68864.hc1871181, hpExp := Block68864.hpExp871181, ht := by decide },
  { original := ⟨69016, by norm_num⟩, p := 871229, hp := Block68864.hp871229, r := 369993, t := 653576, hrt := by decide, hc1 := Block68864.hc1871229, hpExp := Block68864.hpExp871229, ht := by decide },
  { original := ⟨69017, by norm_num⟩, p := 871229, hp := Block68864.hp871229, r := 714639, t := 544942, hrt := by decide, hc1 := Block68864.hc1871229, hpExp := Block68864.hpExp871229, ht := by decide },
  { original := ⟨69018, by norm_num⟩, p := 871229, hp := Block68864.hp871229, r := 758254, t := 543940, hrt := by decide, hc1 := Block68864.hc1871229, hpExp := Block68864.hpExp871229, ht := by decide },
  { original := ⟨69019, by norm_num⟩, p := 871231, hp := Block68864.hp871231, r := 204812, t := 496203, hrt := by decide, hc1 := Block68864.hc1871231, hpExp := Block68864.hpExp871231, ht := by decide },
  { original := ⟨69020, by norm_num⟩, p := 871231, hp := Block68864.hp871231, r := 482450, t := 456455, hrt := by decide, hc1 := Block68864.hc1871231, hpExp := Block68864.hpExp871231, ht := by decide },
  { original := ⟨69021, by norm_num⟩, p := 871231, hp := Block68864.hp871231, r := 488425, t := 789804, hrt := by decide, hc1 := Block68864.hc1871231, hpExp := Block68864.hpExp871231, ht := by decide },
  { original := ⟨69022, by norm_num⟩, p := 871259, hp := Block68864.hp871259, r := 51097, t := 377512, hrt := by decide, hc1 := Block68864.hc1871259, hpExp := Block68864.hpExp871259, ht := by decide },
  { original := ⟨69023, by norm_num⟩, p := 871259, hp := Block68864.hp871259, r := 209881, t := 284455, hrt := by decide, hc1 := Block68864.hc1871259, hpExp := Block68864.hpExp871259, ht := by decide },
  { original := ⟨69024, by norm_num⟩, p := 871259, hp := Block68864.hp871259, r := 711842, t := 209292, hrt := by decide, hc1 := Block68864.hc1871259, hpExp := Block68864.hpExp871259, ht := by decide },
  { original := ⟨69025, by norm_num⟩, p := 871271, hp := Block68864.hp871271, r := 461130, t := 120682, hrt := by decide, hc1 := Block68864.hc1871271, hpExp := Block68864.hpExp871271, ht := by decide },
  { original := ⟨69026, by norm_num⟩, p := 871303, hp := Block68864.hp871303, r := 824078, t := 37439, hrt := by decide, hc1 := Block68864.hc1871303, hpExp := Block68864.hpExp871303, ht := by decide },
  { original := ⟨69027, by norm_num⟩, p := 871337, hp := Block68864.hp871337, r := 268254, t := 31415, hrt := by decide, hc1 := Block68864.hc1871337, hpExp := Block68864.hpExp871337, ht := by decide },
  { original := ⟨69028, by norm_num⟩, p := 871349, hp := Block68864.hp871349, r := 321649, t := 17357, hrt := by decide, hc1 := Block68864.hc1871349, hpExp := Block68864.hpExp871349, ht := by decide },
  { original := ⟨69029, by norm_num⟩, p := 871349, hp := Block68864.hp871349, r := 433816, t := 156727, hrt := by decide, hc1 := Block68864.hc1871349, hpExp := Block68864.hpExp871349, ht := by decide },
  { original := ⟨69030, by norm_num⟩, p := 871349, hp := Block68864.hp871349, r := 659505, t := 697265, hrt := by decide, hc1 := Block68864.hc1871349, hpExp := Block68864.hpExp871349, ht := by decide },
  { original := ⟨69031, by norm_num⟩, p := 871393, hp := Block68864.hp871393, r := 783455, t := 717667, hrt := by decide, hc1 := Block68864.hc1871393, hpExp := Block68864.hpExp871393, ht := by decide },
  { original := ⟨69032, by norm_num⟩, p := 871439, hp := Block68864.hp871439, r := 417891, t := 841879, hrt := by decide, hc1 := Block68864.hc1871439, hpExp := Block68864.hpExp871439, ht := by decide },
  { original := ⟨69033, by norm_num⟩, p := 871459, hp := Block68864.hp871459, r := 571904, t := 836472, hrt := by decide, hc1 := Block68864.hc1871459, hpExp := Block68864.hpExp871459, ht := by decide },
  { original := ⟨69034, by norm_num⟩, p := 871463, hp := Block68864.hp871463, r := 82414, t := 677661, hrt := by decide, hc1 := Block68864.hc1871463, hpExp := Block68864.hpExp871463, ht := by decide },
  { original := ⟨69035, by norm_num⟩, p := 871463, hp := Block68864.hp871463, r := 441277, t := 168595, hrt := by decide, hc1 := Block68864.hc1871463, hpExp := Block68864.hpExp871463, ht := by decide },
  { original := ⟨69036, by norm_num⟩, p := 871463, hp := Block68864.hp871463, r := 483811, t := 25207, hrt := by decide, hc1 := Block68864.hc1871463, hpExp := Block68864.hpExp871463, ht := by decide },
  { original := ⟨69037, by norm_num⟩, p := 871477, hp := Block68864.hp871477, r := 837744, t := 453635, hrt := by decide, hc1 := Block68864.hc1871477, hpExp := Block68864.hpExp871477, ht := by decide },
  { original := ⟨69038, by norm_num⟩, p := 871513, hp := Block68864.hp871513, r := 102546, t := 691382, hrt := by decide, hc1 := Block68864.hc1871513, hpExp := Block68864.hpExp871513, ht := by decide },
  { original := ⟨69039, by norm_num⟩, p := 871517, hp := Block68864.hp871517, r := 321975, t := 762814, hrt := by decide, hc1 := Block68864.hc1871517, hpExp := Block68864.hpExp871517, ht := by decide },
  { original := ⟨69040, by norm_num⟩, p := 871517, hp := Block68864.hp871517, r := 527489, t := 140875, hrt := by decide, hc1 := Block68864.hc1871517, hpExp := Block68864.hpExp871517, ht := by decide },
  { original := ⟨69041, by norm_num⟩, p := 871517, hp := Block68864.hp871517, r := 585775, t := 839345, hrt := by decide, hc1 := Block68864.hc1871517, hpExp := Block68864.hpExp871517, ht := by decide },
  { original := ⟨69042, by norm_num⟩, p := 871531, hp := Block68864.hp871531, r := 271797, t := 692880, hrt := by decide, hc1 := Block68864.hc1871531, hpExp := Block68864.hpExp871531, ht := by decide },
  { original := ⟨69043, by norm_num⟩, p := 871531, hp := Block68864.hp871531, r := 377063, t := 683880, hrt := by decide, hc1 := Block68864.hc1871531, hpExp := Block68864.hpExp871531, ht := by decide },
  { original := ⟨69044, by norm_num⟩, p := 871531, hp := Block68864.hp871531, r := 459372, t := 366302, hrt := by decide, hc1 := Block68864.hc1871531, hpExp := Block68864.hpExp871531, ht := by decide },
  { original := ⟨69045, by norm_num⟩, p := 871553, hp := Block68864.hp871553, r := 279150, t := 708610, hrt := by decide, hc1 := Block68864.hc1871553, hpExp := Block68864.hpExp871553, ht := by decide },
  { original := ⟨69046, by norm_num⟩, p := 871571, hp := Block68864.hp871571, r := 546665, t := 387832, hrt := by decide, hc1 := Block68864.hc1871571, hpExp := Block68864.hpExp871571, ht := by decide },
  { original := ⟨69047, by norm_num⟩, p := 871589, hp := Block68864.hp871589, r := 448361, t := 131325, hrt := by decide, hc1 := Block68864.hc1871589, hpExp := Block68864.hpExp871589, ht := by decide },
  { original := ⟨69048, by norm_num⟩, p := 871643, hp := Block68864.hp871643, r := 364165, t := 687286, hrt := by decide, hc1 := Block68864.hc1871643, hpExp := Block68864.hpExp871643, ht := by decide },
  { original := ⟨69049, by norm_num⟩, p := 871649, hp := Block68864.hp871649, r := 575813, t := 713805, hrt := by decide, hc1 := Block68864.hc1871649, hpExp := Block68864.hpExp871649, ht := by decide },
  { original := ⟨69050, by norm_num⟩, p := 871649, hp := Block68864.hp871649, r := 746629, t := 74386, hrt := by decide, hc1 := Block68864.hc1871649, hpExp := Block68864.hpExp871649, ht := by decide },
  { original := ⟨69051, by norm_num⟩, p := 871649, hp := Block68864.hp871649, r := 758977, t := 83458, hrt := by decide, hc1 := Block68864.hc1871649, hpExp := Block68864.hpExp871649, ht := by decide },
  { original := ⟨69052, by norm_num⟩, p := 871657, hp := Block68864.hp871657, r := 359350, t := 578502, hrt := by decide, hc1 := Block68864.hc1871657, hpExp := Block68864.hpExp871657, ht := by decide },
  { original := ⟨69053, by norm_num⟩, p := 871679, hp := Block68864.hp871679, r := 847250, t := 768910, hrt := by decide, hc1 := Block68864.hc1871679, hpExp := Block68864.hpExp871679, ht := by decide },
  { original := ⟨69054, by norm_num⟩, p := 871681, hp := Block68864.hp871681, r := 339643, t := 293439, hrt := by decide, hc1 := Block68864.hc1871681, hpExp := Block68864.hpExp871681, ht := by decide },
  { original := ⟨69055, by norm_num⟩, p := 871687, hp := Block68864.hp871687, r := 319304, t := 700856, hrt := by decide, hc1 := Block68864.hc1871687, hpExp := Block68864.hpExp871687, ht := by decide },
  { original := ⟨69056, by norm_num⟩, p := 871687, hp := Block68864.hp871687, r := 407930, t := 804381, hrt := by decide, hc1 := Block68864.hc1871687, hpExp := Block68864.hpExp871687, ht := by decide },
  { original := ⟨69057, by norm_num⟩, p := 871687, hp := Block68864.hp871687, r := 508263, t := 238137, hrt := by decide, hc1 := Block68864.hc1871687, hpExp := Block68864.hpExp871687, ht := by decide },
  { original := ⟨69058, by norm_num⟩, p := 871763, hp := Block68864.hp871763, r := 434296, t := 294408, hrt := by decide, hc1 := Block68864.hc1871763, hpExp := Block68864.hpExp871763, ht := by decide },
  { original := ⟨69059, by norm_num⟩, p := 871763, hp := Block68864.hp871763, r := 774148, t := 535910, hrt := by decide, hc1 := Block68864.hc1871763, hpExp := Block68864.hpExp871763, ht := by decide },
  { original := ⟨69060, by norm_num⟩, p := 871763, hp := Block68864.hp871763, r := 823008, t := 41445, hrt := by decide, hc1 := Block68864.hc1871763, hpExp := Block68864.hpExp871763, ht := by decide },
  { original := ⟨69061, by norm_num⟩, p := 871771, hp := Block68864.hp871771, r := 112012, t := 516948, hrt := by decide, hc1 := Block68864.hc1871771, hpExp := Block68864.hpExp871771, ht := by decide },
  { original := ⟨69062, by norm_num⟩, p := 871789, hp := Block68864.hp871789, r := 516748, t := 232308, hrt := by decide, hc1 := Block68864.hc1871789, hpExp := Block68864.hpExp871789, ht := by decide },
  { original := ⟨69063, by norm_num⟩, p := 871817, hp := Block68864.hp871817, r := 714, t := 464121, hrt := by decide, hc1 := Block68864.hc1871817, hpExp := Block68864.hpExp871817, ht := by decide },
  { original := ⟨69064, by norm_num⟩, p := 871817, hp := Block68864.hp871817, r := 30525, t := 590651, hrt := by decide, hc1 := Block68864.hc1871817, hpExp := Block68864.hpExp871817, ht := by decide },
  { original := ⟨69065, by norm_num⟩, p := 871817, hp := Block68864.hp871817, r := 334350, t := 688862, hrt := by decide, hc1 := Block68864.hc1871817, hpExp := Block68864.hpExp871817, ht := by decide },
  { original := ⟨69066, by norm_num⟩, p := 871823, hp := Block68864.hp871823, r := 674600, t := 780752, hrt := by decide, hc1 := Block68864.hc1871823, hpExp := Block68864.hpExp871823, ht := by decide },
  { original := ⟨69067, by norm_num⟩, p := 871837, hp := Block68864.hp871837, r := 531792, t := 765829, hrt := by decide, hc1 := Block68864.hc1871837, hpExp := Block68864.hpExp871837, ht := by decide },
  { original := ⟨69068, by norm_num⟩, p := 871883, hp := Block68864.hp871883, r := 82346, t := 447666, hrt := by decide, hc1 := Block68864.hc1871883, hpExp := Block68864.hpExp871883, ht := by decide },
  { original := ⟨69069, by norm_num⟩, p := 871883, hp := Block68864.hp871883, r := 295492, t := 722449, hrt := by decide, hc1 := Block68864.hc1871883, hpExp := Block68864.hpExp871883, ht := by decide },
  { original := ⟨69070, by norm_num⟩, p := 871883, hp := Block68864.hp871883, r := 741582, t := 573651, hrt := by decide, hc1 := Block68864.hc1871883, hpExp := Block68864.hpExp871883, ht := by decide },
  { original := ⟨69071, by norm_num⟩, p := 871901, hp := Block68864.hp871901, r := 828332, t := 454755, hrt := by decide, hc1 := Block68864.hc1871901, hpExp := Block68864.hpExp871901, ht := by decide },
  { original := ⟨69072, by norm_num⟩, p := 871931, hp := Block68864.hp871931, r := 5467, t := 323561, hrt := by decide, hc1 := Block68864.hc1871931, hpExp := Block68864.hpExp871931, ht := by decide },
  { original := ⟨69073, by norm_num⟩, p := 871931, hp := Block68864.hp871931, r := 353998, t := 606422, hrt := by decide, hc1 := Block68864.hc1871931, hpExp := Block68864.hpExp871931, ht := by decide },
  { original := ⟨69074, by norm_num⟩, p := 871931, hp := Block68864.hp871931, r := 430141, t := 813879, hrt := by decide, hc1 := Block68864.hc1871931, hpExp := Block68864.hpExp871931, ht := by decide },
  { original := ⟨69075, by norm_num⟩, p := 871957, hp := Block68864.hp871957, r := 251417, t := 116602, hrt := by decide, hc1 := Block68864.hc1871957, hpExp := Block68864.hpExp871957, ht := by decide },
  { original := ⟨69076, by norm_num⟩, p := 871957, hp := Block68864.hp871957, r := 355099, t := 845075, hrt := by decide, hc1 := Block68864.hc1871957, hpExp := Block68864.hpExp871957, ht := by decide },
  { original := ⟨69077, by norm_num⟩, p := 871957, hp := Block68864.hp871957, r := 471826, t := 782237, hrt := by decide, hc1 := Block68864.hc1871957, hpExp := Block68864.hpExp871957, ht := by decide },
  { original := ⟨69078, by norm_num⟩, p := 871963, hp := Block68864.hp871963, r := 335042, t := 528805, hrt := by decide, hc1 := Block68864.hc1871963, hpExp := Block68864.hpExp871963, ht := by decide },
  { original := ⟨69079, by norm_num⟩, p := 871973, hp := Block68864.hp871973, r := 175738, t := 339873, hrt := by decide, hc1 := Block68864.hc1871973, hpExp := Block68864.hpExp871973, ht := by decide },
  { original := ⟨69080, by norm_num⟩, p := 871973, hp := Block68864.hp871973, r := 756015, t := 274072, hrt := by decide, hc1 := Block68864.hc1871973, hpExp := Block68864.hpExp871973, ht := by decide },
  { original := ⟨69081, by norm_num⟩, p := 871973, hp := Block68864.hp871973, r := 820695, t := 258028, hrt := by decide, hc1 := Block68864.hc1871973, hpExp := Block68864.hpExp871973, ht := by decide },
  { original := ⟨69082, by norm_num⟩, p := 871993, hp := Block68864.hp871993, r := 53319, t := 177929, hrt := by decide, hc1 := Block68864.hc1871993, hpExp := Block68864.hpExp871993, ht := by decide },
  { original := ⟨69083, by norm_num⟩, p := 871993, hp := Block68864.hp871993, r := 420102, t := 255939, hrt := by decide, hc1 := Block68864.hc1871993, hpExp := Block68864.hpExp871993, ht := by decide },
  { original := ⟨69084, by norm_num⟩, p := 871993, hp := Block68864.hp871993, r := 426319, t := 438125, hrt := by decide, hc1 := Block68864.hc1871993, hpExp := Block68864.hpExp871993, ht := by decide },
  { original := ⟨69085, by norm_num⟩, p := 872017, hp := Block68864.hp872017, r := 30620, t := 494857, hrt := by decide, hc1 := Block68864.hc1872017, hpExp := Block68864.hpExp872017, ht := by decide },
  { original := ⟨69086, by norm_num⟩, p := 872017, hp := Block68864.hp872017, r := 535947, t := 335411, hrt := by decide, hc1 := Block68864.hc1872017, hpExp := Block68864.hpExp872017, ht := by decide },
  { original := ⟨69087, by norm_num⟩, p := 872017, hp := Block68864.hp872017, r := 631791, t := 41749, hrt := by decide, hc1 := Block68864.hc1872017, hpExp := Block68864.hpExp872017, ht := by decide },
  { original := ⟨69088, by norm_num⟩, p := 872023, hp := Block68864.hp872023, r := 839081, t := 560942, hrt := by decide, hc1 := Block68864.hc1872023, hpExp := Block68864.hpExp872023, ht := by decide },
  { original := ⟨69089, by norm_num⟩, p := 872041, hp := Block68864.hp872041, r := 807591, t := 515185, hrt := by decide, hc1 := Block68864.hc1872041, hpExp := Block68864.hpExp872041, ht := by decide },
  { original := ⟨69090, by norm_num⟩, p := 872057, hp := Block68864.hp872057, r := 833088, t := 169390, hrt := by decide, hc1 := Block68864.hc1872057, hpExp := Block68864.hpExp872057, ht := by decide },
  { original := ⟨69091, by norm_num⟩, p := 872071, hp := Block68864.hp872071, r := 608065, t := 231053, hrt := by decide, hc1 := Block68864.hc1872071, hpExp := Block68864.hpExp872071, ht := by decide },
  { original := ⟨69092, by norm_num⟩, p := 872077, hp := Block68864.hp872077, r := 114513, t := 325604, hrt := by decide, hc1 := Block68864.hc1872077, hpExp := Block68864.hpExp872077, ht := by decide },
  { original := ⟨69093, by norm_num⟩, p := 872077, hp := Block68864.hp872077, r := 523818, t := 346211, hrt := by decide, hc1 := Block68864.hc1872077, hpExp := Block68864.hpExp872077, ht := by decide },
  { original := ⟨69094, by norm_num⟩, p := 872077, hp := Block68864.hp872077, r := 582285, t := 200262, hrt := by decide, hc1 := Block68864.hc1872077, hpExp := Block68864.hpExp872077, ht := by decide },
  { original := ⟨69095, by norm_num⟩, p := 872099, hp := Block68864.hp872099, r := 850753, t := 26253, hrt := by decide, hc1 := Block68864.hc1872099, hpExp := Block68864.hpExp872099, ht := by decide },
  { original := ⟨69096, by norm_num⟩, p := 872129, hp := Block68864.hp872129, r := 163048, t := 545305, hrt := by decide, hc1 := Block68864.hc1872129, hpExp := Block68864.hpExp872129, ht := by decide },
  { original := ⟨69097, by norm_num⟩, p := 872141, hp := Block68864.hp872141, r := 536066, t := 803021, hrt := by decide, hc1 := Block68864.hc1872141, hpExp := Block68864.hpExp872141, ht := by decide },
  { original := ⟨69098, by norm_num⟩, p := 872149, hp := Block68864.hp872149, r := 282685, t := 492951, hrt := by decide, hc1 := Block68864.hc1872149, hpExp := Block68864.hpExp872149, ht := by decide },
  { original := ⟨69099, by norm_num⟩, p := 872159, hp := Block68864.hp872159, r := 327657, t := 687602, hrt := by decide, hc1 := Block68864.hc1872159, hpExp := Block68864.hpExp872159, ht := by decide },
  { original := ⟨69100, by norm_num⟩, p := 872161, hp := Block68864.hp872161, r := 678332, t := 622545, hrt := by decide, hc1 := Block68864.hc1872161, hpExp := Block68864.hpExp872161, ht := by decide },
  { original := ⟨69101, by norm_num⟩, p := 872173, hp := Block68864.hp872173, r := 749569, t := 4439, hrt := by decide, hc1 := Block68864.hc1872173, hpExp := Block68864.hpExp872173, ht := by decide },
  { original := ⟨69102, by norm_num⟩, p := 872177, hp := Block68864.hp872177, r := 662, t := 731182, hrt := by decide, hc1 := Block68864.hc1872177, hpExp := Block68864.hpExp872177, ht := by decide },
  { original := ⟨69103, by norm_num⟩, p := 872177, hp := Block68864.hp872177, r := 115514, t := 803466, hrt := by decide, hc1 := Block68864.hc1872177, hpExp := Block68864.hpExp872177, ht := by decide },
  { original := ⟨69104, by norm_num⟩, p := 872177, hp := Block68864.hp872177, r := 863932, t := 209706, hrt := by decide, hc1 := Block68864.hc1872177, hpExp := Block68864.hpExp872177, ht := by decide },
  { original := ⟨69105, by norm_num⟩, p := 872189, hp := Block68864.hp872189, r := 467378, t := 706919, hrt := by decide, hc1 := Block68864.hc1872189, hpExp := Block68864.hpExp872189, ht := by decide },
  { original := ⟨69106, by norm_num⟩, p := 872203, hp := Block68864.hp872203, r := 34052, t := 439406, hrt := by decide, hc1 := Block68864.hc1872203, hpExp := Block68864.hpExp872203, ht := by decide },
  { original := ⟨69107, by norm_num⟩, p := 872203, hp := Block68864.hp872203, r := 181741, t := 538714, hrt := by decide, hc1 := Block68864.hc1872203, hpExp := Block68864.hpExp872203, ht := by decide },
  { original := ⟨69108, by norm_num⟩, p := 872203, hp := Block68864.hp872203, r := 755280, t := 766286, hrt := by decide, hc1 := Block68864.hc1872203, hpExp := Block68864.hpExp872203, ht := by decide },
  { original := ⟨69109, by norm_num⟩, p := 872231, hp := Block68864.hp872231, r := 125333, t := 685270, hrt := by decide, hc1 := Block68864.hc1872231, hpExp := Block68864.hpExp872231, ht := by decide },
  { original := ⟨69110, by norm_num⟩, p := 872231, hp := Block68864.hp872231, r := 381748, t := 419170, hrt := by decide, hc1 := Block68864.hc1872231, hpExp := Block68864.hpExp872231, ht := by decide },
  { original := ⟨69111, by norm_num⟩, p := 872231, hp := Block68864.hp872231, r := 639893, t := 640022, hrt := by decide, hc1 := Block68864.hc1872231, hpExp := Block68864.hpExp872231, ht := by decide },
  { original := ⟨69112, by norm_num⟩, p := 872237, hp := Block68864.hp872237, r := 592034, t := 117258, hrt := by decide, hc1 := Block68864.hc1872237, hpExp := Block68864.hpExp872237, ht := by decide },
  { original := ⟨69113, by norm_num⟩, p := 872243, hp := Block68864.hp872243, r := 67625, t := 17481, hrt := by decide, hc1 := Block68864.hc1872243, hpExp := Block68864.hpExp872243, ht := by decide },
  { original := ⟨69114, by norm_num⟩, p := 872251, hp := Block68864.hp872251, r := 175154, t := 246141, hrt := by decide, hc1 := Block68864.hc1872251, hpExp := Block68864.hpExp872251, ht := by decide },
  { original := ⟨69115, by norm_num⟩, p := 872257, hp := Block68864.hp872257, r := 505925, t := 112252, hrt := by decide, hc1 := Block68864.hc1872257, hpExp := Block68864.hpExp872257, ht := by decide },
  { original := ⟨69116, by norm_num⟩, p := 872269, hp := Block68864.hp872269, r := 364815, t := 596112, hrt := by decide, hc1 := Block68864.hc1872269, hpExp := Block68864.hpExp872269, ht := by decide },
  { original := ⟨69117, by norm_num⟩, p := 872281, hp := Block68864.hp872281, r := 458894, t := 36042, hrt := by decide, hc1 := Block68864.hc1872281, hpExp := Block68864.hpExp872281, ht := by decide },
  { original := ⟨69118, by norm_num⟩, p := 872317, hp := Block68864.hp872317, r := 191863, t := 480616, hrt := by decide, hc1 := Block68864.hc1872317, hpExp := Block68864.hpExp872317, ht := by decide },
  { original := ⟨69119, by norm_num⟩, p := 872317, hp := Block68864.hp872317, r := 259741, t := 416200, hrt := by decide, hc1 := Block68864.hc1872317, hpExp := Block68864.hpExp872317, ht := by decide },
  { original := ⟨69120, by norm_num⟩, p := 872317, hp := Block68864.hp872317, r := 346549, t := 847818, hrt := by decide, hc1 := Block68864.hc1872317, hpExp := Block68864.hpExp872317, ht := by decide },
  { original := ⟨69121, by norm_num⟩, p := 872323, hp := Block68864.hp872323, r := 528188, t := 566690, hrt := by decide, hc1 := Block68864.hc1872323, hpExp := Block68864.hpExp872323, ht := by decide },
  { original := ⟨69122, by norm_num⟩, p := 872351, hp := Block68864.hp872351, r := 716892, t := 471422, hrt := by decide, hc1 := Block68864.hc1872351, hpExp := Block68864.hpExp872351, ht := by decide },
  { original := ⟨69123, by norm_num⟩, p := 872353, hp := Block68864.hp872353, r := 470457, t := 790400, hrt := by decide, hc1 := Block68864.hc1872353, hpExp := Block68864.hpExp872353, ht := by decide },
  { original := ⟨69124, by norm_num⟩, p := 872369, hp := Block68864.hp872369, r := 383953, t := 53832, hrt := by decide, hc1 := Block68864.hc1872369, hpExp := Block68864.hpExp872369, ht := by decide },
  { original := ⟨69125, by norm_num⟩, p := 872369, hp := Block68864.hp872369, r := 516786, t := 670584, hrt := by decide, hc1 := Block68864.hc1872369, hpExp := Block68864.hpExp872369, ht := by decide },
  { original := ⟨69126, by norm_num⟩, p := 872369, hp := Block68864.hp872369, r := 540701, t := 147953, hrt := by decide, hc1 := Block68864.hc1872369, hpExp := Block68864.hpExp872369, ht := by decide },
  { original := ⟨69127, by norm_num⟩, p := 872381, hp := Block68864.hp872381, r := 810472, t := 428421, hrt := by decide, hc1 := Block68864.hc1872381, hpExp := Block68864.hpExp872381, ht := by decide },
  { original := ⟨69128, by norm_num⟩, p := 872411, hp := Block68864.hp872411, r := 828205, t := 675126, hrt := by decide, hc1 := Block68864.hc1872411, hpExp := Block68864.hpExp872411, ht := by decide },
  { original := ⟨69129, by norm_num⟩, p := 872419, hp := Block68864.hp872419, r := 265888, t := 442322, hrt := by decide, hc1 := Block68864.hc1872419, hpExp := Block68864.hpExp872419, ht := by decide },
  { original := ⟨69130, by norm_num⟩, p := 872437, hp := Block68864.hp872437, r := 10755, t := 244756, hrt := by decide, hc1 := Block68864.hc1872437, hpExp := Block68864.hpExp872437, ht := by decide },
  { original := ⟨69131, by norm_num⟩, p := 872453, hp := Block68864.hp872453, r := 584344, t := 28914, hrt := by decide, hc1 := Block68864.hc1872453, hpExp := Block68864.hpExp872453, ht := by decide },
  { original := ⟨69132, by norm_num⟩, p := 872477, hp := Block68864.hp872477, r := 297909, t := 320237, hrt := by decide, hc1 := Block68864.hc1872477, hpExp := Block68864.hpExp872477, ht := by decide },
  { original := ⟨69133, by norm_num⟩, p := 872533, hp := Block68864.hp872533, r := 278460, t := 160149, hrt := by decide, hc1 := Block68864.hc1872533, hpExp := Block68864.hpExp872533, ht := by decide },
  { original := ⟨69134, by norm_num⟩, p := 872561, hp := Block68864.hp872561, r := 341938, t := 557170, hrt := by decide, hc1 := Block68864.hc1872561, hpExp := Block68864.hpExp872561, ht := by decide },
  { original := ⟨69135, by norm_num⟩, p := 872561, hp := Block68864.hp872561, r := 405221, t := 77767, hrt := by decide, hc1 := Block68864.hc1872561, hpExp := Block68864.hpExp872561, ht := by decide },
  { original := ⟨69136, by norm_num⟩, p := 872561, hp := Block68864.hp872561, r := 414322, t := 237624, hrt := by decide, hc1 := Block68864.hc1872561, hpExp := Block68864.hpExp872561, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime68864 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert68864 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert68864_original : CertSeq 68864 cert68864 := by intro i; fin_cases i <;> rfl

theorem cert68864_rawRoot (i : Fin 256) : rawEval (cert68864 i).p (cert68864 i).r = 0 := by
  exact cert_rawRoot (cert68864 i)

@[simp] theorem prime68864_absNorm (i : Fin 256) :
    (prime68864 i).asIdeal.absNorm = (cert68864 i).p := by
  simp [prime68864]

@[simp] theorem prime68864_inertiaDeg (i : Fin 256) :
    (prime68864 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime68864]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert68864_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert68864_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68864_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68864_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
