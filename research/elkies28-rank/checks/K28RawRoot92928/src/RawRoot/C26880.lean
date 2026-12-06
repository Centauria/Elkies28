import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block26880
theorem hp311341 : Nat.Prime 311341 := by norm_num
theorem hc1311341 : (K28Cubic.c1 : ZMod 311341) ≠ 0 := by decide
theorem hpExp311341 : ¬ 311341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311371 : Nat.Prime 311371 := by norm_num
theorem hc1311371 : (K28Cubic.c1 : ZMod 311371) ≠ 0 := by decide
theorem hpExp311371 : ¬ 311371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311407 : Nat.Prime 311407 := by norm_num
theorem hc1311407 : (K28Cubic.c1 : ZMod 311407) ≠ 0 := by decide
theorem hpExp311407 : ¬ 311407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311447 : Nat.Prime 311447 := by norm_num
theorem hc1311447 : (K28Cubic.c1 : ZMod 311447) ≠ 0 := by decide
theorem hpExp311447 : ¬ 311447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311473 : Nat.Prime 311473 := by norm_num
theorem hc1311473 : (K28Cubic.c1 : ZMod 311473) ≠ 0 := by decide
theorem hpExp311473 : ¬ 311473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311533 : Nat.Prime 311533 := by norm_num
theorem hc1311533 : (K28Cubic.c1 : ZMod 311533) ≠ 0 := by decide
theorem hpExp311533 : ¬ 311533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311537 : Nat.Prime 311537 := by norm_num
theorem hc1311537 : (K28Cubic.c1 : ZMod 311537) ≠ 0 := by decide
theorem hpExp311537 : ¬ 311537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311539 : Nat.Prime 311539 := by norm_num
theorem hc1311539 : (K28Cubic.c1 : ZMod 311539) ≠ 0 := by decide
theorem hpExp311539 : ¬ 311539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311551 : Nat.Prime 311551 := by norm_num
theorem hc1311551 : (K28Cubic.c1 : ZMod 311551) ≠ 0 := by decide
theorem hpExp311551 : ¬ 311551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311557 : Nat.Prime 311557 := by norm_num
theorem hc1311557 : (K28Cubic.c1 : ZMod 311557) ≠ 0 := by decide
theorem hpExp311557 : ¬ 311557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311567 : Nat.Prime 311567 := by norm_num
theorem hc1311567 : (K28Cubic.c1 : ZMod 311567) ≠ 0 := by decide
theorem hpExp311567 : ¬ 311567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311603 : Nat.Prime 311603 := by norm_num
theorem hc1311603 : (K28Cubic.c1 : ZMod 311603) ≠ 0 := by decide
theorem hpExp311603 : ¬ 311603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311609 : Nat.Prime 311609 := by norm_num
theorem hc1311609 : (K28Cubic.c1 : ZMod 311609) ≠ 0 := by decide
theorem hpExp311609 : ¬ 311609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311659 : Nat.Prime 311659 := by norm_num
theorem hc1311659 : (K28Cubic.c1 : ZMod 311659) ≠ 0 := by decide
theorem hpExp311659 : ¬ 311659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311681 : Nat.Prime 311681 := by norm_num
theorem hc1311681 : (K28Cubic.c1 : ZMod 311681) ≠ 0 := by decide
theorem hpExp311681 : ¬ 311681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311687 : Nat.Prime 311687 := by norm_num
theorem hc1311687 : (K28Cubic.c1 : ZMod 311687) ≠ 0 := by decide
theorem hpExp311687 : ¬ 311687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311743 : Nat.Prime 311743 := by norm_num
theorem hc1311743 : (K28Cubic.c1 : ZMod 311743) ≠ 0 := by decide
theorem hpExp311743 : ¬ 311743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311749 : Nat.Prime 311749 := by norm_num
theorem hc1311749 : (K28Cubic.c1 : ZMod 311749) ≠ 0 := by decide
theorem hpExp311749 : ¬ 311749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311791 : Nat.Prime 311791 := by norm_num
theorem hc1311791 : (K28Cubic.c1 : ZMod 311791) ≠ 0 := by decide
theorem hpExp311791 : ¬ 311791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311803 : Nat.Prime 311803 := by norm_num
theorem hc1311803 : (K28Cubic.c1 : ZMod 311803) ≠ 0 := by decide
theorem hpExp311803 : ¬ 311803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311821 : Nat.Prime 311821 := by norm_num
theorem hc1311821 : (K28Cubic.c1 : ZMod 311821) ≠ 0 := by decide
theorem hpExp311821 : ¬ 311821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311827 : Nat.Prime 311827 := by norm_num
theorem hc1311827 : (K28Cubic.c1 : ZMod 311827) ≠ 0 := by decide
theorem hpExp311827 : ¬ 311827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311869 : Nat.Prime 311869 := by norm_num
theorem hc1311869 : (K28Cubic.c1 : ZMod 311869) ≠ 0 := by decide
theorem hpExp311869 : ¬ 311869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311881 : Nat.Prime 311881 := by norm_num
theorem hc1311881 : (K28Cubic.c1 : ZMod 311881) ≠ 0 := by decide
theorem hpExp311881 : ¬ 311881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311897 : Nat.Prime 311897 := by norm_num
theorem hc1311897 : (K28Cubic.c1 : ZMod 311897) ≠ 0 := by decide
theorem hpExp311897 : ¬ 311897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311951 : Nat.Prime 311951 := by norm_num
theorem hc1311951 : (K28Cubic.c1 : ZMod 311951) ≠ 0 := by decide
theorem hpExp311951 : ¬ 311951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311957 : Nat.Prime 311957 := by norm_num
theorem hc1311957 : (K28Cubic.c1 : ZMod 311957) ≠ 0 := by decide
theorem hpExp311957 : ¬ 311957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311963 : Nat.Prime 311963 := by norm_num
theorem hc1311963 : (K28Cubic.c1 : ZMod 311963) ≠ 0 := by decide
theorem hpExp311963 : ¬ 311963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312007 : Nat.Prime 312007 := by norm_num
theorem hc1312007 : (K28Cubic.c1 : ZMod 312007) ≠ 0 := by decide
theorem hpExp312007 : ¬ 312007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312023 : Nat.Prime 312023 := by norm_num
theorem hc1312023 : (K28Cubic.c1 : ZMod 312023) ≠ 0 := by decide
theorem hpExp312023 : ¬ 312023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312029 : Nat.Prime 312029 := by norm_num
theorem hc1312029 : (K28Cubic.c1 : ZMod 312029) ≠ 0 := by decide
theorem hpExp312029 : ¬ 312029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312031 : Nat.Prime 312031 := by norm_num
theorem hc1312031 : (K28Cubic.c1 : ZMod 312031) ≠ 0 := by decide
theorem hpExp312031 : ¬ 312031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312043 : Nat.Prime 312043 := by norm_num
theorem hc1312043 : (K28Cubic.c1 : ZMod 312043) ≠ 0 := by decide
theorem hpExp312043 : ¬ 312043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312071 : Nat.Prime 312071 := by norm_num
theorem hc1312071 : (K28Cubic.c1 : ZMod 312071) ≠ 0 := by decide
theorem hpExp312071 : ¬ 312071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312083 : Nat.Prime 312083 := by norm_num
theorem hc1312083 : (K28Cubic.c1 : ZMod 312083) ≠ 0 := by decide
theorem hpExp312083 : ¬ 312083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312121 : Nat.Prime 312121 := by norm_num
theorem hc1312121 : (K28Cubic.c1 : ZMod 312121) ≠ 0 := by decide
theorem hpExp312121 : ¬ 312121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312197 : Nat.Prime 312197 := by norm_num
theorem hc1312197 : (K28Cubic.c1 : ZMod 312197) ≠ 0 := by decide
theorem hpExp312197 : ¬ 312197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312203 : Nat.Prime 312203 := by norm_num
theorem hc1312203 : (K28Cubic.c1 : ZMod 312203) ≠ 0 := by decide
theorem hpExp312203 : ¬ 312203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312209 : Nat.Prime 312209 := by norm_num
theorem hc1312209 : (K28Cubic.c1 : ZMod 312209) ≠ 0 := by decide
theorem hpExp312209 : ¬ 312209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312217 : Nat.Prime 312217 := by norm_num
theorem hc1312217 : (K28Cubic.c1 : ZMod 312217) ≠ 0 := by decide
theorem hpExp312217 : ¬ 312217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312229 : Nat.Prime 312229 := by norm_num
theorem hc1312229 : (K28Cubic.c1 : ZMod 312229) ≠ 0 := by decide
theorem hpExp312229 : ¬ 312229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312241 : Nat.Prime 312241 := by norm_num
theorem hc1312241 : (K28Cubic.c1 : ZMod 312241) ≠ 0 := by decide
theorem hpExp312241 : ¬ 312241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312251 : Nat.Prime 312251 := by norm_num
theorem hc1312251 : (K28Cubic.c1 : ZMod 312251) ≠ 0 := by decide
theorem hpExp312251 : ¬ 312251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312253 : Nat.Prime 312253 := by norm_num
theorem hc1312253 : (K28Cubic.c1 : ZMod 312253) ≠ 0 := by decide
theorem hpExp312253 : ¬ 312253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312269 : Nat.Prime 312269 := by norm_num
theorem hc1312269 : (K28Cubic.c1 : ZMod 312269) ≠ 0 := by decide
theorem hpExp312269 : ¬ 312269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312283 : Nat.Prime 312283 := by norm_num
theorem hc1312283 : (K28Cubic.c1 : ZMod 312283) ≠ 0 := by decide
theorem hpExp312283 : ¬ 312283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312289 : Nat.Prime 312289 := by norm_num
theorem hc1312289 : (K28Cubic.c1 : ZMod 312289) ≠ 0 := by decide
theorem hpExp312289 : ¬ 312289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312311 : Nat.Prime 312311 := by norm_num
theorem hc1312311 : (K28Cubic.c1 : ZMod 312311) ≠ 0 := by decide
theorem hpExp312311 : ¬ 312311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312313 : Nat.Prime 312313 := by norm_num
theorem hc1312313 : (K28Cubic.c1 : ZMod 312313) ≠ 0 := by decide
theorem hpExp312313 : ¬ 312313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312349 : Nat.Prime 312349 := by norm_num
theorem hc1312349 : (K28Cubic.c1 : ZMod 312349) ≠ 0 := by decide
theorem hpExp312349 : ¬ 312349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312353 : Nat.Prime 312353 := by norm_num
theorem hc1312353 : (K28Cubic.c1 : ZMod 312353) ≠ 0 := by decide
theorem hpExp312353 : ¬ 312353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312383 : Nat.Prime 312383 := by norm_num
theorem hc1312383 : (K28Cubic.c1 : ZMod 312383) ≠ 0 := by decide
theorem hpExp312383 : ¬ 312383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312397 : Nat.Prime 312397 := by norm_num
theorem hc1312397 : (K28Cubic.c1 : ZMod 312397) ≠ 0 := by decide
theorem hpExp312397 : ¬ 312397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312401 : Nat.Prime 312401 := by norm_num
theorem hc1312401 : (K28Cubic.c1 : ZMod 312401) ≠ 0 := by decide
theorem hpExp312401 : ¬ 312401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312413 : Nat.Prime 312413 := by norm_num
theorem hc1312413 : (K28Cubic.c1 : ZMod 312413) ≠ 0 := by decide
theorem hpExp312413 : ¬ 312413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312451 : Nat.Prime 312451 := by norm_num
theorem hc1312451 : (K28Cubic.c1 : ZMod 312451) ≠ 0 := by decide
theorem hpExp312451 : ¬ 312451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312509 : Nat.Prime 312509 := by norm_num
theorem hc1312509 : (K28Cubic.c1 : ZMod 312509) ≠ 0 := by decide
theorem hpExp312509 : ¬ 312509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312517 : Nat.Prime 312517 := by norm_num
theorem hc1312517 : (K28Cubic.c1 : ZMod 312517) ≠ 0 := by decide
theorem hpExp312517 : ¬ 312517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312527 : Nat.Prime 312527 := by norm_num
theorem hc1312527 : (K28Cubic.c1 : ZMod 312527) ≠ 0 := by decide
theorem hpExp312527 : ¬ 312527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312553 : Nat.Prime 312553 := by norm_num
theorem hc1312553 : (K28Cubic.c1 : ZMod 312553) ≠ 0 := by decide
theorem hpExp312553 : ¬ 312553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312563 : Nat.Prime 312563 := by norm_num
theorem hc1312563 : (K28Cubic.c1 : ZMod 312563) ≠ 0 := by decide
theorem hpExp312563 : ¬ 312563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312581 : Nat.Prime 312581 := by norm_num
theorem hc1312581 : (K28Cubic.c1 : ZMod 312581) ≠ 0 := by decide
theorem hpExp312581 : ¬ 312581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312601 : Nat.Prime 312601 := by norm_num
theorem hc1312601 : (K28Cubic.c1 : ZMod 312601) ≠ 0 := by decide
theorem hpExp312601 : ¬ 312601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312617 : Nat.Prime 312617 := by norm_num
theorem hc1312617 : (K28Cubic.c1 : ZMod 312617) ≠ 0 := by decide
theorem hpExp312617 : ¬ 312617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312643 : Nat.Prime 312643 := by norm_num
theorem hc1312643 : (K28Cubic.c1 : ZMod 312643) ≠ 0 := by decide
theorem hpExp312643 : ¬ 312643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312673 : Nat.Prime 312673 := by norm_num
theorem hc1312673 : (K28Cubic.c1 : ZMod 312673) ≠ 0 := by decide
theorem hpExp312673 : ¬ 312673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312679 : Nat.Prime 312679 := by norm_num
theorem hc1312679 : (K28Cubic.c1 : ZMod 312679) ≠ 0 := by decide
theorem hpExp312679 : ¬ 312679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312703 : Nat.Prime 312703 := by norm_num
theorem hc1312703 : (K28Cubic.c1 : ZMod 312703) ≠ 0 := by decide
theorem hpExp312703 : ¬ 312703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312709 : Nat.Prime 312709 := by norm_num
theorem hc1312709 : (K28Cubic.c1 : ZMod 312709) ≠ 0 := by decide
theorem hpExp312709 : ¬ 312709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312727 : Nat.Prime 312727 := by norm_num
theorem hc1312727 : (K28Cubic.c1 : ZMod 312727) ≠ 0 := by decide
theorem hpExp312727 : ¬ 312727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312737 : Nat.Prime 312737 := by norm_num
theorem hc1312737 : (K28Cubic.c1 : ZMod 312737) ≠ 0 := by decide
theorem hpExp312737 : ¬ 312737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312743 : Nat.Prime 312743 := by norm_num
theorem hc1312743 : (K28Cubic.c1 : ZMod 312743) ≠ 0 := by decide
theorem hpExp312743 : ¬ 312743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312757 : Nat.Prime 312757 := by norm_num
theorem hc1312757 : (K28Cubic.c1 : ZMod 312757) ≠ 0 := by decide
theorem hpExp312757 : ¬ 312757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312773 : Nat.Prime 312773 := by norm_num
theorem hc1312773 : (K28Cubic.c1 : ZMod 312773) ≠ 0 := by decide
theorem hpExp312773 : ¬ 312773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312779 : Nat.Prime 312779 := by norm_num
theorem hc1312779 : (K28Cubic.c1 : ZMod 312779) ≠ 0 := by decide
theorem hpExp312779 : ¬ 312779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312839 : Nat.Prime 312839 := by norm_num
theorem hc1312839 : (K28Cubic.c1 : ZMod 312839) ≠ 0 := by decide
theorem hpExp312839 : ¬ 312839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312841 : Nat.Prime 312841 := by norm_num
theorem hc1312841 : (K28Cubic.c1 : ZMod 312841) ≠ 0 := by decide
theorem hpExp312841 : ¬ 312841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312857 : Nat.Prime 312857 := by norm_num
theorem hc1312857 : (K28Cubic.c1 : ZMod 312857) ≠ 0 := by decide
theorem hpExp312857 : ¬ 312857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312863 : Nat.Prime 312863 := by norm_num
theorem hc1312863 : (K28Cubic.c1 : ZMod 312863) ≠ 0 := by decide
theorem hpExp312863 : ¬ 312863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312931 : Nat.Prime 312931 := by norm_num
theorem hc1312931 : (K28Cubic.c1 : ZMod 312931) ≠ 0 := by decide
theorem hpExp312931 : ¬ 312931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312937 : Nat.Prime 312937 := by norm_num
theorem hc1312937 : (K28Cubic.c1 : ZMod 312937) ≠ 0 := by decide
theorem hpExp312937 : ¬ 312937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312941 : Nat.Prime 312941 := by norm_num
theorem hc1312941 : (K28Cubic.c1 : ZMod 312941) ≠ 0 := by decide
theorem hpExp312941 : ¬ 312941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312943 : Nat.Prime 312943 := by norm_num
theorem hc1312943 : (K28Cubic.c1 : ZMod 312943) ≠ 0 := by decide
theorem hpExp312943 : ¬ 312943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312967 : Nat.Prime 312967 := by norm_num
theorem hc1312967 : (K28Cubic.c1 : ZMod 312967) ≠ 0 := by decide
theorem hpExp312967 : ¬ 312967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312979 : Nat.Prime 312979 := by norm_num
theorem hc1312979 : (K28Cubic.c1 : ZMod 312979) ≠ 0 := by decide
theorem hpExp312979 : ¬ 312979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp312989 : Nat.Prime 312989 := by norm_num
theorem hc1312989 : (K28Cubic.c1 : ZMod 312989) ≠ 0 := by decide
theorem hpExp312989 : ¬ 312989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 312989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313009 : Nat.Prime 313009 := by norm_num
theorem hc1313009 : (K28Cubic.c1 : ZMod 313009) ≠ 0 := by decide
theorem hpExp313009 : ¬ 313009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313081 : Nat.Prime 313081 := by norm_num
theorem hc1313081 : (K28Cubic.c1 : ZMod 313081) ≠ 0 := by decide
theorem hpExp313081 : ¬ 313081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313109 : Nat.Prime 313109 := by norm_num
theorem hc1313109 : (K28Cubic.c1 : ZMod 313109) ≠ 0 := by decide
theorem hpExp313109 : ¬ 313109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313127 : Nat.Prime 313127 := by norm_num
theorem hc1313127 : (K28Cubic.c1 : ZMod 313127) ≠ 0 := by decide
theorem hpExp313127 : ¬ 313127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313153 : Nat.Prime 313153 := by norm_num
theorem hc1313153 : (K28Cubic.c1 : ZMod 313153) ≠ 0 := by decide
theorem hpExp313153 : ¬ 313153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313207 : Nat.Prime 313207 := by norm_num
theorem hc1313207 : (K28Cubic.c1 : ZMod 313207) ≠ 0 := by decide
theorem hpExp313207 : ¬ 313207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313211 : Nat.Prime 313211 := by norm_num
theorem hc1313211 : (K28Cubic.c1 : ZMod 313211) ≠ 0 := by decide
theorem hpExp313211 : ¬ 313211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313241 : Nat.Prime 313241 := by norm_num
theorem hc1313241 : (K28Cubic.c1 : ZMod 313241) ≠ 0 := by decide
theorem hpExp313241 : ¬ 313241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313249 : Nat.Prime 313249 := by norm_num
theorem hc1313249 : (K28Cubic.c1 : ZMod 313249) ≠ 0 := by decide
theorem hpExp313249 : ¬ 313249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313273 : Nat.Prime 313273 := by norm_num
theorem hc1313273 : (K28Cubic.c1 : ZMod 313273) ≠ 0 := by decide
theorem hpExp313273 : ¬ 313273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313301 : Nat.Prime 313301 := by norm_num
theorem hc1313301 : (K28Cubic.c1 : ZMod 313301) ≠ 0 := by decide
theorem hpExp313301 : ¬ 313301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313307 : Nat.Prime 313307 := by norm_num
theorem hc1313307 : (K28Cubic.c1 : ZMod 313307) ≠ 0 := by decide
theorem hpExp313307 : ¬ 313307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313321 : Nat.Prime 313321 := by norm_num
theorem hc1313321 : (K28Cubic.c1 : ZMod 313321) ≠ 0 := by decide
theorem hpExp313321 : ¬ 313321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313333 : Nat.Prime 313333 := by norm_num
theorem hc1313333 : (K28Cubic.c1 : ZMod 313333) ≠ 0 := by decide
theorem hpExp313333 : ¬ 313333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313373 : Nat.Prime 313373 := by norm_num
theorem hc1313373 : (K28Cubic.c1 : ZMod 313373) ≠ 0 := by decide
theorem hpExp313373 : ¬ 313373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313381 : Nat.Prime 313381 := by norm_num
theorem hc1313381 : (K28Cubic.c1 : ZMod 313381) ≠ 0 := by decide
theorem hpExp313381 : ¬ 313381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313387 : Nat.Prime 313387 := by norm_num
theorem hc1313387 : (K28Cubic.c1 : ZMod 313387) ≠ 0 := by decide
theorem hpExp313387 : ¬ 313387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313409 : Nat.Prime 313409 := by norm_num
theorem hc1313409 : (K28Cubic.c1 : ZMod 313409) ≠ 0 := by decide
theorem hpExp313409 : ¬ 313409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313471 : Nat.Prime 313471 := by norm_num
theorem hc1313471 : (K28Cubic.c1 : ZMod 313471) ≠ 0 := by decide
theorem hpExp313471 : ¬ 313471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313477 : Nat.Prime 313477 := by norm_num
theorem hc1313477 : (K28Cubic.c1 : ZMod 313477) ≠ 0 := by decide
theorem hpExp313477 : ¬ 313477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313507 : Nat.Prime 313507 := by norm_num
theorem hc1313507 : (K28Cubic.c1 : ZMod 313507) ≠ 0 := by decide
theorem hpExp313507 : ¬ 313507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313517 : Nat.Prime 313517 := by norm_num
theorem hc1313517 : (K28Cubic.c1 : ZMod 313517) ≠ 0 := by decide
theorem hpExp313517 : ¬ 313517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313543 : Nat.Prime 313543 := by norm_num
theorem hc1313543 : (K28Cubic.c1 : ZMod 313543) ≠ 0 := by decide
theorem hpExp313543 : ¬ 313543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313549 : Nat.Prime 313549 := by norm_num
theorem hc1313549 : (K28Cubic.c1 : ZMod 313549) ≠ 0 := by decide
theorem hpExp313549 : ¬ 313549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313553 : Nat.Prime 313553 := by norm_num
theorem hc1313553 : (K28Cubic.c1 : ZMod 313553) ≠ 0 := by decide
theorem hpExp313553 : ¬ 313553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313561 : Nat.Prime 313561 := by norm_num
theorem hc1313561 : (K28Cubic.c1 : ZMod 313561) ≠ 0 := by decide
theorem hpExp313561 : ¬ 313561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313567 : Nat.Prime 313567 := by norm_num
theorem hc1313567 : (K28Cubic.c1 : ZMod 313567) ≠ 0 := by decide
theorem hpExp313567 : ¬ 313567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313571 : Nat.Prime 313571 := by norm_num
theorem hc1313571 : (K28Cubic.c1 : ZMod 313571) ≠ 0 := by decide
theorem hpExp313571 : ¬ 313571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313583 : Nat.Prime 313583 := by norm_num
theorem hc1313583 : (K28Cubic.c1 : ZMod 313583) ≠ 0 := by decide
theorem hpExp313583 : ¬ 313583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313613 : Nat.Prime 313613 := by norm_num
theorem hc1313613 : (K28Cubic.c1 : ZMod 313613) ≠ 0 := by decide
theorem hpExp313613 : ¬ 313613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313637 : Nat.Prime 313637 := by norm_num
theorem hc1313637 : (K28Cubic.c1 : ZMod 313637) ≠ 0 := by decide
theorem hpExp313637 : ¬ 313637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313639 : Nat.Prime 313639 := by norm_num
theorem hc1313639 : (K28Cubic.c1 : ZMod 313639) ≠ 0 := by decide
theorem hpExp313639 : ¬ 313639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313669 : Nat.Prime 313669 := by norm_num
theorem hc1313669 : (K28Cubic.c1 : ZMod 313669) ≠ 0 := by decide
theorem hpExp313669 : ¬ 313669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313679 : Nat.Prime 313679 := by norm_num
theorem hc1313679 : (K28Cubic.c1 : ZMod 313679) ≠ 0 := by decide
theorem hpExp313679 : ¬ 313679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313699 : Nat.Prime 313699 := by norm_num
theorem hc1313699 : (K28Cubic.c1 : ZMod 313699) ≠ 0 := by decide
theorem hpExp313699 : ¬ 313699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313717 : Nat.Prime 313717 := by norm_num
theorem hc1313717 : (K28Cubic.c1 : ZMod 313717) ≠ 0 := by decide
theorem hpExp313717 : ¬ 313717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313721 : Nat.Prime 313721 := by norm_num
theorem hc1313721 : (K28Cubic.c1 : ZMod 313721) ≠ 0 := by decide
theorem hpExp313721 : ¬ 313721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313727 : Nat.Prime 313727 := by norm_num
theorem hc1313727 : (K28Cubic.c1 : ZMod 313727) ≠ 0 := by decide
theorem hpExp313727 : ¬ 313727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313739 : Nat.Prime 313739 := by norm_num
theorem hc1313739 : (K28Cubic.c1 : ZMod 313739) ≠ 0 := by decide
theorem hpExp313739 : ¬ 313739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313741 : Nat.Prime 313741 := by norm_num
theorem hc1313741 : (K28Cubic.c1 : ZMod 313741) ≠ 0 := by decide
theorem hpExp313741 : ¬ 313741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313763 : Nat.Prime 313763 := by norm_num
theorem hc1313763 : (K28Cubic.c1 : ZMod 313763) ≠ 0 := by decide
theorem hpExp313763 : ¬ 313763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313777 : Nat.Prime 313777 := by norm_num
theorem hc1313777 : (K28Cubic.c1 : ZMod 313777) ≠ 0 := by decide
theorem hpExp313777 : ¬ 313777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313783 : Nat.Prime 313783 := by norm_num
theorem hc1313783 : (K28Cubic.c1 : ZMod 313783) ≠ 0 := by decide
theorem hpExp313783 : ¬ 313783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313829 : Nat.Prime 313829 := by norm_num
theorem hc1313829 : (K28Cubic.c1 : ZMod 313829) ≠ 0 := by decide
theorem hpExp313829 : ¬ 313829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313853 : Nat.Prime 313853 := by norm_num
theorem hc1313853 : (K28Cubic.c1 : ZMod 313853) ≠ 0 := by decide
theorem hpExp313853 : ¬ 313853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313879 : Nat.Prime 313879 := by norm_num
theorem hc1313879 : (K28Cubic.c1 : ZMod 313879) ≠ 0 := by decide
theorem hpExp313879 : ¬ 313879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313883 : Nat.Prime 313883 := by norm_num
theorem hc1313883 : (K28Cubic.c1 : ZMod 313883) ≠ 0 := by decide
theorem hpExp313883 : ¬ 313883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313909 : Nat.Prime 313909 := by norm_num
theorem hc1313909 : (K28Cubic.c1 : ZMod 313909) ≠ 0 := by decide
theorem hpExp313909 : ¬ 313909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313931 : Nat.Prime 313931 := by norm_num
theorem hc1313931 : (K28Cubic.c1 : ZMod 313931) ≠ 0 := by decide
theorem hpExp313931 : ¬ 313931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313949 : Nat.Prime 313949 := by norm_num
theorem hc1313949 : (K28Cubic.c1 : ZMod 313949) ≠ 0 := by decide
theorem hpExp313949 : ¬ 313949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313961 : Nat.Prime 313961 := by norm_num
theorem hc1313961 : (K28Cubic.c1 : ZMod 313961) ≠ 0 := by decide
theorem hpExp313961 : ¬ 313961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313979 : Nat.Prime 313979 := by norm_num
theorem hc1313979 : (K28Cubic.c1 : ZMod 313979) ≠ 0 := by decide
theorem hpExp313979 : ¬ 313979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313981 : Nat.Prime 313981 := by norm_num
theorem hc1313981 : (K28Cubic.c1 : ZMod 313981) ≠ 0 := by decide
theorem hpExp313981 : ¬ 313981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313991 : Nat.Prime 313991 := by norm_num
theorem hc1313991 : (K28Cubic.c1 : ZMod 313991) ≠ 0 := by decide
theorem hpExp313991 : ¬ 313991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp313993 : Nat.Prime 313993 := by norm_num
theorem hc1313993 : (K28Cubic.c1 : ZMod 313993) ≠ 0 := by decide
theorem hpExp313993 : ¬ 313993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 313993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314003 : Nat.Prime 314003 := by norm_num
theorem hc1314003 : (K28Cubic.c1 : ZMod 314003) ≠ 0 := by decide
theorem hpExp314003 : ¬ 314003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314021 : Nat.Prime 314021 := by norm_num
theorem hc1314021 : (K28Cubic.c1 : ZMod 314021) ≠ 0 := by decide
theorem hpExp314021 : ¬ 314021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314059 : Nat.Prime 314059 := by norm_num
theorem hc1314059 : (K28Cubic.c1 : ZMod 314059) ≠ 0 := by decide
theorem hpExp314059 : ¬ 314059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314113 : Nat.Prime 314113 := by norm_num
theorem hc1314113 : (K28Cubic.c1 : ZMod 314113) ≠ 0 := by decide
theorem hpExp314113 : ¬ 314113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314129 : Nat.Prime 314129 := by norm_num
theorem hc1314129 : (K28Cubic.c1 : ZMod 314129) ≠ 0 := by decide
theorem hpExp314129 : ¬ 314129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314159 : Nat.Prime 314159 := by norm_num
theorem hc1314159 : (K28Cubic.c1 : ZMod 314159) ≠ 0 := by decide
theorem hpExp314159 : ¬ 314159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314161 : Nat.Prime 314161 := by norm_num
theorem hc1314161 : (K28Cubic.c1 : ZMod 314161) ≠ 0 := by decide
theorem hpExp314161 : ¬ 314161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314173 : Nat.Prime 314173 := by norm_num
theorem hc1314173 : (K28Cubic.c1 : ZMod 314173) ≠ 0 := by decide
theorem hpExp314173 : ¬ 314173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314213 : Nat.Prime 314213 := by norm_num
theorem hc1314213 : (K28Cubic.c1 : ZMod 314213) ≠ 0 := by decide
theorem hpExp314213 : ¬ 314213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314227 : Nat.Prime 314227 := by norm_num
theorem hc1314227 : (K28Cubic.c1 : ZMod 314227) ≠ 0 := by decide
theorem hpExp314227 : ¬ 314227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314233 : Nat.Prime 314233 := by norm_num
theorem hc1314233 : (K28Cubic.c1 : ZMod 314233) ≠ 0 := by decide
theorem hpExp314233 : ¬ 314233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314239 : Nat.Prime 314239 := by norm_num
theorem hc1314239 : (K28Cubic.c1 : ZMod 314239) ≠ 0 := by decide
theorem hpExp314239 : ¬ 314239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314243 : Nat.Prime 314243 := by norm_num
theorem hc1314243 : (K28Cubic.c1 : ZMod 314243) ≠ 0 := by decide
theorem hpExp314243 : ¬ 314243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314257 : Nat.Prime 314257 := by norm_num
theorem hc1314257 : (K28Cubic.c1 : ZMod 314257) ≠ 0 := by decide
theorem hpExp314257 : ¬ 314257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314263 : Nat.Prime 314263 := by norm_num
theorem hc1314263 : (K28Cubic.c1 : ZMod 314263) ≠ 0 := by decide
theorem hpExp314263 : ¬ 314263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314267 : Nat.Prime 314267 := by norm_num
theorem hc1314267 : (K28Cubic.c1 : ZMod 314267) ≠ 0 := by decide
theorem hpExp314267 : ¬ 314267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314299 : Nat.Prime 314299 := by norm_num
theorem hc1314299 : (K28Cubic.c1 : ZMod 314299) ≠ 0 := by decide
theorem hpExp314299 : ¬ 314299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314329 : Nat.Prime 314329 := by norm_num
theorem hc1314329 : (K28Cubic.c1 : ZMod 314329) ≠ 0 := by decide
theorem hpExp314329 : ¬ 314329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314339 : Nat.Prime 314339 := by norm_num
theorem hc1314339 : (K28Cubic.c1 : ZMod 314339) ≠ 0 := by decide
theorem hpExp314339 : ¬ 314339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314351 : Nat.Prime 314351 := by norm_num
theorem hc1314351 : (K28Cubic.c1 : ZMod 314351) ≠ 0 := by decide
theorem hpExp314351 : ¬ 314351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314357 : Nat.Prime 314357 := by norm_num
theorem hc1314357 : (K28Cubic.c1 : ZMod 314357) ≠ 0 := by decide
theorem hpExp314357 : ¬ 314357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314399 : Nat.Prime 314399 := by norm_num
theorem hc1314399 : (K28Cubic.c1 : ZMod 314399) ≠ 0 := by decide
theorem hpExp314399 : ¬ 314399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block26880

/-- Raw-root certificates 26880 through 27135; original columns are stored explicitly. -/
def cert26880 : Fin 256 → RootCert := ![
  { original := ⟨26897, by norm_num⟩, p := 311341, hp := Block26880.hp311341, r := 268752, t := 265239, hrt := by decide, hc1 := Block26880.hc1311341, hpExp := Block26880.hpExp311341, ht := by decide },
  { original := ⟨26898, by norm_num⟩, p := 311371, hp := Block26880.hp311371, r := 120406, t := 133712, hrt := by decide, hc1 := Block26880.hc1311371, hpExp := Block26880.hpExp311371, ht := by decide },
  { original := ⟨26899, by norm_num⟩, p := 311371, hp := Block26880.hp311371, r := 217243, t := 118876, hrt := by decide, hc1 := Block26880.hc1311371, hpExp := Block26880.hpExp311371, ht := by decide },
  { original := ⟨26900, by norm_num⟩, p := 311371, hp := Block26880.hp311371, r := 240624, t := 58783, hrt := by decide, hc1 := Block26880.hc1311371, hpExp := Block26880.hpExp311371, ht := by decide },
  { original := ⟨26901, by norm_num⟩, p := 311407, hp := Block26880.hp311407, r := 113342, t := 13639, hrt := by decide, hc1 := Block26880.hc1311407, hpExp := Block26880.hpExp311407, ht := by decide },
  { original := ⟨26902, by norm_num⟩, p := 311447, hp := Block26880.hp311447, r := 119862, t := 227092, hrt := by decide, hc1 := Block26880.hc1311447, hpExp := Block26880.hpExp311447, ht := by decide },
  { original := ⟨26903, by norm_num⟩, p := 311473, hp := Block26880.hp311473, r := 244407, t := 288780, hrt := by decide, hc1 := Block26880.hc1311473, hpExp := Block26880.hpExp311473, ht := by decide },
  { original := ⟨26904, by norm_num⟩, p := 311533, hp := Block26880.hp311533, r := 238675, t := 230418, hrt := by decide, hc1 := Block26880.hc1311533, hpExp := Block26880.hpExp311533, ht := by decide },
  { original := ⟨26905, by norm_num⟩, p := 311537, hp := Block26880.hp311537, r := 148208, t := 67325, hrt := by decide, hc1 := Block26880.hc1311537, hpExp := Block26880.hpExp311537, ht := by decide },
  { original := ⟨26906, by norm_num⟩, p := 311537, hp := Block26880.hp311537, r := 194499, t := 79093, hrt := by decide, hc1 := Block26880.hc1311537, hpExp := Block26880.hpExp311537, ht := by decide },
  { original := ⟨26907, by norm_num⟩, p := 311537, hp := Block26880.hp311537, r := 229034, t := 165119, hrt := by decide, hc1 := Block26880.hc1311537, hpExp := Block26880.hpExp311537, ht := by decide },
  { original := ⟨26908, by norm_num⟩, p := 311539, hp := Block26880.hp311539, r := 119857, t := 149377, hrt := by decide, hc1 := Block26880.hc1311539, hpExp := Block26880.hpExp311539, ht := by decide },
  { original := ⟨26909, by norm_num⟩, p := 311539, hp := Block26880.hp311539, r := 122723, t := 103621, hrt := by decide, hc1 := Block26880.hc1311539, hpExp := Block26880.hpExp311539, ht := by decide },
  { original := ⟨26910, by norm_num⟩, p := 311539, hp := Block26880.hp311539, r := 179172, t := 58541, hrt := by decide, hc1 := Block26880.hc1311539, hpExp := Block26880.hpExp311539, ht := by decide },
  { original := ⟨26911, by norm_num⟩, p := 311551, hp := Block26880.hp311551, r := 291117, t := 135358, hrt := by decide, hc1 := Block26880.hc1311551, hpExp := Block26880.hpExp311551, ht := by decide },
  { original := ⟨26912, by norm_num⟩, p := 311557, hp := Block26880.hp311557, r := 9302, t := 273955, hrt := by decide, hc1 := Block26880.hc1311557, hpExp := Block26880.hpExp311557, ht := by decide },
  { original := ⟨26913, by norm_num⟩, p := 311557, hp := Block26880.hp311557, r := 14100, t := 164247, hrt := by decide, hc1 := Block26880.hc1311557, hpExp := Block26880.hpExp311557, ht := by decide },
  { original := ⟨26914, by norm_num⟩, p := 311557, hp := Block26880.hp311557, r := 297303, t := 184912, hrt := by decide, hc1 := Block26880.hc1311557, hpExp := Block26880.hpExp311557, ht := by decide },
  { original := ⟨26915, by norm_num⟩, p := 311567, hp := Block26880.hp311567, r := 295856, t := 164976, hrt := by decide, hc1 := Block26880.hc1311567, hpExp := Block26880.hpExp311567, ht := by decide },
  { original := ⟨26916, by norm_num⟩, p := 311603, hp := Block26880.hp311603, r := 304268, t := 301636, hrt := by decide, hc1 := Block26880.hc1311603, hpExp := Block26880.hpExp311603, ht := by decide },
  { original := ⟨26917, by norm_num⟩, p := 311609, hp := Block26880.hp311609, r := 68444, t := 116085, hrt := by decide, hc1 := Block26880.hc1311609, hpExp := Block26880.hpExp311609, ht := by decide },
  { original := ⟨26918, by norm_num⟩, p := 311659, hp := Block26880.hp311659, r := 44048, t := 297172, hrt := by decide, hc1 := Block26880.hc1311659, hpExp := Block26880.hpExp311659, ht := by decide },
  { original := ⟨26919, by norm_num⟩, p := 311659, hp := Block26880.hp311659, r := 73414, t := 94653, hrt := by decide, hc1 := Block26880.hc1311659, hpExp := Block26880.hpExp311659, ht := by decide },
  { original := ⟨26920, by norm_num⟩, p := 311659, hp := Block26880.hp311659, r := 134163, t := 231493, hrt := by decide, hc1 := Block26880.hc1311659, hpExp := Block26880.hpExp311659, ht := by decide },
  { original := ⟨26921, by norm_num⟩, p := 311681, hp := Block26880.hp311681, r := 59342, t := 209328, hrt := by decide, hc1 := Block26880.hc1311681, hpExp := Block26880.hpExp311681, ht := by decide },
  { original := ⟨26922, by norm_num⟩, p := 311687, hp := Block26880.hp311687, r := 120177, t := 152274, hrt := by decide, hc1 := Block26880.hc1311687, hpExp := Block26880.hpExp311687, ht := by decide },
  { original := ⟨26923, by norm_num⟩, p := 311743, hp := Block26880.hp311743, r := 170047, t := 38456, hrt := by decide, hc1 := Block26880.hc1311743, hpExp := Block26880.hpExp311743, ht := by decide },
  { original := ⟨26924, by norm_num⟩, p := 311749, hp := Block26880.hp311749, r := 247272, t := 229430, hrt := by decide, hc1 := Block26880.hc1311749, hpExp := Block26880.hpExp311749, ht := by decide },
  { original := ⟨26925, by norm_num⟩, p := 311791, hp := Block26880.hp311791, r := 121541, t := 211000, hrt := by decide, hc1 := Block26880.hc1311791, hpExp := Block26880.hpExp311791, ht := by decide },
  { original := ⟨26926, by norm_num⟩, p := 311791, hp := Block26880.hp311791, r := 188557, t := 58988, hrt := by decide, hc1 := Block26880.hc1311791, hpExp := Block26880.hpExp311791, ht := by decide },
  { original := ⟨26927, by norm_num⟩, p := 311791, hp := Block26880.hp311791, r := 281992, t := 41803, hrt := by decide, hc1 := Block26880.hc1311791, hpExp := Block26880.hpExp311791, ht := by decide },
  { original := ⟨26928, by norm_num⟩, p := 311803, hp := Block26880.hp311803, r := 126629, t := 206713, hrt := by decide, hc1 := Block26880.hc1311803, hpExp := Block26880.hpExp311803, ht := by decide },
  { original := ⟨26929, by norm_num⟩, p := 311821, hp := Block26880.hp311821, r := 258762, t := 180319, hrt := by decide, hc1 := Block26880.hc1311821, hpExp := Block26880.hpExp311821, ht := by decide },
  { original := ⟨26930, by norm_num⟩, p := 311827, hp := Block26880.hp311827, r := 229049, t := 238357, hrt := by decide, hc1 := Block26880.hc1311827, hpExp := Block26880.hpExp311827, ht := by decide },
  { original := ⟨26931, by norm_num⟩, p := 311869, hp := Block26880.hp311869, r := 50351, t := 275516, hrt := by decide, hc1 := Block26880.hc1311869, hpExp := Block26880.hpExp311869, ht := by decide },
  { original := ⟨26932, by norm_num⟩, p := 311881, hp := Block26880.hp311881, r := 164892, t := 168298, hrt := by decide, hc1 := Block26880.hc1311881, hpExp := Block26880.hpExp311881, ht := by decide },
  { original := ⟨26933, by norm_num⟩, p := 311897, hp := Block26880.hp311897, r := 35632, t := 261407, hrt := by decide, hc1 := Block26880.hc1311897, hpExp := Block26880.hpExp311897, ht := by decide },
  { original := ⟨26934, by norm_num⟩, p := 311951, hp := Block26880.hp311951, r := 35855, t := 7908, hrt := by decide, hc1 := Block26880.hc1311951, hpExp := Block26880.hpExp311951, ht := by decide },
  { original := ⟨26935, by norm_num⟩, p := 311951, hp := Block26880.hp311951, r := 210802, t := 233453, hrt := by decide, hc1 := Block26880.hc1311951, hpExp := Block26880.hpExp311951, ht := by decide },
  { original := ⟨26936, by norm_num⟩, p := 311951, hp := Block26880.hp311951, r := 298269, t := 70590, hrt := by decide, hc1 := Block26880.hc1311951, hpExp := Block26880.hpExp311951, ht := by decide },
  { original := ⟨26937, by norm_num⟩, p := 311957, hp := Block26880.hp311957, r := 46744, t := 173034, hrt := by decide, hc1 := Block26880.hc1311957, hpExp := Block26880.hpExp311957, ht := by decide },
  { original := ⟨26938, by norm_num⟩, p := 311963, hp := Block26880.hp311963, r := 12906, t := 214677, hrt := by decide, hc1 := Block26880.hc1311963, hpExp := Block26880.hpExp311963, ht := by decide },
  { original := ⟨26939, by norm_num⟩, p := 311963, hp := Block26880.hp311963, r := 63038, t := 71398, hrt := by decide, hc1 := Block26880.hc1311963, hpExp := Block26880.hpExp311963, ht := by decide },
  { original := ⟨26940, by norm_num⟩, p := 311963, hp := Block26880.hp311963, r := 180716, t := 25888, hrt := by decide, hc1 := Block26880.hc1311963, hpExp := Block26880.hpExp311963, ht := by decide },
  { original := ⟨26941, by norm_num⟩, p := 312007, hp := Block26880.hp312007, r := 235438, t := 231696, hrt := by decide, hc1 := Block26880.hc1312007, hpExp := Block26880.hpExp312007, ht := by decide },
  { original := ⟨26942, by norm_num⟩, p := 312023, hp := Block26880.hp312023, r := 174334, t := 303290, hrt := by decide, hc1 := Block26880.hc1312023, hpExp := Block26880.hpExp312023, ht := by decide },
  { original := ⟨26943, by norm_num⟩, p := 312029, hp := Block26880.hp312029, r := 131212, t := 44400, hrt := by decide, hc1 := Block26880.hc1312029, hpExp := Block26880.hpExp312029, ht := by decide },
  { original := ⟨26944, by norm_num⟩, p := 312031, hp := Block26880.hp312031, r := 65287, t := 137922, hrt := by decide, hc1 := Block26880.hc1312031, hpExp := Block26880.hpExp312031, ht := by decide },
  { original := ⟨26945, by norm_num⟩, p := 312043, hp := Block26880.hp312043, r := 106235, t := 13978, hrt := by decide, hc1 := Block26880.hc1312043, hpExp := Block26880.hpExp312043, ht := by decide },
  { original := ⟨26946, by norm_num⟩, p := 312071, hp := Block26880.hp312071, r := 104497, t := 212922, hrt := by decide, hc1 := Block26880.hc1312071, hpExp := Block26880.hpExp312071, ht := by decide },
  { original := ⟨26947, by norm_num⟩, p := 312083, hp := Block26880.hp312083, r := 308007, t := 216159, hrt := by decide, hc1 := Block26880.hc1312083, hpExp := Block26880.hpExp312083, ht := by decide },
  { original := ⟨26948, by norm_num⟩, p := 312121, hp := Block26880.hp312121, r := 258293, t := 288099, hrt := by decide, hc1 := Block26880.hc1312121, hpExp := Block26880.hpExp312121, ht := by decide },
  { original := ⟨26949, by norm_num⟩, p := 312197, hp := Block26880.hp312197, r := 78693, t := 252346, hrt := by decide, hc1 := Block26880.hc1312197, hpExp := Block26880.hpExp312197, ht := by decide },
  { original := ⟨26950, by norm_num⟩, p := 312203, hp := Block26880.hp312203, r := 69944, t := 141749, hrt := by decide, hc1 := Block26880.hc1312203, hpExp := Block26880.hpExp312203, ht := by decide },
  { original := ⟨26951, by norm_num⟩, p := 312203, hp := Block26880.hp312203, r := 261337, t := 305828, hrt := by decide, hc1 := Block26880.hc1312203, hpExp := Block26880.hpExp312203, ht := by decide },
  { original := ⟨26952, by norm_num⟩, p := 312203, hp := Block26880.hp312203, r := 308003, t := 176829, hrt := by decide, hc1 := Block26880.hc1312203, hpExp := Block26880.hpExp312203, ht := by decide },
  { original := ⟨26953, by norm_num⟩, p := 312209, hp := Block26880.hp312209, r := 39740, t := 88965, hrt := by decide, hc1 := Block26880.hc1312209, hpExp := Block26880.hpExp312209, ht := by decide },
  { original := ⟨26954, by norm_num⟩, p := 312217, hp := Block26880.hp312217, r := 200608, t := 76654, hrt := by decide, hc1 := Block26880.hc1312217, hpExp := Block26880.hpExp312217, ht := by decide },
  { original := ⟨26955, by norm_num⟩, p := 312229, hp := Block26880.hp312229, r := 131091, t := 214808, hrt := by decide, hc1 := Block26880.hc1312229, hpExp := Block26880.hpExp312229, ht := by decide },
  { original := ⟨26956, by norm_num⟩, p := 312241, hp := Block26880.hp312241, r := 95031, t := 160710, hrt := by decide, hc1 := Block26880.hc1312241, hpExp := Block26880.hpExp312241, ht := by decide },
  { original := ⟨26957, by norm_num⟩, p := 312251, hp := Block26880.hp312251, r := 144077, t := 254549, hrt := by decide, hc1 := Block26880.hc1312251, hpExp := Block26880.hpExp312251, ht := by decide },
  { original := ⟨26958, by norm_num⟩, p := 312251, hp := Block26880.hp312251, r := 251884, t := 255356, hrt := by decide, hc1 := Block26880.hc1312251, hpExp := Block26880.hpExp312251, ht := by decide },
  { original := ⟨26959, by norm_num⟩, p := 312251, hp := Block26880.hp312251, r := 252232, t := 114597, hrt := by decide, hc1 := Block26880.hc1312251, hpExp := Block26880.hpExp312251, ht := by decide },
  { original := ⟨26960, by norm_num⟩, p := 312253, hp := Block26880.hp312253, r := 17278, t := 211236, hrt := by decide, hc1 := Block26880.hc1312253, hpExp := Block26880.hpExp312253, ht := by decide },
  { original := ⟨26961, by norm_num⟩, p := 312253, hp := Block26880.hp312253, r := 116585, t := 124359, hrt := by decide, hc1 := Block26880.hc1312253, hpExp := Block26880.hpExp312253, ht := by decide },
  { original := ⟨26962, by norm_num⟩, p := 312253, hp := Block26880.hp312253, r := 283093, t := 288911, hrt := by decide, hc1 := Block26880.hc1312253, hpExp := Block26880.hpExp312253, ht := by decide },
  { original := ⟨26963, by norm_num⟩, p := 312269, hp := Block26880.hp312269, r := 189897, t := 90292, hrt := by decide, hc1 := Block26880.hc1312269, hpExp := Block26880.hpExp312269, ht := by decide },
  { original := ⟨26964, by norm_num⟩, p := 312283, hp := Block26880.hp312283, r := 132210, t := 170773, hrt := by decide, hc1 := Block26880.hc1312283, hpExp := Block26880.hpExp312283, ht := by decide },
  { original := ⟨26965, by norm_num⟩, p := 312283, hp := Block26880.hp312283, r := 211915, t := 116166, hrt := by decide, hc1 := Block26880.hc1312283, hpExp := Block26880.hpExp312283, ht := by decide },
  { original := ⟨26966, by norm_num⟩, p := 312283, hp := Block26880.hp312283, r := 212886, t := 25344, hrt := by decide, hc1 := Block26880.hc1312283, hpExp := Block26880.hpExp312283, ht := by decide },
  { original := ⟨26967, by norm_num⟩, p := 312289, hp := Block26880.hp312289, r := 64146, t := 230468, hrt := by decide, hc1 := Block26880.hc1312289, hpExp := Block26880.hpExp312289, ht := by decide },
  { original := ⟨26968, by norm_num⟩, p := 312311, hp := Block26880.hp312311, r := 221978, t := 192371, hrt := by decide, hc1 := Block26880.hc1312311, hpExp := Block26880.hpExp312311, ht := by decide },
  { original := ⟨26969, by norm_num⟩, p := 312313, hp := Block26880.hp312313, r := 134682, t := 105603, hrt := by decide, hc1 := Block26880.hc1312313, hpExp := Block26880.hpExp312313, ht := by decide },
  { original := ⟨26970, by norm_num⟩, p := 312349, hp := Block26880.hp312349, r := 143301, t := 146455, hrt := by decide, hc1 := Block26880.hc1312349, hpExp := Block26880.hpExp312349, ht := by decide },
  { original := ⟨26971, by norm_num⟩, p := 312353, hp := Block26880.hp312353, r := 64870, t := 195551, hrt := by decide, hc1 := Block26880.hc1312353, hpExp := Block26880.hpExp312353, ht := by decide },
  { original := ⟨26972, by norm_num⟩, p := 312353, hp := Block26880.hp312353, r := 111422, t := 18715, hrt := by decide, hc1 := Block26880.hc1312353, hpExp := Block26880.hpExp312353, ht := by decide },
  { original := ⟨26973, by norm_num⟩, p := 312353, hp := Block26880.hp312353, r := 124102, t := 98087, hrt := by decide, hc1 := Block26880.hc1312353, hpExp := Block26880.hpExp312353, ht := by decide },
  { original := ⟨26974, by norm_num⟩, p := 312383, hp := Block26880.hp312383, r := 186342, t := 216557, hrt := by decide, hc1 := Block26880.hc1312383, hpExp := Block26880.hpExp312383, ht := by decide },
  { original := ⟨26975, by norm_num⟩, p := 312397, hp := Block26880.hp312397, r := 91820, t := 124942, hrt := by decide, hc1 := Block26880.hc1312397, hpExp := Block26880.hpExp312397, ht := by decide },
  { original := ⟨26976, by norm_num⟩, p := 312401, hp := Block26880.hp312401, r := 36639, t := 230395, hrt := by decide, hc1 := Block26880.hc1312401, hpExp := Block26880.hpExp312401, ht := by decide },
  { original := ⟨26977, by norm_num⟩, p := 312401, hp := Block26880.hp312401, r := 260279, t := 267435, hrt := by decide, hc1 := Block26880.hc1312401, hpExp := Block26880.hpExp312401, ht := by decide },
  { original := ⟨26978, by norm_num⟩, p := 312401, hp := Block26880.hp312401, r := 284958, t := 126972, hrt := by decide, hc1 := Block26880.hc1312401, hpExp := Block26880.hpExp312401, ht := by decide },
  { original := ⟨26979, by norm_num⟩, p := 312413, hp := Block26880.hp312413, r := 17060, t := 216094, hrt := by decide, hc1 := Block26880.hc1312413, hpExp := Block26880.hpExp312413, ht := by decide },
  { original := ⟨26980, by norm_num⟩, p := 312451, hp := Block26880.hp312451, r := 8494, t := 298154, hrt := by decide, hc1 := Block26880.hc1312451, hpExp := Block26880.hpExp312451, ht := by decide },
  { original := ⟨26981, by norm_num⟩, p := 312509, hp := Block26880.hp312509, r := 863, t := 28309, hrt := by decide, hc1 := Block26880.hc1312509, hpExp := Block26880.hpExp312509, ht := by decide },
  { original := ⟨26982, by norm_num⟩, p := 312517, hp := Block26880.hp312517, r := 270819, t := 48483, hrt := by decide, hc1 := Block26880.hc1312517, hpExp := Block26880.hpExp312517, ht := by decide },
  { original := ⟨26983, by norm_num⟩, p := 312527, hp := Block26880.hp312527, r := 29595, t := 275619, hrt := by decide, hc1 := Block26880.hc1312527, hpExp := Block26880.hpExp312527, ht := by decide },
  { original := ⟨26984, by norm_num⟩, p := 312527, hp := Block26880.hp312527, r := 100395, t := 198428, hrt := by decide, hc1 := Block26880.hc1312527, hpExp := Block26880.hpExp312527, ht := by decide },
  { original := ⟨26985, by norm_num⟩, p := 312527, hp := Block26880.hp312527, r := 142744, t := 151007, hrt := by decide, hc1 := Block26880.hc1312527, hpExp := Block26880.hpExp312527, ht := by decide },
  { original := ⟨26986, by norm_num⟩, p := 312553, hp := Block26880.hp312553, r := 295255, t := 157726, hrt := by decide, hc1 := Block26880.hc1312553, hpExp := Block26880.hpExp312553, ht := by decide },
  { original := ⟨26987, by norm_num⟩, p := 312563, hp := Block26880.hp312563, r := 75152, t := 297479, hrt := by decide, hc1 := Block26880.hc1312563, hpExp := Block26880.hpExp312563, ht := by decide },
  { original := ⟨26988, by norm_num⟩, p := 312581, hp := Block26880.hp312581, r := 118825, t := 285350, hrt := by decide, hc1 := Block26880.hc1312581, hpExp := Block26880.hpExp312581, ht := by decide },
  { original := ⟨26989, by norm_num⟩, p := 312581, hp := Block26880.hp312581, r := 206195, t := 249968, hrt := by decide, hc1 := Block26880.hc1312581, hpExp := Block26880.hpExp312581, ht := by decide },
  { original := ⟨26990, by norm_num⟩, p := 312581, hp := Block26880.hp312581, r := 238887, t := 89844, hrt := by decide, hc1 := Block26880.hc1312581, hpExp := Block26880.hpExp312581, ht := by decide },
  { original := ⟨26991, by norm_num⟩, p := 312601, hp := Block26880.hp312601, r := 232079, t := 5244, hrt := by decide, hc1 := Block26880.hc1312601, hpExp := Block26880.hpExp312601, ht := by decide },
  { original := ⟨26992, by norm_num⟩, p := 312617, hp := Block26880.hp312617, r := 111164, t := 292511, hrt := by decide, hc1 := Block26880.hc1312617, hpExp := Block26880.hpExp312617, ht := by decide },
  { original := ⟨26993, by norm_num⟩, p := 312643, hp := Block26880.hp312643, r := 18459, t := 28023, hrt := by decide, hc1 := Block26880.hc1312643, hpExp := Block26880.hpExp312643, ht := by decide },
  { original := ⟨26994, by norm_num⟩, p := 312673, hp := Block26880.hp312673, r := 287122, t := 206463, hrt := by decide, hc1 := Block26880.hc1312673, hpExp := Block26880.hpExp312673, ht := by decide },
  { original := ⟨26995, by norm_num⟩, p := 312679, hp := Block26880.hp312679, r := 134101, t := 135857, hrt := by decide, hc1 := Block26880.hc1312679, hpExp := Block26880.hpExp312679, ht := by decide },
  { original := ⟨26996, by norm_num⟩, p := 312679, hp := Block26880.hp312679, r := 240835, t := 275788, hrt := by decide, hc1 := Block26880.hc1312679, hpExp := Block26880.hpExp312679, ht := by decide },
  { original := ⟨26997, by norm_num⟩, p := 312679, hp := Block26880.hp312679, r := 305387, t := 213713, hrt := by decide, hc1 := Block26880.hc1312679, hpExp := Block26880.hpExp312679, ht := by decide },
  { original := ⟨26998, by norm_num⟩, p := 312703, hp := Block26880.hp312703, r := 130669, t := 269881, hrt := by decide, hc1 := Block26880.hc1312703, hpExp := Block26880.hpExp312703, ht := by decide },
  { original := ⟨26999, by norm_num⟩, p := 312703, hp := Block26880.hp312703, r := 136930, t := 12028, hrt := by decide, hc1 := Block26880.hc1312703, hpExp := Block26880.hpExp312703, ht := by decide },
  { original := ⟨27000, by norm_num⟩, p := 312703, hp := Block26880.hp312703, r := 178455, t := 30794, hrt := by decide, hc1 := Block26880.hc1312703, hpExp := Block26880.hpExp312703, ht := by decide },
  { original := ⟨27001, by norm_num⟩, p := 312709, hp := Block26880.hp312709, r := 263750, t := 136793, hrt := by decide, hc1 := Block26880.hc1312709, hpExp := Block26880.hpExp312709, ht := by decide },
  { original := ⟨27002, by norm_num⟩, p := 312727, hp := Block26880.hp312727, r := 18254, t := 66057, hrt := by decide, hc1 := Block26880.hc1312727, hpExp := Block26880.hpExp312727, ht := by decide },
  { original := ⟨27003, by norm_num⟩, p := 312737, hp := Block26880.hp312737, r := 60349, t := 84305, hrt := by decide, hc1 := Block26880.hc1312737, hpExp := Block26880.hpExp312737, ht := by decide },
  { original := ⟨27004, by norm_num⟩, p := 312737, hp := Block26880.hp312737, r := 123721, t := 138631, hrt := by decide, hc1 := Block26880.hc1312737, hpExp := Block26880.hpExp312737, ht := by decide },
  { original := ⟨27005, by norm_num⟩, p := 312737, hp := Block26880.hp312737, r := 229248, t := 89801, hrt := by decide, hc1 := Block26880.hc1312737, hpExp := Block26880.hpExp312737, ht := by decide },
  { original := ⟨27006, by norm_num⟩, p := 312743, hp := Block26880.hp312743, r := 179403, t := 55146, hrt := by decide, hc1 := Block26880.hc1312743, hpExp := Block26880.hpExp312743, ht := by decide },
  { original := ⟨27007, by norm_num⟩, p := 312743, hp := Block26880.hp312743, r := 274138, t := 20168, hrt := by decide, hc1 := Block26880.hc1312743, hpExp := Block26880.hpExp312743, ht := by decide },
  { original := ⟨27008, by norm_num⟩, p := 312743, hp := Block26880.hp312743, r := 292155, t := 237429, hrt := by decide, hc1 := Block26880.hc1312743, hpExp := Block26880.hpExp312743, ht := by decide },
  { original := ⟨27009, by norm_num⟩, p := 312757, hp := Block26880.hp312757, r := 200201, t := 163781, hrt := by decide, hc1 := Block26880.hc1312757, hpExp := Block26880.hpExp312757, ht := by decide },
  { original := ⟨27010, by norm_num⟩, p := 312773, hp := Block26880.hp312773, r := 32812, t := 6985, hrt := by decide, hc1 := Block26880.hc1312773, hpExp := Block26880.hpExp312773, ht := by decide },
  { original := ⟨27011, by norm_num⟩, p := 312773, hp := Block26880.hp312773, r := 111380, t := 127484, hrt := by decide, hc1 := Block26880.hc1312773, hpExp := Block26880.hpExp312773, ht := by decide },
  { original := ⟨27012, by norm_num⟩, p := 312773, hp := Block26880.hp312773, r := 137453, t := 178304, hrt := by decide, hc1 := Block26880.hc1312773, hpExp := Block26880.hpExp312773, ht := by decide },
  { original := ⟨27013, by norm_num⟩, p := 312779, hp := Block26880.hp312779, r := 63457, t := 294253, hrt := by decide, hc1 := Block26880.hc1312779, hpExp := Block26880.hpExp312779, ht := by decide },
  { original := ⟨27014, by norm_num⟩, p := 312779, hp := Block26880.hp312779, r := 164257, t := 183214, hrt := by decide, hc1 := Block26880.hc1312779, hpExp := Block26880.hpExp312779, ht := by decide },
  { original := ⟨27015, by norm_num⟩, p := 312779, hp := Block26880.hp312779, r := 304291, t := 148091, hrt := by decide, hc1 := Block26880.hc1312779, hpExp := Block26880.hpExp312779, ht := by decide },
  { original := ⟨27016, by norm_num⟩, p := 312839, hp := Block26880.hp312839, r := 264975, t := 7574, hrt := by decide, hc1 := Block26880.hc1312839, hpExp := Block26880.hpExp312839, ht := by decide },
  { original := ⟨27017, by norm_num⟩, p := 312839, hp := Block26880.hp312839, r := 286259, t := 39049, hrt := by decide, hc1 := Block26880.hc1312839, hpExp := Block26880.hpExp312839, ht := by decide },
  { original := ⟨27018, by norm_num⟩, p := 312839, hp := Block26880.hp312839, r := 298219, t := 266216, hrt := by decide, hc1 := Block26880.hc1312839, hpExp := Block26880.hpExp312839, ht := by decide },
  { original := ⟨27019, by norm_num⟩, p := 312841, hp := Block26880.hp312841, r := 217105, t := 91704, hrt := by decide, hc1 := Block26880.hc1312841, hpExp := Block26880.hpExp312841, ht := by decide },
  { original := ⟨27020, by norm_num⟩, p := 312857, hp := Block26880.hp312857, r := 124549, t := 152669, hrt := by decide, hc1 := Block26880.hc1312857, hpExp := Block26880.hpExp312857, ht := by decide },
  { original := ⟨27021, by norm_num⟩, p := 312863, hp := Block26880.hp312863, r := 191654, t := 54102, hrt := by decide, hc1 := Block26880.hc1312863, hpExp := Block26880.hpExp312863, ht := by decide },
  { original := ⟨27022, by norm_num⟩, p := 312931, hp := Block26880.hp312931, r := 74158, t := 297243, hrt := by decide, hc1 := Block26880.hc1312931, hpExp := Block26880.hpExp312931, ht := by decide },
  { original := ⟨27023, by norm_num⟩, p := 312931, hp := Block26880.hp312931, r := 95747, t := 277945, hrt := by decide, hc1 := Block26880.hc1312931, hpExp := Block26880.hpExp312931, ht := by decide },
  { original := ⟨27024, by norm_num⟩, p := 312931, hp := Block26880.hp312931, r := 259726, t := 50674, hrt := by decide, hc1 := Block26880.hc1312931, hpExp := Block26880.hpExp312931, ht := by decide },
  { original := ⟨27025, by norm_num⟩, p := 312937, hp := Block26880.hp312937, r := 147322, t := 69034, hrt := by decide, hc1 := Block26880.hc1312937, hpExp := Block26880.hpExp312937, ht := by decide },
  { original := ⟨27026, by norm_num⟩, p := 312941, hp := Block26880.hp312941, r := 130893, t := 188776, hrt := by decide, hc1 := Block26880.hc1312941, hpExp := Block26880.hpExp312941, ht := by decide },
  { original := ⟨27027, by norm_num⟩, p := 312943, hp := Block26880.hp312943, r := 67525, t := 128474, hrt := by decide, hc1 := Block26880.hc1312943, hpExp := Block26880.hpExp312943, ht := by decide },
  { original := ⟨27028, by norm_num⟩, p := 312967, hp := Block26880.hp312967, r := 126820, t := 298448, hrt := by decide, hc1 := Block26880.hc1312967, hpExp := Block26880.hpExp312967, ht := by decide },
  { original := ⟨27029, by norm_num⟩, p := 312979, hp := Block26880.hp312979, r := 210616, t := 112965, hrt := by decide, hc1 := Block26880.hc1312979, hpExp := Block26880.hpExp312979, ht := by decide },
  { original := ⟨27030, by norm_num⟩, p := 312989, hp := Block26880.hp312989, r := 125597, t := 287111, hrt := by decide, hc1 := Block26880.hc1312989, hpExp := Block26880.hpExp312989, ht := by decide },
  { original := ⟨27031, by norm_num⟩, p := 313009, hp := Block26880.hp313009, r := 167118, t := 281050, hrt := by decide, hc1 := Block26880.hc1313009, hpExp := Block26880.hpExp313009, ht := by decide },
  { original := ⟨27032, by norm_num⟩, p := 313081, hp := Block26880.hp313081, r := 44062, t := 45779, hrt := by decide, hc1 := Block26880.hc1313081, hpExp := Block26880.hpExp313081, ht := by decide },
  { original := ⟨27033, by norm_num⟩, p := 313081, hp := Block26880.hp313081, r := 297493, t := 131859, hrt := by decide, hc1 := Block26880.hc1313081, hpExp := Block26880.hpExp313081, ht := by decide },
  { original := ⟨27034, by norm_num⟩, p := 313081, hp := Block26880.hp313081, r := 307812, t := 135443, hrt := by decide, hc1 := Block26880.hc1313081, hpExp := Block26880.hpExp313081, ht := by decide },
  { original := ⟨27035, by norm_num⟩, p := 313109, hp := Block26880.hp313109, r := 303162, t := 32446, hrt := by decide, hc1 := Block26880.hc1313109, hpExp := Block26880.hpExp313109, ht := by decide },
  { original := ⟨27036, by norm_num⟩, p := 313127, hp := Block26880.hp313127, r := 137255, t := 8294, hrt := by decide, hc1 := Block26880.hc1313127, hpExp := Block26880.hpExp313127, ht := by decide },
  { original := ⟨27037, by norm_num⟩, p := 313153, hp := Block26880.hp313153, r := 8390, t := 103450, hrt := by decide, hc1 := Block26880.hc1313153, hpExp := Block26880.hpExp313153, ht := by decide },
  { original := ⟨27038, by norm_num⟩, p := 313153, hp := Block26880.hp313153, r := 48217, t := 246384, hrt := by decide, hc1 := Block26880.hc1313153, hpExp := Block26880.hpExp313153, ht := by decide },
  { original := ⟨27039, by norm_num⟩, p := 313153, hp := Block26880.hp313153, r := 253781, t := 276472, hrt := by decide, hc1 := Block26880.hc1313153, hpExp := Block26880.hpExp313153, ht := by decide },
  { original := ⟨27040, by norm_num⟩, p := 313207, hp := Block26880.hp313207, r := 258706, t := 63529, hrt := by decide, hc1 := Block26880.hc1313207, hpExp := Block26880.hpExp313207, ht := by decide },
  { original := ⟨27041, by norm_num⟩, p := 313211, hp := Block26880.hp313211, r := 191614, t := 102216, hrt := by decide, hc1 := Block26880.hc1313211, hpExp := Block26880.hpExp313211, ht := by decide },
  { original := ⟨27042, by norm_num⟩, p := 313241, hp := Block26880.hp313241, r := 188339, t := 7436, hrt := by decide, hc1 := Block26880.hc1313241, hpExp := Block26880.hpExp313241, ht := by decide },
  { original := ⟨27043, by norm_num⟩, p := 313249, hp := Block26880.hp313249, r := 265412, t := 296019, hrt := by decide, hc1 := Block26880.hc1313249, hpExp := Block26880.hpExp313249, ht := by decide },
  { original := ⟨27044, by norm_num⟩, p := 313273, hp := Block26880.hp313273, r := 149063, t := 19547, hrt := by decide, hc1 := Block26880.hc1313273, hpExp := Block26880.hpExp313273, ht := by decide },
  { original := ⟨27045, by norm_num⟩, p := 313273, hp := Block26880.hp313273, r := 213783, t := 271471, hrt := by decide, hc1 := Block26880.hc1313273, hpExp := Block26880.hpExp313273, ht := by decide },
  { original := ⟨27046, by norm_num⟩, p := 313273, hp := Block26880.hp313273, r := 298658, t := 22255, hrt := by decide, hc1 := Block26880.hc1313273, hpExp := Block26880.hpExp313273, ht := by decide },
  { original := ⟨27047, by norm_num⟩, p := 313301, hp := Block26880.hp313301, r := 260069, t := 86926, hrt := by decide, hc1 := Block26880.hc1313301, hpExp := Block26880.hpExp313301, ht := by decide },
  { original := ⟨27048, by norm_num⟩, p := 313307, hp := Block26880.hp313307, r := 237237, t := 252216, hrt := by decide, hc1 := Block26880.hc1313307, hpExp := Block26880.hpExp313307, ht := by decide },
  { original := ⟨27049, by norm_num⟩, p := 313321, hp := Block26880.hp313321, r := 40241, t := 308267, hrt := by decide, hc1 := Block26880.hc1313321, hpExp := Block26880.hpExp313321, ht := by decide },
  { original := ⟨27050, by norm_num⟩, p := 313333, hp := Block26880.hp313333, r := 58967, t := 298612, hrt := by decide, hc1 := Block26880.hc1313333, hpExp := Block26880.hpExp313333, ht := by decide },
  { original := ⟨27051, by norm_num⟩, p := 313373, hp := Block26880.hp313373, r := 120825, t := 243659, hrt := by decide, hc1 := Block26880.hc1313373, hpExp := Block26880.hpExp313373, ht := by decide },
  { original := ⟨27052, by norm_num⟩, p := 313381, hp := Block26880.hp313381, r := 157922, t := 87774, hrt := by decide, hc1 := Block26880.hc1313381, hpExp := Block26880.hpExp313381, ht := by decide },
  { original := ⟨27053, by norm_num⟩, p := 313387, hp := Block26880.hp313387, r := 138401, t := 17540, hrt := by decide, hc1 := Block26880.hc1313387, hpExp := Block26880.hpExp313387, ht := by decide },
  { original := ⟨27054, by norm_num⟩, p := 313409, hp := Block26880.hp313409, r := 241875, t := 122061, hrt := by decide, hc1 := Block26880.hc1313409, hpExp := Block26880.hpExp313409, ht := by decide },
  { original := ⟨27055, by norm_num⟩, p := 313471, hp := Block26880.hp313471, r := 262565, t := 262971, hrt := by decide, hc1 := Block26880.hc1313471, hpExp := Block26880.hpExp313471, ht := by decide },
  { original := ⟨27056, by norm_num⟩, p := 313477, hp := Block26880.hp313477, r := 118297, t := 150734, hrt := by decide, hc1 := Block26880.hc1313477, hpExp := Block26880.hpExp313477, ht := by decide },
  { original := ⟨27057, by norm_num⟩, p := 313477, hp := Block26880.hp313477, r := 209777, t := 214803, hrt := by decide, hc1 := Block26880.hc1313477, hpExp := Block26880.hpExp313477, ht := by decide },
  { original := ⟨27058, by norm_num⟩, p := 313477, hp := Block26880.hp313477, r := 210477, t := 261417, hrt := by decide, hc1 := Block26880.hc1313477, hpExp := Block26880.hpExp313477, ht := by decide },
  { original := ⟨27059, by norm_num⟩, p := 313507, hp := Block26880.hp313507, r := 47028, t := 263179, hrt := by decide, hc1 := Block26880.hc1313507, hpExp := Block26880.hpExp313507, ht := by decide },
  { original := ⟨27060, by norm_num⟩, p := 313507, hp := Block26880.hp313507, r := 184609, t := 226961, hrt := by decide, hc1 := Block26880.hc1313507, hpExp := Block26880.hpExp313507, ht := by decide },
  { original := ⟨27061, by norm_num⟩, p := 313507, hp := Block26880.hp313507, r := 223728, t := 136874, hrt := by decide, hc1 := Block26880.hc1313507, hpExp := Block26880.hpExp313507, ht := by decide },
  { original := ⟨27062, by norm_num⟩, p := 313517, hp := Block26880.hp313517, r := 11208, t := 289049, hrt := by decide, hc1 := Block26880.hc1313517, hpExp := Block26880.hpExp313517, ht := by decide },
  { original := ⟨27063, by norm_num⟩, p := 313517, hp := Block26880.hp313517, r := 197932, t := 250838, hrt := by decide, hc1 := Block26880.hc1313517, hpExp := Block26880.hpExp313517, ht := by decide },
  { original := ⟨27064, by norm_num⟩, p := 313517, hp := Block26880.hp313517, r := 232580, t := 87147, hrt := by decide, hc1 := Block26880.hc1313517, hpExp := Block26880.hpExp313517, ht := by decide },
  { original := ⟨27065, by norm_num⟩, p := 313543, hp := Block26880.hp313543, r := 112186, t := 172062, hrt := by decide, hc1 := Block26880.hc1313543, hpExp := Block26880.hpExp313543, ht := by decide },
  { original := ⟨27066, by norm_num⟩, p := 313549, hp := Block26880.hp313549, r := 11057, t := 32575, hrt := by decide, hc1 := Block26880.hc1313549, hpExp := Block26880.hpExp313549, ht := by decide },
  { original := ⟨27067, by norm_num⟩, p := 313553, hp := Block26880.hp313553, r := 276354, t := 189202, hrt := by decide, hc1 := Block26880.hc1313553, hpExp := Block26880.hpExp313553, ht := by decide },
  { original := ⟨27068, by norm_num⟩, p := 313561, hp := Block26880.hp313561, r := 16762, t := 223013, hrt := by decide, hc1 := Block26880.hc1313561, hpExp := Block26880.hpExp313561, ht := by decide },
  { original := ⟨27069, by norm_num⟩, p := 313561, hp := Block26880.hp313561, r := 137115, t := 212529, hrt := by decide, hc1 := Block26880.hc1313561, hpExp := Block26880.hpExp313561, ht := by decide },
  { original := ⟨27070, by norm_num⟩, p := 313561, hp := Block26880.hp313561, r := 226834, t := 191580, hrt := by decide, hc1 := Block26880.hc1313561, hpExp := Block26880.hpExp313561, ht := by decide },
  { original := ⟨27071, by norm_num⟩, p := 313567, hp := Block26880.hp313567, r := 68771, t := 83154, hrt := by decide, hc1 := Block26880.hc1313567, hpExp := Block26880.hpExp313567, ht := by decide },
  { original := ⟨27072, by norm_num⟩, p := 313571, hp := Block26880.hp313571, r := 126597, t := 312678, hrt := by decide, hc1 := Block26880.hc1313571, hpExp := Block26880.hpExp313571, ht := by decide },
  { original := ⟨27073, by norm_num⟩, p := 313571, hp := Block26880.hp313571, r := 245070, t := 198880, hrt := by decide, hc1 := Block26880.hc1313571, hpExp := Block26880.hpExp313571, ht := by decide },
  { original := ⟨27074, by norm_num⟩, p := 313571, hp := Block26880.hp313571, r := 274264, t := 115584, hrt := by decide, hc1 := Block26880.hc1313571, hpExp := Block26880.hpExp313571, ht := by decide },
  { original := ⟨27075, by norm_num⟩, p := 313583, hp := Block26880.hp313583, r := 78540, t := 198415, hrt := by decide, hc1 := Block26880.hc1313583, hpExp := Block26880.hpExp313583, ht := by decide },
  { original := ⟨27076, by norm_num⟩, p := 313583, hp := Block26880.hp313583, r := 136188, t := 290313, hrt := by decide, hc1 := Block26880.hc1313583, hpExp := Block26880.hpExp313583, ht := by decide },
  { original := ⟨27077, by norm_num⟩, p := 313583, hp := Block26880.hp313583, r := 282452, t := 138438, hrt := by decide, hc1 := Block26880.hc1313583, hpExp := Block26880.hpExp313583, ht := by decide },
  { original := ⟨27078, by norm_num⟩, p := 313613, hp := Block26880.hp313613, r := 232687, t := 140614, hrt := by decide, hc1 := Block26880.hc1313613, hpExp := Block26880.hpExp313613, ht := by decide },
  { original := ⟨27079, by norm_num⟩, p := 313637, hp := Block26880.hp313637, r := 29074, t := 3061, hrt := by decide, hc1 := Block26880.hc1313637, hpExp := Block26880.hpExp313637, ht := by decide },
  { original := ⟨27080, by norm_num⟩, p := 313639, hp := Block26880.hp313639, r := 182907, t := 97563, hrt := by decide, hc1 := Block26880.hc1313639, hpExp := Block26880.hpExp313639, ht := by decide },
  { original := ⟨27081, by norm_num⟩, p := 313669, hp := Block26880.hp313669, r := 2505, t := 150110, hrt := by decide, hc1 := Block26880.hc1313669, hpExp := Block26880.hpExp313669, ht := by decide },
  { original := ⟨27082, by norm_num⟩, p := 313679, hp := Block26880.hp313679, r := 221531, t := 104650, hrt := by decide, hc1 := Block26880.hc1313679, hpExp := Block26880.hpExp313679, ht := by decide },
  { original := ⟨27083, by norm_num⟩, p := 313699, hp := Block26880.hp313699, r := 65241, t := 58406, hrt := by decide, hc1 := Block26880.hc1313699, hpExp := Block26880.hpExp313699, ht := by decide },
  { original := ⟨27084, by norm_num⟩, p := 313699, hp := Block26880.hp313699, r := 68392, t := 248205, hrt := by decide, hc1 := Block26880.hc1313699, hpExp := Block26880.hpExp313699, ht := by decide },
  { original := ⟨27085, by norm_num⟩, p := 313699, hp := Block26880.hp313699, r := 187362, t := 7088, hrt := by decide, hc1 := Block26880.hc1313699, hpExp := Block26880.hpExp313699, ht := by decide },
  { original := ⟨27086, by norm_num⟩, p := 313717, hp := Block26880.hp313717, r := 61290, t := 46570, hrt := by decide, hc1 := Block26880.hc1313717, hpExp := Block26880.hpExp313717, ht := by decide },
  { original := ⟨27087, by norm_num⟩, p := 313717, hp := Block26880.hp313717, r := 146121, t := 47861, hrt := by decide, hc1 := Block26880.hc1313717, hpExp := Block26880.hpExp313717, ht := by decide },
  { original := ⟨27088, by norm_num⟩, p := 313717, hp := Block26880.hp313717, r := 214495, t := 219286, hrt := by decide, hc1 := Block26880.hc1313717, hpExp := Block26880.hpExp313717, ht := by decide },
  { original := ⟨27089, by norm_num⟩, p := 313721, hp := Block26880.hp313721, r := 99002, t := 23248, hrt := by decide, hc1 := Block26880.hc1313721, hpExp := Block26880.hpExp313721, ht := by decide },
  { original := ⟨27090, by norm_num⟩, p := 313727, hp := Block26880.hp313727, r := 279123, t := 176007, hrt := by decide, hc1 := Block26880.hc1313727, hpExp := Block26880.hpExp313727, ht := by decide },
  { original := ⟨27091, by norm_num⟩, p := 313739, hp := Block26880.hp313739, r := 11747, t := 78527, hrt := by decide, hc1 := Block26880.hc1313739, hpExp := Block26880.hpExp313739, ht := by decide },
  { original := ⟨27092, by norm_num⟩, p := 313739, hp := Block26880.hp313739, r := 80332, t := 242428, hrt := by decide, hc1 := Block26880.hc1313739, hpExp := Block26880.hpExp313739, ht := by decide },
  { original := ⟨27093, by norm_num⟩, p := 313739, hp := Block26880.hp313739, r := 106479, t := 306523, hrt := by decide, hc1 := Block26880.hc1313739, hpExp := Block26880.hpExp313739, ht := by decide },
  { original := ⟨27094, by norm_num⟩, p := 313741, hp := Block26880.hp313741, r := 304971, t := 9858, hrt := by decide, hc1 := Block26880.hc1313741, hpExp := Block26880.hpExp313741, ht := by decide },
  { original := ⟨27095, by norm_num⟩, p := 313763, hp := Block26880.hp313763, r := 58702, t := 112843, hrt := by decide, hc1 := Block26880.hc1313763, hpExp := Block26880.hpExp313763, ht := by decide },
  { original := ⟨27096, by norm_num⟩, p := 313763, hp := Block26880.hp313763, r := 73477, t := 26278, hrt := by decide, hc1 := Block26880.hc1313763, hpExp := Block26880.hpExp313763, ht := by decide },
  { original := ⟨27097, by norm_num⟩, p := 313763, hp := Block26880.hp313763, r := 242088, t := 174642, hrt := by decide, hc1 := Block26880.hc1313763, hpExp := Block26880.hpExp313763, ht := by decide },
  { original := ⟨27098, by norm_num⟩, p := 313777, hp := Block26880.hp313777, r := 10199, t := 141632, hrt := by decide, hc1 := Block26880.hc1313777, hpExp := Block26880.hpExp313777, ht := by decide },
  { original := ⟨27099, by norm_num⟩, p := 313783, hp := Block26880.hp313783, r := 64423, t := 144880, hrt := by decide, hc1 := Block26880.hc1313783, hpExp := Block26880.hpExp313783, ht := by decide },
  { original := ⟨27100, by norm_num⟩, p := 313829, hp := Block26880.hp313829, r := 22363, t := 26527, hrt := by decide, hc1 := Block26880.hc1313829, hpExp := Block26880.hpExp313829, ht := by decide },
  { original := ⟨27101, by norm_num⟩, p := 313829, hp := Block26880.hp313829, r := 207334, t := 293336, hrt := by decide, hc1 := Block26880.hc1313829, hpExp := Block26880.hpExp313829, ht := by decide },
  { original := ⟨27102, by norm_num⟩, p := 313829, hp := Block26880.hp313829, r := 227216, t := 307795, hrt := by decide, hc1 := Block26880.hc1313829, hpExp := Block26880.hpExp313829, ht := by decide },
  { original := ⟨27103, by norm_num⟩, p := 313853, hp := Block26880.hp313853, r := 48571, t := 205929, hrt := by decide, hc1 := Block26880.hc1313853, hpExp := Block26880.hpExp313853, ht := by decide },
  { original := ⟨27104, by norm_num⟩, p := 313853, hp := Block26880.hp313853, r := 157867, t := 162644, hrt := by decide, hc1 := Block26880.hc1313853, hpExp := Block26880.hpExp313853, ht := by decide },
  { original := ⟨27105, by norm_num⟩, p := 313853, hp := Block26880.hp313853, r := 166508, t := 259133, hrt := by decide, hc1 := Block26880.hc1313853, hpExp := Block26880.hpExp313853, ht := by decide },
  { original := ⟨27106, by norm_num⟩, p := 313879, hp := Block26880.hp313879, r := 230253, t := 258957, hrt := by decide, hc1 := Block26880.hc1313879, hpExp := Block26880.hpExp313879, ht := by decide },
  { original := ⟨27107, by norm_num⟩, p := 313883, hp := Block26880.hp313883, r := 59891, t := 139128, hrt := by decide, hc1 := Block26880.hc1313883, hpExp := Block26880.hpExp313883, ht := by decide },
  { original := ⟨27108, by norm_num⟩, p := 313909, hp := Block26880.hp313909, r := 62165, t := 159484, hrt := by decide, hc1 := Block26880.hc1313909, hpExp := Block26880.hpExp313909, ht := by decide },
  { original := ⟨27109, by norm_num⟩, p := 313909, hp := Block26880.hp313909, r := 218721, t := 11873, hrt := by decide, hc1 := Block26880.hc1313909, hpExp := Block26880.hpExp313909, ht := by decide },
  { original := ⟨27110, by norm_num⟩, p := 313909, hp := Block26880.hp313909, r := 256907, t := 142552, hrt := by decide, hc1 := Block26880.hc1313909, hpExp := Block26880.hpExp313909, ht := by decide },
  { original := ⟨27111, by norm_num⟩, p := 313931, hp := Block26880.hp313931, r := 34579, t := 292149, hrt := by decide, hc1 := Block26880.hc1313931, hpExp := Block26880.hpExp313931, ht := by decide },
  { original := ⟨27112, by norm_num⟩, p := 313931, hp := Block26880.hp313931, r := 43741, t := 71631, hrt := by decide, hc1 := Block26880.hc1313931, hpExp := Block26880.hpExp313931, ht := by decide },
  { original := ⟨27113, by norm_num⟩, p := 313931, hp := Block26880.hp313931, r := 302065, t := 264082, hrt := by decide, hc1 := Block26880.hc1313931, hpExp := Block26880.hpExp313931, ht := by decide },
  { original := ⟨27114, by norm_num⟩, p := 313949, hp := Block26880.hp313949, r := 7047, t := 234980, hrt := by decide, hc1 := Block26880.hc1313949, hpExp := Block26880.hpExp313949, ht := by decide },
  { original := ⟨27115, by norm_num⟩, p := 313961, hp := Block26880.hp313961, r := 288267, t := 216598, hrt := by decide, hc1 := Block26880.hc1313961, hpExp := Block26880.hpExp313961, ht := by decide },
  { original := ⟨27116, by norm_num⟩, p := 313979, hp := Block26880.hp313979, r := 2515, t := 159890, hrt := by decide, hc1 := Block26880.hc1313979, hpExp := Block26880.hpExp313979, ht := by decide },
  { original := ⟨27117, by norm_num⟩, p := 313981, hp := Block26880.hp313981, r := 68005, t := 189241, hrt := by decide, hc1 := Block26880.hc1313981, hpExp := Block26880.hpExp313981, ht := by decide },
  { original := ⟨27118, by norm_num⟩, p := 313991, hp := Block26880.hp313991, r := 241532, t := 58041, hrt := by decide, hc1 := Block26880.hc1313991, hpExp := Block26880.hpExp313991, ht := by decide },
  { original := ⟨27119, by norm_num⟩, p := 313993, hp := Block26880.hp313993, r := 34243, t := 62600, hrt := by decide, hc1 := Block26880.hc1313993, hpExp := Block26880.hpExp313993, ht := by decide },
  { original := ⟨27120, by norm_num⟩, p := 314003, hp := Block26880.hp314003, r := 134558, t := 85193, hrt := by decide, hc1 := Block26880.hc1314003, hpExp := Block26880.hpExp314003, ht := by decide },
  { original := ⟨27121, by norm_num⟩, p := 314021, hp := Block26880.hp314021, r := 186358, t := 52696, hrt := by decide, hc1 := Block26880.hc1314021, hpExp := Block26880.hpExp314021, ht := by decide },
  { original := ⟨27122, by norm_num⟩, p := 314059, hp := Block26880.hp314059, r := 264658, t := 8792, hrt := by decide, hc1 := Block26880.hc1314059, hpExp := Block26880.hpExp314059, ht := by decide },
  { original := ⟨27123, by norm_num⟩, p := 314113, hp := Block26880.hp314113, r := 281338, t := 47490, hrt := by decide, hc1 := Block26880.hc1314113, hpExp := Block26880.hpExp314113, ht := by decide },
  { original := ⟨27124, by norm_num⟩, p := 314129, hp := Block26880.hp314129, r := 272200, t := 181879, hrt := by decide, hc1 := Block26880.hc1314129, hpExp := Block26880.hpExp314129, ht := by decide },
  { original := ⟨27125, by norm_num⟩, p := 314159, hp := Block26880.hp314159, r := 178160, t := 223179, hrt := by decide, hc1 := Block26880.hc1314159, hpExp := Block26880.hpExp314159, ht := by decide },
  { original := ⟨27126, by norm_num⟩, p := 314161, hp := Block26880.hp314161, r := 16138, t := 172794, hrt := by decide, hc1 := Block26880.hc1314161, hpExp := Block26880.hpExp314161, ht := by decide },
  { original := ⟨27127, by norm_num⟩, p := 314161, hp := Block26880.hp314161, r := 193514, t := 205305, hrt := by decide, hc1 := Block26880.hc1314161, hpExp := Block26880.hpExp314161, ht := by decide },
  { original := ⟨27128, by norm_num⟩, p := 314161, hp := Block26880.hp314161, r := 230242, t := 250223, hrt := by decide, hc1 := Block26880.hc1314161, hpExp := Block26880.hpExp314161, ht := by decide },
  { original := ⟨27129, by norm_num⟩, p := 314173, hp := Block26880.hp314173, r := 71002, t := 305719, hrt := by decide, hc1 := Block26880.hc1314173, hpExp := Block26880.hpExp314173, ht := by decide },
  { original := ⟨27130, by norm_num⟩, p := 314213, hp := Block26880.hp314213, r := 123321, t := 303887, hrt := by decide, hc1 := Block26880.hc1314213, hpExp := Block26880.hpExp314213, ht := by decide },
  { original := ⟨27131, by norm_num⟩, p := 314227, hp := Block26880.hp314227, r := 308051, t := 279317, hrt := by decide, hc1 := Block26880.hc1314227, hpExp := Block26880.hpExp314227, ht := by decide },
  { original := ⟨27132, by norm_num⟩, p := 314233, hp := Block26880.hp314233, r := 122621, t := 102000, hrt := by decide, hc1 := Block26880.hc1314233, hpExp := Block26880.hpExp314233, ht := by decide },
  { original := ⟨27133, by norm_num⟩, p := 314239, hp := Block26880.hp314239, r := 115426, t := 61350, hrt := by decide, hc1 := Block26880.hc1314239, hpExp := Block26880.hpExp314239, ht := by decide },
  { original := ⟨27134, by norm_num⟩, p := 314243, hp := Block26880.hp314243, r := 105344, t := 104922, hrt := by decide, hc1 := Block26880.hc1314243, hpExp := Block26880.hpExp314243, ht := by decide },
  { original := ⟨27135, by norm_num⟩, p := 314257, hp := Block26880.hp314257, r := 174501, t := 161516, hrt := by decide, hc1 := Block26880.hc1314257, hpExp := Block26880.hpExp314257, ht := by decide },
  { original := ⟨27136, by norm_num⟩, p := 314257, hp := Block26880.hp314257, r := 231912, t := 92839, hrt := by decide, hc1 := Block26880.hc1314257, hpExp := Block26880.hpExp314257, ht := by decide },
  { original := ⟨27137, by norm_num⟩, p := 314257, hp := Block26880.hp314257, r := 299137, t := 59902, hrt := by decide, hc1 := Block26880.hc1314257, hpExp := Block26880.hpExp314257, ht := by decide },
  { original := ⟨27138, by norm_num⟩, p := 314263, hp := Block26880.hp314263, r := 213767, t := 27306, hrt := by decide, hc1 := Block26880.hc1314263, hpExp := Block26880.hpExp314263, ht := by decide },
  { original := ⟨27139, by norm_num⟩, p := 314267, hp := Block26880.hp314267, r := 101681, t := 28691, hrt := by decide, hc1 := Block26880.hc1314267, hpExp := Block26880.hpExp314267, ht := by decide },
  { original := ⟨27140, by norm_num⟩, p := 314267, hp := Block26880.hp314267, r := 102362, t := 199167, hrt := by decide, hc1 := Block26880.hc1314267, hpExp := Block26880.hpExp314267, ht := by decide },
  { original := ⟨27141, by norm_num⟩, p := 314267, hp := Block26880.hp314267, r := 190092, t := 86409, hrt := by decide, hc1 := Block26880.hc1314267, hpExp := Block26880.hpExp314267, ht := by decide },
  { original := ⟨27142, by norm_num⟩, p := 314299, hp := Block26880.hp314299, r := 167940, t := 50072, hrt := by decide, hc1 := Block26880.hc1314299, hpExp := Block26880.hpExp314299, ht := by decide },
  { original := ⟨27143, by norm_num⟩, p := 314329, hp := Block26880.hp314329, r := 197526, t := 304213, hrt := by decide, hc1 := Block26880.hc1314329, hpExp := Block26880.hpExp314329, ht := by decide },
  { original := ⟨27144, by norm_num⟩, p := 314339, hp := Block26880.hp314339, r := 42366, t := 32803, hrt := by decide, hc1 := Block26880.hc1314339, hpExp := Block26880.hpExp314339, ht := by decide },
  { original := ⟨27145, by norm_num⟩, p := 314339, hp := Block26880.hp314339, r := 181343, t := 221633, hrt := by decide, hc1 := Block26880.hc1314339, hpExp := Block26880.hpExp314339, ht := by decide },
  { original := ⟨27146, by norm_num⟩, p := 314339, hp := Block26880.hp314339, r := 228495, t := 59903, hrt := by decide, hc1 := Block26880.hc1314339, hpExp := Block26880.hpExp314339, ht := by decide },
  { original := ⟨27147, by norm_num⟩, p := 314351, hp := Block26880.hp314351, r := 114803, t := 253227, hrt := by decide, hc1 := Block26880.hc1314351, hpExp := Block26880.hpExp314351, ht := by decide },
  { original := ⟨27148, by norm_num⟩, p := 314351, hp := Block26880.hp314351, r := 229795, t := 217378, hrt := by decide, hc1 := Block26880.hc1314351, hpExp := Block26880.hpExp314351, ht := by decide },
  { original := ⟨27149, by norm_num⟩, p := 314351, hp := Block26880.hp314351, r := 234762, t := 158097, hrt := by decide, hc1 := Block26880.hc1314351, hpExp := Block26880.hpExp314351, ht := by decide },
  { original := ⟨27150, by norm_num⟩, p := 314357, hp := Block26880.hp314357, r := 283804, t := 234856, hrt := by decide, hc1 := Block26880.hc1314357, hpExp := Block26880.hpExp314357, ht := by decide },
  { original := ⟨27151, by norm_num⟩, p := 314399, hp := Block26880.hp314399, r := 84206, t := 108165, hrt := by decide, hc1 := Block26880.hc1314399, hpExp := Block26880.hpExp314399, ht := by decide },
  { original := ⟨27152, by norm_num⟩, p := 314399, hp := Block26880.hp314399, r := 155777, t := 115854, hrt := by decide, hc1 := Block26880.hc1314399, hpExp := Block26880.hpExp314399, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime26880 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert26880 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert26880_original : CertSeq 26880 cert26880 := by intro i; fin_cases i <;> rfl

theorem cert26880_rawRoot (i : Fin 256) : rawEval (cert26880 i).p (cert26880 i).r = 0 := by
  exact cert_rawRoot (cert26880 i)

@[simp] theorem prime26880_absNorm (i : Fin 256) :
    (prime26880 i).asIdeal.absNorm = (cert26880 i).p := by
  simp [prime26880]

@[simp] theorem prime26880_inertiaDeg (i : Fin 256) :
    (prime26880 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime26880]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert26880_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert26880_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26880_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26880_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
