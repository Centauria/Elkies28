import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block71168
theorem hp900587 : Nat.Prime 900587 := by norm_num
theorem hc1900587 : (K28Cubic.c1 : ZMod 900587) ≠ 0 := by decide
theorem hpExp900587 : ¬ 900587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900589 : Nat.Prime 900589 := by norm_num
theorem hc1900589 : (K28Cubic.c1 : ZMod 900589) ≠ 0 := by decide
theorem hpExp900589 : ¬ 900589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900593 : Nat.Prime 900593 := by norm_num
theorem hc1900593 : (K28Cubic.c1 : ZMod 900593) ≠ 0 := by decide
theorem hpExp900593 : ¬ 900593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900607 : Nat.Prime 900607 := by norm_num
theorem hc1900607 : (K28Cubic.c1 : ZMod 900607) ≠ 0 := by decide
theorem hpExp900607 : ¬ 900607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900659 : Nat.Prime 900659 := by norm_num
theorem hc1900659 : (K28Cubic.c1 : ZMod 900659) ≠ 0 := by decide
theorem hpExp900659 : ¬ 900659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900671 : Nat.Prime 900671 := by norm_num
theorem hc1900671 : (K28Cubic.c1 : ZMod 900671) ≠ 0 := by decide
theorem hpExp900671 : ¬ 900671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900689 : Nat.Prime 900689 := by norm_num
theorem hc1900689 : (K28Cubic.c1 : ZMod 900689) ≠ 0 := by decide
theorem hpExp900689 : ¬ 900689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900701 : Nat.Prime 900701 := by norm_num
theorem hc1900701 : (K28Cubic.c1 : ZMod 900701) ≠ 0 := by decide
theorem hpExp900701 : ¬ 900701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900719 : Nat.Prime 900719 := by norm_num
theorem hc1900719 : (K28Cubic.c1 : ZMod 900719) ≠ 0 := by decide
theorem hpExp900719 : ¬ 900719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900737 : Nat.Prime 900737 := by norm_num
theorem hc1900737 : (K28Cubic.c1 : ZMod 900737) ≠ 0 := by decide
theorem hpExp900737 : ¬ 900737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900743 : Nat.Prime 900743 := by norm_num
theorem hc1900743 : (K28Cubic.c1 : ZMod 900743) ≠ 0 := by decide
theorem hpExp900743 : ¬ 900743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900761 : Nat.Prime 900761 := by norm_num
theorem hc1900761 : (K28Cubic.c1 : ZMod 900761) ≠ 0 := by decide
theorem hpExp900761 : ¬ 900761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900763 : Nat.Prime 900763 := by norm_num
theorem hc1900763 : (K28Cubic.c1 : ZMod 900763) ≠ 0 := by decide
theorem hpExp900763 : ¬ 900763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900773 : Nat.Prime 900773 := by norm_num
theorem hc1900773 : (K28Cubic.c1 : ZMod 900773) ≠ 0 := by decide
theorem hpExp900773 : ¬ 900773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900797 : Nat.Prime 900797 := by norm_num
theorem hc1900797 : (K28Cubic.c1 : ZMod 900797) ≠ 0 := by decide
theorem hpExp900797 : ¬ 900797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900803 : Nat.Prime 900803 := by norm_num
theorem hc1900803 : (K28Cubic.c1 : ZMod 900803) ≠ 0 := by decide
theorem hpExp900803 : ¬ 900803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900817 : Nat.Prime 900817 := by norm_num
theorem hc1900817 : (K28Cubic.c1 : ZMod 900817) ≠ 0 := by decide
theorem hpExp900817 : ¬ 900817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900863 : Nat.Prime 900863 := by norm_num
theorem hc1900863 : (K28Cubic.c1 : ZMod 900863) ≠ 0 := by decide
theorem hpExp900863 : ¬ 900863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900917 : Nat.Prime 900917 := by norm_num
theorem hc1900917 : (K28Cubic.c1 : ZMod 900917) ≠ 0 := by decide
theorem hpExp900917 : ¬ 900917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900931 : Nat.Prime 900931 := by norm_num
theorem hc1900931 : (K28Cubic.c1 : ZMod 900931) ≠ 0 := by decide
theorem hpExp900931 : ¬ 900931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900937 : Nat.Prime 900937 := by norm_num
theorem hc1900937 : (K28Cubic.c1 : ZMod 900937) ≠ 0 := by decide
theorem hpExp900937 : ¬ 900937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900959 : Nat.Prime 900959 := by norm_num
theorem hc1900959 : (K28Cubic.c1 : ZMod 900959) ≠ 0 := by decide
theorem hpExp900959 : ¬ 900959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900971 : Nat.Prime 900971 := by norm_num
theorem hc1900971 : (K28Cubic.c1 : ZMod 900971) ≠ 0 := by decide
theorem hpExp900971 : ¬ 900971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900973 : Nat.Prime 900973 := by norm_num
theorem hc1900973 : (K28Cubic.c1 : ZMod 900973) ≠ 0 := by decide
theorem hpExp900973 : ¬ 900973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900997 : Nat.Prime 900997 := by norm_num
theorem hc1900997 : (K28Cubic.c1 : ZMod 900997) ≠ 0 := by decide
theorem hpExp900997 : ¬ 900997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901007 : Nat.Prime 901007 := by norm_num
theorem hc1901007 : (K28Cubic.c1 : ZMod 901007) ≠ 0 := by decide
theorem hpExp901007 : ¬ 901007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901093 : Nat.Prime 901093 := by norm_num
theorem hc1901093 : (K28Cubic.c1 : ZMod 901093) ≠ 0 := by decide
theorem hpExp901093 : ¬ 901093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901097 : Nat.Prime 901097 := by norm_num
theorem hc1901097 : (K28Cubic.c1 : ZMod 901097) ≠ 0 := by decide
theorem hpExp901097 : ¬ 901097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901111 : Nat.Prime 901111 := by norm_num
theorem hc1901111 : (K28Cubic.c1 : ZMod 901111) ≠ 0 := by decide
theorem hpExp901111 : ¬ 901111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901141 : Nat.Prime 901141 := by norm_num
theorem hc1901141 : (K28Cubic.c1 : ZMod 901141) ≠ 0 := by decide
theorem hpExp901141 : ¬ 901141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901169 : Nat.Prime 901169 := by norm_num
theorem hc1901169 : (K28Cubic.c1 : ZMod 901169) ≠ 0 := by decide
theorem hpExp901169 : ¬ 901169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901171 : Nat.Prime 901171 := by norm_num
theorem hc1901171 : (K28Cubic.c1 : ZMod 901171) ≠ 0 := by decide
theorem hpExp901171 : ¬ 901171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901177 : Nat.Prime 901177 := by norm_num
theorem hc1901177 : (K28Cubic.c1 : ZMod 901177) ≠ 0 := by decide
theorem hpExp901177 : ¬ 901177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901193 : Nat.Prime 901193 := by norm_num
theorem hc1901193 : (K28Cubic.c1 : ZMod 901193) ≠ 0 := by decide
theorem hpExp901193 : ¬ 901193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901211 : Nat.Prime 901211 := by norm_num
theorem hc1901211 : (K28Cubic.c1 : ZMod 901211) ≠ 0 := by decide
theorem hpExp901211 : ¬ 901211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901213 : Nat.Prime 901213 := by norm_num
theorem hc1901213 : (K28Cubic.c1 : ZMod 901213) ≠ 0 := by decide
theorem hpExp901213 : ¬ 901213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901249 : Nat.Prime 901249 := by norm_num
theorem hc1901249 : (K28Cubic.c1 : ZMod 901249) ≠ 0 := by decide
theorem hpExp901249 : ¬ 901249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901273 : Nat.Prime 901273 := by norm_num
theorem hc1901273 : (K28Cubic.c1 : ZMod 901273) ≠ 0 := by decide
theorem hpExp901273 : ¬ 901273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901309 : Nat.Prime 901309 := by norm_num
theorem hc1901309 : (K28Cubic.c1 : ZMod 901309) ≠ 0 := by decide
theorem hpExp901309 : ¬ 901309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901333 : Nat.Prime 901333 := by norm_num
theorem hc1901333 : (K28Cubic.c1 : ZMod 901333) ≠ 0 := by decide
theorem hpExp901333 : ¬ 901333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901367 : Nat.Prime 901367 := by norm_num
theorem hc1901367 : (K28Cubic.c1 : ZMod 901367) ≠ 0 := by decide
theorem hpExp901367 : ¬ 901367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901399 : Nat.Prime 901399 := by norm_num
theorem hc1901399 : (K28Cubic.c1 : ZMod 901399) ≠ 0 := by decide
theorem hpExp901399 : ¬ 901399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901427 : Nat.Prime 901427 := by norm_num
theorem hc1901427 : (K28Cubic.c1 : ZMod 901427) ≠ 0 := by decide
theorem hpExp901427 : ¬ 901427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901429 : Nat.Prime 901429 := by norm_num
theorem hc1901429 : (K28Cubic.c1 : ZMod 901429) ≠ 0 := by decide
theorem hpExp901429 : ¬ 901429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901447 : Nat.Prime 901447 := by norm_num
theorem hc1901447 : (K28Cubic.c1 : ZMod 901447) ≠ 0 := by decide
theorem hpExp901447 : ¬ 901447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901451 : Nat.Prime 901451 := by norm_num
theorem hc1901451 : (K28Cubic.c1 : ZMod 901451) ≠ 0 := by decide
theorem hpExp901451 : ¬ 901451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901457 : Nat.Prime 901457 := by norm_num
theorem hc1901457 : (K28Cubic.c1 : ZMod 901457) ≠ 0 := by decide
theorem hpExp901457 : ¬ 901457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901471 : Nat.Prime 901471 := by norm_num
theorem hc1901471 : (K28Cubic.c1 : ZMod 901471) ≠ 0 := by decide
theorem hpExp901471 : ¬ 901471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901489 : Nat.Prime 901489 := by norm_num
theorem hc1901489 : (K28Cubic.c1 : ZMod 901489) ≠ 0 := by decide
theorem hpExp901489 : ¬ 901489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901499 : Nat.Prime 901499 := by norm_num
theorem hc1901499 : (K28Cubic.c1 : ZMod 901499) ≠ 0 := by decide
theorem hpExp901499 : ¬ 901499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901501 : Nat.Prime 901501 := by norm_num
theorem hc1901501 : (K28Cubic.c1 : ZMod 901501) ≠ 0 := by decide
theorem hpExp901501 : ¬ 901501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901513 : Nat.Prime 901513 := by norm_num
theorem hc1901513 : (K28Cubic.c1 : ZMod 901513) ≠ 0 := by decide
theorem hpExp901513 : ¬ 901513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901547 : Nat.Prime 901547 := by norm_num
theorem hc1901547 : (K28Cubic.c1 : ZMod 901547) ≠ 0 := by decide
theorem hpExp901547 : ¬ 901547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901567 : Nat.Prime 901567 := by norm_num
theorem hc1901567 : (K28Cubic.c1 : ZMod 901567) ≠ 0 := by decide
theorem hpExp901567 : ¬ 901567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901613 : Nat.Prime 901613 := by norm_num
theorem hc1901613 : (K28Cubic.c1 : ZMod 901613) ≠ 0 := by decide
theorem hpExp901613 : ¬ 901613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901679 : Nat.Prime 901679 := by norm_num
theorem hc1901679 : (K28Cubic.c1 : ZMod 901679) ≠ 0 := by decide
theorem hpExp901679 : ¬ 901679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901687 : Nat.Prime 901687 := by norm_num
theorem hc1901687 : (K28Cubic.c1 : ZMod 901687) ≠ 0 := by decide
theorem hpExp901687 : ¬ 901687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901709 : Nat.Prime 901709 := by norm_num
theorem hc1901709 : (K28Cubic.c1 : ZMod 901709) ≠ 0 := by decide
theorem hpExp901709 : ¬ 901709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901741 : Nat.Prime 901741 := by norm_num
theorem hc1901741 : (K28Cubic.c1 : ZMod 901741) ≠ 0 := by decide
theorem hpExp901741 : ¬ 901741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901751 : Nat.Prime 901751 := by norm_num
theorem hc1901751 : (K28Cubic.c1 : ZMod 901751) ≠ 0 := by decide
theorem hpExp901751 : ¬ 901751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901787 : Nat.Prime 901787 := by norm_num
theorem hc1901787 : (K28Cubic.c1 : ZMod 901787) ≠ 0 := by decide
theorem hpExp901787 : ¬ 901787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901811 : Nat.Prime 901811 := by norm_num
theorem hc1901811 : (K28Cubic.c1 : ZMod 901811) ≠ 0 := by decide
theorem hpExp901811 : ¬ 901811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901841 : Nat.Prime 901841 := by norm_num
theorem hc1901841 : (K28Cubic.c1 : ZMod 901841) ≠ 0 := by decide
theorem hpExp901841 : ¬ 901841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901861 : Nat.Prime 901861 := by norm_num
theorem hc1901861 : (K28Cubic.c1 : ZMod 901861) ≠ 0 := by decide
theorem hpExp901861 : ¬ 901861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901891 : Nat.Prime 901891 := by norm_num
theorem hc1901891 : (K28Cubic.c1 : ZMod 901891) ≠ 0 := by decide
theorem hpExp901891 : ¬ 901891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901909 : Nat.Prime 901909 := by norm_num
theorem hc1901909 : (K28Cubic.c1 : ZMod 901909) ≠ 0 := by decide
theorem hpExp901909 : ¬ 901909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901919 : Nat.Prime 901919 := by norm_num
theorem hc1901919 : (K28Cubic.c1 : ZMod 901919) ≠ 0 := by decide
theorem hpExp901919 : ¬ 901919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901931 : Nat.Prime 901931 := by norm_num
theorem hc1901931 : (K28Cubic.c1 : ZMod 901931) ≠ 0 := by decide
theorem hpExp901931 : ¬ 901931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901963 : Nat.Prime 901963 := by norm_num
theorem hc1901963 : (K28Cubic.c1 : ZMod 901963) ≠ 0 := by decide
theorem hpExp901963 : ¬ 901963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp901973 : Nat.Prime 901973 := by norm_num
theorem hc1901973 : (K28Cubic.c1 : ZMod 901973) ≠ 0 := by decide
theorem hpExp901973 : ¬ 901973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 901973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902017 : Nat.Prime 902017 := by norm_num
theorem hc1902017 : (K28Cubic.c1 : ZMod 902017) ≠ 0 := by decide
theorem hpExp902017 : ¬ 902017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902029 : Nat.Prime 902029 := by norm_num
theorem hc1902029 : (K28Cubic.c1 : ZMod 902029) ≠ 0 := by decide
theorem hpExp902029 : ¬ 902029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902053 : Nat.Prime 902053 := by norm_num
theorem hc1902053 : (K28Cubic.c1 : ZMod 902053) ≠ 0 := by decide
theorem hpExp902053 : ¬ 902053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902087 : Nat.Prime 902087 := by norm_num
theorem hc1902087 : (K28Cubic.c1 : ZMod 902087) ≠ 0 := by decide
theorem hpExp902087 : ¬ 902087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902089 : Nat.Prime 902089 := by norm_num
theorem hc1902089 : (K28Cubic.c1 : ZMod 902089) ≠ 0 := by decide
theorem hpExp902089 : ¬ 902089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902119 : Nat.Prime 902119 := by norm_num
theorem hc1902119 : (K28Cubic.c1 : ZMod 902119) ≠ 0 := by decide
theorem hpExp902119 : ¬ 902119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902137 : Nat.Prime 902137 := by norm_num
theorem hc1902137 : (K28Cubic.c1 : ZMod 902137) ≠ 0 := by decide
theorem hpExp902137 : ¬ 902137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902179 : Nat.Prime 902179 := by norm_num
theorem hc1902179 : (K28Cubic.c1 : ZMod 902179) ≠ 0 := by decide
theorem hpExp902179 : ¬ 902179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902191 : Nat.Prime 902191 := by norm_num
theorem hc1902191 : (K28Cubic.c1 : ZMod 902191) ≠ 0 := by decide
theorem hpExp902191 : ¬ 902191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902201 : Nat.Prime 902201 := by norm_num
theorem hc1902201 : (K28Cubic.c1 : ZMod 902201) ≠ 0 := by decide
theorem hpExp902201 : ¬ 902201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902227 : Nat.Prime 902227 := by norm_num
theorem hc1902227 : (K28Cubic.c1 : ZMod 902227) ≠ 0 := by decide
theorem hpExp902227 : ¬ 902227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902261 : Nat.Prime 902261 := by norm_num
theorem hc1902261 : (K28Cubic.c1 : ZMod 902261) ≠ 0 := by decide
theorem hpExp902261 : ¬ 902261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902263 : Nat.Prime 902263 := by norm_num
theorem hc1902263 : (K28Cubic.c1 : ZMod 902263) ≠ 0 := by decide
theorem hpExp902263 : ¬ 902263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902299 : Nat.Prime 902299 := by norm_num
theorem hc1902299 : (K28Cubic.c1 : ZMod 902299) ≠ 0 := by decide
theorem hpExp902299 : ¬ 902299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902303 : Nat.Prime 902303 := by norm_num
theorem hc1902303 : (K28Cubic.c1 : ZMod 902303) ≠ 0 := by decide
theorem hpExp902303 : ¬ 902303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902311 : Nat.Prime 902311 := by norm_num
theorem hc1902311 : (K28Cubic.c1 : ZMod 902311) ≠ 0 := by decide
theorem hpExp902311 : ¬ 902311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902333 : Nat.Prime 902333 := by norm_num
theorem hc1902333 : (K28Cubic.c1 : ZMod 902333) ≠ 0 := by decide
theorem hpExp902333 : ¬ 902333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902357 : Nat.Prime 902357 := by norm_num
theorem hc1902357 : (K28Cubic.c1 : ZMod 902357) ≠ 0 := by decide
theorem hpExp902357 : ¬ 902357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902389 : Nat.Prime 902389 := by norm_num
theorem hc1902389 : (K28Cubic.c1 : ZMod 902389) ≠ 0 := by decide
theorem hpExp902389 : ¬ 902389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902413 : Nat.Prime 902413 := by norm_num
theorem hc1902413 : (K28Cubic.c1 : ZMod 902413) ≠ 0 := by decide
theorem hpExp902413 : ¬ 902413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902471 : Nat.Prime 902471 := by norm_num
theorem hc1902471 : (K28Cubic.c1 : ZMod 902471) ≠ 0 := by decide
theorem hpExp902471 : ¬ 902471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902501 : Nat.Prime 902501 := by norm_num
theorem hc1902501 : (K28Cubic.c1 : ZMod 902501) ≠ 0 := by decide
theorem hpExp902501 : ¬ 902501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902507 : Nat.Prime 902507 := by norm_num
theorem hc1902507 : (K28Cubic.c1 : ZMod 902507) ≠ 0 := by decide
theorem hpExp902507 : ¬ 902507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902521 : Nat.Prime 902521 := by norm_num
theorem hc1902521 : (K28Cubic.c1 : ZMod 902521) ≠ 0 := by decide
theorem hpExp902521 : ¬ 902521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902569 : Nat.Prime 902569 := by norm_num
theorem hc1902569 : (K28Cubic.c1 : ZMod 902569) ≠ 0 := by decide
theorem hpExp902569 : ¬ 902569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902579 : Nat.Prime 902579 := by norm_num
theorem hc1902579 : (K28Cubic.c1 : ZMod 902579) ≠ 0 := by decide
theorem hpExp902579 : ¬ 902579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902591 : Nat.Prime 902591 := by norm_num
theorem hc1902591 : (K28Cubic.c1 : ZMod 902591) ≠ 0 := by decide
theorem hpExp902591 : ¬ 902591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902599 : Nat.Prime 902599 := by norm_num
theorem hc1902599 : (K28Cubic.c1 : ZMod 902599) ≠ 0 := by decide
theorem hpExp902599 : ¬ 902599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902639 : Nat.Prime 902639 := by norm_num
theorem hc1902639 : (K28Cubic.c1 : ZMod 902639) ≠ 0 := by decide
theorem hpExp902639 : ¬ 902639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902669 : Nat.Prime 902669 := by norm_num
theorem hc1902669 : (K28Cubic.c1 : ZMod 902669) ≠ 0 := by decide
theorem hpExp902669 : ¬ 902669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902677 : Nat.Prime 902677 := by norm_num
theorem hc1902677 : (K28Cubic.c1 : ZMod 902677) ≠ 0 := by decide
theorem hpExp902677 : ¬ 902677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902719 : Nat.Prime 902719 := by norm_num
theorem hc1902719 : (K28Cubic.c1 : ZMod 902719) ≠ 0 := by decide
theorem hpExp902719 : ¬ 902719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902723 : Nat.Prime 902723 := by norm_num
theorem hc1902723 : (K28Cubic.c1 : ZMod 902723) ≠ 0 := by decide
theorem hpExp902723 : ¬ 902723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902753 : Nat.Prime 902753 := by norm_num
theorem hc1902753 : (K28Cubic.c1 : ZMod 902753) ≠ 0 := by decide
theorem hpExp902753 : ¬ 902753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902767 : Nat.Prime 902767 := by norm_num
theorem hc1902767 : (K28Cubic.c1 : ZMod 902767) ≠ 0 := by decide
theorem hpExp902767 : ¬ 902767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902771 : Nat.Prime 902771 := by norm_num
theorem hc1902771 : (K28Cubic.c1 : ZMod 902771) ≠ 0 := by decide
theorem hpExp902771 : ¬ 902771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902789 : Nat.Prime 902789 := by norm_num
theorem hc1902789 : (K28Cubic.c1 : ZMod 902789) ≠ 0 := by decide
theorem hpExp902789 : ¬ 902789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902821 : Nat.Prime 902821 := by norm_num
theorem hc1902821 : (K28Cubic.c1 : ZMod 902821) ≠ 0 := by decide
theorem hpExp902821 : ¬ 902821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902827 : Nat.Prime 902827 := by norm_num
theorem hc1902827 : (K28Cubic.c1 : ZMod 902827) ≠ 0 := by decide
theorem hpExp902827 : ¬ 902827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902849 : Nat.Prime 902849 := by norm_num
theorem hc1902849 : (K28Cubic.c1 : ZMod 902849) ≠ 0 := by decide
theorem hpExp902849 : ¬ 902849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902873 : Nat.Prime 902873 := by norm_num
theorem hc1902873 : (K28Cubic.c1 : ZMod 902873) ≠ 0 := by decide
theorem hpExp902873 : ¬ 902873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902903 : Nat.Prime 902903 := by norm_num
theorem hc1902903 : (K28Cubic.c1 : ZMod 902903) ≠ 0 := by decide
theorem hpExp902903 : ¬ 902903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902971 : Nat.Prime 902971 := by norm_num
theorem hc1902971 : (K28Cubic.c1 : ZMod 902971) ≠ 0 := by decide
theorem hpExp902971 : ¬ 902971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902977 : Nat.Prime 902977 := by norm_num
theorem hc1902977 : (K28Cubic.c1 : ZMod 902977) ≠ 0 := by decide
theorem hpExp902977 : ¬ 902977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902981 : Nat.Prime 902981 := by norm_num
theorem hc1902981 : (K28Cubic.c1 : ZMod 902981) ≠ 0 := by decide
theorem hpExp902981 : ¬ 902981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp902987 : Nat.Prime 902987 := by norm_num
theorem hc1902987 : (K28Cubic.c1 : ZMod 902987) ≠ 0 := by decide
theorem hpExp902987 : ¬ 902987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 902987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903017 : Nat.Prime 903017 := by norm_num
theorem hc1903017 : (K28Cubic.c1 : ZMod 903017) ≠ 0 := by decide
theorem hpExp903017 : ¬ 903017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903029 : Nat.Prime 903029 := by norm_num
theorem hc1903029 : (K28Cubic.c1 : ZMod 903029) ≠ 0 := by decide
theorem hpExp903029 : ¬ 903029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903037 : Nat.Prime 903037 := by norm_num
theorem hc1903037 : (K28Cubic.c1 : ZMod 903037) ≠ 0 := by decide
theorem hpExp903037 : ¬ 903037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903079 : Nat.Prime 903079 := by norm_num
theorem hc1903079 : (K28Cubic.c1 : ZMod 903079) ≠ 0 := by decide
theorem hpExp903079 : ¬ 903079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903103 : Nat.Prime 903103 := by norm_num
theorem hc1903103 : (K28Cubic.c1 : ZMod 903103) ≠ 0 := by decide
theorem hpExp903103 : ¬ 903103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903163 : Nat.Prime 903163 := by norm_num
theorem hc1903163 : (K28Cubic.c1 : ZMod 903163) ≠ 0 := by decide
theorem hpExp903163 : ¬ 903163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903179 : Nat.Prime 903179 := by norm_num
theorem hc1903179 : (K28Cubic.c1 : ZMod 903179) ≠ 0 := by decide
theorem hpExp903179 : ¬ 903179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903223 : Nat.Prime 903223 := by norm_num
theorem hc1903223 : (K28Cubic.c1 : ZMod 903223) ≠ 0 := by decide
theorem hpExp903223 : ¬ 903223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903251 : Nat.Prime 903251 := by norm_num
theorem hc1903251 : (K28Cubic.c1 : ZMod 903251) ≠ 0 := by decide
theorem hpExp903251 : ¬ 903251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903257 : Nat.Prime 903257 := by norm_num
theorem hc1903257 : (K28Cubic.c1 : ZMod 903257) ≠ 0 := by decide
theorem hpExp903257 : ¬ 903257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903311 : Nat.Prime 903311 := by norm_num
theorem hc1903311 : (K28Cubic.c1 : ZMod 903311) ≠ 0 := by decide
theorem hpExp903311 : ¬ 903311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903337 : Nat.Prime 903337 := by norm_num
theorem hc1903337 : (K28Cubic.c1 : ZMod 903337) ≠ 0 := by decide
theorem hpExp903337 : ¬ 903337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903347 : Nat.Prime 903347 := by norm_num
theorem hc1903347 : (K28Cubic.c1 : ZMod 903347) ≠ 0 := by decide
theorem hpExp903347 : ¬ 903347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903359 : Nat.Prime 903359 := by norm_num
theorem hc1903359 : (K28Cubic.c1 : ZMod 903359) ≠ 0 := by decide
theorem hpExp903359 : ¬ 903359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903367 : Nat.Prime 903367 := by norm_num
theorem hc1903367 : (K28Cubic.c1 : ZMod 903367) ≠ 0 := by decide
theorem hpExp903367 : ¬ 903367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903389 : Nat.Prime 903389 := by norm_num
theorem hc1903389 : (K28Cubic.c1 : ZMod 903389) ≠ 0 := by decide
theorem hpExp903389 : ¬ 903389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903391 : Nat.Prime 903391 := by norm_num
theorem hc1903391 : (K28Cubic.c1 : ZMod 903391) ≠ 0 := by decide
theorem hpExp903391 : ¬ 903391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903403 : Nat.Prime 903403 := by norm_num
theorem hc1903403 : (K28Cubic.c1 : ZMod 903403) ≠ 0 := by decide
theorem hpExp903403 : ¬ 903403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903407 : Nat.Prime 903407 := by norm_num
theorem hc1903407 : (K28Cubic.c1 : ZMod 903407) ≠ 0 := by decide
theorem hpExp903407 : ¬ 903407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903421 : Nat.Prime 903421 := by norm_num
theorem hc1903421 : (K28Cubic.c1 : ZMod 903421) ≠ 0 := by decide
theorem hpExp903421 : ¬ 903421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903449 : Nat.Prime 903449 := by norm_num
theorem hc1903449 : (K28Cubic.c1 : ZMod 903449) ≠ 0 := by decide
theorem hpExp903449 : ¬ 903449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903457 : Nat.Prime 903457 := by norm_num
theorem hc1903457 : (K28Cubic.c1 : ZMod 903457) ≠ 0 := by decide
theorem hpExp903457 : ¬ 903457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903479 : Nat.Prime 903479 := by norm_num
theorem hc1903479 : (K28Cubic.c1 : ZMod 903479) ≠ 0 := by decide
theorem hpExp903479 : ¬ 903479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903493 : Nat.Prime 903493 := by norm_num
theorem hc1903493 : (K28Cubic.c1 : ZMod 903493) ≠ 0 := by decide
theorem hpExp903493 : ¬ 903493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903527 : Nat.Prime 903527 := by norm_num
theorem hc1903527 : (K28Cubic.c1 : ZMod 903527) ≠ 0 := by decide
theorem hpExp903527 : ¬ 903527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903547 : Nat.Prime 903547 := by norm_num
theorem hc1903547 : (K28Cubic.c1 : ZMod 903547) ≠ 0 := by decide
theorem hpExp903547 : ¬ 903547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903563 : Nat.Prime 903563 := by norm_num
theorem hc1903563 : (K28Cubic.c1 : ZMod 903563) ≠ 0 := by decide
theorem hpExp903563 : ¬ 903563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903569 : Nat.Prime 903569 := by norm_num
theorem hc1903569 : (K28Cubic.c1 : ZMod 903569) ≠ 0 := by decide
theorem hpExp903569 : ¬ 903569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903607 : Nat.Prime 903607 := by norm_num
theorem hc1903607 : (K28Cubic.c1 : ZMod 903607) ≠ 0 := by decide
theorem hpExp903607 : ¬ 903607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903613 : Nat.Prime 903613 := by norm_num
theorem hc1903613 : (K28Cubic.c1 : ZMod 903613) ≠ 0 := by decide
theorem hpExp903613 : ¬ 903613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903649 : Nat.Prime 903649 := by norm_num
theorem hc1903649 : (K28Cubic.c1 : ZMod 903649) ≠ 0 := by decide
theorem hpExp903649 : ¬ 903649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903673 : Nat.Prime 903673 := by norm_num
theorem hc1903673 : (K28Cubic.c1 : ZMod 903673) ≠ 0 := by decide
theorem hpExp903673 : ¬ 903673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903677 : Nat.Prime 903677 := by norm_num
theorem hc1903677 : (K28Cubic.c1 : ZMod 903677) ≠ 0 := by decide
theorem hpExp903677 : ¬ 903677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903691 : Nat.Prime 903691 := by norm_num
theorem hc1903691 : (K28Cubic.c1 : ZMod 903691) ≠ 0 := by decide
theorem hpExp903691 : ¬ 903691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903701 : Nat.Prime 903701 := by norm_num
theorem hc1903701 : (K28Cubic.c1 : ZMod 903701) ≠ 0 := by decide
theorem hpExp903701 : ¬ 903701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903709 : Nat.Prime 903709 := by norm_num
theorem hc1903709 : (K28Cubic.c1 : ZMod 903709) ≠ 0 := by decide
theorem hpExp903709 : ¬ 903709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903751 : Nat.Prime 903751 := by norm_num
theorem hc1903751 : (K28Cubic.c1 : ZMod 903751) ≠ 0 := by decide
theorem hpExp903751 : ¬ 903751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903761 : Nat.Prime 903761 := by norm_num
theorem hc1903761 : (K28Cubic.c1 : ZMod 903761) ≠ 0 := by decide
theorem hpExp903761 : ¬ 903761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903781 : Nat.Prime 903781 := by norm_num
theorem hc1903781 : (K28Cubic.c1 : ZMod 903781) ≠ 0 := by decide
theorem hpExp903781 : ¬ 903781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903803 : Nat.Prime 903803 := by norm_num
theorem hc1903803 : (K28Cubic.c1 : ZMod 903803) ≠ 0 := by decide
theorem hpExp903803 : ¬ 903803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903871 : Nat.Prime 903871 := by norm_num
theorem hc1903871 : (K28Cubic.c1 : ZMod 903871) ≠ 0 := by decide
theorem hpExp903871 : ¬ 903871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903883 : Nat.Prime 903883 := by norm_num
theorem hc1903883 : (K28Cubic.c1 : ZMod 903883) ≠ 0 := by decide
theorem hpExp903883 : ¬ 903883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903899 : Nat.Prime 903899 := by norm_num
theorem hc1903899 : (K28Cubic.c1 : ZMod 903899) ≠ 0 := by decide
theorem hpExp903899 : ¬ 903899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903913 : Nat.Prime 903913 := by norm_num
theorem hc1903913 : (K28Cubic.c1 : ZMod 903913) ≠ 0 := by decide
theorem hpExp903913 : ¬ 903913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903919 : Nat.Prime 903919 := by norm_num
theorem hc1903919 : (K28Cubic.c1 : ZMod 903919) ≠ 0 := by decide
theorem hpExp903919 : ¬ 903919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903949 : Nat.Prime 903949 := by norm_num
theorem hc1903949 : (K28Cubic.c1 : ZMod 903949) ≠ 0 := by decide
theorem hpExp903949 : ¬ 903949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903967 : Nat.Prime 903967 := by norm_num
theorem hc1903967 : (K28Cubic.c1 : ZMod 903967) ≠ 0 := by decide
theorem hpExp903967 : ¬ 903967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp903979 : Nat.Prime 903979 := by norm_num
theorem hc1903979 : (K28Cubic.c1 : ZMod 903979) ≠ 0 := by decide
theorem hpExp903979 : ¬ 903979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 903979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block71168

/-- Raw-root certificates 71168 through 71423; original columns are stored explicitly. -/
def cert71168 : Fin 256 → RootCert := ![
  { original := ⟨71185, by norm_num⟩, p := 900587, hp := Block71168.hp900587, r := 767264, t := 137044, hrt := by decide, hc1 := Block71168.hc1900587, hpExp := Block71168.hpExp900587, ht := by decide },
  { original := ⟨71186, by norm_num⟩, p := 900589, hp := Block71168.hp900589, r := 180678, t := 374255, hrt := by decide, hc1 := Block71168.hc1900589, hpExp := Block71168.hpExp900589, ht := by decide },
  { original := ⟨71187, by norm_num⟩, p := 900589, hp := Block71168.hp900589, r := 258978, t := 684547, hrt := by decide, hc1 := Block71168.hc1900589, hpExp := Block71168.hpExp900589, ht := by decide },
  { original := ⟨71188, by norm_num⟩, p := 900589, hp := Block71168.hp900589, r := 528215, t := 742376, hrt := by decide, hc1 := Block71168.hc1900589, hpExp := Block71168.hpExp900589, ht := by decide },
  { original := ⟨71189, by norm_num⟩, p := 900593, hp := Block71168.hp900593, r := 307153, t := 369137, hrt := by decide, hc1 := Block71168.hc1900593, hpExp := Block71168.hpExp900593, ht := by decide },
  { original := ⟨71190, by norm_num⟩, p := 900607, hp := Block71168.hp900607, r := 83463, t := 708290, hrt := by decide, hc1 := Block71168.hc1900607, hpExp := Block71168.hpExp900607, ht := by decide },
  { original := ⟨71191, by norm_num⟩, p := 900607, hp := Block71168.hp900607, r := 313900, t := 49697, hrt := by decide, hc1 := Block71168.hc1900607, hpExp := Block71168.hpExp900607, ht := by decide },
  { original := ⟨71192, by norm_num⟩, p := 900607, hp := Block71168.hp900607, r := 877309, t := 142620, hrt := by decide, hc1 := Block71168.hc1900607, hpExp := Block71168.hpExp900607, ht := by decide },
  { original := ⟨71193, by norm_num⟩, p := 900659, hp := Block71168.hp900659, r := 673548, t := 376659, hrt := by decide, hc1 := Block71168.hc1900659, hpExp := Block71168.hpExp900659, ht := by decide },
  { original := ⟨71194, by norm_num⟩, p := 900671, hp := Block71168.hp900671, r := 533118, t := 870448, hrt := by decide, hc1 := Block71168.hc1900671, hpExp := Block71168.hpExp900671, ht := by decide },
  { original := ⟨71195, by norm_num⟩, p := 900689, hp := Block71168.hp900689, r := 584980, t := 221633, hrt := by decide, hc1 := Block71168.hc1900689, hpExp := Block71168.hpExp900689, ht := by decide },
  { original := ⟨71196, by norm_num⟩, p := 900689, hp := Block71168.hp900689, r := 735611, t := 547811, hrt := by decide, hc1 := Block71168.hc1900689, hpExp := Block71168.hpExp900689, ht := by decide },
  { original := ⟨71197, by norm_num⟩, p := 900689, hp := Block71168.hp900689, r := 751090, t := 131245, hrt := by decide, hc1 := Block71168.hc1900689, hpExp := Block71168.hpExp900689, ht := by decide },
  { original := ⟨71198, by norm_num⟩, p := 900701, hp := Block71168.hp900701, r := 293778, t := 228491, hrt := by decide, hc1 := Block71168.hc1900701, hpExp := Block71168.hpExp900701, ht := by decide },
  { original := ⟨71199, by norm_num⟩, p := 900701, hp := Block71168.hp900701, r := 713624, t := 373648, hrt := by decide, hc1 := Block71168.hc1900701, hpExp := Block71168.hpExp900701, ht := by decide },
  { original := ⟨71200, by norm_num⟩, p := 900701, hp := Block71168.hp900701, r := 825221, t := 298562, hrt := by decide, hc1 := Block71168.hc1900701, hpExp := Block71168.hpExp900701, ht := by decide },
  { original := ⟨71201, by norm_num⟩, p := 900719, hp := Block71168.hp900719, r := 898803, t := 306642, hrt := by decide, hc1 := Block71168.hc1900719, hpExp := Block71168.hpExp900719, ht := by decide },
  { original := ⟨71202, by norm_num⟩, p := 900737, hp := Block71168.hp900737, r := 91177, t := 248334, hrt := by decide, hc1 := Block71168.hc1900737, hpExp := Block71168.hpExp900737, ht := by decide },
  { original := ⟨71203, by norm_num⟩, p := 900743, hp := Block71168.hp900743, r := 224916, t := 29432, hrt := by decide, hc1 := Block71168.hc1900743, hpExp := Block71168.hpExp900743, ht := by decide },
  { original := ⟨71204, by norm_num⟩, p := 900761, hp := Block71168.hp900761, r := 288507, t := 88933, hrt := by decide, hc1 := Block71168.hc1900761, hpExp := Block71168.hpExp900761, ht := by decide },
  { original := ⟨71205, by norm_num⟩, p := 900761, hp := Block71168.hp900761, r := 770071, t := 591188, hrt := by decide, hc1 := Block71168.hc1900761, hpExp := Block71168.hpExp900761, ht := by decide },
  { original := ⟨71206, by norm_num⟩, p := 900761, hp := Block71168.hp900761, r := 820314, t := 220640, hrt := by decide, hc1 := Block71168.hc1900761, hpExp := Block71168.hpExp900761, ht := by decide },
  { original := ⟨71207, by norm_num⟩, p := 900763, hp := Block71168.hp900763, r := 900175, t := 310211, hrt := by decide, hc1 := Block71168.hc1900763, hpExp := Block71168.hpExp900763, ht := by decide },
  { original := ⟨71208, by norm_num⟩, p := 900773, hp := Block71168.hp900773, r := 212251, t := 410004, hrt := by decide, hc1 := Block71168.hc1900773, hpExp := Block71168.hpExp900773, ht := by decide },
  { original := ⟨71209, by norm_num⟩, p := 900797, hp := Block71168.hp900797, r := 391541, t := 390470, hrt := by decide, hc1 := Block71168.hc1900797, hpExp := Block71168.hpExp900797, ht := by decide },
  { original := ⟨71210, by norm_num⟩, p := 900803, hp := Block71168.hp900803, r := 458832, t := 857996, hrt := by decide, hc1 := Block71168.hc1900803, hpExp := Block71168.hpExp900803, ht := by decide },
  { original := ⟨71211, by norm_num⟩, p := 900803, hp := Block71168.hp900803, r := 626620, t := 369714, hrt := by decide, hc1 := Block71168.hc1900803, hpExp := Block71168.hpExp900803, ht := by decide },
  { original := ⟨71212, by norm_num⟩, p := 900803, hp := Block71168.hp900803, r := 883411, t := 573896, hrt := by decide, hc1 := Block71168.hc1900803, hpExp := Block71168.hpExp900803, ht := by decide },
  { original := ⟨71213, by norm_num⟩, p := 900817, hp := Block71168.hp900817, r := 305014, t := 141571, hrt := by decide, hc1 := Block71168.hc1900817, hpExp := Block71168.hpExp900817, ht := by decide },
  { original := ⟨71214, by norm_num⟩, p := 900817, hp := Block71168.hp900817, r := 350184, t := 276144, hrt := by decide, hc1 := Block71168.hc1900817, hpExp := Block71168.hpExp900817, ht := by decide },
  { original := ⟨71215, by norm_num⟩, p := 900817, hp := Block71168.hp900817, r := 487185, t := 483102, hrt := by decide, hc1 := Block71168.hc1900817, hpExp := Block71168.hpExp900817, ht := by decide },
  { original := ⟨71216, by norm_num⟩, p := 900863, hp := Block71168.hp900863, r := 535213, t := 177389, hrt := by decide, hc1 := Block71168.hc1900863, hpExp := Block71168.hpExp900863, ht := by decide },
  { original := ⟨71217, by norm_num⟩, p := 900917, hp := Block71168.hp900917, r := 390345, t := 229482, hrt := by decide, hc1 := Block71168.hc1900917, hpExp := Block71168.hpExp900917, ht := by decide },
  { original := ⟨71218, by norm_num⟩, p := 900917, hp := Block71168.hp900917, r := 644506, t := 287215, hrt := by decide, hc1 := Block71168.hc1900917, hpExp := Block71168.hpExp900917, ht := by decide },
  { original := ⟨71219, by norm_num⟩, p := 900917, hp := Block71168.hp900917, r := 742808, t := 384220, hrt := by decide, hc1 := Block71168.hc1900917, hpExp := Block71168.hpExp900917, ht := by decide },
  { original := ⟨71220, by norm_num⟩, p := 900931, hp := Block71168.hp900931, r := 85714, t := 877858, hrt := by decide, hc1 := Block71168.hc1900931, hpExp := Block71168.hpExp900931, ht := by decide },
  { original := ⟨71221, by norm_num⟩, p := 900931, hp := Block71168.hp900931, r := 492037, t := 760679, hrt := by decide, hc1 := Block71168.hc1900931, hpExp := Block71168.hpExp900931, ht := by decide },
  { original := ⟨71222, by norm_num⟩, p := 900931, hp := Block71168.hp900931, r := 675767, t := 163325, hrt := by decide, hc1 := Block71168.hc1900931, hpExp := Block71168.hpExp900931, ht := by decide },
  { original := ⟨71223, by norm_num⟩, p := 900937, hp := Block71168.hp900937, r := 20293, t := 177299, hrt := by decide, hc1 := Block71168.hc1900937, hpExp := Block71168.hpExp900937, ht := by decide },
  { original := ⟨71224, by norm_num⟩, p := 900937, hp := Block71168.hp900937, r := 506258, t := 653863, hrt := by decide, hc1 := Block71168.hc1900937, hpExp := Block71168.hpExp900937, ht := by decide },
  { original := ⟨71225, by norm_num⟩, p := 900937, hp := Block71168.hp900937, r := 587933, t := 69775, hrt := by decide, hc1 := Block71168.hc1900937, hpExp := Block71168.hpExp900937, ht := by decide },
  { original := ⟨71226, by norm_num⟩, p := 900959, hp := Block71168.hp900959, r := 572646, t := 517731, hrt := by decide, hc1 := Block71168.hc1900959, hpExp := Block71168.hpExp900959, ht := by decide },
  { original := ⟨71227, by norm_num⟩, p := 900971, hp := Block71168.hp900971, r := 506515, t := 114475, hrt := by decide, hc1 := Block71168.hc1900971, hpExp := Block71168.hpExp900971, ht := by decide },
  { original := ⟨71228, by norm_num⟩, p := 900973, hp := Block71168.hp900973, r := 623827, t := 619322, hrt := by decide, hc1 := Block71168.hc1900973, hpExp := Block71168.hpExp900973, ht := by decide },
  { original := ⟨71229, by norm_num⟩, p := 900973, hp := Block71168.hp900973, r := 671079, t := 411934, hrt := by decide, hc1 := Block71168.hc1900973, hpExp := Block71168.hpExp900973, ht := by decide },
  { original := ⟨71230, by norm_num⟩, p := 900973, hp := Block71168.hp900973, r := 811945, t := 770690, hrt := by decide, hc1 := Block71168.hc1900973, hpExp := Block71168.hpExp900973, ht := by decide },
  { original := ⟨71231, by norm_num⟩, p := 900997, hp := Block71168.hp900997, r := 240533, t := 617582, hrt := by decide, hc1 := Block71168.hc1900997, hpExp := Block71168.hpExp900997, ht := by decide },
  { original := ⟨71232, by norm_num⟩, p := 901007, hp := Block71168.hp901007, r := 694761, t := 498644, hrt := by decide, hc1 := Block71168.hc1901007, hpExp := Block71168.hpExp901007, ht := by decide },
  { original := ⟨71233, by norm_num⟩, p := 901093, hp := Block71168.hp901093, r := 202590, t := 691574, hrt := by decide, hc1 := Block71168.hc1901093, hpExp := Block71168.hpExp901093, ht := by decide },
  { original := ⟨71234, by norm_num⟩, p := 901097, hp := Block71168.hp901097, r := 131322, t := 657601, hrt := by decide, hc1 := Block71168.hc1901097, hpExp := Block71168.hpExp901097, ht := by decide },
  { original := ⟨71235, by norm_num⟩, p := 901111, hp := Block71168.hp901111, r := 487739, t := 24790, hrt := by decide, hc1 := Block71168.hc1901111, hpExp := Block71168.hpExp901111, ht := by decide },
  { original := ⟨71236, by norm_num⟩, p := 901141, hp := Block71168.hp901141, r := 501528, t := 157424, hrt := by decide, hc1 := Block71168.hc1901141, hpExp := Block71168.hpExp901141, ht := by decide },
  { original := ⟨71237, by norm_num⟩, p := 901169, hp := Block71168.hp901169, r := 12586, t := 638553, hrt := by decide, hc1 := Block71168.hc1901169, hpExp := Block71168.hpExp901169, ht := by decide },
  { original := ⟨71238, by norm_num⟩, p := 901169, hp := Block71168.hp901169, r := 368907, t := 614987, hrt := by decide, hc1 := Block71168.hc1901169, hpExp := Block71168.hpExp901169, ht := by decide },
  { original := ⟨71239, by norm_num⟩, p := 901169, hp := Block71168.hp901169, r := 382828, t := 548798, hrt := by decide, hc1 := Block71168.hc1901169, hpExp := Block71168.hpExp901169, ht := by decide },
  { original := ⟨71240, by norm_num⟩, p := 901171, hp := Block71168.hp901171, r := 693815, t := 483020, hrt := by decide, hc1 := Block71168.hc1901171, hpExp := Block71168.hpExp901171, ht := by decide },
  { original := ⟨71241, by norm_num⟩, p := 901177, hp := Block71168.hp901177, r := 722853, t := 469896, hrt := by decide, hc1 := Block71168.hc1901177, hpExp := Block71168.hpExp901177, ht := by decide },
  { original := ⟨71242, by norm_num⟩, p := 901193, hp := Block71168.hp901193, r := 842994, t := 565170, hrt := by decide, hc1 := Block71168.hc1901193, hpExp := Block71168.hpExp901193, ht := by decide },
  { original := ⟨71243, by norm_num⟩, p := 901211, hp := Block71168.hp901211, r := 27104, t := 8312, hrt := by decide, hc1 := Block71168.hc1901211, hpExp := Block71168.hpExp901211, ht := by decide },
  { original := ⟨71244, by norm_num⟩, p := 901213, hp := Block71168.hp901213, r := 312262, t := 744175, hrt := by decide, hc1 := Block71168.hc1901213, hpExp := Block71168.hpExp901213, ht := by decide },
  { original := ⟨71245, by norm_num⟩, p := 901213, hp := Block71168.hp901213, r := 498947, t := 418504, hrt := by decide, hc1 := Block71168.hc1901213, hpExp := Block71168.hpExp901213, ht := by decide },
  { original := ⟨71246, by norm_num⟩, p := 901213, hp := Block71168.hp901213, r := 832021, t := 639747, hrt := by decide, hc1 := Block71168.hc1901213, hpExp := Block71168.hpExp901213, ht := by decide },
  { original := ⟨71247, by norm_num⟩, p := 901249, hp := Block71168.hp901249, r := 513506, t := 536629, hrt := by decide, hc1 := Block71168.hc1901249, hpExp := Block71168.hpExp901249, ht := by decide },
  { original := ⟨71248, by norm_num⟩, p := 901273, hp := Block71168.hp901273, r := 52996, t := 311890, hrt := by decide, hc1 := Block71168.hc1901273, hpExp := Block71168.hpExp901273, ht := by decide },
  { original := ⟨71249, by norm_num⟩, p := 901273, hp := Block71168.hp901273, r := 429125, t := 497111, hrt := by decide, hc1 := Block71168.hc1901273, hpExp := Block71168.hpExp901273, ht := by decide },
  { original := ⟨71250, by norm_num⟩, p := 901273, hp := Block71168.hp901273, r := 874101, t := 92272, hrt := by decide, hc1 := Block71168.hc1901273, hpExp := Block71168.hpExp901273, ht := by decide },
  { original := ⟨71251, by norm_num⟩, p := 901309, hp := Block71168.hp901309, r := 832137, t := 295744, hrt := by decide, hc1 := Block71168.hc1901309, hpExp := Block71168.hpExp901309, ht := by decide },
  { original := ⟨71252, by norm_num⟩, p := 901333, hp := Block71168.hp901333, r := 712632, t := 850020, hrt := by decide, hc1 := Block71168.hc1901333, hpExp := Block71168.hpExp901333, ht := by decide },
  { original := ⟨71253, by norm_num⟩, p := 901367, hp := Block71168.hp901367, r := 765879, t := 517028, hrt := by decide, hc1 := Block71168.hc1901367, hpExp := Block71168.hpExp901367, ht := by decide },
  { original := ⟨71254, by norm_num⟩, p := 901399, hp := Block71168.hp901399, r := 414035, t := 355797, hrt := by decide, hc1 := Block71168.hc1901399, hpExp := Block71168.hpExp901399, ht := by decide },
  { original := ⟨71255, by norm_num⟩, p := 901427, hp := Block71168.hp901427, r := 106823, t := 795237, hrt := by decide, hc1 := Block71168.hc1901427, hpExp := Block71168.hpExp901427, ht := by decide },
  { original := ⟨71256, by norm_num⟩, p := 901427, hp := Block71168.hp901427, r := 134268, t := 535667, hrt := by decide, hc1 := Block71168.hc1901427, hpExp := Block71168.hpExp901427, ht := by decide },
  { original := ⟨71257, by norm_num⟩, p := 901427, hp := Block71168.hp901427, r := 334664, t := 471950, hrt := by decide, hc1 := Block71168.hc1901427, hpExp := Block71168.hpExp901427, ht := by decide },
  { original := ⟨71258, by norm_num⟩, p := 901429, hp := Block71168.hp901429, r := 766043, t := 408575, hrt := by decide, hc1 := Block71168.hc1901429, hpExp := Block71168.hpExp901429, ht := by decide },
  { original := ⟨71259, by norm_num⟩, p := 901447, hp := Block71168.hp901447, r := 848476, t := 205384, hrt := by decide, hc1 := Block71168.hc1901447, hpExp := Block71168.hpExp901447, ht := by decide },
  { original := ⟨71260, by norm_num⟩, p := 901451, hp := Block71168.hp901451, r := 311069, t := 871784, hrt := by decide, hc1 := Block71168.hc1901451, hpExp := Block71168.hpExp901451, ht := by decide },
  { original := ⟨71261, by norm_num⟩, p := 901451, hp := Block71168.hp901451, r := 705870, t := 333024, hrt := by decide, hc1 := Block71168.hc1901451, hpExp := Block71168.hpExp901451, ht := by decide },
  { original := ⟨71262, by norm_num⟩, p := 901451, hp := Block71168.hp901451, r := 862748, t := 598094, hrt := by decide, hc1 := Block71168.hc1901451, hpExp := Block71168.hpExp901451, ht := by decide },
  { original := ⟨71263, by norm_num⟩, p := 901457, hp := Block71168.hp901457, r := 176678, t := 643371, hrt := by decide, hc1 := Block71168.hc1901457, hpExp := Block71168.hpExp901457, ht := by decide },
  { original := ⟨71264, by norm_num⟩, p := 901457, hp := Block71168.hp901457, r := 251242, t := 495035, hrt := by decide, hc1 := Block71168.hc1901457, hpExp := Block71168.hpExp901457, ht := by decide },
  { original := ⟨71265, by norm_num⟩, p := 901457, hp := Block71168.hp901457, r := 776999, t := 664508, hrt := by decide, hc1 := Block71168.hc1901457, hpExp := Block71168.hpExp901457, ht := by decide },
  { original := ⟨71266, by norm_num⟩, p := 901471, hp := Block71168.hp901471, r := 690171, t := 210389, hrt := by decide, hc1 := Block71168.hc1901471, hpExp := Block71168.hpExp901471, ht := by decide },
  { original := ⟨71267, by norm_num⟩, p := 901489, hp := Block71168.hp901489, r := 74320, t := 114388, hrt := by decide, hc1 := Block71168.hc1901489, hpExp := Block71168.hpExp901489, ht := by decide },
  { original := ⟨71268, by norm_num⟩, p := 901489, hp := Block71168.hp901489, r := 726029, t := 741777, hrt := by decide, hc1 := Block71168.hc1901489, hpExp := Block71168.hpExp901489, ht := by decide },
  { original := ⟨71269, by norm_num⟩, p := 901489, hp := Block71168.hp901489, r := 837820, t := 45324, hrt := by decide, hc1 := Block71168.hc1901489, hpExp := Block71168.hpExp901489, ht := by decide },
  { original := ⟨71270, by norm_num⟩, p := 901499, hp := Block71168.hp901499, r := 236330, t := 767127, hrt := by decide, hc1 := Block71168.hc1901499, hpExp := Block71168.hpExp901499, ht := by decide },
  { original := ⟨71271, by norm_num⟩, p := 901501, hp := Block71168.hp901501, r := 603925, t := 453366, hrt := by decide, hc1 := Block71168.hc1901501, hpExp := Block71168.hpExp901501, ht := by decide },
  { original := ⟨71272, by norm_num⟩, p := 901513, hp := Block71168.hp901513, r := 129082, t := 724853, hrt := by decide, hc1 := Block71168.hc1901513, hpExp := Block71168.hpExp901513, ht := by decide },
  { original := ⟨71273, by norm_num⟩, p := 901547, hp := Block71168.hp901547, r := 115727, t := 318711, hrt := by decide, hc1 := Block71168.hc1901547, hpExp := Block71168.hpExp901547, ht := by decide },
  { original := ⟨71274, by norm_num⟩, p := 901567, hp := Block71168.hp901567, r := 683807, t := 319821, hrt := by decide, hc1 := Block71168.hc1901567, hpExp := Block71168.hpExp901567, ht := by decide },
  { original := ⟨71275, by norm_num⟩, p := 901613, hp := Block71168.hp901613, r := 596658, t := 694708, hrt := by decide, hc1 := Block71168.hc1901613, hpExp := Block71168.hpExp901613, ht := by decide },
  { original := ⟨71276, by norm_num⟩, p := 901679, hp := Block71168.hp901679, r := 178772, t := 125396, hrt := by decide, hc1 := Block71168.hc1901679, hpExp := Block71168.hpExp901679, ht := by decide },
  { original := ⟨71277, by norm_num⟩, p := 901679, hp := Block71168.hp901679, r := 665025, t := 50059, hrt := by decide, hc1 := Block71168.hc1901679, hpExp := Block71168.hpExp901679, ht := by decide },
  { original := ⟨71278, by norm_num⟩, p := 901679, hp := Block71168.hp901679, r := 881550, t := 726224, hrt := by decide, hc1 := Block71168.hc1901679, hpExp := Block71168.hpExp901679, ht := by decide },
  { original := ⟨71279, by norm_num⟩, p := 901687, hp := Block71168.hp901687, r := 74257, t := 390061, hrt := by decide, hc1 := Block71168.hc1901687, hpExp := Block71168.hpExp901687, ht := by decide },
  { original := ⟨71280, by norm_num⟩, p := 901709, hp := Block71168.hp901709, r := 38207, t := 24351, hrt := by decide, hc1 := Block71168.hc1901709, hpExp := Block71168.hpExp901709, ht := by decide },
  { original := ⟨71281, by norm_num⟩, p := 901741, hp := Block71168.hp901741, r := 880616, t := 370696, hrt := by decide, hc1 := Block71168.hc1901741, hpExp := Block71168.hpExp901741, ht := by decide },
  { original := ⟨71282, by norm_num⟩, p := 901751, hp := Block71168.hp901751, r := 24097, t := 798221, hrt := by decide, hc1 := Block71168.hc1901751, hpExp := Block71168.hpExp901751, ht := by decide },
  { original := ⟨71283, by norm_num⟩, p := 901787, hp := Block71168.hp901787, r := 236388, t := 533818, hrt := by decide, hc1 := Block71168.hc1901787, hpExp := Block71168.hpExp901787, ht := by decide },
  { original := ⟨71284, by norm_num⟩, p := 901811, hp := Block71168.hp901811, r := 158095, t := 731029, hrt := by decide, hc1 := Block71168.hc1901811, hpExp := Block71168.hpExp901811, ht := by decide },
  { original := ⟨71285, by norm_num⟩, p := 901811, hp := Block71168.hp901811, r := 326785, t := 2850, hrt := by decide, hc1 := Block71168.hc1901811, hpExp := Block71168.hpExp901811, ht := by decide },
  { original := ⟨71286, by norm_num⟩, p := 901811, hp := Block71168.hp901811, r := 493671, t := 167932, hrt := by decide, hc1 := Block71168.hc1901811, hpExp := Block71168.hpExp901811, ht := by decide },
  { original := ⟨71287, by norm_num⟩, p := 901841, hp := Block71168.hp901841, r := 535236, t := 108727, hrt := by decide, hc1 := Block71168.hc1901841, hpExp := Block71168.hpExp901841, ht := by decide },
  { original := ⟨71288, by norm_num⟩, p := 901841, hp := Block71168.hp901841, r := 745698, t := 43746, hrt := by decide, hc1 := Block71168.hc1901841, hpExp := Block71168.hpExp901841, ht := by decide },
  { original := ⟨71289, by norm_num⟩, p := 901841, hp := Block71168.hp901841, r := 751395, t := 749368, hrt := by decide, hc1 := Block71168.hc1901841, hpExp := Block71168.hpExp901841, ht := by decide },
  { original := ⟨71290, by norm_num⟩, p := 901861, hp := Block71168.hp901861, r := 206795, t := 313972, hrt := by decide, hc1 := Block71168.hc1901861, hpExp := Block71168.hpExp901861, ht := by decide },
  { original := ⟨71291, by norm_num⟩, p := 901891, hp := Block71168.hp901891, r := 400787, t := 289129, hrt := by decide, hc1 := Block71168.hc1901891, hpExp := Block71168.hpExp901891, ht := by decide },
  { original := ⟨71292, by norm_num⟩, p := 901909, hp := Block71168.hp901909, r := 488292, t := 411438, hrt := by decide, hc1 := Block71168.hc1901909, hpExp := Block71168.hpExp901909, ht := by decide },
  { original := ⟨71293, by norm_num⟩, p := 901919, hp := Block71168.hp901919, r := 854191, t := 489127, hrt := by decide, hc1 := Block71168.hc1901919, hpExp := Block71168.hpExp901919, ht := by decide },
  { original := ⟨71294, by norm_num⟩, p := 901931, hp := Block71168.hp901931, r := 608653, t := 432699, hrt := by decide, hc1 := Block71168.hc1901931, hpExp := Block71168.hpExp901931, ht := by decide },
  { original := ⟨71295, by norm_num⟩, p := 901963, hp := Block71168.hp901963, r := 767307, t := 122526, hrt := by decide, hc1 := Block71168.hc1901963, hpExp := Block71168.hpExp901963, ht := by decide },
  { original := ⟨71296, by norm_num⟩, p := 901973, hp := Block71168.hp901973, r := 373703, t := 251661, hrt := by decide, hc1 := Block71168.hc1901973, hpExp := Block71168.hpExp901973, ht := by decide },
  { original := ⟨71297, by norm_num⟩, p := 901973, hp := Block71168.hp901973, r := 620418, t := 367276, hrt := by decide, hc1 := Block71168.hc1901973, hpExp := Block71168.hpExp901973, ht := by decide },
  { original := ⟨71298, by norm_num⟩, p := 901973, hp := Block71168.hp901973, r := 700797, t := 283036, hrt := by decide, hc1 := Block71168.hc1901973, hpExp := Block71168.hpExp901973, ht := by decide },
  { original := ⟨71299, by norm_num⟩, p := 902017, hp := Block71168.hp902017, r := 132998, t := 578082, hrt := by decide, hc1 := Block71168.hc1902017, hpExp := Block71168.hpExp902017, ht := by decide },
  { original := ⟨71300, by norm_num⟩, p := 902029, hp := Block71168.hp902029, r := 162073, t := 227773, hrt := by decide, hc1 := Block71168.hc1902029, hpExp := Block71168.hpExp902029, ht := by decide },
  { original := ⟨71301, by norm_num⟩, p := 902053, hp := Block71168.hp902053, r := 317202, t := 758721, hrt := by decide, hc1 := Block71168.hc1902053, hpExp := Block71168.hpExp902053, ht := by decide },
  { original := ⟨71302, by norm_num⟩, p := 902053, hp := Block71168.hp902053, r := 573173, t := 163202, hrt := by decide, hc1 := Block71168.hc1902053, hpExp := Block71168.hpExp902053, ht := by decide },
  { original := ⟨71303, by norm_num⟩, p := 902053, hp := Block71168.hp902053, r := 744278, t := 882183, hrt := by decide, hc1 := Block71168.hc1902053, hpExp := Block71168.hpExp902053, ht := by decide },
  { original := ⟨71304, by norm_num⟩, p := 902087, hp := Block71168.hp902087, r := 862997, t := 78598, hrt := by decide, hc1 := Block71168.hc1902087, hpExp := Block71168.hpExp902087, ht := by decide },
  { original := ⟨71305, by norm_num⟩, p := 902089, hp := Block71168.hp902089, r := 651931, t := 48375, hrt := by decide, hc1 := Block71168.hc1902089, hpExp := Block71168.hpExp902089, ht := by decide },
  { original := ⟨71306, by norm_num⟩, p := 902119, hp := Block71168.hp902119, r := 651221, t := 745891, hrt := by decide, hc1 := Block71168.hc1902119, hpExp := Block71168.hpExp902119, ht := by decide },
  { original := ⟨71307, by norm_num⟩, p := 902137, hp := Block71168.hp902137, r := 428006, t := 54379, hrt := by decide, hc1 := Block71168.hc1902137, hpExp := Block71168.hpExp902137, ht := by decide },
  { original := ⟨71308, by norm_num⟩, p := 902179, hp := Block71168.hp902179, r := 393928, t := 533677, hrt := by decide, hc1 := Block71168.hc1902179, hpExp := Block71168.hpExp902179, ht := by decide },
  { original := ⟨71309, by norm_num⟩, p := 902191, hp := Block71168.hp902191, r := 48897, t := 120860, hrt := by decide, hc1 := Block71168.hc1902191, hpExp := Block71168.hpExp902191, ht := by decide },
  { original := ⟨71310, by norm_num⟩, p := 902191, hp := Block71168.hp902191, r := 210589, t := 91592, hrt := by decide, hc1 := Block71168.hc1902191, hpExp := Block71168.hpExp902191, ht := by decide },
  { original := ⟨71311, by norm_num⟩, p := 902191, hp := Block71168.hp902191, r := 715481, t := 689739, hrt := by decide, hc1 := Block71168.hc1902191, hpExp := Block71168.hpExp902191, ht := by decide },
  { original := ⟨71312, by norm_num⟩, p := 902201, hp := Block71168.hp902201, r := 746621, t := 396655, hrt := by decide, hc1 := Block71168.hc1902201, hpExp := Block71168.hpExp902201, ht := by decide },
  { original := ⟨71313, by norm_num⟩, p := 902227, hp := Block71168.hp902227, r := 348770, t := 681375, hrt := by decide, hc1 := Block71168.hc1902227, hpExp := Block71168.hpExp902227, ht := by decide },
  { original := ⟨71314, by norm_num⟩, p := 902227, hp := Block71168.hp902227, r := 707251, t := 266284, hrt := by decide, hc1 := Block71168.hc1902227, hpExp := Block71168.hpExp902227, ht := by decide },
  { original := ⟨71315, by norm_num⟩, p := 902227, hp := Block71168.hp902227, r := 745238, t := 856795, hrt := by decide, hc1 := Block71168.hc1902227, hpExp := Block71168.hpExp902227, ht := by decide },
  { original := ⟨71316, by norm_num⟩, p := 902261, hp := Block71168.hp902261, r := 534466, t := 574759, hrt := by decide, hc1 := Block71168.hc1902261, hpExp := Block71168.hpExp902261, ht := by decide },
  { original := ⟨71317, by norm_num⟩, p := 902263, hp := Block71168.hp902263, r := 831425, t := 563347, hrt := by decide, hc1 := Block71168.hc1902263, hpExp := Block71168.hpExp902263, ht := by decide },
  { original := ⟨71318, by norm_num⟩, p := 902299, hp := Block71168.hp902299, r := 493765, t := 647011, hrt := by decide, hc1 := Block71168.hc1902299, hpExp := Block71168.hpExp902299, ht := by decide },
  { original := ⟨71319, by norm_num⟩, p := 902303, hp := Block71168.hp902303, r := 675967, t := 76226, hrt := by decide, hc1 := Block71168.hc1902303, hpExp := Block71168.hpExp902303, ht := by decide },
  { original := ⟨71320, by norm_num⟩, p := 902311, hp := Block71168.hp902311, r := 159149, t := 263337, hrt := by decide, hc1 := Block71168.hc1902311, hpExp := Block71168.hpExp902311, ht := by decide },
  { original := ⟨71321, by norm_num⟩, p := 902333, hp := Block71168.hp902333, r := 10641, t := 81927, hrt := by decide, hc1 := Block71168.hc1902333, hpExp := Block71168.hpExp902333, ht := by decide },
  { original := ⟨71322, by norm_num⟩, p := 902333, hp := Block71168.hp902333, r := 646278, t := 385545, hrt := by decide, hc1 := Block71168.hc1902333, hpExp := Block71168.hpExp902333, ht := by decide },
  { original := ⟨71323, by norm_num⟩, p := 902333, hp := Block71168.hp902333, r := 657512, t := 434861, hrt := by decide, hc1 := Block71168.hc1902333, hpExp := Block71168.hpExp902333, ht := by decide },
  { original := ⟨71324, by norm_num⟩, p := 902357, hp := Block71168.hp902357, r := 491530, t := 520674, hrt := by decide, hc1 := Block71168.hc1902357, hpExp := Block71168.hpExp902357, ht := by decide },
  { original := ⟨71325, by norm_num⟩, p := 902389, hp := Block71168.hp902389, r := 423978, t := 144922, hrt := by decide, hc1 := Block71168.hc1902389, hpExp := Block71168.hpExp902389, ht := by decide },
  { original := ⟨71326, by norm_num⟩, p := 902413, hp := Block71168.hp902413, r := 127160, t := 835575, hrt := by decide, hc1 := Block71168.hc1902413, hpExp := Block71168.hpExp902413, ht := by decide },
  { original := ⟨71327, by norm_num⟩, p := 902413, hp := Block71168.hp902413, r := 295511, t := 710973, hrt := by decide, hc1 := Block71168.hc1902413, hpExp := Block71168.hpExp902413, ht := by decide },
  { original := ⟨71328, by norm_num⟩, p := 902413, hp := Block71168.hp902413, r := 622592, t := 258278, hrt := by decide, hc1 := Block71168.hc1902413, hpExp := Block71168.hpExp902413, ht := by decide },
  { original := ⟨71329, by norm_num⟩, p := 902471, hp := Block71168.hp902471, r := 77842, t := 264625, hrt := by decide, hc1 := Block71168.hc1902471, hpExp := Block71168.hpExp902471, ht := by decide },
  { original := ⟨71330, by norm_num⟩, p := 902501, hp := Block71168.hp902501, r := 303575, t := 585497, hrt := by decide, hc1 := Block71168.hc1902501, hpExp := Block71168.hpExp902501, ht := by decide },
  { original := ⟨71331, by norm_num⟩, p := 902501, hp := Block71168.hp902501, r := 598785, t := 694550, hrt := by decide, hc1 := Block71168.hc1902501, hpExp := Block71168.hpExp902501, ht := by decide },
  { original := ⟨71332, by norm_num⟩, p := 902501, hp := Block71168.hp902501, r := 676264, t := 524955, hrt := by decide, hc1 := Block71168.hc1902501, hpExp := Block71168.hpExp902501, ht := by decide },
  { original := ⟨71333, by norm_num⟩, p := 902507, hp := Block71168.hp902507, r := 176893, t := 867095, hrt := by decide, hc1 := Block71168.hc1902507, hpExp := Block71168.hpExp902507, ht := by decide },
  { original := ⟨71334, by norm_num⟩, p := 902521, hp := Block71168.hp902521, r := 121062, t := 812520, hrt := by decide, hc1 := Block71168.hc1902521, hpExp := Block71168.hpExp902521, ht := by decide },
  { original := ⟨71335, by norm_num⟩, p := 902521, hp := Block71168.hp902521, r := 769396, t := 612128, hrt := by decide, hc1 := Block71168.hc1902521, hpExp := Block71168.hpExp902521, ht := by decide },
  { original := ⟨71336, by norm_num⟩, p := 902521, hp := Block71168.hp902521, r := 838755, t := 380394, hrt := by decide, hc1 := Block71168.hc1902521, hpExp := Block71168.hpExp902521, ht := by decide },
  { original := ⟨71337, by norm_num⟩, p := 902569, hp := Block71168.hp902569, r := 154460, t := 443251, hrt := by decide, hc1 := Block71168.hc1902569, hpExp := Block71168.hpExp902569, ht := by decide },
  { original := ⟨71338, by norm_num⟩, p := 902579, hp := Block71168.hp902579, r := 77851, t := 775007, hrt := by decide, hc1 := Block71168.hc1902579, hpExp := Block71168.hpExp902579, ht := by decide },
  { original := ⟨71339, by norm_num⟩, p := 902579, hp := Block71168.hp902579, r := 158024, t := 399764, hrt := by decide, hc1 := Block71168.hc1902579, hpExp := Block71168.hpExp902579, ht := by decide },
  { original := ⟨71340, by norm_num⟩, p := 902579, hp := Block71168.hp902579, r := 775639, t := 630387, hrt := by decide, hc1 := Block71168.hc1902579, hpExp := Block71168.hpExp902579, ht := by decide },
  { original := ⟨71341, by norm_num⟩, p := 902591, hp := Block71168.hp902591, r := 527487, t := 187361, hrt := by decide, hc1 := Block71168.hc1902591, hpExp := Block71168.hpExp902591, ht := by decide },
  { original := ⟨71342, by norm_num⟩, p := 902599, hp := Block71168.hp902599, r := 95155, t := 823792, hrt := by decide, hc1 := Block71168.hc1902599, hpExp := Block71168.hpExp902599, ht := by decide },
  { original := ⟨71343, by norm_num⟩, p := 902599, hp := Block71168.hp902599, r := 759601, t := 213295, hrt := by decide, hc1 := Block71168.hc1902599, hpExp := Block71168.hpExp902599, ht := by decide },
  { original := ⟨71344, by norm_num⟩, p := 902599, hp := Block71168.hp902599, r := 897559, t := 768111, hrt := by decide, hc1 := Block71168.hc1902599, hpExp := Block71168.hpExp902599, ht := by decide },
  { original := ⟨71345, by norm_num⟩, p := 902639, hp := Block71168.hp902639, r := 871666, t := 768299, hrt := by decide, hc1 := Block71168.hc1902639, hpExp := Block71168.hpExp902639, ht := by decide },
  { original := ⟨71346, by norm_num⟩, p := 902669, hp := Block71168.hp902669, r := 200352, t := 123915, hrt := by decide, hc1 := Block71168.hc1902669, hpExp := Block71168.hpExp902669, ht := by decide },
  { original := ⟨71347, by norm_num⟩, p := 902669, hp := Block71168.hp902669, r := 485290, t := 276831, hrt := by decide, hc1 := Block71168.hc1902669, hpExp := Block71168.hpExp902669, ht := by decide },
  { original := ⟨71348, by norm_num⟩, p := 902669, hp := Block71168.hp902669, r := 557950, t := 501923, hrt := by decide, hc1 := Block71168.hc1902669, hpExp := Block71168.hpExp902669, ht := by decide },
  { original := ⟨71349, by norm_num⟩, p := 902677, hp := Block71168.hp902677, r := 244993, t := 29722, hrt := by decide, hc1 := Block71168.hc1902677, hpExp := Block71168.hpExp902677, ht := by decide },
  { original := ⟨71350, by norm_num⟩, p := 902677, hp := Block71168.hp902677, r := 767958, t := 439426, hrt := by decide, hc1 := Block71168.hc1902677, hpExp := Block71168.hpExp902677, ht := by decide },
  { original := ⟨71351, by norm_num⟩, p := 902677, hp := Block71168.hp902677, r := 845249, t := 433529, hrt := by decide, hc1 := Block71168.hc1902677, hpExp := Block71168.hpExp902677, ht := by decide },
  { original := ⟨71352, by norm_num⟩, p := 902719, hp := Block71168.hp902719, r := 602911, t := 634904, hrt := by decide, hc1 := Block71168.hc1902719, hpExp := Block71168.hpExp902719, ht := by decide },
  { original := ⟨71353, by norm_num⟩, p := 902723, hp := Block71168.hp902723, r := 821041, t := 849808, hrt := by decide, hc1 := Block71168.hc1902723, hpExp := Block71168.hpExp902723, ht := by decide },
  { original := ⟨71354, by norm_num⟩, p := 902753, hp := Block71168.hp902753, r := 70209, t := 281316, hrt := by decide, hc1 := Block71168.hc1902753, hpExp := Block71168.hpExp902753, ht := by decide },
  { original := ⟨71355, by norm_num⟩, p := 902753, hp := Block71168.hp902753, r := 449787, t := 486643, hrt := by decide, hc1 := Block71168.hc1902753, hpExp := Block71168.hpExp902753, ht := by decide },
  { original := ⟨71356, by norm_num⟩, p := 902753, hp := Block71168.hp902753, r := 607491, t := 134794, hrt := by decide, hc1 := Block71168.hc1902753, hpExp := Block71168.hpExp902753, ht := by decide },
  { original := ⟨71357, by norm_num⟩, p := 902767, hp := Block71168.hp902767, r := 140955, t := 672926, hrt := by decide, hc1 := Block71168.hc1902767, hpExp := Block71168.hpExp902767, ht := by decide },
  { original := ⟨71358, by norm_num⟩, p := 902767, hp := Block71168.hp902767, r := 204103, t := 718713, hrt := by decide, hc1 := Block71168.hc1902767, hpExp := Block71168.hpExp902767, ht := by decide },
  { original := ⟨71359, by norm_num⟩, p := 902767, hp := Block71168.hp902767, r := 885534, t := 413895, hrt := by decide, hc1 := Block71168.hc1902767, hpExp := Block71168.hpExp902767, ht := by decide },
  { original := ⟨71360, by norm_num⟩, p := 902771, hp := Block71168.hp902771, r := 136144, t := 700673, hrt := by decide, hc1 := Block71168.hc1902771, hpExp := Block71168.hpExp902771, ht := by decide },
  { original := ⟨71361, by norm_num⟩, p := 902771, hp := Block71168.hp902771, r := 325759, t := 411765, hrt := by decide, hc1 := Block71168.hc1902771, hpExp := Block71168.hpExp902771, ht := by decide },
  { original := ⟨71362, by norm_num⟩, p := 902771, hp := Block71168.hp902771, r := 555603, t := 693104, hrt := by decide, hc1 := Block71168.hc1902771, hpExp := Block71168.hpExp902771, ht := by decide },
  { original := ⟨71363, by norm_num⟩, p := 902789, hp := Block71168.hp902789, r := 612486, t := 769645, hrt := by decide, hc1 := Block71168.hc1902789, hpExp := Block71168.hpExp902789, ht := by decide },
  { original := ⟨71364, by norm_num⟩, p := 902821, hp := Block71168.hp902821, r := 865579, t := 118565, hrt := by decide, hc1 := Block71168.hc1902821, hpExp := Block71168.hpExp902821, ht := by decide },
  { original := ⟨71365, by norm_num⟩, p := 902827, hp := Block71168.hp902827, r := 806652, t := 55559, hrt := by decide, hc1 := Block71168.hc1902827, hpExp := Block71168.hpExp902827, ht := by decide },
  { original := ⟨71366, by norm_num⟩, p := 902849, hp := Block71168.hp902849, r := 320042, t := 643747, hrt := by decide, hc1 := Block71168.hc1902849, hpExp := Block71168.hpExp902849, ht := by decide },
  { original := ⟨71367, by norm_num⟩, p := 902873, hp := Block71168.hp902873, r := 253494, t := 416929, hrt := by decide, hc1 := Block71168.hc1902873, hpExp := Block71168.hpExp902873, ht := by decide },
  { original := ⟨71368, by norm_num⟩, p := 902903, hp := Block71168.hp902903, r := 131324, t := 291718, hrt := by decide, hc1 := Block71168.hc1902903, hpExp := Block71168.hpExp902903, ht := by decide },
  { original := ⟨71369, by norm_num⟩, p := 902903, hp := Block71168.hp902903, r := 350593, t := 292166, hrt := by decide, hc1 := Block71168.hc1902903, hpExp := Block71168.hpExp902903, ht := by decide },
  { original := ⟨71370, by norm_num⟩, p := 902903, hp := Block71168.hp902903, r := 822645, t := 319019, hrt := by decide, hc1 := Block71168.hc1902903, hpExp := Block71168.hpExp902903, ht := by decide },
  { original := ⟨71371, by norm_num⟩, p := 902971, hp := Block71168.hp902971, r := 317308, t := 19430, hrt := by decide, hc1 := Block71168.hc1902971, hpExp := Block71168.hpExp902971, ht := by decide },
  { original := ⟨71372, by norm_num⟩, p := 902977, hp := Block71168.hp902977, r := 39041, t := 689028, hrt := by decide, hc1 := Block71168.hc1902977, hpExp := Block71168.hpExp902977, ht := by decide },
  { original := ⟨71373, by norm_num⟩, p := 902977, hp := Block71168.hp902977, r := 432299, t := 786548, hrt := by decide, hc1 := Block71168.hc1902977, hpExp := Block71168.hpExp902977, ht := by decide },
  { original := ⟨71374, by norm_num⟩, p := 902977, hp := Block71168.hp902977, r := 830751, t := 330378, hrt := by decide, hc1 := Block71168.hc1902977, hpExp := Block71168.hpExp902977, ht := by decide },
  { original := ⟨71375, by norm_num⟩, p := 902981, hp := Block71168.hp902981, r := 524701, t := 666394, hrt := by decide, hc1 := Block71168.hc1902981, hpExp := Block71168.hpExp902981, ht := by decide },
  { original := ⟨71376, by norm_num⟩, p := 902987, hp := Block71168.hp902987, r := 151808, t := 469587, hrt := by decide, hc1 := Block71168.hc1902987, hpExp := Block71168.hpExp902987, ht := by decide },
  { original := ⟨71377, by norm_num⟩, p := 903017, hp := Block71168.hp903017, r := 579980, t := 443816, hrt := by decide, hc1 := Block71168.hc1903017, hpExp := Block71168.hpExp903017, ht := by decide },
  { original := ⟨71378, by norm_num⟩, p := 903029, hp := Block71168.hp903029, r := 142134, t := 761240, hrt := by decide, hc1 := Block71168.hc1903029, hpExp := Block71168.hpExp903029, ht := by decide },
  { original := ⟨71379, by norm_num⟩, p := 903037, hp := Block71168.hp903037, r := 72262, t := 609299, hrt := by decide, hc1 := Block71168.hc1903037, hpExp := Block71168.hpExp903037, ht := by decide },
  { original := ⟨71380, by norm_num⟩, p := 903037, hp := Block71168.hp903037, r := 225524, t := 538485, hrt := by decide, hc1 := Block71168.hc1903037, hpExp := Block71168.hpExp903037, ht := by decide },
  { original := ⟨71381, by norm_num⟩, p := 903037, hp := Block71168.hp903037, r := 411820, t := 658290, hrt := by decide, hc1 := Block71168.hc1903037, hpExp := Block71168.hpExp903037, ht := by decide },
  { original := ⟨71382, by norm_num⟩, p := 903079, hp := Block71168.hp903079, r := 146913, t := 349292, hrt := by decide, hc1 := Block71168.hc1903079, hpExp := Block71168.hpExp903079, ht := by decide },
  { original := ⟨71383, by norm_num⟩, p := 903079, hp := Block71168.hp903079, r := 638652, t := 674792, hrt := by decide, hc1 := Block71168.hc1903079, hpExp := Block71168.hpExp903079, ht := by decide },
  { original := ⟨71384, by norm_num⟩, p := 903079, hp := Block71168.hp903079, r := 851880, t := 782074, hrt := by decide, hc1 := Block71168.hc1903079, hpExp := Block71168.hpExp903079, ht := by decide },
  { original := ⟨71385, by norm_num⟩, p := 903103, hp := Block71168.hp903103, r := 614034, t := 231787, hrt := by decide, hc1 := Block71168.hc1903103, hpExp := Block71168.hpExp903103, ht := by decide },
  { original := ⟨71386, by norm_num⟩, p := 903163, hp := Block71168.hp903163, r := 463172, t := 466567, hrt := by decide, hc1 := Block71168.hc1903163, hpExp := Block71168.hpExp903163, ht := by decide },
  { original := ⟨71387, by norm_num⟩, p := 903163, hp := Block71168.hp903163, r := 571639, t := 483680, hrt := by decide, hc1 := Block71168.hc1903163, hpExp := Block71168.hpExp903163, ht := by decide },
  { original := ⟨71388, by norm_num⟩, p := 903163, hp := Block71168.hp903163, r := 708907, t := 856079, hrt := by decide, hc1 := Block71168.hc1903163, hpExp := Block71168.hpExp903163, ht := by decide },
  { original := ⟨71389, by norm_num⟩, p := 903179, hp := Block71168.hp903179, r := 465834, t := 668840, hrt := by decide, hc1 := Block71168.hc1903179, hpExp := Block71168.hpExp903179, ht := by decide },
  { original := ⟨71390, by norm_num⟩, p := 903223, hp := Block71168.hp903223, r := 61494, t := 602493, hrt := by decide, hc1 := Block71168.hc1903223, hpExp := Block71168.hpExp903223, ht := by decide },
  { original := ⟨71391, by norm_num⟩, p := 903251, hp := Block71168.hp903251, r := 611747, t := 400954, hrt := by decide, hc1 := Block71168.hc1903251, hpExp := Block71168.hpExp903251, ht := by decide },
  { original := ⟨71392, by norm_num⟩, p := 903257, hp := Block71168.hp903257, r := 760777, t := 122825, hrt := by decide, hc1 := Block71168.hc1903257, hpExp := Block71168.hpExp903257, ht := by decide },
  { original := ⟨71393, by norm_num⟩, p := 903311, hp := Block71168.hp903311, r := 403230, t := 209201, hrt := by decide, hc1 := Block71168.hc1903311, hpExp := Block71168.hpExp903311, ht := by decide },
  { original := ⟨71394, by norm_num⟩, p := 903337, hp := Block71168.hp903337, r := 587290, t := 67912, hrt := by decide, hc1 := Block71168.hc1903337, hpExp := Block71168.hpExp903337, ht := by decide },
  { original := ⟨71395, by norm_num⟩, p := 903347, hp := Block71168.hp903347, r := 83446, t := 355120, hrt := by decide, hc1 := Block71168.hc1903347, hpExp := Block71168.hpExp903347, ht := by decide },
  { original := ⟨71396, by norm_num⟩, p := 903359, hp := Block71168.hp903359, r := 659099, t := 765821, hrt := by decide, hc1 := Block71168.hc1903359, hpExp := Block71168.hpExp903359, ht := by decide },
  { original := ⟨71397, by norm_num⟩, p := 903367, hp := Block71168.hp903367, r := 315859, t := 820475, hrt := by decide, hc1 := Block71168.hc1903367, hpExp := Block71168.hpExp903367, ht := by decide },
  { original := ⟨71398, by norm_num⟩, p := 903389, hp := Block71168.hp903389, r := 31158, t := 264719, hrt := by decide, hc1 := Block71168.hc1903389, hpExp := Block71168.hpExp903389, ht := by decide },
  { original := ⟨71399, by norm_num⟩, p := 903389, hp := Block71168.hp903389, r := 579318, t := 654847, hrt := by decide, hc1 := Block71168.hc1903389, hpExp := Block71168.hpExp903389, ht := by decide },
  { original := ⟨71400, by norm_num⟩, p := 903389, hp := Block71168.hp903389, r := 700515, t := 887212, hrt := by decide, hc1 := Block71168.hc1903389, hpExp := Block71168.hpExp903389, ht := by decide },
  { original := ⟨71401, by norm_num⟩, p := 903391, hp := Block71168.hp903391, r := 142350, t := 829962, hrt := by decide, hc1 := Block71168.hc1903391, hpExp := Block71168.hpExp903391, ht := by decide },
  { original := ⟨71402, by norm_num⟩, p := 903403, hp := Block71168.hp903403, r := 775343, t := 277910, hrt := by decide, hc1 := Block71168.hc1903403, hpExp := Block71168.hpExp903403, ht := by decide },
  { original := ⟨71403, by norm_num⟩, p := 903407, hp := Block71168.hp903407, r := 35719, t := 623572, hrt := by decide, hc1 := Block71168.hc1903407, hpExp := Block71168.hpExp903407, ht := by decide },
  { original := ⟨71404, by norm_num⟩, p := 903407, hp := Block71168.hp903407, r := 242053, t := 49633, hrt := by decide, hc1 := Block71168.hc1903407, hpExp := Block71168.hpExp903407, ht := by decide },
  { original := ⟨71405, by norm_num⟩, p := 903407, hp := Block71168.hp903407, r := 411606, t := 230202, hrt := by decide, hc1 := Block71168.hc1903407, hpExp := Block71168.hpExp903407, ht := by decide },
  { original := ⟨71406, by norm_num⟩, p := 903421, hp := Block71168.hp903421, r := 73252, t := 137575, hrt := by decide, hc1 := Block71168.hc1903421, hpExp := Block71168.hpExp903421, ht := by decide },
  { original := ⟨71407, by norm_num⟩, p := 903421, hp := Block71168.hp903421, r := 231119, t := 201740, hrt := by decide, hc1 := Block71168.hc1903421, hpExp := Block71168.hpExp903421, ht := by decide },
  { original := ⟨71408, by norm_num⟩, p := 903421, hp := Block71168.hp903421, r := 689681, t := 564106, hrt := by decide, hc1 := Block71168.hc1903421, hpExp := Block71168.hpExp903421, ht := by decide },
  { original := ⟨71409, by norm_num⟩, p := 903449, hp := Block71168.hp903449, r := 98677, t := 111542, hrt := by decide, hc1 := Block71168.hc1903449, hpExp := Block71168.hpExp903449, ht := by decide },
  { original := ⟨71410, by norm_num⟩, p := 903457, hp := Block71168.hp903457, r := 691467, t := 411817, hrt := by decide, hc1 := Block71168.hc1903457, hpExp := Block71168.hpExp903457, ht := by decide },
  { original := ⟨71411, by norm_num⟩, p := 903479, hp := Block71168.hp903479, r := 852370, t := 45073, hrt := by decide, hc1 := Block71168.hc1903479, hpExp := Block71168.hpExp903479, ht := by decide },
  { original := ⟨71412, by norm_num⟩, p := 903493, hp := Block71168.hp903493, r := 822182, t := 647782, hrt := by decide, hc1 := Block71168.hc1903493, hpExp := Block71168.hpExp903493, ht := by decide },
  { original := ⟨71413, by norm_num⟩, p := 903527, hp := Block71168.hp903527, r := 129603, t := 291228, hrt := by decide, hc1 := Block71168.hc1903527, hpExp := Block71168.hpExp903527, ht := by decide },
  { original := ⟨71414, by norm_num⟩, p := 903547, hp := Block71168.hp903547, r := 244283, t := 506264, hrt := by decide, hc1 := Block71168.hc1903547, hpExp := Block71168.hpExp903547, ht := by decide },
  { original := ⟨71415, by norm_num⟩, p := 903563, hp := Block71168.hp903563, r := 208217, t := 688439, hrt := by decide, hc1 := Block71168.hc1903563, hpExp := Block71168.hpExp903563, ht := by decide },
  { original := ⟨71416, by norm_num⟩, p := 903569, hp := Block71168.hp903569, r := 650010, t := 97604, hrt := by decide, hc1 := Block71168.hc1903569, hpExp := Block71168.hpExp903569, ht := by decide },
  { original := ⟨71417, by norm_num⟩, p := 903607, hp := Block71168.hp903607, r := 548092, t := 138300, hrt := by decide, hc1 := Block71168.hc1903607, hpExp := Block71168.hpExp903607, ht := by decide },
  { original := ⟨71418, by norm_num⟩, p := 903613, hp := Block71168.hp903613, r := 778908, t := 69042, hrt := by decide, hc1 := Block71168.hc1903613, hpExp := Block71168.hpExp903613, ht := by decide },
  { original := ⟨71419, by norm_num⟩, p := 903649, hp := Block71168.hp903649, r := 5059, t := 718219, hrt := by decide, hc1 := Block71168.hc1903649, hpExp := Block71168.hpExp903649, ht := by decide },
  { original := ⟨71420, by norm_num⟩, p := 903673, hp := Block71168.hp903673, r := 67020, t := 130144, hrt := by decide, hc1 := Block71168.hc1903673, hpExp := Block71168.hpExp903673, ht := by decide },
  { original := ⟨71421, by norm_num⟩, p := 903677, hp := Block71168.hp903677, r := 746698, t := 91238, hrt := by decide, hc1 := Block71168.hc1903677, hpExp := Block71168.hpExp903677, ht := by decide },
  { original := ⟨71422, by norm_num⟩, p := 903691, hp := Block71168.hp903691, r := 476014, t := 99444, hrt := by decide, hc1 := Block71168.hc1903691, hpExp := Block71168.hpExp903691, ht := by decide },
  { original := ⟨71423, by norm_num⟩, p := 903701, hp := Block71168.hp903701, r := 656628, t := 772835, hrt := by decide, hc1 := Block71168.hc1903701, hpExp := Block71168.hpExp903701, ht := by decide },
  { original := ⟨71424, by norm_num⟩, p := 903709, hp := Block71168.hp903709, r := 338739, t := 222698, hrt := by decide, hc1 := Block71168.hc1903709, hpExp := Block71168.hpExp903709, ht := by decide },
  { original := ⟨71425, by norm_num⟩, p := 903751, hp := Block71168.hp903751, r := 454868, t := 625287, hrt := by decide, hc1 := Block71168.hc1903751, hpExp := Block71168.hpExp903751, ht := by decide },
  { original := ⟨71426, by norm_num⟩, p := 903761, hp := Block71168.hp903761, r := 505810, t := 281139, hrt := by decide, hc1 := Block71168.hc1903761, hpExp := Block71168.hpExp903761, ht := by decide },
  { original := ⟨71427, by norm_num⟩, p := 903781, hp := Block71168.hp903781, r := 549694, t := 777925, hrt := by decide, hc1 := Block71168.hc1903781, hpExp := Block71168.hpExp903781, ht := by decide },
  { original := ⟨71428, by norm_num⟩, p := 903803, hp := Block71168.hp903803, r := 194055, t := 270742, hrt := by decide, hc1 := Block71168.hc1903803, hpExp := Block71168.hpExp903803, ht := by decide },
  { original := ⟨71429, by norm_num⟩, p := 903803, hp := Block71168.hp903803, r := 613802, t := 437648, hrt := by decide, hc1 := Block71168.hc1903803, hpExp := Block71168.hpExp903803, ht := by decide },
  { original := ⟨71430, by norm_num⟩, p := 903803, hp := Block71168.hp903803, r := 631972, t := 195413, hrt := by decide, hc1 := Block71168.hc1903803, hpExp := Block71168.hpExp903803, ht := by decide },
  { original := ⟨71431, by norm_num⟩, p := 903871, hp := Block71168.hp903871, r := 176089, t := 612048, hrt := by decide, hc1 := Block71168.hc1903871, hpExp := Block71168.hpExp903871, ht := by decide },
  { original := ⟨71432, by norm_num⟩, p := 903883, hp := Block71168.hp903883, r := 212555, t := 825022, hrt := by decide, hc1 := Block71168.hc1903883, hpExp := Block71168.hpExp903883, ht := by decide },
  { original := ⟨71433, by norm_num⟩, p := 903883, hp := Block71168.hp903883, r := 267505, t := 867144, hrt := by decide, hc1 := Block71168.hc1903883, hpExp := Block71168.hpExp903883, ht := by decide },
  { original := ⟨71434, by norm_num⟩, p := 903883, hp := Block71168.hp903883, r := 875541, t := 115600, hrt := by decide, hc1 := Block71168.hc1903883, hpExp := Block71168.hpExp903883, ht := by decide },
  { original := ⟨71435, by norm_num⟩, p := 903899, hp := Block71168.hp903899, r := 36291, t := 593192, hrt := by decide, hc1 := Block71168.hc1903899, hpExp := Block71168.hpExp903899, ht := by decide },
  { original := ⟨71436, by norm_num⟩, p := 903913, hp := Block71168.hp903913, r := 722075, t := 414712, hrt := by decide, hc1 := Block71168.hc1903913, hpExp := Block71168.hpExp903913, ht := by decide },
  { original := ⟨71437, by norm_num⟩, p := 903919, hp := Block71168.hp903919, r := 690275, t := 527433, hrt := by decide, hc1 := Block71168.hc1903919, hpExp := Block71168.hpExp903919, ht := by decide },
  { original := ⟨71438, by norm_num⟩, p := 903949, hp := Block71168.hp903949, r := 292028, t := 569749, hrt := by decide, hc1 := Block71168.hc1903949, hpExp := Block71168.hpExp903949, ht := by decide },
  { original := ⟨71439, by norm_num⟩, p := 903967, hp := Block71168.hp903967, r := 790672, t := 67268, hrt := by decide, hc1 := Block71168.hc1903967, hpExp := Block71168.hpExp903967, ht := by decide },
  { original := ⟨71440, by norm_num⟩, p := 903979, hp := Block71168.hp903979, r := 409019, t := 378804, hrt := by decide, hc1 := Block71168.hc1903979, hpExp := Block71168.hpExp903979, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime71168 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert71168 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert71168_original : CertSeq 71168 cert71168 := by intro i; fin_cases i <;> rfl

theorem cert71168_rawRoot (i : Fin 256) : rawEval (cert71168 i).p (cert71168 i).r = 0 := by
  exact cert_rawRoot (cert71168 i)

@[simp] theorem prime71168_absNorm (i : Fin 256) :
    (prime71168 i).asIdeal.absNorm = (cert71168 i).p := by
  simp [prime71168]

@[simp] theorem prime71168_inertiaDeg (i : Fin 256) :
    (prime71168 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime71168]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert71168_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert71168_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71168_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71168_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
