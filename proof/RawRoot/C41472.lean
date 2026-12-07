import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block41472
theorem hp500839 : Nat.Prime 500839 := by norm_num
theorem hc1500839 : (K28Cubic.c1 : ZMod 500839) ≠ 0 := by decide
theorem hpExp500839 : ¬ 500839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500861 : Nat.Prime 500861 := by norm_num
theorem hc1500861 : (K28Cubic.c1 : ZMod 500861) ≠ 0 := by decide
theorem hpExp500861 : ¬ 500861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500891 : Nat.Prime 500891 := by norm_num
theorem hc1500891 : (K28Cubic.c1 : ZMod 500891) ≠ 0 := by decide
theorem hpExp500891 : ¬ 500891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500911 : Nat.Prime 500911 := by norm_num
theorem hc1500911 : (K28Cubic.c1 : ZMod 500911) ≠ 0 := by decide
theorem hpExp500911 : ¬ 500911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500921 : Nat.Prime 500921 := by norm_num
theorem hc1500921 : (K28Cubic.c1 : ZMod 500921) ≠ 0 := by decide
theorem hpExp500921 : ¬ 500921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500923 : Nat.Prime 500923 := by norm_num
theorem hc1500923 : (K28Cubic.c1 : ZMod 500923) ≠ 0 := by decide
theorem hpExp500923 : ¬ 500923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500933 : Nat.Prime 500933 := by norm_num
theorem hc1500933 : (K28Cubic.c1 : ZMod 500933) ≠ 0 := by decide
theorem hpExp500933 : ¬ 500933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500947 : Nat.Prime 500947 := by norm_num
theorem hc1500947 : (K28Cubic.c1 : ZMod 500947) ≠ 0 := by decide
theorem hpExp500947 : ¬ 500947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp500953 : Nat.Prime 500953 := by norm_num
theorem hc1500953 : (K28Cubic.c1 : ZMod 500953) ≠ 0 := by decide
theorem hpExp500953 : ¬ 500953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 500953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501013 : Nat.Prime 501013 := by norm_num
theorem hc1501013 : (K28Cubic.c1 : ZMod 501013) ≠ 0 := by decide
theorem hpExp501013 : ¬ 501013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501019 : Nat.Prime 501019 := by norm_num
theorem hc1501019 : (K28Cubic.c1 : ZMod 501019) ≠ 0 := by decide
theorem hpExp501019 : ¬ 501019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501031 : Nat.Prime 501031 := by norm_num
theorem hc1501031 : (K28Cubic.c1 : ZMod 501031) ≠ 0 := by decide
theorem hpExp501031 : ¬ 501031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501043 : Nat.Prime 501043 := by norm_num
theorem hc1501043 : (K28Cubic.c1 : ZMod 501043) ≠ 0 := by decide
theorem hpExp501043 : ¬ 501043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501077 : Nat.Prime 501077 := by norm_num
theorem hc1501077 : (K28Cubic.c1 : ZMod 501077) ≠ 0 := by decide
theorem hpExp501077 : ¬ 501077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501089 : Nat.Prime 501089 := by norm_num
theorem hc1501089 : (K28Cubic.c1 : ZMod 501089) ≠ 0 := by decide
theorem hpExp501089 : ¬ 501089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501121 : Nat.Prime 501121 := by norm_num
theorem hc1501121 : (K28Cubic.c1 : ZMod 501121) ≠ 0 := by decide
theorem hpExp501121 : ¬ 501121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501133 : Nat.Prime 501133 := by norm_num
theorem hc1501133 : (K28Cubic.c1 : ZMod 501133) ≠ 0 := by decide
theorem hpExp501133 : ¬ 501133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501139 : Nat.Prime 501139 := by norm_num
theorem hc1501139 : (K28Cubic.c1 : ZMod 501139) ≠ 0 := by decide
theorem hpExp501139 : ¬ 501139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501173 : Nat.Prime 501173 := by norm_num
theorem hc1501173 : (K28Cubic.c1 : ZMod 501173) ≠ 0 := by decide
theorem hpExp501173 : ¬ 501173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501187 : Nat.Prime 501187 := by norm_num
theorem hc1501187 : (K28Cubic.c1 : ZMod 501187) ≠ 0 := by decide
theorem hpExp501187 : ¬ 501187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501197 : Nat.Prime 501197 := by norm_num
theorem hc1501197 : (K28Cubic.c1 : ZMod 501197) ≠ 0 := by decide
theorem hpExp501197 : ¬ 501197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501203 : Nat.Prime 501203 := by norm_num
theorem hc1501203 : (K28Cubic.c1 : ZMod 501203) ≠ 0 := by decide
theorem hpExp501203 : ¬ 501203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501217 : Nat.Prime 501217 := by norm_num
theorem hc1501217 : (K28Cubic.c1 : ZMod 501217) ≠ 0 := by decide
theorem hpExp501217 : ¬ 501217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501233 : Nat.Prime 501233 := by norm_num
theorem hc1501233 : (K28Cubic.c1 : ZMod 501233) ≠ 0 := by decide
theorem hpExp501233 : ¬ 501233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501257 : Nat.Prime 501257 := by norm_num
theorem hc1501257 : (K28Cubic.c1 : ZMod 501257) ≠ 0 := by decide
theorem hpExp501257 : ¬ 501257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501271 : Nat.Prime 501271 := by norm_num
theorem hc1501271 : (K28Cubic.c1 : ZMod 501271) ≠ 0 := by decide
theorem hpExp501271 : ¬ 501271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501287 : Nat.Prime 501287 := by norm_num
theorem hc1501287 : (K28Cubic.c1 : ZMod 501287) ≠ 0 := by decide
theorem hpExp501287 : ¬ 501287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501317 : Nat.Prime 501317 := by norm_num
theorem hc1501317 : (K28Cubic.c1 : ZMod 501317) ≠ 0 := by decide
theorem hpExp501317 : ¬ 501317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501367 : Nat.Prime 501367 := by norm_num
theorem hc1501367 : (K28Cubic.c1 : ZMod 501367) ≠ 0 := by decide
theorem hpExp501367 : ¬ 501367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501383 : Nat.Prime 501383 := by norm_num
theorem hc1501383 : (K28Cubic.c1 : ZMod 501383) ≠ 0 := by decide
theorem hpExp501383 : ¬ 501383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501401 : Nat.Prime 501401 := by norm_num
theorem hc1501401 : (K28Cubic.c1 : ZMod 501401) ≠ 0 := by decide
theorem hpExp501401 : ¬ 501401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501451 : Nat.Prime 501451 := by norm_num
theorem hc1501451 : (K28Cubic.c1 : ZMod 501451) ≠ 0 := by decide
theorem hpExp501451 : ¬ 501451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501463 : Nat.Prime 501463 := by norm_num
theorem hc1501463 : (K28Cubic.c1 : ZMod 501463) ≠ 0 := by decide
theorem hpExp501463 : ¬ 501463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501493 : Nat.Prime 501493 := by norm_num
theorem hc1501493 : (K28Cubic.c1 : ZMod 501493) ≠ 0 := by decide
theorem hpExp501493 : ¬ 501493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501503 : Nat.Prime 501503 := by norm_num
theorem hc1501503 : (K28Cubic.c1 : ZMod 501503) ≠ 0 := by decide
theorem hpExp501503 : ¬ 501503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501563 : Nat.Prime 501563 := by norm_num
theorem hc1501563 : (K28Cubic.c1 : ZMod 501563) ≠ 0 := by decide
theorem hpExp501563 : ¬ 501563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501577 : Nat.Prime 501577 := by norm_num
theorem hc1501577 : (K28Cubic.c1 : ZMod 501577) ≠ 0 := by decide
theorem hpExp501577 : ¬ 501577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501601 : Nat.Prime 501601 := by norm_num
theorem hc1501601 : (K28Cubic.c1 : ZMod 501601) ≠ 0 := by decide
theorem hpExp501601 : ¬ 501601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501617 : Nat.Prime 501617 := by norm_num
theorem hc1501617 : (K28Cubic.c1 : ZMod 501617) ≠ 0 := by decide
theorem hpExp501617 : ¬ 501617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501623 : Nat.Prime 501623 := by norm_num
theorem hc1501623 : (K28Cubic.c1 : ZMod 501623) ≠ 0 := by decide
theorem hpExp501623 : ¬ 501623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501637 : Nat.Prime 501637 := by norm_num
theorem hc1501637 : (K28Cubic.c1 : ZMod 501637) ≠ 0 := by decide
theorem hpExp501637 : ¬ 501637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501691 : Nat.Prime 501691 := by norm_num
theorem hc1501691 : (K28Cubic.c1 : ZMod 501691) ≠ 0 := by decide
theorem hpExp501691 : ¬ 501691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501703 : Nat.Prime 501703 := by norm_num
theorem hc1501703 : (K28Cubic.c1 : ZMod 501703) ≠ 0 := by decide
theorem hpExp501703 : ¬ 501703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501707 : Nat.Prime 501707 := by norm_num
theorem hc1501707 : (K28Cubic.c1 : ZMod 501707) ≠ 0 := by decide
theorem hpExp501707 : ¬ 501707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501719 : Nat.Prime 501719 := by norm_num
theorem hc1501719 : (K28Cubic.c1 : ZMod 501719) ≠ 0 := by decide
theorem hpExp501719 : ¬ 501719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501731 : Nat.Prime 501731 := by norm_num
theorem hc1501731 : (K28Cubic.c1 : ZMod 501731) ≠ 0 := by decide
theorem hpExp501731 : ¬ 501731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501769 : Nat.Prime 501769 := by norm_num
theorem hc1501769 : (K28Cubic.c1 : ZMod 501769) ≠ 0 := by decide
theorem hpExp501769 : ¬ 501769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501803 : Nat.Prime 501803 := by norm_num
theorem hc1501803 : (K28Cubic.c1 : ZMod 501803) ≠ 0 := by decide
theorem hpExp501803 : ¬ 501803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501817 : Nat.Prime 501817 := by norm_num
theorem hc1501817 : (K28Cubic.c1 : ZMod 501817) ≠ 0 := by decide
theorem hpExp501817 : ¬ 501817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501821 : Nat.Prime 501821 := by norm_num
theorem hc1501821 : (K28Cubic.c1 : ZMod 501821) ≠ 0 := by decide
theorem hpExp501821 : ¬ 501821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501827 : Nat.Prime 501827 := by norm_num
theorem hc1501827 : (K28Cubic.c1 : ZMod 501827) ≠ 0 := by decide
theorem hpExp501827 : ¬ 501827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501841 : Nat.Prime 501841 := by norm_num
theorem hc1501841 : (K28Cubic.c1 : ZMod 501841) ≠ 0 := by decide
theorem hpExp501841 : ¬ 501841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501889 : Nat.Prime 501889 := by norm_num
theorem hc1501889 : (K28Cubic.c1 : ZMod 501889) ≠ 0 := by decide
theorem hpExp501889 : ¬ 501889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501931 : Nat.Prime 501931 := by norm_num
theorem hc1501931 : (K28Cubic.c1 : ZMod 501931) ≠ 0 := by decide
theorem hpExp501931 : ¬ 501931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501947 : Nat.Prime 501947 := by norm_num
theorem hc1501947 : (K28Cubic.c1 : ZMod 501947) ≠ 0 := by decide
theorem hpExp501947 : ¬ 501947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501953 : Nat.Prime 501953 := by norm_num
theorem hc1501953 : (K28Cubic.c1 : ZMod 501953) ≠ 0 := by decide
theorem hpExp501953 : ¬ 501953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501967 : Nat.Prime 501967 := by norm_num
theorem hc1501967 : (K28Cubic.c1 : ZMod 501967) ≠ 0 := by decide
theorem hpExp501967 : ¬ 501967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501971 : Nat.Prime 501971 := by norm_num
theorem hc1501971 : (K28Cubic.c1 : ZMod 501971) ≠ 0 := by decide
theorem hpExp501971 : ¬ 501971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp501997 : Nat.Prime 501997 := by norm_num
theorem hc1501997 : (K28Cubic.c1 : ZMod 501997) ≠ 0 := by decide
theorem hpExp501997 : ¬ 501997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 501997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502001 : Nat.Prime 502001 := by norm_num
theorem hc1502001 : (K28Cubic.c1 : ZMod 502001) ≠ 0 := by decide
theorem hpExp502001 : ¬ 502001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502013 : Nat.Prime 502013 := by norm_num
theorem hc1502013 : (K28Cubic.c1 : ZMod 502013) ≠ 0 := by decide
theorem hpExp502013 : ¬ 502013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502057 : Nat.Prime 502057 := by norm_num
theorem hc1502057 : (K28Cubic.c1 : ZMod 502057) ≠ 0 := by decide
theorem hpExp502057 : ¬ 502057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502079 : Nat.Prime 502079 := by norm_num
theorem hc1502079 : (K28Cubic.c1 : ZMod 502079) ≠ 0 := by decide
theorem hpExp502079 : ¬ 502079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502081 : Nat.Prime 502081 := by norm_num
theorem hc1502081 : (K28Cubic.c1 : ZMod 502081) ≠ 0 := by decide
theorem hpExp502081 : ¬ 502081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502087 : Nat.Prime 502087 := by norm_num
theorem hc1502087 : (K28Cubic.c1 : ZMod 502087) ≠ 0 := by decide
theorem hpExp502087 : ¬ 502087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502093 : Nat.Prime 502093 := by norm_num
theorem hc1502093 : (K28Cubic.c1 : ZMod 502093) ≠ 0 := by decide
theorem hpExp502093 : ¬ 502093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502141 : Nat.Prime 502141 := by norm_num
theorem hc1502141 : (K28Cubic.c1 : ZMod 502141) ≠ 0 := by decide
theorem hpExp502141 : ¬ 502141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502181 : Nat.Prime 502181 := by norm_num
theorem hc1502181 : (K28Cubic.c1 : ZMod 502181) ≠ 0 := by decide
theorem hpExp502181 : ¬ 502181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502217 : Nat.Prime 502217 := by norm_num
theorem hc1502217 : (K28Cubic.c1 : ZMod 502217) ≠ 0 := by decide
theorem hpExp502217 : ¬ 502217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502247 : Nat.Prime 502247 := by norm_num
theorem hc1502247 : (K28Cubic.c1 : ZMod 502247) ≠ 0 := by decide
theorem hpExp502247 : ¬ 502247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502259 : Nat.Prime 502259 := by norm_num
theorem hc1502259 : (K28Cubic.c1 : ZMod 502259) ≠ 0 := by decide
theorem hpExp502259 : ¬ 502259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502261 : Nat.Prime 502261 := by norm_num
theorem hc1502261 : (K28Cubic.c1 : ZMod 502261) ≠ 0 := by decide
theorem hpExp502261 : ¬ 502261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502277 : Nat.Prime 502277 := by norm_num
theorem hc1502277 : (K28Cubic.c1 : ZMod 502277) ≠ 0 := by decide
theorem hpExp502277 : ¬ 502277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502339 : Nat.Prime 502339 := by norm_num
theorem hc1502339 : (K28Cubic.c1 : ZMod 502339) ≠ 0 := by decide
theorem hpExp502339 : ¬ 502339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502393 : Nat.Prime 502393 := by norm_num
theorem hc1502393 : (K28Cubic.c1 : ZMod 502393) ≠ 0 := by decide
theorem hpExp502393 : ¬ 502393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502421 : Nat.Prime 502421 := by norm_num
theorem hc1502421 : (K28Cubic.c1 : ZMod 502421) ≠ 0 := by decide
theorem hpExp502421 : ¬ 502421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502451 : Nat.Prime 502451 := by norm_num
theorem hc1502451 : (K28Cubic.c1 : ZMod 502451) ≠ 0 := by decide
theorem hpExp502451 : ¬ 502451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502507 : Nat.Prime 502507 := by norm_num
theorem hc1502507 : (K28Cubic.c1 : ZMod 502507) ≠ 0 := by decide
theorem hpExp502507 : ¬ 502507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502517 : Nat.Prime 502517 := by norm_num
theorem hc1502517 : (K28Cubic.c1 : ZMod 502517) ≠ 0 := by decide
theorem hpExp502517 : ¬ 502517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502543 : Nat.Prime 502543 := by norm_num
theorem hc1502543 : (K28Cubic.c1 : ZMod 502543) ≠ 0 := by decide
theorem hpExp502543 : ¬ 502543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502549 : Nat.Prime 502549 := by norm_num
theorem hc1502549 : (K28Cubic.c1 : ZMod 502549) ≠ 0 := by decide
theorem hpExp502549 : ¬ 502549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502553 : Nat.Prime 502553 := by norm_num
theorem hc1502553 : (K28Cubic.c1 : ZMod 502553) ≠ 0 := by decide
theorem hpExp502553 : ¬ 502553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502591 : Nat.Prime 502591 := by norm_num
theorem hc1502591 : (K28Cubic.c1 : ZMod 502591) ≠ 0 := by decide
theorem hpExp502591 : ¬ 502591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502597 : Nat.Prime 502597 := by norm_num
theorem hc1502597 : (K28Cubic.c1 : ZMod 502597) ≠ 0 := by decide
theorem hpExp502597 : ¬ 502597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502631 : Nat.Prime 502631 := by norm_num
theorem hc1502631 : (K28Cubic.c1 : ZMod 502631) ≠ 0 := by decide
theorem hpExp502631 : ¬ 502631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502633 : Nat.Prime 502633 := by norm_num
theorem hc1502633 : (K28Cubic.c1 : ZMod 502633) ≠ 0 := by decide
theorem hpExp502633 : ¬ 502633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502651 : Nat.Prime 502651 := by norm_num
theorem hc1502651 : (K28Cubic.c1 : ZMod 502651) ≠ 0 := by decide
theorem hpExp502651 : ¬ 502651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502669 : Nat.Prime 502669 := by norm_num
theorem hc1502669 : (K28Cubic.c1 : ZMod 502669) ≠ 0 := by decide
theorem hpExp502669 : ¬ 502669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502687 : Nat.Prime 502687 := by norm_num
theorem hc1502687 : (K28Cubic.c1 : ZMod 502687) ≠ 0 := by decide
theorem hpExp502687 : ¬ 502687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502699 : Nat.Prime 502699 := by norm_num
theorem hc1502699 : (K28Cubic.c1 : ZMod 502699) ≠ 0 := by decide
theorem hpExp502699 : ¬ 502699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502703 : Nat.Prime 502703 := by norm_num
theorem hc1502703 : (K28Cubic.c1 : ZMod 502703) ≠ 0 := by decide
theorem hpExp502703 : ¬ 502703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502717 : Nat.Prime 502717 := by norm_num
theorem hc1502717 : (K28Cubic.c1 : ZMod 502717) ≠ 0 := by decide
theorem hpExp502717 : ¬ 502717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502769 : Nat.Prime 502769 := by norm_num
theorem hc1502769 : (K28Cubic.c1 : ZMod 502769) ≠ 0 := by decide
theorem hpExp502769 : ¬ 502769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502771 : Nat.Prime 502771 := by norm_num
theorem hc1502771 : (K28Cubic.c1 : ZMod 502771) ≠ 0 := by decide
theorem hpExp502771 : ¬ 502771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502781 : Nat.Prime 502781 := by norm_num
theorem hc1502781 : (K28Cubic.c1 : ZMod 502781) ≠ 0 := by decide
theorem hpExp502781 : ¬ 502781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502829 : Nat.Prime 502829 := by norm_num
theorem hc1502829 : (K28Cubic.c1 : ZMod 502829) ≠ 0 := by decide
theorem hpExp502829 : ¬ 502829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502841 : Nat.Prime 502841 := by norm_num
theorem hc1502841 : (K28Cubic.c1 : ZMod 502841) ≠ 0 := by decide
theorem hpExp502841 : ¬ 502841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502861 : Nat.Prime 502861 := by norm_num
theorem hc1502861 : (K28Cubic.c1 : ZMod 502861) ≠ 0 := by decide
theorem hpExp502861 : ¬ 502861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502883 : Nat.Prime 502883 := by norm_num
theorem hc1502883 : (K28Cubic.c1 : ZMod 502883) ≠ 0 := by decide
theorem hpExp502883 : ¬ 502883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502937 : Nat.Prime 502937 := by norm_num
theorem hc1502937 : (K28Cubic.c1 : ZMod 502937) ≠ 0 := by decide
theorem hpExp502937 : ¬ 502937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp502961 : Nat.Prime 502961 := by norm_num
theorem hc1502961 : (K28Cubic.c1 : ZMod 502961) ≠ 0 := by decide
theorem hpExp502961 : ¬ 502961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 502961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503003 : Nat.Prime 503003 := by norm_num
theorem hc1503003 : (K28Cubic.c1 : ZMod 503003) ≠ 0 := by decide
theorem hpExp503003 : ¬ 503003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503017 : Nat.Prime 503017 := by norm_num
theorem hc1503017 : (K28Cubic.c1 : ZMod 503017) ≠ 0 := by decide
theorem hpExp503017 : ¬ 503017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503039 : Nat.Prime 503039 := by norm_num
theorem hc1503039 : (K28Cubic.c1 : ZMod 503039) ≠ 0 := by decide
theorem hpExp503039 : ¬ 503039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503053 : Nat.Prime 503053 := by norm_num
theorem hc1503053 : (K28Cubic.c1 : ZMod 503053) ≠ 0 := by decide
theorem hpExp503053 : ¬ 503053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503077 : Nat.Prime 503077 := by norm_num
theorem hc1503077 : (K28Cubic.c1 : ZMod 503077) ≠ 0 := by decide
theorem hpExp503077 : ¬ 503077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503131 : Nat.Prime 503131 := by norm_num
theorem hc1503131 : (K28Cubic.c1 : ZMod 503131) ≠ 0 := by decide
theorem hpExp503131 : ¬ 503131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503197 : Nat.Prime 503197 := by norm_num
theorem hc1503197 : (K28Cubic.c1 : ZMod 503197) ≠ 0 := by decide
theorem hpExp503197 : ¬ 503197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503207 : Nat.Prime 503207 := by norm_num
theorem hc1503207 : (K28Cubic.c1 : ZMod 503207) ≠ 0 := by decide
theorem hpExp503207 : ¬ 503207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503213 : Nat.Prime 503213 := by norm_num
theorem hc1503213 : (K28Cubic.c1 : ZMod 503213) ≠ 0 := by decide
theorem hpExp503213 : ¬ 503213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503227 : Nat.Prime 503227 := by norm_num
theorem hc1503227 : (K28Cubic.c1 : ZMod 503227) ≠ 0 := by decide
theorem hpExp503227 : ¬ 503227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503231 : Nat.Prime 503231 := by norm_num
theorem hc1503231 : (K28Cubic.c1 : ZMod 503231) ≠ 0 := by decide
theorem hpExp503231 : ¬ 503231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503267 : Nat.Prime 503267 := by norm_num
theorem hc1503267 : (K28Cubic.c1 : ZMod 503267) ≠ 0 := by decide
theorem hpExp503267 : ¬ 503267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503287 : Nat.Prime 503287 := by norm_num
theorem hc1503287 : (K28Cubic.c1 : ZMod 503287) ≠ 0 := by decide
theorem hpExp503287 : ¬ 503287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503297 : Nat.Prime 503297 := by norm_num
theorem hc1503297 : (K28Cubic.c1 : ZMod 503297) ≠ 0 := by decide
theorem hpExp503297 : ¬ 503297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503303 : Nat.Prime 503303 := by norm_num
theorem hc1503303 : (K28Cubic.c1 : ZMod 503303) ≠ 0 := by decide
theorem hpExp503303 : ¬ 503303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503339 : Nat.Prime 503339 := by norm_num
theorem hc1503339 : (K28Cubic.c1 : ZMod 503339) ≠ 0 := by decide
theorem hpExp503339 : ¬ 503339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503351 : Nat.Prime 503351 := by norm_num
theorem hc1503351 : (K28Cubic.c1 : ZMod 503351) ≠ 0 := by decide
theorem hpExp503351 : ¬ 503351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503389 : Nat.Prime 503389 := by norm_num
theorem hc1503389 : (K28Cubic.c1 : ZMod 503389) ≠ 0 := by decide
theorem hpExp503389 : ¬ 503389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503407 : Nat.Prime 503407 := by norm_num
theorem hc1503407 : (K28Cubic.c1 : ZMod 503407) ≠ 0 := by decide
theorem hpExp503407 : ¬ 503407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503413 : Nat.Prime 503413 := by norm_num
theorem hc1503413 : (K28Cubic.c1 : ZMod 503413) ≠ 0 := by decide
theorem hpExp503413 : ¬ 503413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503423 : Nat.Prime 503423 := by norm_num
theorem hc1503423 : (K28Cubic.c1 : ZMod 503423) ≠ 0 := by decide
theorem hpExp503423 : ¬ 503423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503431 : Nat.Prime 503431 := by norm_num
theorem hc1503431 : (K28Cubic.c1 : ZMod 503431) ≠ 0 := by decide
theorem hpExp503431 : ¬ 503431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503483 : Nat.Prime 503483 := by norm_num
theorem hc1503483 : (K28Cubic.c1 : ZMod 503483) ≠ 0 := by decide
theorem hpExp503483 : ¬ 503483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503501 : Nat.Prime 503501 := by norm_num
theorem hc1503501 : (K28Cubic.c1 : ZMod 503501) ≠ 0 := by decide
theorem hpExp503501 : ¬ 503501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503593 : Nat.Prime 503593 := by norm_num
theorem hc1503593 : (K28Cubic.c1 : ZMod 503593) ≠ 0 := by decide
theorem hpExp503593 : ¬ 503593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503599 : Nat.Prime 503599 := by norm_num
theorem hc1503599 : (K28Cubic.c1 : ZMod 503599) ≠ 0 := by decide
theorem hpExp503599 : ¬ 503599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503611 : Nat.Prime 503611 := by norm_num
theorem hc1503611 : (K28Cubic.c1 : ZMod 503611) ≠ 0 := by decide
theorem hpExp503611 : ¬ 503611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503621 : Nat.Prime 503621 := by norm_num
theorem hc1503621 : (K28Cubic.c1 : ZMod 503621) ≠ 0 := by decide
theorem hpExp503621 : ¬ 503621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503653 : Nat.Prime 503653 := by norm_num
theorem hc1503653 : (K28Cubic.c1 : ZMod 503653) ≠ 0 := by decide
theorem hpExp503653 : ¬ 503653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503717 : Nat.Prime 503717 := by norm_num
theorem hc1503717 : (K28Cubic.c1 : ZMod 503717) ≠ 0 := by decide
theorem hpExp503717 : ¬ 503717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503743 : Nat.Prime 503743 := by norm_num
theorem hc1503743 : (K28Cubic.c1 : ZMod 503743) ≠ 0 := by decide
theorem hpExp503743 : ¬ 503743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503753 : Nat.Prime 503753 := by norm_num
theorem hc1503753 : (K28Cubic.c1 : ZMod 503753) ≠ 0 := by decide
theorem hpExp503753 : ¬ 503753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503771 : Nat.Prime 503771 := by norm_num
theorem hc1503771 : (K28Cubic.c1 : ZMod 503771) ≠ 0 := by decide
theorem hpExp503771 : ¬ 503771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503777 : Nat.Prime 503777 := by norm_num
theorem hc1503777 : (K28Cubic.c1 : ZMod 503777) ≠ 0 := by decide
theorem hpExp503777 : ¬ 503777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503779 : Nat.Prime 503779 := by norm_num
theorem hc1503779 : (K28Cubic.c1 : ZMod 503779) ≠ 0 := by decide
theorem hpExp503779 : ¬ 503779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503803 : Nat.Prime 503803 := by norm_num
theorem hc1503803 : (K28Cubic.c1 : ZMod 503803) ≠ 0 := by decide
theorem hpExp503803 : ¬ 503803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503827 : Nat.Prime 503827 := by norm_num
theorem hc1503827 : (K28Cubic.c1 : ZMod 503827) ≠ 0 := by decide
theorem hpExp503827 : ¬ 503827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503851 : Nat.Prime 503851 := by norm_num
theorem hc1503851 : (K28Cubic.c1 : ZMod 503851) ≠ 0 := by decide
theorem hpExp503851 : ¬ 503851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503857 : Nat.Prime 503857 := by norm_num
theorem hc1503857 : (K28Cubic.c1 : ZMod 503857) ≠ 0 := by decide
theorem hpExp503857 : ¬ 503857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503879 : Nat.Prime 503879 := by norm_num
theorem hc1503879 : (K28Cubic.c1 : ZMod 503879) ≠ 0 := by decide
theorem hpExp503879 : ¬ 503879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503911 : Nat.Prime 503911 := by norm_num
theorem hc1503911 : (K28Cubic.c1 : ZMod 503911) ≠ 0 := by decide
theorem hpExp503911 : ¬ 503911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503929 : Nat.Prime 503929 := by norm_num
theorem hc1503929 : (K28Cubic.c1 : ZMod 503929) ≠ 0 := by decide
theorem hpExp503929 : ¬ 503929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503939 : Nat.Prime 503939 := by norm_num
theorem hc1503939 : (K28Cubic.c1 : ZMod 503939) ≠ 0 := by decide
theorem hpExp503939 : ¬ 503939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503959 : Nat.Prime 503959 := by norm_num
theorem hc1503959 : (K28Cubic.c1 : ZMod 503959) ≠ 0 := by decide
theorem hpExp503959 : ¬ 503959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503963 : Nat.Prime 503963 := by norm_num
theorem hc1503963 : (K28Cubic.c1 : ZMod 503963) ≠ 0 := by decide
theorem hpExp503963 : ¬ 503963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503969 : Nat.Prime 503969 := by norm_num
theorem hc1503969 : (K28Cubic.c1 : ZMod 503969) ≠ 0 := by decide
theorem hpExp503969 : ¬ 503969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503983 : Nat.Prime 503983 := by norm_num
theorem hc1503983 : (K28Cubic.c1 : ZMod 503983) ≠ 0 := by decide
theorem hpExp503983 : ¬ 503983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp503989 : Nat.Prime 503989 := by norm_num
theorem hc1503989 : (K28Cubic.c1 : ZMod 503989) ≠ 0 := by decide
theorem hpExp503989 : ¬ 503989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504001 : Nat.Prime 504001 := by norm_num
theorem hc1504001 : (K28Cubic.c1 : ZMod 504001) ≠ 0 := by decide
theorem hpExp504001 : ¬ 504001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504011 : Nat.Prime 504011 := by norm_num
theorem hc1504011 : (K28Cubic.c1 : ZMod 504011) ≠ 0 := by decide
theorem hpExp504011 : ¬ 504011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504017 : Nat.Prime 504017 := by norm_num
theorem hc1504017 : (K28Cubic.c1 : ZMod 504017) ≠ 0 := by decide
theorem hpExp504017 : ¬ 504017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504061 : Nat.Prime 504061 := by norm_num
theorem hc1504061 : (K28Cubic.c1 : ZMod 504061) ≠ 0 := by decide
theorem hpExp504061 : ¬ 504061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504103 : Nat.Prime 504103 := by norm_num
theorem hc1504103 : (K28Cubic.c1 : ZMod 504103) ≠ 0 := by decide
theorem hpExp504103 : ¬ 504103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504121 : Nat.Prime 504121 := by norm_num
theorem hc1504121 : (K28Cubic.c1 : ZMod 504121) ≠ 0 := by decide
theorem hpExp504121 : ¬ 504121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504139 : Nat.Prime 504139 := by norm_num
theorem hc1504139 : (K28Cubic.c1 : ZMod 504139) ≠ 0 := by decide
theorem hpExp504139 : ¬ 504139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504151 : Nat.Prime 504151 := by norm_num
theorem hc1504151 : (K28Cubic.c1 : ZMod 504151) ≠ 0 := by decide
theorem hpExp504151 : ¬ 504151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504157 : Nat.Prime 504157 := by norm_num
theorem hc1504157 : (K28Cubic.c1 : ZMod 504157) ≠ 0 := by decide
theorem hpExp504157 : ¬ 504157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504197 : Nat.Prime 504197 := by norm_num
theorem hc1504197 : (K28Cubic.c1 : ZMod 504197) ≠ 0 := by decide
theorem hpExp504197 : ¬ 504197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504209 : Nat.Prime 504209 := by norm_num
theorem hc1504209 : (K28Cubic.c1 : ZMod 504209) ≠ 0 := by decide
theorem hpExp504209 : ¬ 504209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504221 : Nat.Prime 504221 := by norm_num
theorem hc1504221 : (K28Cubic.c1 : ZMod 504221) ≠ 0 := by decide
theorem hpExp504221 : ¬ 504221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504247 : Nat.Prime 504247 := by norm_num
theorem hc1504247 : (K28Cubic.c1 : ZMod 504247) ≠ 0 := by decide
theorem hpExp504247 : ¬ 504247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504269 : Nat.Prime 504269 := by norm_num
theorem hc1504269 : (K28Cubic.c1 : ZMod 504269) ≠ 0 := by decide
theorem hpExp504269 : ¬ 504269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504299 : Nat.Prime 504299 := by norm_num
theorem hc1504299 : (K28Cubic.c1 : ZMod 504299) ≠ 0 := by decide
theorem hpExp504299 : ¬ 504299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504311 : Nat.Prime 504311 := by norm_num
theorem hc1504311 : (K28Cubic.c1 : ZMod 504311) ≠ 0 := by decide
theorem hpExp504311 : ¬ 504311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block41472

/-- Raw-root certificates 41472 through 41727; original columns are stored explicitly. -/
def cert41472 : Fin 256 → RootCert := ![
  { original := ⟨41489, by norm_num⟩, p := 500839, hp := Block41472.hp500839, r := 404623, t := 46067, hrt := by decide, hc1 := Block41472.hc1500839, hpExp := Block41472.hpExp500839, ht := by decide },
  { original := ⟨41490, by norm_num⟩, p := 500861, hp := Block41472.hp500861, r := 428225, t := 380753, hrt := by decide, hc1 := Block41472.hc1500861, hpExp := Block41472.hpExp500861, ht := by decide },
  { original := ⟨41491, by norm_num⟩, p := 500891, hp := Block41472.hp500891, r := 65503, t := 163138, hrt := by decide, hc1 := Block41472.hc1500891, hpExp := Block41472.hpExp500891, ht := by decide },
  { original := ⟨41492, by norm_num⟩, p := 500911, hp := Block41472.hp500911, r := 372871, t := 266949, hrt := by decide, hc1 := Block41472.hc1500911, hpExp := Block41472.hpExp500911, ht := by decide },
  { original := ⟨41493, by norm_num⟩, p := 500921, hp := Block41472.hp500921, r := 217371, t := 409810, hrt := by decide, hc1 := Block41472.hc1500921, hpExp := Block41472.hpExp500921, ht := by decide },
  { original := ⟨41494, by norm_num⟩, p := 500923, hp := Block41472.hp500923, r := 50254, t := 79729, hrt := by decide, hc1 := Block41472.hc1500923, hpExp := Block41472.hpExp500923, ht := by decide },
  { original := ⟨41495, by norm_num⟩, p := 500923, hp := Block41472.hp500923, r := 81248, t := 334087, hrt := by decide, hc1 := Block41472.hc1500923, hpExp := Block41472.hpExp500923, ht := by decide },
  { original := ⟨41496, by norm_num⟩, p := 500923, hp := Block41472.hp500923, r := 373833, t := 87107, hrt := by decide, hc1 := Block41472.hc1500923, hpExp := Block41472.hpExp500923, ht := by decide },
  { original := ⟨41497, by norm_num⟩, p := 500933, hp := Block41472.hp500933, r := 485176, t := 67111, hrt := by decide, hc1 := Block41472.hc1500933, hpExp := Block41472.hpExp500933, ht := by decide },
  { original := ⟨41498, by norm_num⟩, p := 500947, hp := Block41472.hp500947, r := 150549, t := 214038, hrt := by decide, hc1 := Block41472.hc1500947, hpExp := Block41472.hpExp500947, ht := by decide },
  { original := ⟨41499, by norm_num⟩, p := 500947, hp := Block41472.hp500947, r := 307345, t := 415805, hrt := by decide, hc1 := Block41472.hc1500947, hpExp := Block41472.hpExp500947, ht := by decide },
  { original := ⟨41500, by norm_num⟩, p := 500947, hp := Block41472.hp500947, r := 404934, t := 372051, hrt := by decide, hc1 := Block41472.hc1500947, hpExp := Block41472.hpExp500947, ht := by decide },
  { original := ⟨41501, by norm_num⟩, p := 500953, hp := Block41472.hp500953, r := 48600, t := 440380, hrt := by decide, hc1 := Block41472.hc1500953, hpExp := Block41472.hpExp500953, ht := by decide },
  { original := ⟨41502, by norm_num⟩, p := 500953, hp := Block41472.hp500953, r := 160757, t := 198561, hrt := by decide, hc1 := Block41472.hc1500953, hpExp := Block41472.hpExp500953, ht := by decide },
  { original := ⟨41503, by norm_num⟩, p := 500953, hp := Block41472.hp500953, r := 442955, t := 362965, hrt := by decide, hc1 := Block41472.hc1500953, hpExp := Block41472.hpExp500953, ht := by decide },
  { original := ⟨41504, by norm_num⟩, p := 501013, hp := Block41472.hp501013, r := 10308, t := 495628, hrt := by decide, hc1 := Block41472.hc1501013, hpExp := Block41472.hpExp501013, ht := by decide },
  { original := ⟨41505, by norm_num⟩, p := 501019, hp := Block41472.hp501019, r := 473132, t := 99393, hrt := by decide, hc1 := Block41472.hc1501019, hpExp := Block41472.hpExp501019, ht := by decide },
  { original := ⟨41506, by norm_num⟩, p := 501031, hp := Block41472.hp501031, r := 345249, t := 394270, hrt := by decide, hc1 := Block41472.hc1501031, hpExp := Block41472.hpExp501031, ht := by decide },
  { original := ⟨41507, by norm_num⟩, p := 501043, hp := Block41472.hp501043, r := 231370, t := 489609, hrt := by decide, hc1 := Block41472.hc1501043, hpExp := Block41472.hpExp501043, ht := by decide },
  { original := ⟨41508, by norm_num⟩, p := 501077, hp := Block41472.hp501077, r := 7895, t := 171168, hrt := by decide, hc1 := Block41472.hc1501077, hpExp := Block41472.hpExp501077, ht := by decide },
  { original := ⟨41509, by norm_num⟩, p := 501077, hp := Block41472.hp501077, r := 349258, t := 277636, hrt := by decide, hc1 := Block41472.hc1501077, hpExp := Block41472.hpExp501077, ht := by decide },
  { original := ⟨41510, by norm_num⟩, p := 501077, hp := Block41472.hp501077, r := 350983, t := 52273, hrt := by decide, hc1 := Block41472.hc1501077, hpExp := Block41472.hpExp501077, ht := by decide },
  { original := ⟨41511, by norm_num⟩, p := 501089, hp := Block41472.hp501089, r := 23730, t := 292717, hrt := by decide, hc1 := Block41472.hc1501089, hpExp := Block41472.hpExp501089, ht := by decide },
  { original := ⟨41512, by norm_num⟩, p := 501089, hp := Block41472.hp501089, r := 102193, t := 356758, hrt := by decide, hc1 := Block41472.hc1501089, hpExp := Block41472.hpExp501089, ht := by decide },
  { original := ⟨41513, by norm_num⟩, p := 501089, hp := Block41472.hp501089, r := 444265, t := 352703, hrt := by decide, hc1 := Block41472.hc1501089, hpExp := Block41472.hpExp501089, ht := by decide },
  { original := ⟨41514, by norm_num⟩, p := 501121, hp := Block41472.hp501121, r := 205092, t := 118575, hrt := by decide, hc1 := Block41472.hc1501121, hpExp := Block41472.hpExp501121, ht := by decide },
  { original := ⟨41515, by norm_num⟩, p := 501133, hp := Block41472.hp501133, r := 347814, t := 387079, hrt := by decide, hc1 := Block41472.hc1501133, hpExp := Block41472.hpExp501133, ht := by decide },
  { original := ⟨41516, by norm_num⟩, p := 501133, hp := Block41472.hp501133, r := 471482, t := 264609, hrt := by decide, hc1 := Block41472.hc1501133, hpExp := Block41472.hpExp501133, ht := by decide },
  { original := ⟨41517, by norm_num⟩, p := 501133, hp := Block41472.hp501133, r := 486740, t := 350578, hrt := by decide, hc1 := Block41472.hc1501133, hpExp := Block41472.hpExp501133, ht := by decide },
  { original := ⟨41518, by norm_num⟩, p := 501139, hp := Block41472.hp501139, r := 39860, t := 409135, hrt := by decide, hc1 := Block41472.hc1501139, hpExp := Block41472.hpExp501139, ht := by decide },
  { original := ⟨41519, by norm_num⟩, p := 501139, hp := Block41472.hp501139, r := 121502, t := 208457, hrt := by decide, hc1 := Block41472.hc1501139, hpExp := Block41472.hpExp501139, ht := by decide },
  { original := ⟨41520, by norm_num⟩, p := 501139, hp := Block41472.hp501139, r := 474880, t := 384686, hrt := by decide, hc1 := Block41472.hc1501139, hpExp := Block41472.hpExp501139, ht := by decide },
  { original := ⟨41521, by norm_num⟩, p := 501173, hp := Block41472.hp501173, r := 156395, t := 131359, hrt := by decide, hc1 := Block41472.hc1501173, hpExp := Block41472.hpExp501173, ht := by decide },
  { original := ⟨41522, by norm_num⟩, p := 501187, hp := Block41472.hp501187, r := 317137, t := 39030, hrt := by decide, hc1 := Block41472.hc1501187, hpExp := Block41472.hpExp501187, ht := by decide },
  { original := ⟨41523, by norm_num⟩, p := 501197, hp := Block41472.hp501197, r := 469854, t := 210571, hrt := by decide, hc1 := Block41472.hc1501197, hpExp := Block41472.hpExp501197, ht := by decide },
  { original := ⟨41524, by norm_num⟩, p := 501203, hp := Block41472.hp501203, r := 316204, t := 270395, hrt := by decide, hc1 := Block41472.hc1501203, hpExp := Block41472.hpExp501203, ht := by decide },
  { original := ⟨41525, by norm_num⟩, p := 501217, hp := Block41472.hp501217, r := 10154, t := 330853, hrt := by decide, hc1 := Block41472.hc1501217, hpExp := Block41472.hpExp501217, ht := by decide },
  { original := ⟨41526, by norm_num⟩, p := 501233, hp := Block41472.hp501233, r := 467973, t := 448796, hrt := by decide, hc1 := Block41472.hc1501233, hpExp := Block41472.hpExp501233, ht := by decide },
  { original := ⟨41527, by norm_num⟩, p := 501257, hp := Block41472.hp501257, r := 249381, t := 13952, hrt := by decide, hc1 := Block41472.hc1501257, hpExp := Block41472.hpExp501257, ht := by decide },
  { original := ⟨41528, by norm_num⟩, p := 501257, hp := Block41472.hp501257, r := 350128, t := 124984, hrt := by decide, hc1 := Block41472.hc1501257, hpExp := Block41472.hpExp501257, ht := by decide },
  { original := ⟨41529, by norm_num⟩, p := 501257, hp := Block41472.hp501257, r := 471709, t := 362321, hrt := by decide, hc1 := Block41472.hc1501257, hpExp := Block41472.hpExp501257, ht := by decide },
  { original := ⟨41530, by norm_num⟩, p := 501271, hp := Block41472.hp501271, r := 198056, t := 114104, hrt := by decide, hc1 := Block41472.hc1501271, hpExp := Block41472.hpExp501271, ht := by decide },
  { original := ⟨41531, by norm_num⟩, p := 501287, hp := Block41472.hp501287, r := 266350, t := 438786, hrt := by decide, hc1 := Block41472.hc1501287, hpExp := Block41472.hpExp501287, ht := by decide },
  { original := ⟨41532, by norm_num⟩, p := 501317, hp := Block41472.hp501317, r := 493, t := 113169, hrt := by decide, hc1 := Block41472.hc1501317, hpExp := Block41472.hpExp501317, ht := by decide },
  { original := ⟨41533, by norm_num⟩, p := 501317, hp := Block41472.hp501317, r := 120971, t := 427273, hrt := by decide, hc1 := Block41472.hc1501317, hpExp := Block41472.hpExp501317, ht := by decide },
  { original := ⟨41534, by norm_num⟩, p := 501317, hp := Block41472.hp501317, r := 362899, t := 462192, hrt := by decide, hc1 := Block41472.hc1501317, hpExp := Block41472.hpExp501317, ht := by decide },
  { original := ⟨41535, by norm_num⟩, p := 501367, hp := Block41472.hp501367, r := 41296, t := 341949, hrt := by decide, hc1 := Block41472.hc1501367, hpExp := Block41472.hpExp501367, ht := by decide },
  { original := ⟨41536, by norm_num⟩, p := 501367, hp := Block41472.hp501367, r := 59628, t := 174467, hrt := by decide, hc1 := Block41472.hc1501367, hpExp := Block41472.hpExp501367, ht := by decide },
  { original := ⟨41537, by norm_num⟩, p := 501367, hp := Block41472.hp501367, r := 345583, t := 486318, hrt := by decide, hc1 := Block41472.hc1501367, hpExp := Block41472.hpExp501367, ht := by decide },
  { original := ⟨41538, by norm_num⟩, p := 501383, hp := Block41472.hp501383, r := 134806, t := 3957, hrt := by decide, hc1 := Block41472.hc1501383, hpExp := Block41472.hpExp501383, ht := by decide },
  { original := ⟨41539, by norm_num⟩, p := 501383, hp := Block41472.hp501383, r := 399755, t := 435480, hrt := by decide, hc1 := Block41472.hc1501383, hpExp := Block41472.hpExp501383, ht := by decide },
  { original := ⟨41540, by norm_num⟩, p := 501383, hp := Block41472.hp501383, r := 440570, t := 61946, hrt := by decide, hc1 := Block41472.hc1501383, hpExp := Block41472.hpExp501383, ht := by decide },
  { original := ⟨41541, by norm_num⟩, p := 501401, hp := Block41472.hp501401, r := 165184, t := 176119, hrt := by decide, hc1 := Block41472.hc1501401, hpExp := Block41472.hpExp501401, ht := by decide },
  { original := ⟨41542, by norm_num⟩, p := 501451, hp := Block41472.hp501451, r := 315810, t := 307085, hrt := by decide, hc1 := Block41472.hc1501451, hpExp := Block41472.hpExp501451, ht := by decide },
  { original := ⟨41543, by norm_num⟩, p := 501463, hp := Block41472.hp501463, r := 133316, t := 215822, hrt := by decide, hc1 := Block41472.hc1501463, hpExp := Block41472.hpExp501463, ht := by decide },
  { original := ⟨41544, by norm_num⟩, p := 501493, hp := Block41472.hp501493, r := 29863, t := 136406, hrt := by decide, hc1 := Block41472.hc1501493, hpExp := Block41472.hpExp501493, ht := by decide },
  { original := ⟨41545, by norm_num⟩, p := 501503, hp := Block41472.hp501503, r := 368939, t := 150485, hrt := by decide, hc1 := Block41472.hc1501503, hpExp := Block41472.hpExp501503, ht := by decide },
  { original := ⟨41546, by norm_num⟩, p := 501503, hp := Block41472.hp501503, r := 402310, t := 491426, hrt := by decide, hc1 := Block41472.hc1501503, hpExp := Block41472.hpExp501503, ht := by decide },
  { original := ⟨41547, by norm_num⟩, p := 501503, hp := Block41472.hp501503, r := 412472, t := 361095, hrt := by decide, hc1 := Block41472.hc1501503, hpExp := Block41472.hpExp501503, ht := by decide },
  { original := ⟨41548, by norm_num⟩, p := 501563, hp := Block41472.hp501563, r := 55945, t := 229263, hrt := by decide, hc1 := Block41472.hc1501563, hpExp := Block41472.hpExp501563, ht := by decide },
  { original := ⟨41549, by norm_num⟩, p := 501563, hp := Block41472.hp501563, r := 248498, t := 21251, hrt := by decide, hc1 := Block41472.hc1501563, hpExp := Block41472.hpExp501563, ht := by decide },
  { original := ⟨41550, by norm_num⟩, p := 501563, hp := Block41472.hp501563, r := 456271, t := 251049, hrt := by decide, hc1 := Block41472.hc1501563, hpExp := Block41472.hpExp501563, ht := by decide },
  { original := ⟨41551, by norm_num⟩, p := 501577, hp := Block41472.hp501577, r := 65920, t := 112699, hrt := by decide, hc1 := Block41472.hc1501577, hpExp := Block41472.hpExp501577, ht := by decide },
  { original := ⟨41552, by norm_num⟩, p := 501577, hp := Block41472.hp501577, r := 352049, t := 2683, hrt := by decide, hc1 := Block41472.hc1501577, hpExp := Block41472.hpExp501577, ht := by decide },
  { original := ⟨41553, by norm_num⟩, p := 501577, hp := Block41472.hp501577, r := 434324, t := 386195, hrt := by decide, hc1 := Block41472.hc1501577, hpExp := Block41472.hpExp501577, ht := by decide },
  { original := ⟨41554, by norm_num⟩, p := 501601, hp := Block41472.hp501601, r := 248015, t := 332323, hrt := by decide, hc1 := Block41472.hc1501601, hpExp := Block41472.hpExp501601, ht := by decide },
  { original := ⟨41555, by norm_num⟩, p := 501617, hp := Block41472.hp501617, r := 51191, t := 292168, hrt := by decide, hc1 := Block41472.hc1501617, hpExp := Block41472.hpExp501617, ht := by decide },
  { original := ⟨41556, by norm_num⟩, p := 501617, hp := Block41472.hp501617, r := 250472, t := 86513, hrt := by decide, hc1 := Block41472.hc1501617, hpExp := Block41472.hpExp501617, ht := by decide },
  { original := ⟨41557, by norm_num⟩, p := 501617, hp := Block41472.hp501617, r := 396341, t := 122936, hrt := by decide, hc1 := Block41472.hc1501617, hpExp := Block41472.hpExp501617, ht := by decide },
  { original := ⟨41558, by norm_num⟩, p := 501623, hp := Block41472.hp501623, r := 182312, t := 114873, hrt := by decide, hc1 := Block41472.hc1501623, hpExp := Block41472.hpExp501623, ht := by decide },
  { original := ⟨41559, by norm_num⟩, p := 501637, hp := Block41472.hp501637, r := 395951, t := 172212, hrt := by decide, hc1 := Block41472.hc1501637, hpExp := Block41472.hpExp501637, ht := by decide },
  { original := ⟨41560, by norm_num⟩, p := 501691, hp := Block41472.hp501691, r := 295416, t := 249092, hrt := by decide, hc1 := Block41472.hc1501691, hpExp := Block41472.hpExp501691, ht := by decide },
  { original := ⟨41561, by norm_num⟩, p := 501703, hp := Block41472.hp501703, r := 461912, t := 95861, hrt := by decide, hc1 := Block41472.hc1501703, hpExp := Block41472.hpExp501703, ht := by decide },
  { original := ⟨41562, by norm_num⟩, p := 501707, hp := Block41472.hp501707, r := 398938, t := 98946, hrt := by decide, hc1 := Block41472.hc1501707, hpExp := Block41472.hpExp501707, ht := by decide },
  { original := ⟨41563, by norm_num⟩, p := 501719, hp := Block41472.hp501719, r := 101807, t := 461516, hrt := by decide, hc1 := Block41472.hc1501719, hpExp := Block41472.hpExp501719, ht := by decide },
  { original := ⟨41564, by norm_num⟩, p := 501731, hp := Block41472.hp501731, r := 174756, t := 415082, hrt := by decide, hc1 := Block41472.hc1501731, hpExp := Block41472.hpExp501731, ht := by decide },
  { original := ⟨41565, by norm_num⟩, p := 501769, hp := Block41472.hp501769, r := 144798, t := 244926, hrt := by decide, hc1 := Block41472.hc1501769, hpExp := Block41472.hpExp501769, ht := by decide },
  { original := ⟨41566, by norm_num⟩, p := 501769, hp := Block41472.hp501769, r := 237524, t := 290793, hrt := by decide, hc1 := Block41472.hc1501769, hpExp := Block41472.hpExp501769, ht := by decide },
  { original := ⟨41567, by norm_num⟩, p := 501769, hp := Block41472.hp501769, r := 494738, t := 467819, hrt := by decide, hc1 := Block41472.hc1501769, hpExp := Block41472.hpExp501769, ht := by decide },
  { original := ⟨41568, by norm_num⟩, p := 501803, hp := Block41472.hp501803, r := 89577, t := 447331, hrt := by decide, hc1 := Block41472.hc1501803, hpExp := Block41472.hpExp501803, ht := by decide },
  { original := ⟨41569, by norm_num⟩, p := 501803, hp := Block41472.hp501803, r := 130399, t := 92624, hrt := by decide, hc1 := Block41472.hc1501803, hpExp := Block41472.hpExp501803, ht := by decide },
  { original := ⟨41570, by norm_num⟩, p := 501803, hp := Block41472.hp501803, r := 362242, t := 463651, hrt := by decide, hc1 := Block41472.hc1501803, hpExp := Block41472.hpExp501803, ht := by decide },
  { original := ⟨41571, by norm_num⟩, p := 501817, hp := Block41472.hp501817, r := 102816, t := 259623, hrt := by decide, hc1 := Block41472.hc1501817, hpExp := Block41472.hpExp501817, ht := by decide },
  { original := ⟨41572, by norm_num⟩, p := 501817, hp := Block41472.hp501817, r := 263550, t := 449833, hrt := by decide, hc1 := Block41472.hc1501817, hpExp := Block41472.hpExp501817, ht := by decide },
  { original := ⟨41573, by norm_num⟩, p := 501817, hp := Block41472.hp501817, r := 315795, t := 294178, hrt := by decide, hc1 := Block41472.hc1501817, hpExp := Block41472.hpExp501817, ht := by decide },
  { original := ⟨41574, by norm_num⟩, p := 501821, hp := Block41472.hp501821, r := 13487, t := 310009, hrt := by decide, hc1 := Block41472.hc1501821, hpExp := Block41472.hpExp501821, ht := by decide },
  { original := ⟨41575, by norm_num⟩, p := 501827, hp := Block41472.hp501827, r := 437626, t := 441216, hrt := by decide, hc1 := Block41472.hc1501827, hpExp := Block41472.hpExp501827, ht := by decide },
  { original := ⟨41576, by norm_num⟩, p := 501841, hp := Block41472.hp501841, r := 16434, t := 78323, hrt := by decide, hc1 := Block41472.hc1501841, hpExp := Block41472.hpExp501841, ht := by decide },
  { original := ⟨41577, by norm_num⟩, p := 501889, hp := Block41472.hp501889, r := 174721, t := 257350, hrt := by decide, hc1 := Block41472.hc1501889, hpExp := Block41472.hpExp501889, ht := by decide },
  { original := ⟨41578, by norm_num⟩, p := 501931, hp := Block41472.hp501931, r := 147591, t := 24811, hrt := by decide, hc1 := Block41472.hc1501931, hpExp := Block41472.hpExp501931, ht := by decide },
  { original := ⟨41579, by norm_num⟩, p := 501931, hp := Block41472.hp501931, r := 168906, t := 393954, hrt := by decide, hc1 := Block41472.hc1501931, hpExp := Block41472.hpExp501931, ht := by decide },
  { original := ⟨41580, by norm_num⟩, p := 501931, hp := Block41472.hp501931, r := 291459, t := 83166, hrt := by decide, hc1 := Block41472.hc1501931, hpExp := Block41472.hpExp501931, ht := by decide },
  { original := ⟨41581, by norm_num⟩, p := 501947, hp := Block41472.hp501947, r := 35117, t := 251512, hrt := by decide, hc1 := Block41472.hc1501947, hpExp := Block41472.hpExp501947, ht := by decide },
  { original := ⟨41582, by norm_num⟩, p := 501947, hp := Block41472.hp501947, r := 376176, t := 112641, hrt := by decide, hc1 := Block41472.hc1501947, hpExp := Block41472.hpExp501947, ht := by decide },
  { original := ⟨41583, by norm_num⟩, p := 501947, hp := Block41472.hp501947, r := 464204, t := 137794, hrt := by decide, hc1 := Block41472.hc1501947, hpExp := Block41472.hpExp501947, ht := by decide },
  { original := ⟨41584, by norm_num⟩, p := 501953, hp := Block41472.hp501953, r := 448328, t := 244667, hrt := by decide, hc1 := Block41472.hc1501953, hpExp := Block41472.hpExp501953, ht := by decide },
  { original := ⟨41585, by norm_num⟩, p := 501967, hp := Block41472.hp501967, r := 210589, t := 360831, hrt := by decide, hc1 := Block41472.hc1501967, hpExp := Block41472.hpExp501967, ht := by decide },
  { original := ⟨41586, by norm_num⟩, p := 501971, hp := Block41472.hp501971, r := 26466, t := 30421, hrt := by decide, hc1 := Block41472.hc1501971, hpExp := Block41472.hpExp501971, ht := by decide },
  { original := ⟨41587, by norm_num⟩, p := 501997, hp := Block41472.hp501997, r := 494221, t := 15781, hrt := by decide, hc1 := Block41472.hc1501997, hpExp := Block41472.hpExp501997, ht := by decide },
  { original := ⟨41588, by norm_num⟩, p := 502001, hp := Block41472.hp502001, r := 361551, t := 37809, hrt := by decide, hc1 := Block41472.hc1502001, hpExp := Block41472.hpExp502001, ht := by decide },
  { original := ⟨41589, by norm_num⟩, p := 502013, hp := Block41472.hp502013, r := 355212, t := 169203, hrt := by decide, hc1 := Block41472.hc1502013, hpExp := Block41472.hpExp502013, ht := by decide },
  { original := ⟨41590, by norm_num⟩, p := 502057, hp := Block41472.hp502057, r := 296036, t := 11463, hrt := by decide, hc1 := Block41472.hc1502057, hpExp := Block41472.hpExp502057, ht := by decide },
  { original := ⟨41591, by norm_num⟩, p := 502057, hp := Block41472.hp502057, r := 463898, t := 474777, hrt := by decide, hc1 := Block41472.hc1502057, hpExp := Block41472.hpExp502057, ht := by decide },
  { original := ⟨41592, by norm_num⟩, p := 502057, hp := Block41472.hp502057, r := 500747, t := 15817, hrt := by decide, hc1 := Block41472.hc1502057, hpExp := Block41472.hpExp502057, ht := by decide },
  { original := ⟨41593, by norm_num⟩, p := 502079, hp := Block41472.hp502079, r := 254432, t := 285953, hrt := by decide, hc1 := Block41472.hc1502079, hpExp := Block41472.hpExp502079, ht := by decide },
  { original := ⟨41594, by norm_num⟩, p := 502081, hp := Block41472.hp502081, r := 304643, t := 486968, hrt := by decide, hc1 := Block41472.hc1502081, hpExp := Block41472.hpExp502081, ht := by decide },
  { original := ⟨41595, by norm_num⟩, p := 502087, hp := Block41472.hp502087, r := 137791, t := 237133, hrt := by decide, hc1 := Block41472.hc1502087, hpExp := Block41472.hpExp502087, ht := by decide },
  { original := ⟨41596, by norm_num⟩, p := 502087, hp := Block41472.hp502087, r := 165453, t := 486014, hrt := by decide, hc1 := Block41472.hc1502087, hpExp := Block41472.hpExp502087, ht := by decide },
  { original := ⟨41597, by norm_num⟩, p := 502087, hp := Block41472.hp502087, r := 431080, t := 281027, hrt := by decide, hc1 := Block41472.hc1502087, hpExp := Block41472.hpExp502087, ht := by decide },
  { original := ⟨41598, by norm_num⟩, p := 502093, hp := Block41472.hp502093, r := 62048, t := 280473, hrt := by decide, hc1 := Block41472.hc1502093, hpExp := Block41472.hpExp502093, ht := by decide },
  { original := ⟨41599, by norm_num⟩, p := 502093, hp := Block41472.hp502093, r := 355152, t := 105479, hrt := by decide, hc1 := Block41472.hc1502093, hpExp := Block41472.hpExp502093, ht := by decide },
  { original := ⟨41600, by norm_num⟩, p := 502093, hp := Block41472.hp502093, r := 483910, t := 116141, hrt := by decide, hc1 := Block41472.hc1502093, hpExp := Block41472.hpExp502093, ht := by decide },
  { original := ⟨41601, by norm_num⟩, p := 502141, hp := Block41472.hp502141, r := 54853, t := 6195, hrt := by decide, hc1 := Block41472.hc1502141, hpExp := Block41472.hpExp502141, ht := by decide },
  { original := ⟨41602, by norm_num⟩, p := 502181, hp := Block41472.hp502181, r := 180330, t := 248069, hrt := by decide, hc1 := Block41472.hc1502181, hpExp := Block41472.hpExp502181, ht := by decide },
  { original := ⟨41603, by norm_num⟩, p := 502217, hp := Block41472.hp502217, r := 23362, t := 368910, hrt := by decide, hc1 := Block41472.hc1502217, hpExp := Block41472.hpExp502217, ht := by decide },
  { original := ⟨41604, by norm_num⟩, p := 502217, hp := Block41472.hp502217, r := 70638, t := 328025, hrt := by decide, hc1 := Block41472.hc1502217, hpExp := Block41472.hpExp502217, ht := by decide },
  { original := ⟨41605, by norm_num⟩, p := 502217, hp := Block41472.hp502217, r := 118903, t := 307499, hrt := by decide, hc1 := Block41472.hc1502217, hpExp := Block41472.hpExp502217, ht := by decide },
  { original := ⟨41606, by norm_num⟩, p := 502247, hp := Block41472.hp502247, r := 130136, t := 208911, hrt := by decide, hc1 := Block41472.hc1502247, hpExp := Block41472.hpExp502247, ht := by decide },
  { original := ⟨41607, by norm_num⟩, p := 502259, hp := Block41472.hp502259, r := 190669, t := 487235, hrt := by decide, hc1 := Block41472.hc1502259, hpExp := Block41472.hpExp502259, ht := by decide },
  { original := ⟨41608, by norm_num⟩, p := 502261, hp := Block41472.hp502261, r := 4161, t := 66613, hrt := by decide, hc1 := Block41472.hc1502261, hpExp := Block41472.hpExp502261, ht := by decide },
  { original := ⟨41609, by norm_num⟩, p := 502261, hp := Block41472.hp502261, r := 332038, t := 74160, hrt := by decide, hc1 := Block41472.hc1502261, hpExp := Block41472.hpExp502261, ht := by decide },
  { original := ⟨41610, by norm_num⟩, p := 502261, hp := Block41472.hp502261, r := 445328, t := 361488, hrt := by decide, hc1 := Block41472.hc1502261, hpExp := Block41472.hpExp502261, ht := by decide },
  { original := ⟨41611, by norm_num⟩, p := 502277, hp := Block41472.hp502277, r := 345308, t := 140908, hrt := by decide, hc1 := Block41472.hc1502277, hpExp := Block41472.hpExp502277, ht := by decide },
  { original := ⟨41612, by norm_num⟩, p := 502339, hp := Block41472.hp502339, r := 389728, t := 425787, hrt := by decide, hc1 := Block41472.hc1502339, hpExp := Block41472.hpExp502339, ht := by decide },
  { original := ⟨41613, by norm_num⟩, p := 502393, hp := Block41472.hp502393, r := 341107, t := 100037, hrt := by decide, hc1 := Block41472.hc1502393, hpExp := Block41472.hpExp502393, ht := by decide },
  { original := ⟨41614, by norm_num⟩, p := 502421, hp := Block41472.hp502421, r := 243922, t := 247343, hrt := by decide, hc1 := Block41472.hc1502421, hpExp := Block41472.hpExp502421, ht := by decide },
  { original := ⟨41615, by norm_num⟩, p := 502451, hp := Block41472.hp502451, r := 313114, t := 431708, hrt := by decide, hc1 := Block41472.hc1502451, hpExp := Block41472.hpExp502451, ht := by decide },
  { original := ⟨41616, by norm_num⟩, p := 502507, hp := Block41472.hp502507, r := 470216, t := 469663, hrt := by decide, hc1 := Block41472.hc1502507, hpExp := Block41472.hpExp502507, ht := by decide },
  { original := ⟨41617, by norm_num⟩, p := 502517, hp := Block41472.hp502517, r := 345974, t := 241179, hrt := by decide, hc1 := Block41472.hc1502517, hpExp := Block41472.hpExp502517, ht := by decide },
  { original := ⟨41618, by norm_num⟩, p := 502543, hp := Block41472.hp502543, r := 421703, t := 379778, hrt := by decide, hc1 := Block41472.hc1502543, hpExp := Block41472.hpExp502543, ht := by decide },
  { original := ⟨41619, by norm_num⟩, p := 502549, hp := Block41472.hp502549, r := 151897, t := 284945, hrt := by decide, hc1 := Block41472.hc1502549, hpExp := Block41472.hpExp502549, ht := by decide },
  { original := ⟨41620, by norm_num⟩, p := 502553, hp := Block41472.hp502553, r := 172694, t := 129438, hrt := by decide, hc1 := Block41472.hc1502553, hpExp := Block41472.hpExp502553, ht := by decide },
  { original := ⟨41621, by norm_num⟩, p := 502591, hp := Block41472.hp502591, r := 134950, t := 258772, hrt := by decide, hc1 := Block41472.hc1502591, hpExp := Block41472.hpExp502591, ht := by decide },
  { original := ⟨41622, by norm_num⟩, p := 502591, hp := Block41472.hp502591, r := 210173, t := 402837, hrt := by decide, hc1 := Block41472.hc1502591, hpExp := Block41472.hpExp502591, ht := by decide },
  { original := ⟨41623, by norm_num⟩, p := 502591, hp := Block41472.hp502591, r := 357976, t := 343573, hrt := by decide, hc1 := Block41472.hc1502591, hpExp := Block41472.hpExp502591, ht := by decide },
  { original := ⟨41624, by norm_num⟩, p := 502597, hp := Block41472.hp502597, r := 470974, t := 306546, hrt := by decide, hc1 := Block41472.hc1502597, hpExp := Block41472.hpExp502597, ht := by decide },
  { original := ⟨41625, by norm_num⟩, p := 502631, hp := Block41472.hp502631, r := 91458, t := 250577, hrt := by decide, hc1 := Block41472.hc1502631, hpExp := Block41472.hpExp502631, ht := by decide },
  { original := ⟨41626, by norm_num⟩, p := 502633, hp := Block41472.hp502633, r := 69389, t := 73151, hrt := by decide, hc1 := Block41472.hc1502633, hpExp := Block41472.hpExp502633, ht := by decide },
  { original := ⟨41627, by norm_num⟩, p := 502651, hp := Block41472.hp502651, r := 320556, t := 133774, hrt := by decide, hc1 := Block41472.hc1502651, hpExp := Block41472.hpExp502651, ht := by decide },
  { original := ⟨41628, by norm_num⟩, p := 502669, hp := Block41472.hp502669, r := 241631, t := 290978, hrt := by decide, hc1 := Block41472.hc1502669, hpExp := Block41472.hpExp502669, ht := by decide },
  { original := ⟨41629, by norm_num⟩, p := 502687, hp := Block41472.hp502687, r := 464438, t := 416182, hrt := by decide, hc1 := Block41472.hc1502687, hpExp := Block41472.hpExp502687, ht := by decide },
  { original := ⟨41630, by norm_num⟩, p := 502699, hp := Block41472.hp502699, r := 189543, t := 454063, hrt := by decide, hc1 := Block41472.hc1502699, hpExp := Block41472.hpExp502699, ht := by decide },
  { original := ⟨41631, by norm_num⟩, p := 502703, hp := Block41472.hp502703, r := 33997, t := 352016, hrt := by decide, hc1 := Block41472.hc1502703, hpExp := Block41472.hpExp502703, ht := by decide },
  { original := ⟨41632, by norm_num⟩, p := 502703, hp := Block41472.hp502703, r := 325847, t := 226104, hrt := by decide, hc1 := Block41472.hc1502703, hpExp := Block41472.hpExp502703, ht := by decide },
  { original := ⟨41633, by norm_num⟩, p := 502703, hp := Block41472.hp502703, r := 368892, t := 427286, hrt := by decide, hc1 := Block41472.hc1502703, hpExp := Block41472.hpExp502703, ht := by decide },
  { original := ⟨41634, by norm_num⟩, p := 502717, hp := Block41472.hp502717, r := 19725, t := 185136, hrt := by decide, hc1 := Block41472.hc1502717, hpExp := Block41472.hpExp502717, ht := by decide },
  { original := ⟨41635, by norm_num⟩, p := 502769, hp := Block41472.hp502769, r := 422849, t := 10193, hrt := by decide, hc1 := Block41472.hc1502769, hpExp := Block41472.hpExp502769, ht := by decide },
  { original := ⟨41636, by norm_num⟩, p := 502771, hp := Block41472.hp502771, r := 404312, t := 347351, hrt := by decide, hc1 := Block41472.hc1502771, hpExp := Block41472.hpExp502771, ht := by decide },
  { original := ⟨41637, by norm_num⟩, p := 502781, hp := Block41472.hp502781, r := 214222, t := 454389, hrt := by decide, hc1 := Block41472.hc1502781, hpExp := Block41472.hpExp502781, ht := by decide },
  { original := ⟨41638, by norm_num⟩, p := 502829, hp := Block41472.hp502829, r := 81971, t := 440354, hrt := by decide, hc1 := Block41472.hc1502829, hpExp := Block41472.hpExp502829, ht := by decide },
  { original := ⟨41639, by norm_num⟩, p := 502841, hp := Block41472.hp502841, r := 217876, t := 296310, hrt := by decide, hc1 := Block41472.hc1502841, hpExp := Block41472.hpExp502841, ht := by decide },
  { original := ⟨41640, by norm_num⟩, p := 502861, hp := Block41472.hp502861, r := 56436, t := 51824, hrt := by decide, hc1 := Block41472.hc1502861, hpExp := Block41472.hpExp502861, ht := by decide },
  { original := ⟨41641, by norm_num⟩, p := 502861, hp := Block41472.hp502861, r := 74341, t := 358645, hrt := by decide, hc1 := Block41472.hc1502861, hpExp := Block41472.hpExp502861, ht := by decide },
  { original := ⟨41642, by norm_num⟩, p := 502861, hp := Block41472.hp502861, r := 222540, t := 92392, hrt := by decide, hc1 := Block41472.hc1502861, hpExp := Block41472.hpExp502861, ht := by decide },
  { original := ⟨41643, by norm_num⟩, p := 502883, hp := Block41472.hp502883, r := 24811, t := 101152, hrt := by decide, hc1 := Block41472.hc1502883, hpExp := Block41472.hpExp502883, ht := by decide },
  { original := ⟨41644, by norm_num⟩, p := 502883, hp := Block41472.hp502883, r := 274522, t := 136636, hrt := by decide, hc1 := Block41472.hc1502883, hpExp := Block41472.hpExp502883, ht := by decide },
  { original := ⟨41645, by norm_num⟩, p := 502883, hp := Block41472.hp502883, r := 310809, t := 265095, hrt := by decide, hc1 := Block41472.hc1502883, hpExp := Block41472.hpExp502883, ht := by decide },
  { original := ⟨41646, by norm_num⟩, p := 502937, hp := Block41472.hp502937, r := 805, t := 128496, hrt := by decide, hc1 := Block41472.hc1502937, hpExp := Block41472.hpExp502937, ht := by decide },
  { original := ⟨41647, by norm_num⟩, p := 502961, hp := Block41472.hp502961, r := 36748, t := 208040, hrt := by decide, hc1 := Block41472.hc1502961, hpExp := Block41472.hpExp502961, ht := by decide },
  { original := ⟨41648, by norm_num⟩, p := 503003, hp := Block41472.hp503003, r := 124662, t := 261694, hrt := by decide, hc1 := Block41472.hc1503003, hpExp := Block41472.hpExp503003, ht := by decide },
  { original := ⟨41649, by norm_num⟩, p := 503017, hp := Block41472.hp503017, r := 27037, t := 374443, hrt := by decide, hc1 := Block41472.hc1503017, hpExp := Block41472.hpExp503017, ht := by decide },
  { original := ⟨41650, by norm_num⟩, p := 503017, hp := Block41472.hp503017, r := 258583, t := 42851, hrt := by decide, hc1 := Block41472.hc1503017, hpExp := Block41472.hpExp503017, ht := by decide },
  { original := ⟨41651, by norm_num⟩, p := 503017, hp := Block41472.hp503017, r := 418353, t := 85723, hrt := by decide, hc1 := Block41472.hc1503017, hpExp := Block41472.hpExp503017, ht := by decide },
  { original := ⟨41652, by norm_num⟩, p := 503039, hp := Block41472.hp503039, r := 350252, t := 200305, hrt := by decide, hc1 := Block41472.hc1503039, hpExp := Block41472.hpExp503039, ht := by decide },
  { original := ⟨41653, by norm_num⟩, p := 503053, hp := Block41472.hp503053, r := 473469, t := 421989, hrt := by decide, hc1 := Block41472.hc1503053, hpExp := Block41472.hpExp503053, ht := by decide },
  { original := ⟨41654, by norm_num⟩, p := 503077, hp := Block41472.hp503077, r := 302359, t := 272771, hrt := by decide, hc1 := Block41472.hc1503077, hpExp := Block41472.hpExp503077, ht := by decide },
  { original := ⟨41655, by norm_num⟩, p := 503131, hp := Block41472.hp503131, r := 143924, t := 257076, hrt := by decide, hc1 := Block41472.hc1503131, hpExp := Block41472.hpExp503131, ht := by decide },
  { original := ⟨41656, by norm_num⟩, p := 503197, hp := Block41472.hp503197, r := 83661, t := 445750, hrt := by decide, hc1 := Block41472.hc1503197, hpExp := Block41472.hpExp503197, ht := by decide },
  { original := ⟨41657, by norm_num⟩, p := 503197, hp := Block41472.hp503197, r := 234589, t := 64100, hrt := by decide, hc1 := Block41472.hc1503197, hpExp := Block41472.hpExp503197, ht := by decide },
  { original := ⟨41658, by norm_num⟩, p := 503197, hp := Block41472.hp503197, r := 417659, t := 496544, hrt := by decide, hc1 := Block41472.hc1503197, hpExp := Block41472.hpExp503197, ht := by decide },
  { original := ⟨41659, by norm_num⟩, p := 503207, hp := Block41472.hp503207, r := 28035, t := 1647, hrt := by decide, hc1 := Block41472.hc1503207, hpExp := Block41472.hpExp503207, ht := by decide },
  { original := ⟨41660, by norm_num⟩, p := 503213, hp := Block41472.hp503213, r := 385007, t := 502761, hrt := by decide, hc1 := Block41472.hc1503213, hpExp := Block41472.hpExp503213, ht := by decide },
  { original := ⟨41661, by norm_num⟩, p := 503227, hp := Block41472.hp503227, r := 493534, t := 283639, hrt := by decide, hc1 := Block41472.hc1503227, hpExp := Block41472.hpExp503227, ht := by decide },
  { original := ⟨41662, by norm_num⟩, p := 503231, hp := Block41472.hp503231, r := 242672, t := 54863, hrt := by decide, hc1 := Block41472.hc1503231, hpExp := Block41472.hpExp503231, ht := by decide },
  { original := ⟨41663, by norm_num⟩, p := 503267, hp := Block41472.hp503267, r := 212430, t := 292660, hrt := by decide, hc1 := Block41472.hc1503267, hpExp := Block41472.hpExp503267, ht := by decide },
  { original := ⟨41664, by norm_num⟩, p := 503287, hp := Block41472.hp503287, r := 111904, t := 381431, hrt := by decide, hc1 := Block41472.hc1503287, hpExp := Block41472.hpExp503287, ht := by decide },
  { original := ⟨41665, by norm_num⟩, p := 503287, hp := Block41472.hp503287, r := 312837, t := 12491, hrt := by decide, hc1 := Block41472.hc1503287, hpExp := Block41472.hpExp503287, ht := by decide },
  { original := ⟨41666, by norm_num⟩, p := 503287, hp := Block41472.hp503287, r := 452948, t := 109365, hrt := by decide, hc1 := Block41472.hc1503287, hpExp := Block41472.hpExp503287, ht := by decide },
  { original := ⟨41667, by norm_num⟩, p := 503297, hp := Block41472.hp503297, r := 250287, t := 417935, hrt := by decide, hc1 := Block41472.hc1503297, hpExp := Block41472.hpExp503297, ht := by decide },
  { original := ⟨41668, by norm_num⟩, p := 503303, hp := Block41472.hp503303, r := 169417, t := 191162, hrt := by decide, hc1 := Block41472.hc1503303, hpExp := Block41472.hpExp503303, ht := by decide },
  { original := ⟨41669, by norm_num⟩, p := 503339, hp := Block41472.hp503339, r := 4415, t := 200289, hrt := by decide, hc1 := Block41472.hc1503339, hpExp := Block41472.hpExp503339, ht := by decide },
  { original := ⟨41670, by norm_num⟩, p := 503339, hp := Block41472.hp503339, r := 343985, t := 135957, hrt := by decide, hc1 := Block41472.hc1503339, hpExp := Block41472.hpExp503339, ht := by decide },
  { original := ⟨41671, by norm_num⟩, p := 503339, hp := Block41472.hp503339, r := 367227, t := 167093, hrt := by decide, hc1 := Block41472.hc1503339, hpExp := Block41472.hpExp503339, ht := by decide },
  { original := ⟨41672, by norm_num⟩, p := 503351, hp := Block41472.hp503351, r := 459653, t := 281190, hrt := by decide, hc1 := Block41472.hc1503351, hpExp := Block41472.hpExp503351, ht := by decide },
  { original := ⟨41673, by norm_num⟩, p := 503389, hp := Block41472.hp503389, r := 125091, t := 187370, hrt := by decide, hc1 := Block41472.hc1503389, hpExp := Block41472.hpExp503389, ht := by decide },
  { original := ⟨41674, by norm_num⟩, p := 503407, hp := Block41472.hp503407, r := 28417, t := 177685, hrt := by decide, hc1 := Block41472.hc1503407, hpExp := Block41472.hpExp503407, ht := by decide },
  { original := ⟨41675, by norm_num⟩, p := 503407, hp := Block41472.hp503407, r := 218733, t := 356509, hrt := by decide, hc1 := Block41472.hc1503407, hpExp := Block41472.hpExp503407, ht := by decide },
  { original := ⟨41676, by norm_num⟩, p := 503407, hp := Block41472.hp503407, r := 435463, t := 472620, hrt := by decide, hc1 := Block41472.hc1503407, hpExp := Block41472.hpExp503407, ht := by decide },
  { original := ⟨41677, by norm_num⟩, p := 503413, hp := Block41472.hp503413, r := 440358, t := 125615, hrt := by decide, hc1 := Block41472.hc1503413, hpExp := Block41472.hpExp503413, ht := by decide },
  { original := ⟨41678, by norm_num⟩, p := 503413, hp := Block41472.hp503413, r := 455016, t := 435223, hrt := by decide, hc1 := Block41472.hc1503413, hpExp := Block41472.hpExp503413, ht := by decide },
  { original := ⟨41679, by norm_num⟩, p := 503413, hp := Block41472.hp503413, r := 474982, t := 445988, hrt := by decide, hc1 := Block41472.hc1503413, hpExp := Block41472.hpExp503413, ht := by decide },
  { original := ⟨41680, by norm_num⟩, p := 503423, hp := Block41472.hp503423, r := 463547, t := 465898, hrt := by decide, hc1 := Block41472.hc1503423, hpExp := Block41472.hpExp503423, ht := by decide },
  { original := ⟨41681, by norm_num⟩, p := 503431, hp := Block41472.hp503431, r := 39215, t := 463528, hrt := by decide, hc1 := Block41472.hc1503431, hpExp := Block41472.hpExp503431, ht := by decide },
  { original := ⟨41682, by norm_num⟩, p := 503431, hp := Block41472.hp503431, r := 76204, t := 382521, hrt := by decide, hc1 := Block41472.hc1503431, hpExp := Block41472.hpExp503431, ht := by decide },
  { original := ⟨41683, by norm_num⟩, p := 503431, hp := Block41472.hp503431, r := 303777, t := 160813, hrt := by decide, hc1 := Block41472.hc1503431, hpExp := Block41472.hpExp503431, ht := by decide },
  { original := ⟨41684, by norm_num⟩, p := 503483, hp := Block41472.hp503483, r := 499552, t := 214320, hrt := by decide, hc1 := Block41472.hc1503483, hpExp := Block41472.hpExp503483, ht := by decide },
  { original := ⟨41685, by norm_num⟩, p := 503501, hp := Block41472.hp503501, r := 358357, t := 393248, hrt := by decide, hc1 := Block41472.hc1503501, hpExp := Block41472.hpExp503501, ht := by decide },
  { original := ⟨41686, by norm_num⟩, p := 503593, hp := Block41472.hp503593, r := 249928, t := 252831, hrt := by decide, hc1 := Block41472.hc1503593, hpExp := Block41472.hpExp503593, ht := by decide },
  { original := ⟨41687, by norm_num⟩, p := 503599, hp := Block41472.hp503599, r := 321742, t := 210636, hrt := by decide, hc1 := Block41472.hc1503599, hpExp := Block41472.hpExp503599, ht := by decide },
  { original := ⟨41688, by norm_num⟩, p := 503611, hp := Block41472.hp503611, r := 50626, t := 365587, hrt := by decide, hc1 := Block41472.hc1503611, hpExp := Block41472.hpExp503611, ht := by decide },
  { original := ⟨41689, by norm_num⟩, p := 503621, hp := Block41472.hp503621, r := 161807, t := 272284, hrt := by decide, hc1 := Block41472.hc1503621, hpExp := Block41472.hpExp503621, ht := by decide },
  { original := ⟨41690, by norm_num⟩, p := 503653, hp := Block41472.hp503653, r := 109799, t := 231038, hrt := by decide, hc1 := Block41472.hc1503653, hpExp := Block41472.hpExp503653, ht := by decide },
  { original := ⟨41691, by norm_num⟩, p := 503653, hp := Block41472.hp503653, r := 219736, t := 399818, hrt := by decide, hc1 := Block41472.hc1503653, hpExp := Block41472.hpExp503653, ht := by decide },
  { original := ⟨41692, by norm_num⟩, p := 503653, hp := Block41472.hp503653, r := 386699, t := 376450, hrt := by decide, hc1 := Block41472.hc1503653, hpExp := Block41472.hpExp503653, ht := by decide },
  { original := ⟨41693, by norm_num⟩, p := 503717, hp := Block41472.hp503717, r := 354165, t := 119284, hrt := by decide, hc1 := Block41472.hc1503717, hpExp := Block41472.hpExp503717, ht := by decide },
  { original := ⟨41694, by norm_num⟩, p := 503743, hp := Block41472.hp503743, r := 389226, t := 223180, hrt := by decide, hc1 := Block41472.hc1503743, hpExp := Block41472.hpExp503743, ht := by decide },
  { original := ⟨41695, by norm_num⟩, p := 503753, hp := Block41472.hp503753, r := 21726, t := 170167, hrt := by decide, hc1 := Block41472.hc1503753, hpExp := Block41472.hpExp503753, ht := by decide },
  { original := ⟨41696, by norm_num⟩, p := 503753, hp := Block41472.hp503753, r := 62422, t := 47879, hrt := by decide, hc1 := Block41472.hc1503753, hpExp := Block41472.hpExp503753, ht := by decide },
  { original := ⟨41697, by norm_num⟩, p := 503753, hp := Block41472.hp503753, r := 280861, t := 285707, hrt := by decide, hc1 := Block41472.hc1503753, hpExp := Block41472.hpExp503753, ht := by decide },
  { original := ⟨41698, by norm_num⟩, p := 503771, hp := Block41472.hp503771, r := 470685, t := 190714, hrt := by decide, hc1 := Block41472.hc1503771, hpExp := Block41472.hpExp503771, ht := by decide },
  { original := ⟨41699, by norm_num⟩, p := 503777, hp := Block41472.hp503777, r := 270144, t := 363787, hrt := by decide, hc1 := Block41472.hc1503777, hpExp := Block41472.hpExp503777, ht := by decide },
  { original := ⟨41700, by norm_num⟩, p := 503777, hp := Block41472.hp503777, r := 333843, t := 432727, hrt := by decide, hc1 := Block41472.hc1503777, hpExp := Block41472.hpExp503777, ht := by decide },
  { original := ⟨41701, by norm_num⟩, p := 503777, hp := Block41472.hp503777, r := 349176, t := 211040, hrt := by decide, hc1 := Block41472.hc1503777, hpExp := Block41472.hpExp503777, ht := by decide },
  { original := ⟨41702, by norm_num⟩, p := 503779, hp := Block41472.hp503779, r := 417266, t := 222061, hrt := by decide, hc1 := Block41472.hc1503779, hpExp := Block41472.hpExp503779, ht := by decide },
  { original := ⟨41703, by norm_num⟩, p := 503803, hp := Block41472.hp503803, r := 83398, t := 182503, hrt := by decide, hc1 := Block41472.hc1503803, hpExp := Block41472.hpExp503803, ht := by decide },
  { original := ⟨41704, by norm_num⟩, p := 503827, hp := Block41472.hp503827, r := 283285, t := 99612, hrt := by decide, hc1 := Block41472.hc1503827, hpExp := Block41472.hpExp503827, ht := by decide },
  { original := ⟨41705, by norm_num⟩, p := 503851, hp := Block41472.hp503851, r := 4062, t := 333420, hrt := by decide, hc1 := Block41472.hc1503851, hpExp := Block41472.hpExp503851, ht := by decide },
  { original := ⟨41706, by norm_num⟩, p := 503851, hp := Block41472.hp503851, r := 17910, t := 159490, hrt := by decide, hc1 := Block41472.hc1503851, hpExp := Block41472.hpExp503851, ht := by decide },
  { original := ⟨41707, by norm_num⟩, p := 503851, hp := Block41472.hp503851, r := 369707, t := 10941, hrt := by decide, hc1 := Block41472.hc1503851, hpExp := Block41472.hpExp503851, ht := by decide },
  { original := ⟨41708, by norm_num⟩, p := 503857, hp := Block41472.hp503857, r := 15362, t := 202271, hrt := by decide, hc1 := Block41472.hc1503857, hpExp := Block41472.hpExp503857, ht := by decide },
  { original := ⟨41709, by norm_num⟩, p := 503879, hp := Block41472.hp503879, r := 276590, t := 481813, hrt := by decide, hc1 := Block41472.hc1503879, hpExp := Block41472.hpExp503879, ht := by decide },
  { original := ⟨41710, by norm_num⟩, p := 503879, hp := Block41472.hp503879, r := 428438, t := 486057, hrt := by decide, hc1 := Block41472.hc1503879, hpExp := Block41472.hpExp503879, ht := by decide },
  { original := ⟨41711, by norm_num⟩, p := 503879, hp := Block41472.hp503879, r := 500075, t := 39888, hrt := by decide, hc1 := Block41472.hc1503879, hpExp := Block41472.hpExp503879, ht := by decide },
  { original := ⟨41712, by norm_num⟩, p := 503911, hp := Block41472.hp503911, r := 38974, t := 206504, hrt := by decide, hc1 := Block41472.hc1503911, hpExp := Block41472.hpExp503911, ht := by decide },
  { original := ⟨41713, by norm_num⟩, p := 503929, hp := Block41472.hp503929, r := 421705, t := 430971, hrt := by decide, hc1 := Block41472.hc1503929, hpExp := Block41472.hpExp503929, ht := by decide },
  { original := ⟨41714, by norm_num⟩, p := 503939, hp := Block41472.hp503939, r := 172202, t := 259574, hrt := by decide, hc1 := Block41472.hc1503939, hpExp := Block41472.hpExp503939, ht := by decide },
  { original := ⟨41715, by norm_num⟩, p := 503959, hp := Block41472.hp503959, r := 221495, t := 498954, hrt := by decide, hc1 := Block41472.hc1503959, hpExp := Block41472.hpExp503959, ht := by decide },
  { original := ⟨41716, by norm_num⟩, p := 503963, hp := Block41472.hp503963, r := 197485, t := 105481, hrt := by decide, hc1 := Block41472.hc1503963, hpExp := Block41472.hpExp503963, ht := by decide },
  { original := ⟨41717, by norm_num⟩, p := 503969, hp := Block41472.hp503969, r := 118917, t := 58960, hrt := by decide, hc1 := Block41472.hc1503969, hpExp := Block41472.hpExp503969, ht := by decide },
  { original := ⟨41718, by norm_num⟩, p := 503983, hp := Block41472.hp503983, r := 116277, t := 197530, hrt := by decide, hc1 := Block41472.hc1503983, hpExp := Block41472.hpExp503983, ht := by decide },
  { original := ⟨41719, by norm_num⟩, p := 503983, hp := Block41472.hp503983, r := 421054, t := 343752, hrt := by decide, hc1 := Block41472.hc1503983, hpExp := Block41472.hpExp503983, ht := by decide },
  { original := ⟨41720, by norm_num⟩, p := 503983, hp := Block41472.hp503983, r := 429021, t := 466684, hrt := by decide, hc1 := Block41472.hc1503983, hpExp := Block41472.hpExp503983, ht := by decide },
  { original := ⟨41721, by norm_num⟩, p := 503989, hp := Block41472.hp503989, r := 31990, t := 446901, hrt := by decide, hc1 := Block41472.hc1503989, hpExp := Block41472.hpExp503989, ht := by decide },
  { original := ⟨41722, by norm_num⟩, p := 504001, hp := Block41472.hp504001, r := 333385, t := 245207, hrt := by decide, hc1 := Block41472.hc1504001, hpExp := Block41472.hpExp504001, ht := by decide },
  { original := ⟨41723, by norm_num⟩, p := 504011, hp := Block41472.hp504011, r := 144964, t := 126917, hrt := by decide, hc1 := Block41472.hc1504011, hpExp := Block41472.hpExp504011, ht := by decide },
  { original := ⟨41724, by norm_num⟩, p := 504017, hp := Block41472.hp504017, r := 339407, t := 211075, hrt := by decide, hc1 := Block41472.hc1504017, hpExp := Block41472.hpExp504017, ht := by decide },
  { original := ⟨41725, by norm_num⟩, p := 504061, hp := Block41472.hp504061, r := 374224, t := 203796, hrt := by decide, hc1 := Block41472.hc1504061, hpExp := Block41472.hpExp504061, ht := by decide },
  { original := ⟨41726, by norm_num⟩, p := 504061, hp := Block41472.hp504061, r := 388522, t := 62796, hrt := by decide, hc1 := Block41472.hc1504061, hpExp := Block41472.hpExp504061, ht := by decide },
  { original := ⟨41727, by norm_num⟩, p := 504061, hp := Block41472.hp504061, r := 405536, t := 237469, hrt := by decide, hc1 := Block41472.hc1504061, hpExp := Block41472.hpExp504061, ht := by decide },
  { original := ⟨41728, by norm_num⟩, p := 504103, hp := Block41472.hp504103, r := 93686, t := 359116, hrt := by decide, hc1 := Block41472.hc1504103, hpExp := Block41472.hpExp504103, ht := by decide },
  { original := ⟨41729, by norm_num⟩, p := 504121, hp := Block41472.hp504121, r := 109424, t := 199933, hrt := by decide, hc1 := Block41472.hc1504121, hpExp := Block41472.hpExp504121, ht := by decide },
  { original := ⟨41730, by norm_num⟩, p := 504139, hp := Block41472.hp504139, r := 80872, t := 17374, hrt := by decide, hc1 := Block41472.hc1504139, hpExp := Block41472.hpExp504139, ht := by decide },
  { original := ⟨41731, by norm_num⟩, p := 504151, hp := Block41472.hp504151, r := 41286, t := 467678, hrt := by decide, hc1 := Block41472.hc1504151, hpExp := Block41472.hpExp504151, ht := by decide },
  { original := ⟨41732, by norm_num⟩, p := 504157, hp := Block41472.hp504157, r := 137806, t := 253918, hrt := by decide, hc1 := Block41472.hc1504157, hpExp := Block41472.hpExp504157, ht := by decide },
  { original := ⟨41733, by norm_num⟩, p := 504197, hp := Block41472.hp504197, r := 60213, t := 269768, hrt := by decide, hc1 := Block41472.hc1504197, hpExp := Block41472.hpExp504197, ht := by decide },
  { original := ⟨41734, by norm_num⟩, p := 504197, hp := Block41472.hp504197, r := 192855, t := 427903, hrt := by decide, hc1 := Block41472.hc1504197, hpExp := Block41472.hpExp504197, ht := by decide },
  { original := ⟨41735, by norm_num⟩, p := 504197, hp := Block41472.hp504197, r := 280481, t := 310723, hrt := by decide, hc1 := Block41472.hc1504197, hpExp := Block41472.hpExp504197, ht := by decide },
  { original := ⟨41736, by norm_num⟩, p := 504209, hp := Block41472.hp504209, r := 17076, t := 9834, hrt := by decide, hc1 := Block41472.hc1504209, hpExp := Block41472.hpExp504209, ht := by decide },
  { original := ⟨41737, by norm_num⟩, p := 504209, hp := Block41472.hp504209, r := 27702, t := 180609, hrt := by decide, hc1 := Block41472.hc1504209, hpExp := Block41472.hpExp504209, ht := by decide },
  { original := ⟨41738, by norm_num⟩, p := 504209, hp := Block41472.hp504209, r := 266803, t := 313766, hrt := by decide, hc1 := Block41472.hc1504209, hpExp := Block41472.hpExp504209, ht := by decide },
  { original := ⟨41739, by norm_num⟩, p := 504221, hp := Block41472.hp504221, r := 470919, t := 31168, hrt := by decide, hc1 := Block41472.hc1504221, hpExp := Block41472.hpExp504221, ht := by decide },
  { original := ⟨41740, by norm_num⟩, p := 504247, hp := Block41472.hp504247, r := 99940, t := 59703, hrt := by decide, hc1 := Block41472.hc1504247, hpExp := Block41472.hpExp504247, ht := by decide },
  { original := ⟨41741, by norm_num⟩, p := 504269, hp := Block41472.hp504269, r := 46984, t := 326841, hrt := by decide, hc1 := Block41472.hc1504269, hpExp := Block41472.hpExp504269, ht := by decide },
  { original := ⟨41742, by norm_num⟩, p := 504299, hp := Block41472.hp504299, r := 152648, t := 158079, hrt := by decide, hc1 := Block41472.hc1504299, hpExp := Block41472.hpExp504299, ht := by decide },
  { original := ⟨41743, by norm_num⟩, p := 504311, hp := Block41472.hp504311, r := 85190, t := 23683, hrt := by decide, hc1 := Block41472.hc1504311, hpExp := Block41472.hpExp504311, ht := by decide },
  { original := ⟨41744, by norm_num⟩, p := 504311, hp := Block41472.hp504311, r := 144478, t := 272192, hrt := by decide, hc1 := Block41472.hc1504311, hpExp := Block41472.hpExp504311, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime41472 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert41472 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert41472_original : CertSeq 41472 cert41472 := by intro i; fin_cases i <;> rfl

theorem cert41472_rawRoot (i : Fin 256) : rawEval (cert41472 i).p (cert41472 i).r = 0 := by
  exact cert_rawRoot (cert41472 i)

@[simp] theorem prime41472_absNorm (i : Fin 256) :
    (prime41472 i).asIdeal.absNorm = (cert41472 i).p := by
  simp [prime41472]

@[simp] theorem prime41472_inertiaDeg (i : Fin 256) :
    (prime41472 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime41472]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert41472_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert41472_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41472_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41472_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
