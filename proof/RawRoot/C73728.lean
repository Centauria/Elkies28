import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block73728
theorem hp934897 : Nat.Prime 934897 := by norm_num
theorem hc1934897 : (K28Cubic.c1 : ZMod 934897) ≠ 0 := by decide
theorem hpExp934897 : ¬ 934897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934909 : Nat.Prime 934909 := by norm_num
theorem hc1934909 : (K28Cubic.c1 : ZMod 934909) ≠ 0 := by decide
theorem hpExp934909 : ¬ 934909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934919 : Nat.Prime 934919 := by norm_num
theorem hc1934919 : (K28Cubic.c1 : ZMod 934919) ≠ 0 := by decide
theorem hpExp934919 : ¬ 934919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934939 : Nat.Prime 934939 := by norm_num
theorem hc1934939 : (K28Cubic.c1 : ZMod 934939) ≠ 0 := by decide
theorem hpExp934939 : ¬ 934939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934943 : Nat.Prime 934943 := by norm_num
theorem hc1934943 : (K28Cubic.c1 : ZMod 934943) ≠ 0 := by decide
theorem hpExp934943 : ¬ 934943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934951 : Nat.Prime 934951 := by norm_num
theorem hc1934951 : (K28Cubic.c1 : ZMod 934951) ≠ 0 := by decide
theorem hpExp934951 : ¬ 934951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934961 : Nat.Prime 934961 := by norm_num
theorem hc1934961 : (K28Cubic.c1 : ZMod 934961) ≠ 0 := by decide
theorem hpExp934961 : ¬ 934961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934981 : Nat.Prime 934981 := by norm_num
theorem hc1934981 : (K28Cubic.c1 : ZMod 934981) ≠ 0 := by decide
theorem hpExp934981 : ¬ 934981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935021 : Nat.Prime 935021 := by norm_num
theorem hc1935021 : (K28Cubic.c1 : ZMod 935021) ≠ 0 := by decide
theorem hpExp935021 : ¬ 935021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935023 : Nat.Prime 935023 := by norm_num
theorem hc1935023 : (K28Cubic.c1 : ZMod 935023) ≠ 0 := by decide
theorem hpExp935023 : ¬ 935023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935063 : Nat.Prime 935063 := by norm_num
theorem hc1935063 : (K28Cubic.c1 : ZMod 935063) ≠ 0 := by decide
theorem hpExp935063 : ¬ 935063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935093 : Nat.Prime 935093 := by norm_num
theorem hc1935093 : (K28Cubic.c1 : ZMod 935093) ≠ 0 := by decide
theorem hpExp935093 : ¬ 935093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935113 : Nat.Prime 935113 := by norm_num
theorem hc1935113 : (K28Cubic.c1 : ZMod 935113) ≠ 0 := by decide
theorem hpExp935113 : ¬ 935113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935147 : Nat.Prime 935147 := by norm_num
theorem hc1935147 : (K28Cubic.c1 : ZMod 935147) ≠ 0 := by decide
theorem hpExp935147 : ¬ 935147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935149 : Nat.Prime 935149 := by norm_num
theorem hc1935149 : (K28Cubic.c1 : ZMod 935149) ≠ 0 := by decide
theorem hpExp935149 : ¬ 935149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935167 : Nat.Prime 935167 := by norm_num
theorem hc1935167 : (K28Cubic.c1 : ZMod 935167) ≠ 0 := by decide
theorem hpExp935167 : ¬ 935167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935189 : Nat.Prime 935189 := by norm_num
theorem hc1935189 : (K28Cubic.c1 : ZMod 935189) ≠ 0 := by decide
theorem hpExp935189 : ¬ 935189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935197 : Nat.Prime 935197 := by norm_num
theorem hc1935197 : (K28Cubic.c1 : ZMod 935197) ≠ 0 := by decide
theorem hpExp935197 : ¬ 935197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935201 : Nat.Prime 935201 := by norm_num
theorem hc1935201 : (K28Cubic.c1 : ZMod 935201) ≠ 0 := by decide
theorem hpExp935201 : ¬ 935201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935213 : Nat.Prime 935213 := by norm_num
theorem hc1935213 : (K28Cubic.c1 : ZMod 935213) ≠ 0 := by decide
theorem hpExp935213 : ¬ 935213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935243 : Nat.Prime 935243 := by norm_num
theorem hc1935243 : (K28Cubic.c1 : ZMod 935243) ≠ 0 := by decide
theorem hpExp935243 : ¬ 935243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935257 : Nat.Prime 935257 := by norm_num
theorem hc1935257 : (K28Cubic.c1 : ZMod 935257) ≠ 0 := by decide
theorem hpExp935257 : ¬ 935257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935303 : Nat.Prime 935303 := by norm_num
theorem hc1935303 : (K28Cubic.c1 : ZMod 935303) ≠ 0 := by decide
theorem hpExp935303 : ¬ 935303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935339 : Nat.Prime 935339 := by norm_num
theorem hc1935339 : (K28Cubic.c1 : ZMod 935339) ≠ 0 := by decide
theorem hpExp935339 : ¬ 935339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935353 : Nat.Prime 935353 := by norm_num
theorem hc1935353 : (K28Cubic.c1 : ZMod 935353) ≠ 0 := by decide
theorem hpExp935353 : ¬ 935353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935359 : Nat.Prime 935359 := by norm_num
theorem hc1935359 : (K28Cubic.c1 : ZMod 935359) ≠ 0 := by decide
theorem hpExp935359 : ¬ 935359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935377 : Nat.Prime 935377 := by norm_num
theorem hc1935377 : (K28Cubic.c1 : ZMod 935377) ≠ 0 := by decide
theorem hpExp935377 : ¬ 935377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935381 : Nat.Prime 935381 := by norm_num
theorem hc1935381 : (K28Cubic.c1 : ZMod 935381) ≠ 0 := by decide
theorem hpExp935381 : ¬ 935381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935393 : Nat.Prime 935393 := by norm_num
theorem hc1935393 : (K28Cubic.c1 : ZMod 935393) ≠ 0 := by decide
theorem hpExp935393 : ¬ 935393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935399 : Nat.Prime 935399 := by norm_num
theorem hc1935399 : (K28Cubic.c1 : ZMod 935399) ≠ 0 := by decide
theorem hpExp935399 : ¬ 935399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935423 : Nat.Prime 935423 := by norm_num
theorem hc1935423 : (K28Cubic.c1 : ZMod 935423) ≠ 0 := by decide
theorem hpExp935423 : ¬ 935423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935447 : Nat.Prime 935447 := by norm_num
theorem hc1935447 : (K28Cubic.c1 : ZMod 935447) ≠ 0 := by decide
theorem hpExp935447 : ¬ 935447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935507 : Nat.Prime 935507 := by norm_num
theorem hc1935507 : (K28Cubic.c1 : ZMod 935507) ≠ 0 := by decide
theorem hpExp935507 : ¬ 935507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935531 : Nat.Prime 935531 := by norm_num
theorem hc1935531 : (K28Cubic.c1 : ZMod 935531) ≠ 0 := by decide
theorem hpExp935531 : ¬ 935531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935581 : Nat.Prime 935581 := by norm_num
theorem hc1935581 : (K28Cubic.c1 : ZMod 935581) ≠ 0 := by decide
theorem hpExp935581 : ¬ 935581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935587 : Nat.Prime 935587 := by norm_num
theorem hc1935587 : (K28Cubic.c1 : ZMod 935587) ≠ 0 := by decide
theorem hpExp935587 : ¬ 935587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935593 : Nat.Prime 935593 := by norm_num
theorem hc1935593 : (K28Cubic.c1 : ZMod 935593) ≠ 0 := by decide
theorem hpExp935593 : ¬ 935593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935603 : Nat.Prime 935603 := by norm_num
theorem hc1935603 : (K28Cubic.c1 : ZMod 935603) ≠ 0 := by decide
theorem hpExp935603 : ¬ 935603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935639 : Nat.Prime 935639 := by norm_num
theorem hc1935639 : (K28Cubic.c1 : ZMod 935639) ≠ 0 := by decide
theorem hpExp935639 : ¬ 935639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935651 : Nat.Prime 935651 := by norm_num
theorem hc1935651 : (K28Cubic.c1 : ZMod 935651) ≠ 0 := by decide
theorem hpExp935651 : ¬ 935651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935653 : Nat.Prime 935653 := by norm_num
theorem hc1935653 : (K28Cubic.c1 : ZMod 935653) ≠ 0 := by decide
theorem hpExp935653 : ¬ 935653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935699 : Nat.Prime 935699 := by norm_num
theorem hc1935699 : (K28Cubic.c1 : ZMod 935699) ≠ 0 := by decide
theorem hpExp935699 : ¬ 935699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935707 : Nat.Prime 935707 := by norm_num
theorem hc1935707 : (K28Cubic.c1 : ZMod 935707) ≠ 0 := by decide
theorem hpExp935707 : ¬ 935707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935717 : Nat.Prime 935717 := by norm_num
theorem hc1935717 : (K28Cubic.c1 : ZMod 935717) ≠ 0 := by decide
theorem hpExp935717 : ¬ 935717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935761 : Nat.Prime 935761 := by norm_num
theorem hc1935761 : (K28Cubic.c1 : ZMod 935761) ≠ 0 := by decide
theorem hpExp935761 : ¬ 935761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935771 : Nat.Prime 935771 := by norm_num
theorem hc1935771 : (K28Cubic.c1 : ZMod 935771) ≠ 0 := by decide
theorem hpExp935771 : ¬ 935771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935777 : Nat.Prime 935777 := by norm_num
theorem hc1935777 : (K28Cubic.c1 : ZMod 935777) ≠ 0 := by decide
theorem hpExp935777 : ¬ 935777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935791 : Nat.Prime 935791 := by norm_num
theorem hc1935791 : (K28Cubic.c1 : ZMod 935791) ≠ 0 := by decide
theorem hpExp935791 : ¬ 935791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935839 : Nat.Prime 935839 := by norm_num
theorem hc1935839 : (K28Cubic.c1 : ZMod 935839) ≠ 0 := by decide
theorem hpExp935839 : ¬ 935839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935843 : Nat.Prime 935843 := by norm_num
theorem hc1935843 : (K28Cubic.c1 : ZMod 935843) ≠ 0 := by decide
theorem hpExp935843 : ¬ 935843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935861 : Nat.Prime 935861 := by norm_num
theorem hc1935861 : (K28Cubic.c1 : ZMod 935861) ≠ 0 := by decide
theorem hpExp935861 : ¬ 935861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp935971 : Nat.Prime 935971 := by norm_num
theorem hc1935971 : (K28Cubic.c1 : ZMod 935971) ≠ 0 := by decide
theorem hpExp935971 : ¬ 935971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 935971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936007 : Nat.Prime 936007 := by norm_num
theorem hc1936007 : (K28Cubic.c1 : ZMod 936007) ≠ 0 := by decide
theorem hpExp936007 : ¬ 936007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936029 : Nat.Prime 936029 := by norm_num
theorem hc1936029 : (K28Cubic.c1 : ZMod 936029) ≠ 0 := by decide
theorem hpExp936029 : ¬ 936029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936053 : Nat.Prime 936053 := by norm_num
theorem hc1936053 : (K28Cubic.c1 : ZMod 936053) ≠ 0 := by decide
theorem hpExp936053 : ¬ 936053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936127 : Nat.Prime 936127 := by norm_num
theorem hc1936127 : (K28Cubic.c1 : ZMod 936127) ≠ 0 := by decide
theorem hpExp936127 : ¬ 936127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936151 : Nat.Prime 936151 := by norm_num
theorem hc1936151 : (K28Cubic.c1 : ZMod 936151) ≠ 0 := by decide
theorem hpExp936151 : ¬ 936151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936161 : Nat.Prime 936161 := by norm_num
theorem hc1936161 : (K28Cubic.c1 : ZMod 936161) ≠ 0 := by decide
theorem hpExp936161 : ¬ 936161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936179 : Nat.Prime 936179 := by norm_num
theorem hc1936179 : (K28Cubic.c1 : ZMod 936179) ≠ 0 := by decide
theorem hpExp936179 : ¬ 936179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936181 : Nat.Prime 936181 := by norm_num
theorem hc1936181 : (K28Cubic.c1 : ZMod 936181) ≠ 0 := by decide
theorem hpExp936181 : ¬ 936181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936197 : Nat.Prime 936197 := by norm_num
theorem hc1936197 : (K28Cubic.c1 : ZMod 936197) ≠ 0 := by decide
theorem hpExp936197 : ¬ 936197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936203 : Nat.Prime 936203 := by norm_num
theorem hc1936203 : (K28Cubic.c1 : ZMod 936203) ≠ 0 := by decide
theorem hpExp936203 : ¬ 936203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936223 : Nat.Prime 936223 := by norm_num
theorem hc1936223 : (K28Cubic.c1 : ZMod 936223) ≠ 0 := by decide
theorem hpExp936223 : ¬ 936223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936227 : Nat.Prime 936227 := by norm_num
theorem hc1936227 : (K28Cubic.c1 : ZMod 936227) ≠ 0 := by decide
theorem hpExp936227 : ¬ 936227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936259 : Nat.Prime 936259 := by norm_num
theorem hc1936259 : (K28Cubic.c1 : ZMod 936259) ≠ 0 := by decide
theorem hpExp936259 : ¬ 936259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936281 : Nat.Prime 936281 := by norm_num
theorem hc1936281 : (K28Cubic.c1 : ZMod 936281) ≠ 0 := by decide
theorem hpExp936281 : ¬ 936281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936283 : Nat.Prime 936283 := by norm_num
theorem hc1936283 : (K28Cubic.c1 : ZMod 936283) ≠ 0 := by decide
theorem hpExp936283 : ¬ 936283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936311 : Nat.Prime 936311 := by norm_num
theorem hc1936311 : (K28Cubic.c1 : ZMod 936311) ≠ 0 := by decide
theorem hpExp936311 : ¬ 936311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936319 : Nat.Prime 936319 := by norm_num
theorem hc1936319 : (K28Cubic.c1 : ZMod 936319) ≠ 0 := by decide
theorem hpExp936319 : ¬ 936319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936401 : Nat.Prime 936401 := by norm_num
theorem hc1936401 : (K28Cubic.c1 : ZMod 936401) ≠ 0 := by decide
theorem hpExp936401 : ¬ 936401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936413 : Nat.Prime 936413 := by norm_num
theorem hc1936413 : (K28Cubic.c1 : ZMod 936413) ≠ 0 := by decide
theorem hpExp936413 : ¬ 936413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936437 : Nat.Prime 936437 := by norm_num
theorem hc1936437 : (K28Cubic.c1 : ZMod 936437) ≠ 0 := by decide
theorem hpExp936437 : ¬ 936437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936469 : Nat.Prime 936469 := by norm_num
theorem hc1936469 : (K28Cubic.c1 : ZMod 936469) ≠ 0 := by decide
theorem hpExp936469 : ¬ 936469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936493 : Nat.Prime 936493 := by norm_num
theorem hc1936493 : (K28Cubic.c1 : ZMod 936493) ≠ 0 := by decide
theorem hpExp936493 : ¬ 936493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936511 : Nat.Prime 936511 := by norm_num
theorem hc1936511 : (K28Cubic.c1 : ZMod 936511) ≠ 0 := by decide
theorem hpExp936511 : ¬ 936511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936521 : Nat.Prime 936521 := by norm_num
theorem hc1936521 : (K28Cubic.c1 : ZMod 936521) ≠ 0 := by decide
theorem hpExp936521 : ¬ 936521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936527 : Nat.Prime 936527 := by norm_num
theorem hc1936527 : (K28Cubic.c1 : ZMod 936527) ≠ 0 := by decide
theorem hpExp936527 : ¬ 936527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936539 : Nat.Prime 936539 := by norm_num
theorem hc1936539 : (K28Cubic.c1 : ZMod 936539) ≠ 0 := by decide
theorem hpExp936539 : ¬ 936539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936557 : Nat.Prime 936557 := by norm_num
theorem hc1936557 : (K28Cubic.c1 : ZMod 936557) ≠ 0 := by decide
theorem hpExp936557 : ¬ 936557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936587 : Nat.Prime 936587 := by norm_num
theorem hc1936587 : (K28Cubic.c1 : ZMod 936587) ≠ 0 := by decide
theorem hpExp936587 : ¬ 936587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936599 : Nat.Prime 936599 := by norm_num
theorem hc1936599 : (K28Cubic.c1 : ZMod 936599) ≠ 0 := by decide
theorem hpExp936599 : ¬ 936599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936619 : Nat.Prime 936619 := by norm_num
theorem hc1936619 : (K28Cubic.c1 : ZMod 936619) ≠ 0 := by decide
theorem hpExp936619 : ¬ 936619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936659 : Nat.Prime 936659 := by norm_num
theorem hc1936659 : (K28Cubic.c1 : ZMod 936659) ≠ 0 := by decide
theorem hpExp936659 : ¬ 936659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936667 : Nat.Prime 936667 := by norm_num
theorem hc1936667 : (K28Cubic.c1 : ZMod 936667) ≠ 0 := by decide
theorem hpExp936667 : ¬ 936667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936673 : Nat.Prime 936673 := by norm_num
theorem hc1936673 : (K28Cubic.c1 : ZMod 936673) ≠ 0 := by decide
theorem hpExp936673 : ¬ 936673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936679 : Nat.Prime 936679 := by norm_num
theorem hc1936679 : (K28Cubic.c1 : ZMod 936679) ≠ 0 := by decide
theorem hpExp936679 : ¬ 936679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936697 : Nat.Prime 936697 := by norm_num
theorem hc1936697 : (K28Cubic.c1 : ZMod 936697) ≠ 0 := by decide
theorem hpExp936697 : ¬ 936697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936709 : Nat.Prime 936709 := by norm_num
theorem hc1936709 : (K28Cubic.c1 : ZMod 936709) ≠ 0 := by decide
theorem hpExp936709 : ¬ 936709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936713 : Nat.Prime 936713 := by norm_num
theorem hc1936713 : (K28Cubic.c1 : ZMod 936713) ≠ 0 := by decide
theorem hpExp936713 : ¬ 936713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936739 : Nat.Prime 936739 := by norm_num
theorem hc1936739 : (K28Cubic.c1 : ZMod 936739) ≠ 0 := by decide
theorem hpExp936739 : ¬ 936739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936773 : Nat.Prime 936773 := by norm_num
theorem hc1936773 : (K28Cubic.c1 : ZMod 936773) ≠ 0 := by decide
theorem hpExp936773 : ¬ 936773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936797 : Nat.Prime 936797 := by norm_num
theorem hc1936797 : (K28Cubic.c1 : ZMod 936797) ≠ 0 := by decide
theorem hpExp936797 : ¬ 936797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936811 : Nat.Prime 936811 := by norm_num
theorem hc1936811 : (K28Cubic.c1 : ZMod 936811) ≠ 0 := by decide
theorem hpExp936811 : ¬ 936811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936827 : Nat.Prime 936827 := by norm_num
theorem hc1936827 : (K28Cubic.c1 : ZMod 936827) ≠ 0 := by decide
theorem hpExp936827 : ¬ 936827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936869 : Nat.Prime 936869 := by norm_num
theorem hc1936869 : (K28Cubic.c1 : ZMod 936869) ≠ 0 := by decide
theorem hpExp936869 : ¬ 936869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936889 : Nat.Prime 936889 := by norm_num
theorem hc1936889 : (K28Cubic.c1 : ZMod 936889) ≠ 0 := by decide
theorem hpExp936889 : ¬ 936889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936907 : Nat.Prime 936907 := by norm_num
theorem hc1936907 : (K28Cubic.c1 : ZMod 936907) ≠ 0 := by decide
theorem hpExp936907 : ¬ 936907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936911 : Nat.Prime 936911 := by norm_num
theorem hc1936911 : (K28Cubic.c1 : ZMod 936911) ≠ 0 := by decide
theorem hpExp936911 : ¬ 936911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936937 : Nat.Prime 936937 := by norm_num
theorem hc1936937 : (K28Cubic.c1 : ZMod 936937) ≠ 0 := by decide
theorem hpExp936937 : ¬ 936937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936941 : Nat.Prime 936941 := by norm_num
theorem hc1936941 : (K28Cubic.c1 : ZMod 936941) ≠ 0 := by decide
theorem hpExp936941 : ¬ 936941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp936953 : Nat.Prime 936953 := by norm_num
theorem hc1936953 : (K28Cubic.c1 : ZMod 936953) ≠ 0 := by decide
theorem hpExp936953 : ¬ 936953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 936953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937003 : Nat.Prime 937003 := by norm_num
theorem hc1937003 : (K28Cubic.c1 : ZMod 937003) ≠ 0 := by decide
theorem hpExp937003 : ¬ 937003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937007 : Nat.Prime 937007 := by norm_num
theorem hc1937007 : (K28Cubic.c1 : ZMod 937007) ≠ 0 := by decide
theorem hpExp937007 : ¬ 937007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937009 : Nat.Prime 937009 := by norm_num
theorem hc1937009 : (K28Cubic.c1 : ZMod 937009) ≠ 0 := by decide
theorem hpExp937009 : ¬ 937009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937031 : Nat.Prime 937031 := by norm_num
theorem hc1937031 : (K28Cubic.c1 : ZMod 937031) ≠ 0 := by decide
theorem hpExp937031 : ¬ 937031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937067 : Nat.Prime 937067 := by norm_num
theorem hc1937067 : (K28Cubic.c1 : ZMod 937067) ≠ 0 := by decide
theorem hpExp937067 : ¬ 937067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937127 : Nat.Prime 937127 := by norm_num
theorem hc1937127 : (K28Cubic.c1 : ZMod 937127) ≠ 0 := by decide
theorem hpExp937127 : ¬ 937127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937147 : Nat.Prime 937147 := by norm_num
theorem hc1937147 : (K28Cubic.c1 : ZMod 937147) ≠ 0 := by decide
theorem hpExp937147 : ¬ 937147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937171 : Nat.Prime 937171 := by norm_num
theorem hc1937171 : (K28Cubic.c1 : ZMod 937171) ≠ 0 := by decide
theorem hpExp937171 : ¬ 937171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937187 : Nat.Prime 937187 := by norm_num
theorem hc1937187 : (K28Cubic.c1 : ZMod 937187) ≠ 0 := by decide
theorem hpExp937187 : ¬ 937187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937229 : Nat.Prime 937229 := by norm_num
theorem hc1937229 : (K28Cubic.c1 : ZMod 937229) ≠ 0 := by decide
theorem hpExp937229 : ¬ 937229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937331 : Nat.Prime 937331 := by norm_num
theorem hc1937331 : (K28Cubic.c1 : ZMod 937331) ≠ 0 := by decide
theorem hpExp937331 : ¬ 937331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937373 : Nat.Prime 937373 := by norm_num
theorem hc1937373 : (K28Cubic.c1 : ZMod 937373) ≠ 0 := by decide
theorem hpExp937373 : ¬ 937373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937429 : Nat.Prime 937429 := by norm_num
theorem hc1937429 : (K28Cubic.c1 : ZMod 937429) ≠ 0 := by decide
theorem hpExp937429 : ¬ 937429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937459 : Nat.Prime 937459 := by norm_num
theorem hc1937459 : (K28Cubic.c1 : ZMod 937459) ≠ 0 := by decide
theorem hpExp937459 : ¬ 937459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937463 : Nat.Prime 937463 := by norm_num
theorem hc1937463 : (K28Cubic.c1 : ZMod 937463) ≠ 0 := by decide
theorem hpExp937463 : ¬ 937463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937477 : Nat.Prime 937477 := by norm_num
theorem hc1937477 : (K28Cubic.c1 : ZMod 937477) ≠ 0 := by decide
theorem hpExp937477 : ¬ 937477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937481 : Nat.Prime 937481 := by norm_num
theorem hc1937481 : (K28Cubic.c1 : ZMod 937481) ≠ 0 := by decide
theorem hpExp937481 : ¬ 937481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937501 : Nat.Prime 937501 := by norm_num
theorem hc1937501 : (K28Cubic.c1 : ZMod 937501) ≠ 0 := by decide
theorem hpExp937501 : ¬ 937501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937511 : Nat.Prime 937511 := by norm_num
theorem hc1937511 : (K28Cubic.c1 : ZMod 937511) ≠ 0 := by decide
theorem hpExp937511 : ¬ 937511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937537 : Nat.Prime 937537 := by norm_num
theorem hc1937537 : (K28Cubic.c1 : ZMod 937537) ≠ 0 := by decide
theorem hpExp937537 : ¬ 937537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937571 : Nat.Prime 937571 := by norm_num
theorem hc1937571 : (K28Cubic.c1 : ZMod 937571) ≠ 0 := by decide
theorem hpExp937571 : ¬ 937571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937577 : Nat.Prime 937577 := by norm_num
theorem hc1937577 : (K28Cubic.c1 : ZMod 937577) ≠ 0 := by decide
theorem hpExp937577 : ¬ 937577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937627 : Nat.Prime 937627 := by norm_num
theorem hc1937627 : (K28Cubic.c1 : ZMod 937627) ≠ 0 := by decide
theorem hpExp937627 : ¬ 937627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937661 : Nat.Prime 937661 := by norm_num
theorem hc1937661 : (K28Cubic.c1 : ZMod 937661) ≠ 0 := by decide
theorem hpExp937661 : ¬ 937661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937663 : Nat.Prime 937663 := by norm_num
theorem hc1937663 : (K28Cubic.c1 : ZMod 937663) ≠ 0 := by decide
theorem hpExp937663 : ¬ 937663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937667 : Nat.Prime 937667 := by norm_num
theorem hc1937667 : (K28Cubic.c1 : ZMod 937667) ≠ 0 := by decide
theorem hpExp937667 : ¬ 937667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937679 : Nat.Prime 937679 := by norm_num
theorem hc1937679 : (K28Cubic.c1 : ZMod 937679) ≠ 0 := by decide
theorem hpExp937679 : ¬ 937679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937681 : Nat.Prime 937681 := by norm_num
theorem hc1937681 : (K28Cubic.c1 : ZMod 937681) ≠ 0 := by decide
theorem hpExp937681 : ¬ 937681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937721 : Nat.Prime 937721 := by norm_num
theorem hc1937721 : (K28Cubic.c1 : ZMod 937721) ≠ 0 := by decide
theorem hpExp937721 : ¬ 937721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937747 : Nat.Prime 937747 := by norm_num
theorem hc1937747 : (K28Cubic.c1 : ZMod 937747) ≠ 0 := by decide
theorem hpExp937747 : ¬ 937747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937751 : Nat.Prime 937751 := by norm_num
theorem hc1937751 : (K28Cubic.c1 : ZMod 937751) ≠ 0 := by decide
theorem hpExp937751 : ¬ 937751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937789 : Nat.Prime 937789 := by norm_num
theorem hc1937789 : (K28Cubic.c1 : ZMod 937789) ≠ 0 := by decide
theorem hpExp937789 : ¬ 937789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937847 : Nat.Prime 937847 := by norm_num
theorem hc1937847 : (K28Cubic.c1 : ZMod 937847) ≠ 0 := by decide
theorem hpExp937847 : ¬ 937847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937883 : Nat.Prime 937883 := by norm_num
theorem hc1937883 : (K28Cubic.c1 : ZMod 937883) ≠ 0 := by decide
theorem hpExp937883 : ¬ 937883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937891 : Nat.Prime 937891 := by norm_num
theorem hc1937891 : (K28Cubic.c1 : ZMod 937891) ≠ 0 := by decide
theorem hpExp937891 : ¬ 937891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937919 : Nat.Prime 937919 := by norm_num
theorem hc1937919 : (K28Cubic.c1 : ZMod 937919) ≠ 0 := by decide
theorem hpExp937919 : ¬ 937919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937949 : Nat.Prime 937949 := by norm_num
theorem hc1937949 : (K28Cubic.c1 : ZMod 937949) ≠ 0 := by decide
theorem hpExp937949 : ¬ 937949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937969 : Nat.Prime 937969 := by norm_num
theorem hc1937969 : (K28Cubic.c1 : ZMod 937969) ≠ 0 := by decide
theorem hpExp937969 : ¬ 937969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp937991 : Nat.Prime 937991 := by norm_num
theorem hc1937991 : (K28Cubic.c1 : ZMod 937991) ≠ 0 := by decide
theorem hpExp937991 : ¬ 937991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938017 : Nat.Prime 938017 := by norm_num
theorem hc1938017 : (K28Cubic.c1 : ZMod 938017) ≠ 0 := by decide
theorem hpExp938017 : ¬ 938017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938023 : Nat.Prime 938023 := by norm_num
theorem hc1938023 : (K28Cubic.c1 : ZMod 938023) ≠ 0 := by decide
theorem hpExp938023 : ¬ 938023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938051 : Nat.Prime 938051 := by norm_num
theorem hc1938051 : (K28Cubic.c1 : ZMod 938051) ≠ 0 := by decide
theorem hpExp938051 : ¬ 938051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938053 : Nat.Prime 938053 := by norm_num
theorem hc1938053 : (K28Cubic.c1 : ZMod 938053) ≠ 0 := by decide
theorem hpExp938053 : ¬ 938053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938057 : Nat.Prime 938057 := by norm_num
theorem hc1938057 : (K28Cubic.c1 : ZMod 938057) ≠ 0 := by decide
theorem hpExp938057 : ¬ 938057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938059 : Nat.Prime 938059 := by norm_num
theorem hc1938059 : (K28Cubic.c1 : ZMod 938059) ≠ 0 := by decide
theorem hpExp938059 : ¬ 938059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938071 : Nat.Prime 938071 := by norm_num
theorem hc1938071 : (K28Cubic.c1 : ZMod 938071) ≠ 0 := by decide
theorem hpExp938071 : ¬ 938071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938089 : Nat.Prime 938089 := by norm_num
theorem hc1938089 : (K28Cubic.c1 : ZMod 938089) ≠ 0 := by decide
theorem hpExp938089 : ¬ 938089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938129 : Nat.Prime 938129 := by norm_num
theorem hc1938129 : (K28Cubic.c1 : ZMod 938129) ≠ 0 := by decide
theorem hpExp938129 : ¬ 938129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938183 : Nat.Prime 938183 := by norm_num
theorem hc1938183 : (K28Cubic.c1 : ZMod 938183) ≠ 0 := by decide
theorem hpExp938183 : ¬ 938183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938219 : Nat.Prime 938219 := by norm_num
theorem hc1938219 : (K28Cubic.c1 : ZMod 938219) ≠ 0 := by decide
theorem hpExp938219 : ¬ 938219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938243 : Nat.Prime 938243 := by norm_num
theorem hc1938243 : (K28Cubic.c1 : ZMod 938243) ≠ 0 := by decide
theorem hpExp938243 : ¬ 938243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938251 : Nat.Prime 938251 := by norm_num
theorem hc1938251 : (K28Cubic.c1 : ZMod 938251) ≠ 0 := by decide
theorem hpExp938251 : ¬ 938251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938257 : Nat.Prime 938257 := by norm_num
theorem hc1938257 : (K28Cubic.c1 : ZMod 938257) ≠ 0 := by decide
theorem hpExp938257 : ¬ 938257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938263 : Nat.Prime 938263 := by norm_num
theorem hc1938263 : (K28Cubic.c1 : ZMod 938263) ≠ 0 := by decide
theorem hpExp938263 : ¬ 938263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938309 : Nat.Prime 938309 := by norm_num
theorem hc1938309 : (K28Cubic.c1 : ZMod 938309) ≠ 0 := by decide
theorem hpExp938309 : ¬ 938309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938323 : Nat.Prime 938323 := by norm_num
theorem hc1938323 : (K28Cubic.c1 : ZMod 938323) ≠ 0 := by decide
theorem hpExp938323 : ¬ 938323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938341 : Nat.Prime 938341 := by norm_num
theorem hc1938341 : (K28Cubic.c1 : ZMod 938341) ≠ 0 := by decide
theorem hpExp938341 : ¬ 938341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938347 : Nat.Prime 938347 := by norm_num
theorem hc1938347 : (K28Cubic.c1 : ZMod 938347) ≠ 0 := by decide
theorem hpExp938347 : ¬ 938347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938351 : Nat.Prime 938351 := by norm_num
theorem hc1938351 : (K28Cubic.c1 : ZMod 938351) ≠ 0 := by decide
theorem hpExp938351 : ¬ 938351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938359 : Nat.Prime 938359 := by norm_num
theorem hc1938359 : (K28Cubic.c1 : ZMod 938359) ≠ 0 := by decide
theorem hpExp938359 : ¬ 938359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938369 : Nat.Prime 938369 := by norm_num
theorem hc1938369 : (K28Cubic.c1 : ZMod 938369) ≠ 0 := by decide
theorem hpExp938369 : ¬ 938369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938387 : Nat.Prime 938387 := by norm_num
theorem hc1938387 : (K28Cubic.c1 : ZMod 938387) ≠ 0 := by decide
theorem hpExp938387 : ¬ 938387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938393 : Nat.Prime 938393 := by norm_num
theorem hc1938393 : (K28Cubic.c1 : ZMod 938393) ≠ 0 := by decide
theorem hpExp938393 : ¬ 938393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938437 : Nat.Prime 938437 := by norm_num
theorem hc1938437 : (K28Cubic.c1 : ZMod 938437) ≠ 0 := by decide
theorem hpExp938437 : ¬ 938437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938447 : Nat.Prime 938447 := by norm_num
theorem hc1938447 : (K28Cubic.c1 : ZMod 938447) ≠ 0 := by decide
theorem hpExp938447 : ¬ 938447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938459 : Nat.Prime 938459 := by norm_num
theorem hc1938459 : (K28Cubic.c1 : ZMod 938459) ≠ 0 := by decide
theorem hpExp938459 : ¬ 938459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938491 : Nat.Prime 938491 := by norm_num
theorem hc1938491 : (K28Cubic.c1 : ZMod 938491) ≠ 0 := by decide
theorem hpExp938491 : ¬ 938491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938533 : Nat.Prime 938533 := by norm_num
theorem hc1938533 : (K28Cubic.c1 : ZMod 938533) ≠ 0 := by decide
theorem hpExp938533 : ¬ 938533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938537 : Nat.Prime 938537 := by norm_num
theorem hc1938537 : (K28Cubic.c1 : ZMod 938537) ≠ 0 := by decide
theorem hpExp938537 : ¬ 938537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block73728

/-- Raw-root certificates 73728 through 73983; original columns are stored explicitly. -/
def cert73728 : Fin 256 → RootCert := ![
  { original := ⟨73745, by norm_num⟩, p := 934897, hp := Block73728.hp934897, r := 516723, t := 261866, hrt := by decide, hc1 := Block73728.hc1934897, hpExp := Block73728.hpExp934897, ht := by decide },
  { original := ⟨73746, by norm_num⟩, p := 934897, hp := Block73728.hp934897, r := 633678, t := 222107, hrt := by decide, hc1 := Block73728.hc1934897, hpExp := Block73728.hpExp934897, ht := by decide },
  { original := ⟨73747, by norm_num⟩, p := 934909, hp := Block73728.hp934909, r := 683556, t := 751453, hrt := by decide, hc1 := Block73728.hc1934909, hpExp := Block73728.hpExp934909, ht := by decide },
  { original := ⟨73748, by norm_num⟩, p := 934919, hp := Block73728.hp934919, r := 9465, t := 545817, hrt := by decide, hc1 := Block73728.hc1934919, hpExp := Block73728.hpExp934919, ht := by decide },
  { original := ⟨73749, by norm_num⟩, p := 934939, hp := Block73728.hp934939, r := 677380, t := 53585, hrt := by decide, hc1 := Block73728.hc1934939, hpExp := Block73728.hpExp934939, ht := by decide },
  { original := ⟨73750, by norm_num⟩, p := 934943, hp := Block73728.hp934943, r := 560716, t := 659771, hrt := by decide, hc1 := Block73728.hc1934943, hpExp := Block73728.hpExp934943, ht := by decide },
  { original := ⟨73751, by norm_num⟩, p := 934943, hp := Block73728.hp934943, r := 837809, t := 30931, hrt := by decide, hc1 := Block73728.hc1934943, hpExp := Block73728.hpExp934943, ht := by decide },
  { original := ⟨73752, by norm_num⟩, p := 934943, hp := Block73728.hp934943, r := 858788, t := 244241, hrt := by decide, hc1 := Block73728.hc1934943, hpExp := Block73728.hpExp934943, ht := by decide },
  { original := ⟨73753, by norm_num⟩, p := 934951, hp := Block73728.hp934951, r := 201857, t := 360549, hrt := by decide, hc1 := Block73728.hc1934951, hpExp := Block73728.hpExp934951, ht := by decide },
  { original := ⟨73754, by norm_num⟩, p := 934961, hp := Block73728.hp934961, r := 37860, t := 11368, hrt := by decide, hc1 := Block73728.hc1934961, hpExp := Block73728.hpExp934961, ht := by decide },
  { original := ⟨73755, by norm_num⟩, p := 934981, hp := Block73728.hp934981, r := 338706, t := 201685, hrt := by decide, hc1 := Block73728.hc1934981, hpExp := Block73728.hpExp934981, ht := by decide },
  { original := ⟨73756, by norm_num⟩, p := 935021, hp := Block73728.hp935021, r := 700102, t := 558665, hrt := by decide, hc1 := Block73728.hc1935021, hpExp := Block73728.hpExp935021, ht := by decide },
  { original := ⟨73757, by norm_num⟩, p := 935023, hp := Block73728.hp935023, r := 308840, t := 294243, hrt := by decide, hc1 := Block73728.hc1935023, hpExp := Block73728.hpExp935023, ht := by decide },
  { original := ⟨73758, by norm_num⟩, p := 935023, hp := Block73728.hp935023, r := 673659, t := 854386, hrt := by decide, hc1 := Block73728.hc1935023, hpExp := Block73728.hpExp935023, ht := by decide },
  { original := ⟨73759, by norm_num⟩, p := 935023, hp := Block73728.hp935023, r := 824916, t := 721417, hrt := by decide, hc1 := Block73728.hc1935023, hpExp := Block73728.hpExp935023, ht := by decide },
  { original := ⟨73760, by norm_num⟩, p := 935063, hp := Block73728.hp935063, r := 525319, t := 25540, hrt := by decide, hc1 := Block73728.hc1935063, hpExp := Block73728.hpExp935063, ht := by decide },
  { original := ⟨73761, by norm_num⟩, p := 935093, hp := Block73728.hp935093, r := 681287, t := 716344, hrt := by decide, hc1 := Block73728.hc1935093, hpExp := Block73728.hpExp935093, ht := by decide },
  { original := ⟨73762, by norm_num⟩, p := 935113, hp := Block73728.hp935113, r := 721122, t := 590313, hrt := by decide, hc1 := Block73728.hc1935113, hpExp := Block73728.hpExp935113, ht := by decide },
  { original := ⟨73763, by norm_num⟩, p := 935147, hp := Block73728.hp935147, r := 21138, t := 593714, hrt := by decide, hc1 := Block73728.hc1935147, hpExp := Block73728.hpExp935147, ht := by decide },
  { original := ⟨73764, by norm_num⟩, p := 935149, hp := Block73728.hp935149, r := 780747, t := 544288, hrt := by decide, hc1 := Block73728.hc1935149, hpExp := Block73728.hpExp935149, ht := by decide },
  { original := ⟨73765, by norm_num⟩, p := 935167, hp := Block73728.hp935167, r := 296567, t := 296168, hrt := by decide, hc1 := Block73728.hc1935167, hpExp := Block73728.hpExp935167, ht := by decide },
  { original := ⟨73766, by norm_num⟩, p := 935189, hp := Block73728.hp935189, r := 525660, t := 289372, hrt := by decide, hc1 := Block73728.hc1935189, hpExp := Block73728.hpExp935189, ht := by decide },
  { original := ⟨73767, by norm_num⟩, p := 935197, hp := Block73728.hp935197, r := 522568, t := 779049, hrt := by decide, hc1 := Block73728.hc1935197, hpExp := Block73728.hpExp935197, ht := by decide },
  { original := ⟨73768, by norm_num⟩, p := 935201, hp := Block73728.hp935201, r := 427577, t := 810508, hrt := by decide, hc1 := Block73728.hc1935201, hpExp := Block73728.hpExp935201, ht := by decide },
  { original := ⟨73769, by norm_num⟩, p := 935213, hp := Block73728.hp935213, r := 383723, t := 319123, hrt := by decide, hc1 := Block73728.hc1935213, hpExp := Block73728.hpExp935213, ht := by decide },
  { original := ⟨73770, by norm_num⟩, p := 935243, hp := Block73728.hp935243, r := 854421, t := 653844, hrt := by decide, hc1 := Block73728.hc1935243, hpExp := Block73728.hpExp935243, ht := by decide },
  { original := ⟨73771, by norm_num⟩, p := 935257, hp := Block73728.hp935257, r := 519135, t := 119663, hrt := by decide, hc1 := Block73728.hc1935257, hpExp := Block73728.hpExp935257, ht := by decide },
  { original := ⟨73772, by norm_num⟩, p := 935303, hp := Block73728.hp935303, r := 261814, t := 339874, hrt := by decide, hc1 := Block73728.hc1935303, hpExp := Block73728.hpExp935303, ht := by decide },
  { original := ⟨73773, by norm_num⟩, p := 935303, hp := Block73728.hp935303, r := 481993, t := 620385, hrt := by decide, hc1 := Block73728.hc1935303, hpExp := Block73728.hpExp935303, ht := by decide },
  { original := ⟨73774, by norm_num⟩, p := 935303, hp := Block73728.hp935303, r := 853728, t := 910347, hrt := by decide, hc1 := Block73728.hc1935303, hpExp := Block73728.hpExp935303, ht := by decide },
  { original := ⟨73775, by norm_num⟩, p := 935339, hp := Block73728.hp935339, r := 322630, t := 377998, hrt := by decide, hc1 := Block73728.hc1935339, hpExp := Block73728.hpExp935339, ht := by decide },
  { original := ⟨73776, by norm_num⟩, p := 935353, hp := Block73728.hp935353, r := 504966, t := 693017, hrt := by decide, hc1 := Block73728.hc1935353, hpExp := Block73728.hpExp935353, ht := by decide },
  { original := ⟨73777, by norm_num⟩, p := 935353, hp := Block73728.hp935353, r := 840968, t := 778707, hrt := by decide, hc1 := Block73728.hc1935353, hpExp := Block73728.hpExp935353, ht := by decide },
  { original := ⟨73778, by norm_num⟩, p := 935353, hp := Block73728.hp935353, r := 899512, t := 398982, hrt := by decide, hc1 := Block73728.hc1935353, hpExp := Block73728.hpExp935353, ht := by decide },
  { original := ⟨73779, by norm_num⟩, p := 935359, hp := Block73728.hp935359, r := 773233, t := 136869, hrt := by decide, hc1 := Block73728.hc1935359, hpExp := Block73728.hpExp935359, ht := by decide },
  { original := ⟨73780, by norm_num⟩, p := 935377, hp := Block73728.hp935377, r := 544221, t := 382002, hrt := by decide, hc1 := Block73728.hc1935377, hpExp := Block73728.hpExp935377, ht := by decide },
  { original := ⟨73781, by norm_num⟩, p := 935381, hp := Block73728.hp935381, r := 64789, t := 833062, hrt := by decide, hc1 := Block73728.hc1935381, hpExp := Block73728.hpExp935381, ht := by decide },
  { original := ⟨73782, by norm_num⟩, p := 935393, hp := Block73728.hp935393, r := 34504, t := 813050, hrt := by decide, hc1 := Block73728.hc1935393, hpExp := Block73728.hpExp935393, ht := by decide },
  { original := ⟨73783, by norm_num⟩, p := 935393, hp := Block73728.hp935393, r := 288779, t := 85062, hrt := by decide, hc1 := Block73728.hc1935393, hpExp := Block73728.hpExp935393, ht := by decide },
  { original := ⟨73784, by norm_num⟩, p := 935393, hp := Block73728.hp935393, r := 759086, t := 37281, hrt := by decide, hc1 := Block73728.hc1935393, hpExp := Block73728.hpExp935393, ht := by decide },
  { original := ⟨73785, by norm_num⟩, p := 935399, hp := Block73728.hp935399, r := 132279, t := 368530, hrt := by decide, hc1 := Block73728.hc1935399, hpExp := Block73728.hpExp935399, ht := by decide },
  { original := ⟨73786, by norm_num⟩, p := 935423, hp := Block73728.hp935423, r := 612439, t := 583252, hrt := by decide, hc1 := Block73728.hc1935423, hpExp := Block73728.hpExp935423, ht := by decide },
  { original := ⟨73787, by norm_num⟩, p := 935447, hp := Block73728.hp935447, r := 900002, t := 793661, hrt := by decide, hc1 := Block73728.hc1935447, hpExp := Block73728.hpExp935447, ht := by decide },
  { original := ⟨73788, by norm_num⟩, p := 935507, hp := Block73728.hp935507, r := 288619, t := 574100, hrt := by decide, hc1 := Block73728.hc1935507, hpExp := Block73728.hpExp935507, ht := by decide },
  { original := ⟨73789, by norm_num⟩, p := 935531, hp := Block73728.hp935531, r := 687042, t := 631152, hrt := by decide, hc1 := Block73728.hc1935531, hpExp := Block73728.hpExp935531, ht := by decide },
  { original := ⟨73790, by norm_num⟩, p := 935581, hp := Block73728.hp935581, r := 37378, t := 569782, hrt := by decide, hc1 := Block73728.hc1935581, hpExp := Block73728.hpExp935581, ht := by decide },
  { original := ⟨73791, by norm_num⟩, p := 935587, hp := Block73728.hp935587, r := 778981, t := 782838, hrt := by decide, hc1 := Block73728.hc1935587, hpExp := Block73728.hpExp935587, ht := by decide },
  { original := ⟨73792, by norm_num⟩, p := 935593, hp := Block73728.hp935593, r := 456903, t := 922129, hrt := by decide, hc1 := Block73728.hc1935593, hpExp := Block73728.hpExp935593, ht := by decide },
  { original := ⟨73793, by norm_num⟩, p := 935603, hp := Block73728.hp935603, r := 108083, t := 243792, hrt := by decide, hc1 := Block73728.hc1935603, hpExp := Block73728.hpExp935603, ht := by decide },
  { original := ⟨73794, by norm_num⟩, p := 935639, hp := Block73728.hp935639, r := 248169, t := 259655, hrt := by decide, hc1 := Block73728.hc1935639, hpExp := Block73728.hpExp935639, ht := by decide },
  { original := ⟨73795, by norm_num⟩, p := 935639, hp := Block73728.hp935639, r := 638800, t := 2994, hrt := by decide, hc1 := Block73728.hc1935639, hpExp := Block73728.hpExp935639, ht := by decide },
  { original := ⟨73796, by norm_num⟩, p := 935639, hp := Block73728.hp935639, r := 877249, t := 672990, hrt := by decide, hc1 := Block73728.hc1935639, hpExp := Block73728.hpExp935639, ht := by decide },
  { original := ⟨73797, by norm_num⟩, p := 935651, hp := Block73728.hp935651, r := 127483, t := 691120, hrt := by decide, hc1 := Block73728.hc1935651, hpExp := Block73728.hpExp935651, ht := by decide },
  { original := ⟨73798, by norm_num⟩, p := 935651, hp := Block73728.hp935651, r := 299947, t := 454534, hrt := by decide, hc1 := Block73728.hc1935651, hpExp := Block73728.hpExp935651, ht := by decide },
  { original := ⟨73799, by norm_num⟩, p := 935651, hp := Block73728.hp935651, r := 711859, t := 725648, hrt := by decide, hc1 := Block73728.hc1935651, hpExp := Block73728.hpExp935651, ht := by decide },
  { original := ⟨73800, by norm_num⟩, p := 935653, hp := Block73728.hp935653, r := 412529, t := 10419, hrt := by decide, hc1 := Block73728.hc1935653, hpExp := Block73728.hpExp935653, ht := by decide },
  { original := ⟨73801, by norm_num⟩, p := 935653, hp := Block73728.hp935653, r := 440826, t := 709449, hrt := by decide, hc1 := Block73728.hc1935653, hpExp := Block73728.hpExp935653, ht := by decide },
  { original := ⟨73802, by norm_num⟩, p := 935653, hp := Block73728.hp935653, r := 761914, t := 215785, hrt := by decide, hc1 := Block73728.hc1935653, hpExp := Block73728.hpExp935653, ht := by decide },
  { original := ⟨73803, by norm_num⟩, p := 935699, hp := Block73728.hp935699, r := 331187, t := 315703, hrt := by decide, hc1 := Block73728.hc1935699, hpExp := Block73728.hpExp935699, ht := by decide },
  { original := ⟨73804, by norm_num⟩, p := 935699, hp := Block73728.hp935699, r := 461251, t := 224358, hrt := by decide, hc1 := Block73728.hc1935699, hpExp := Block73728.hpExp935699, ht := by decide },
  { original := ⟨73805, by norm_num⟩, p := 935699, hp := Block73728.hp935699, r := 496097, t := 395638, hrt := by decide, hc1 := Block73728.hc1935699, hpExp := Block73728.hpExp935699, ht := by decide },
  { original := ⟨73806, by norm_num⟩, p := 935707, hp := Block73728.hp935707, r := 769472, t := 213082, hrt := by decide, hc1 := Block73728.hc1935707, hpExp := Block73728.hpExp935707, ht := by decide },
  { original := ⟨73807, by norm_num⟩, p := 935717, hp := Block73728.hp935717, r := 228118, t := 302807, hrt := by decide, hc1 := Block73728.hc1935717, hpExp := Block73728.hpExp935717, ht := by decide },
  { original := ⟨73808, by norm_num⟩, p := 935761, hp := Block73728.hp935761, r := 243026, t := 217475, hrt := by decide, hc1 := Block73728.hc1935761, hpExp := Block73728.hpExp935761, ht := by decide },
  { original := ⟨73809, by norm_num⟩, p := 935761, hp := Block73728.hp935761, r := 341726, t := 671574, hrt := by decide, hc1 := Block73728.hc1935761, hpExp := Block73728.hpExp935761, ht := by decide },
  { original := ⟨73810, by norm_num⟩, p := 935761, hp := Block73728.hp935761, r := 713289, t := 46712, hrt := by decide, hc1 := Block73728.hc1935761, hpExp := Block73728.hpExp935761, ht := by decide },
  { original := ⟨73811, by norm_num⟩, p := 935771, hp := Block73728.hp935771, r := 899992, t := 593317, hrt := by decide, hc1 := Block73728.hc1935771, hpExp := Block73728.hpExp935771, ht := by decide },
  { original := ⟨73812, by norm_num⟩, p := 935777, hp := Block73728.hp935777, r := 206894, t := 698832, hrt := by decide, hc1 := Block73728.hc1935777, hpExp := Block73728.hpExp935777, ht := by decide },
  { original := ⟨73813, by norm_num⟩, p := 935777, hp := Block73728.hp935777, r := 387468, t := 178155, hrt := by decide, hc1 := Block73728.hc1935777, hpExp := Block73728.hpExp935777, ht := by decide },
  { original := ⟨73814, by norm_num⟩, p := 935777, hp := Block73728.hp935777, r := 661588, t := 58790, hrt := by decide, hc1 := Block73728.hc1935777, hpExp := Block73728.hpExp935777, ht := by decide },
  { original := ⟨73815, by norm_num⟩, p := 935791, hp := Block73728.hp935791, r := 117002, t := 340578, hrt := by decide, hc1 := Block73728.hc1935791, hpExp := Block73728.hpExp935791, ht := by decide },
  { original := ⟨73816, by norm_num⟩, p := 935839, hp := Block73728.hp935839, r := 219123, t := 207012, hrt := by decide, hc1 := Block73728.hc1935839, hpExp := Block73728.hpExp935839, ht := by decide },
  { original := ⟨73817, by norm_num⟩, p := 935843, hp := Block73728.hp935843, r := 90154, t := 861978, hrt := by decide, hc1 := Block73728.hc1935843, hpExp := Block73728.hpExp935843, ht := by decide },
  { original := ⟨73818, by norm_num⟩, p := 935843, hp := Block73728.hp935843, r := 143444, t := 825520, hrt := by decide, hc1 := Block73728.hc1935843, hpExp := Block73728.hpExp935843, ht := by decide },
  { original := ⟨73819, by norm_num⟩, p := 935843, hp := Block73728.hp935843, r := 642491, t := 184188, hrt := by decide, hc1 := Block73728.hc1935843, hpExp := Block73728.hpExp935843, ht := by decide },
  { original := ⟨73820, by norm_num⟩, p := 935861, hp := Block73728.hp935861, r := 920843, t := 517488, hrt := by decide, hc1 := Block73728.hc1935861, hpExp := Block73728.hpExp935861, ht := by decide },
  { original := ⟨73821, by norm_num⟩, p := 935971, hp := Block73728.hp935971, r := 512230, t := 877365, hrt := by decide, hc1 := Block73728.hc1935971, hpExp := Block73728.hpExp935971, ht := by decide },
  { original := ⟨73822, by norm_num⟩, p := 936007, hp := Block73728.hp936007, r := 654592, t := 507981, hrt := by decide, hc1 := Block73728.hc1936007, hpExp := Block73728.hpExp936007, ht := by decide },
  { original := ⟨73823, by norm_num⟩, p := 936007, hp := Block73728.hp936007, r := 777106, t := 382274, hrt := by decide, hc1 := Block73728.hc1936007, hpExp := Block73728.hpExp936007, ht := by decide },
  { original := ⟨73824, by norm_num⟩, p := 936007, hp := Block73728.hp936007, r := 814413, t := 45752, hrt := by decide, hc1 := Block73728.hc1936007, hpExp := Block73728.hpExp936007, ht := by decide },
  { original := ⟨73825, by norm_num⟩, p := 936029, hp := Block73728.hp936029, r := 43381, t := 39109, hrt := by decide, hc1 := Block73728.hc1936029, hpExp := Block73728.hpExp936029, ht := by decide },
  { original := ⟨73826, by norm_num⟩, p := 936053, hp := Block73728.hp936053, r := 858329, t := 467564, hrt := by decide, hc1 := Block73728.hc1936053, hpExp := Block73728.hpExp936053, ht := by decide },
  { original := ⟨73827, by norm_num⟩, p := 936127, hp := Block73728.hp936127, r := 895467, t := 657825, hrt := by decide, hc1 := Block73728.hc1936127, hpExp := Block73728.hpExp936127, ht := by decide },
  { original := ⟨73828, by norm_num⟩, p := 936151, hp := Block73728.hp936151, r := 792032, t := 297235, hrt := by decide, hc1 := Block73728.hc1936151, hpExp := Block73728.hpExp936151, ht := by decide },
  { original := ⟨73829, by norm_num⟩, p := 936161, hp := Block73728.hp936161, r := 58076, t := 524388, hrt := by decide, hc1 := Block73728.hc1936161, hpExp := Block73728.hpExp936161, ht := by decide },
  { original := ⟨73830, by norm_num⟩, p := 936179, hp := Block73728.hp936179, r := 389864, t := 543413, hrt := by decide, hc1 := Block73728.hc1936179, hpExp := Block73728.hpExp936179, ht := by decide },
  { original := ⟨73831, by norm_num⟩, p := 936181, hp := Block73728.hp936181, r := 267402, t := 935463, hrt := by decide, hc1 := Block73728.hc1936181, hpExp := Block73728.hpExp936181, ht := by decide },
  { original := ⟨73832, by norm_num⟩, p := 936197, hp := Block73728.hp936197, r := 643583, t := 636930, hrt := by decide, hc1 := Block73728.hc1936197, hpExp := Block73728.hpExp936197, ht := by decide },
  { original := ⟨73833, by norm_num⟩, p := 936197, hp := Block73728.hp936197, r := 724748, t := 611232, hrt := by decide, hc1 := Block73728.hc1936197, hpExp := Block73728.hpExp936197, ht := by decide },
  { original := ⟨73834, by norm_num⟩, p := 936197, hp := Block73728.hp936197, r := 820741, t := 624232, hrt := by decide, hc1 := Block73728.hc1936197, hpExp := Block73728.hpExp936197, ht := by decide },
  { original := ⟨73835, by norm_num⟩, p := 936203, hp := Block73728.hp936203, r := 4032, t := 595123, hrt := by decide, hc1 := Block73728.hc1936203, hpExp := Block73728.hpExp936203, ht := by decide },
  { original := ⟨73836, by norm_num⟩, p := 936203, hp := Block73728.hp936203, r := 104888, t := 468015, hrt := by decide, hc1 := Block73728.hc1936203, hpExp := Block73728.hpExp936203, ht := by decide },
  { original := ⟨73837, by norm_num⟩, p := 936203, hp := Block73728.hp936203, r := 512941, t := 809268, hrt := by decide, hc1 := Block73728.hc1936203, hpExp := Block73728.hpExp936203, ht := by decide },
  { original := ⟨73838, by norm_num⟩, p := 936223, hp := Block73728.hp936223, r := 7340, t := 474432, hrt := by decide, hc1 := Block73728.hc1936223, hpExp := Block73728.hpExp936223, ht := by decide },
  { original := ⟨73839, by norm_num⟩, p := 936223, hp := Block73728.hp936223, r := 291416, t := 74179, hrt := by decide, hc1 := Block73728.hc1936223, hpExp := Block73728.hpExp936223, ht := by decide },
  { original := ⟨73840, by norm_num⟩, p := 936223, hp := Block73728.hp936223, r := 736563, t := 387612, hrt := by decide, hc1 := Block73728.hc1936223, hpExp := Block73728.hpExp936223, ht := by decide },
  { original := ⟨73841, by norm_num⟩, p := 936227, hp := Block73728.hp936227, r := 222458, t := 882649, hrt := by decide, hc1 := Block73728.hc1936227, hpExp := Block73728.hpExp936227, ht := by decide },
  { original := ⟨73842, by norm_num⟩, p := 936259, hp := Block73728.hp936259, r := 449562, t := 221303, hrt := by decide, hc1 := Block73728.hc1936259, hpExp := Block73728.hpExp936259, ht := by decide },
  { original := ⟨73843, by norm_num⟩, p := 936281, hp := Block73728.hp936281, r := 513454, t := 191602, hrt := by decide, hc1 := Block73728.hc1936281, hpExp := Block73728.hpExp936281, ht := by decide },
  { original := ⟨73844, by norm_num⟩, p := 936281, hp := Block73728.hp936281, r := 600240, t := 707491, hrt := by decide, hc1 := Block73728.hc1936281, hpExp := Block73728.hpExp936281, ht := by decide },
  { original := ⟨73845, by norm_num⟩, p := 936281, hp := Block73728.hp936281, r := 911450, t := 37188, hrt := by decide, hc1 := Block73728.hc1936281, hpExp := Block73728.hpExp936281, ht := by decide },
  { original := ⟨73846, by norm_num⟩, p := 936283, hp := Block73728.hp936283, r := 86739, t := 506881, hrt := by decide, hc1 := Block73728.hc1936283, hpExp := Block73728.hpExp936283, ht := by decide },
  { original := ⟨73847, by norm_num⟩, p := 936311, hp := Block73728.hp936311, r := 321746, t := 824283, hrt := by decide, hc1 := Block73728.hc1936311, hpExp := Block73728.hpExp936311, ht := by decide },
  { original := ⟨73848, by norm_num⟩, p := 936319, hp := Block73728.hp936319, r := 263347, t := 232944, hrt := by decide, hc1 := Block73728.hc1936319, hpExp := Block73728.hpExp936319, ht := by decide },
  { original := ⟨73849, by norm_num⟩, p := 936401, hp := Block73728.hp936401, r := 461712, t := 465835, hrt := by decide, hc1 := Block73728.hc1936401, hpExp := Block73728.hpExp936401, ht := by decide },
  { original := ⟨73850, by norm_num⟩, p := 936413, hp := Block73728.hp936413, r := 607655, t := 210319, hrt := by decide, hc1 := Block73728.hc1936413, hpExp := Block73728.hpExp936413, ht := by decide },
  { original := ⟨73851, by norm_num⟩, p := 936437, hp := Block73728.hp936437, r := 519365, t := 115468, hrt := by decide, hc1 := Block73728.hc1936437, hpExp := Block73728.hpExp936437, ht := by decide },
  { original := ⟨73852, by norm_num⟩, p := 936469, hp := Block73728.hp936469, r := 335064, t := 563933, hrt := by decide, hc1 := Block73728.hc1936469, hpExp := Block73728.hpExp936469, ht := by decide },
  { original := ⟨73853, by norm_num⟩, p := 936493, hp := Block73728.hp936493, r := 71123, t := 38425, hrt := by decide, hc1 := Block73728.hc1936493, hpExp := Block73728.hpExp936493, ht := by decide },
  { original := ⟨73854, by norm_num⟩, p := 936493, hp := Block73728.hp936493, r := 355545, t := 755850, hrt := by decide, hc1 := Block73728.hc1936493, hpExp := Block73728.hpExp936493, ht := by decide },
  { original := ⟨73855, by norm_num⟩, p := 936493, hp := Block73728.hp936493, r := 606678, t := 142218, hrt := by decide, hc1 := Block73728.hc1936493, hpExp := Block73728.hpExp936493, ht := by decide },
  { original := ⟨73856, by norm_num⟩, p := 936511, hp := Block73728.hp936511, r := 895032, t := 47543, hrt := by decide, hc1 := Block73728.hc1936511, hpExp := Block73728.hpExp936511, ht := by decide },
  { original := ⟨73857, by norm_num⟩, p := 936521, hp := Block73728.hp936521, r := 89518, t := 583208, hrt := by decide, hc1 := Block73728.hc1936521, hpExp := Block73728.hpExp936521, ht := by decide },
  { original := ⟨73858, by norm_num⟩, p := 936527, hp := Block73728.hp936527, r := 207047, t := 843359, hrt := by decide, hc1 := Block73728.hc1936527, hpExp := Block73728.hpExp936527, ht := by decide },
  { original := ⟨73859, by norm_num⟩, p := 936539, hp := Block73728.hp936539, r := 459939, t := 275186, hrt := by decide, hc1 := Block73728.hc1936539, hpExp := Block73728.hpExp936539, ht := by decide },
  { original := ⟨73860, by norm_num⟩, p := 936539, hp := Block73728.hp936539, r := 722341, t := 399972, hrt := by decide, hc1 := Block73728.hc1936539, hpExp := Block73728.hpExp936539, ht := by decide },
  { original := ⟨73861, by norm_num⟩, p := 936539, hp := Block73728.hp936539, r := 797927, t := 261381, hrt := by decide, hc1 := Block73728.hc1936539, hpExp := Block73728.hpExp936539, ht := by decide },
  { original := ⟨73862, by norm_num⟩, p := 936557, hp := Block73728.hp936557, r := 234004, t := 909043, hrt := by decide, hc1 := Block73728.hc1936557, hpExp := Block73728.hpExp936557, ht := by decide },
  { original := ⟨73863, by norm_num⟩, p := 936557, hp := Block73728.hp936557, r := 856229, t := 445306, hrt := by decide, hc1 := Block73728.hc1936557, hpExp := Block73728.hpExp936557, ht := by decide },
  { original := ⟨73864, by norm_num⟩, p := 936557, hp := Block73728.hp936557, r := 893724, t := 518765, hrt := by decide, hc1 := Block73728.hc1936557, hpExp := Block73728.hpExp936557, ht := by decide },
  { original := ⟨73865, by norm_num⟩, p := 936587, hp := Block73728.hp936587, r := 466098, t := 755660, hrt := by decide, hc1 := Block73728.hc1936587, hpExp := Block73728.hpExp936587, ht := by decide },
  { original := ⟨73866, by norm_num⟩, p := 936599, hp := Block73728.hp936599, r := 287102, t := 470842, hrt := by decide, hc1 := Block73728.hc1936599, hpExp := Block73728.hpExp936599, ht := by decide },
  { original := ⟨73867, by norm_num⟩, p := 936619, hp := Block73728.hp936619, r := 570747, t := 281279, hrt := by decide, hc1 := Block73728.hc1936619, hpExp := Block73728.hpExp936619, ht := by decide },
  { original := ⟨73868, by norm_num⟩, p := 936659, hp := Block73728.hp936659, r := 48148, t := 192054, hrt := by decide, hc1 := Block73728.hc1936659, hpExp := Block73728.hpExp936659, ht := by decide },
  { original := ⟨73869, by norm_num⟩, p := 936667, hp := Block73728.hp936667, r := 56049, t := 497085, hrt := by decide, hc1 := Block73728.hc1936667, hpExp := Block73728.hpExp936667, ht := by decide },
  { original := ⟨73870, by norm_num⟩, p := 936667, hp := Block73728.hp936667, r := 680359, t := 461555, hrt := by decide, hc1 := Block73728.hc1936667, hpExp := Block73728.hpExp936667, ht := by decide },
  { original := ⟨73871, by norm_num⟩, p := 936667, hp := Block73728.hp936667, r := 752131, t := 914694, hrt := by decide, hc1 := Block73728.hc1936667, hpExp := Block73728.hpExp936667, ht := by decide },
  { original := ⟨73872, by norm_num⟩, p := 936673, hp := Block73728.hp936673, r := 194018, t := 564903, hrt := by decide, hc1 := Block73728.hc1936673, hpExp := Block73728.hpExp936673, ht := by decide },
  { original := ⟨73873, by norm_num⟩, p := 936679, hp := Block73728.hp936679, r := 401073, t := 916499, hrt := by decide, hc1 := Block73728.hc1936679, hpExp := Block73728.hpExp936679, ht := by decide },
  { original := ⟨73874, by norm_num⟩, p := 936697, hp := Block73728.hp936697, r := 175976, t := 175616, hrt := by decide, hc1 := Block73728.hc1936697, hpExp := Block73728.hpExp936697, ht := by decide },
  { original := ⟨73875, by norm_num⟩, p := 936697, hp := Block73728.hp936697, r := 416815, t := 262102, hrt := by decide, hc1 := Block73728.hc1936697, hpExp := Block73728.hpExp936697, ht := by decide },
  { original := ⟨73876, by norm_num⟩, p := 936697, hp := Block73728.hp936697, r := 736423, t := 498979, hrt := by decide, hc1 := Block73728.hc1936697, hpExp := Block73728.hpExp936697, ht := by decide },
  { original := ⟨73877, by norm_num⟩, p := 936709, hp := Block73728.hp936709, r := 34478, t := 737757, hrt := by decide, hc1 := Block73728.hc1936709, hpExp := Block73728.hpExp936709, ht := by decide },
  { original := ⟨73878, by norm_num⟩, p := 936713, hp := Block73728.hp936713, r := 571693, t := 903149, hrt := by decide, hc1 := Block73728.hc1936713, hpExp := Block73728.hpExp936713, ht := by decide },
  { original := ⟨73879, by norm_num⟩, p := 936713, hp := Block73728.hp936713, r := 854074, t := 447500, hrt := by decide, hc1 := Block73728.hc1936713, hpExp := Block73728.hpExp936713, ht := by decide },
  { original := ⟨73880, by norm_num⟩, p := 936713, hp := Block73728.hp936713, r := 860079, t := 522777, hrt := by decide, hc1 := Block73728.hc1936713, hpExp := Block73728.hpExp936713, ht := by decide },
  { original := ⟨73881, by norm_num⟩, p := 936739, hp := Block73728.hp936739, r := 534812, t := 855180, hrt := by decide, hc1 := Block73728.hc1936739, hpExp := Block73728.hpExp936739, ht := by decide },
  { original := ⟨73882, by norm_num⟩, p := 936773, hp := Block73728.hp936773, r := 861305, t := 871951, hrt := by decide, hc1 := Block73728.hc1936773, hpExp := Block73728.hpExp936773, ht := by decide },
  { original := ⟨73883, by norm_num⟩, p := 936797, hp := Block73728.hp936797, r := 924996, t := 286385, hrt := by decide, hc1 := Block73728.hc1936797, hpExp := Block73728.hpExp936797, ht := by decide },
  { original := ⟨73884, by norm_num⟩, p := 936811, hp := Block73728.hp936811, r := 504008, t := 4984, hrt := by decide, hc1 := Block73728.hc1936811, hpExp := Block73728.hpExp936811, ht := by decide },
  { original := ⟨73885, by norm_num⟩, p := 936811, hp := Block73728.hp936811, r := 651678, t := 286183, hrt := by decide, hc1 := Block73728.hc1936811, hpExp := Block73728.hpExp936811, ht := by decide },
  { original := ⟨73886, by norm_num⟩, p := 936811, hp := Block73728.hp936811, r := 722209, t := 645644, hrt := by decide, hc1 := Block73728.hc1936811, hpExp := Block73728.hpExp936811, ht := by decide },
  { original := ⟨73887, by norm_num⟩, p := 936827, hp := Block73728.hp936827, r := 355174, t := 583623, hrt := by decide, hc1 := Block73728.hc1936827, hpExp := Block73728.hpExp936827, ht := by decide },
  { original := ⟨73888, by norm_num⟩, p := 936869, hp := Block73728.hp936869, r := 185877, t := 302945, hrt := by decide, hc1 := Block73728.hc1936869, hpExp := Block73728.hpExp936869, ht := by decide },
  { original := ⟨73889, by norm_num⟩, p := 936869, hp := Block73728.hp936869, r := 579765, t := 731324, hrt := by decide, hc1 := Block73728.hc1936869, hpExp := Block73728.hpExp936869, ht := by decide },
  { original := ⟨73890, by norm_num⟩, p := 936869, hp := Block73728.hp936869, r := 603390, t := 839469, hrt := by decide, hc1 := Block73728.hc1936869, hpExp := Block73728.hpExp936869, ht := by decide },
  { original := ⟨73891, by norm_num⟩, p := 936889, hp := Block73728.hp936889, r := 724810, t := 160914, hrt := by decide, hc1 := Block73728.hc1936889, hpExp := Block73728.hpExp936889, ht := by decide },
  { original := ⟨73892, by norm_num⟩, p := 936907, hp := Block73728.hp936907, r := 596872, t := 630280, hrt := by decide, hc1 := Block73728.hc1936907, hpExp := Block73728.hpExp936907, ht := by decide },
  { original := ⟨73893, by norm_num⟩, p := 936911, hp := Block73728.hp936911, r := 129691, t := 199996, hrt := by decide, hc1 := Block73728.hc1936911, hpExp := Block73728.hpExp936911, ht := by decide },
  { original := ⟨73894, by norm_num⟩, p := 936937, hp := Block73728.hp936937, r := 112067, t := 732689, hrt := by decide, hc1 := Block73728.hc1936937, hpExp := Block73728.hpExp936937, ht := by decide },
  { original := ⟨73895, by norm_num⟩, p := 936941, hp := Block73728.hp936941, r := 399474, t := 458091, hrt := by decide, hc1 := Block73728.hc1936941, hpExp := Block73728.hpExp936941, ht := by decide },
  { original := ⟨73896, by norm_num⟩, p := 936941, hp := Block73728.hp936941, r := 404821, t := 706334, hrt := by decide, hc1 := Block73728.hc1936941, hpExp := Block73728.hpExp936941, ht := by decide },
  { original := ⟨73897, by norm_num⟩, p := 936941, hp := Block73728.hp936941, r := 546326, t := 709457, hrt := by decide, hc1 := Block73728.hc1936941, hpExp := Block73728.hpExp936941, ht := by decide },
  { original := ⟨73898, by norm_num⟩, p := 936953, hp := Block73728.hp936953, r := 752738, t := 91831, hrt := by decide, hc1 := Block73728.hc1936953, hpExp := Block73728.hpExp936953, ht := by decide },
  { original := ⟨73899, by norm_num⟩, p := 937003, hp := Block73728.hp937003, r := 139637, t := 839391, hrt := by decide, hc1 := Block73728.hc1937003, hpExp := Block73728.hpExp937003, ht := by decide },
  { original := ⟨73900, by norm_num⟩, p := 937007, hp := Block73728.hp937007, r := 611805, t := 921661, hrt := by decide, hc1 := Block73728.hc1937007, hpExp := Block73728.hpExp937007, ht := by decide },
  { original := ⟨73901, by norm_num⟩, p := 937009, hp := Block73728.hp937009, r := 791499, t := 214834, hrt := by decide, hc1 := Block73728.hc1937009, hpExp := Block73728.hpExp937009, ht := by decide },
  { original := ⟨73902, by norm_num⟩, p := 937031, hp := Block73728.hp937031, r := 24002, t := 519633, hrt := by decide, hc1 := Block73728.hc1937031, hpExp := Block73728.hpExp937031, ht := by decide },
  { original := ⟨73903, by norm_num⟩, p := 937067, hp := Block73728.hp937067, r := 513414, t := 47197, hrt := by decide, hc1 := Block73728.hc1937067, hpExp := Block73728.hpExp937067, ht := by decide },
  { original := ⟨73904, by norm_num⟩, p := 937127, hp := Block73728.hp937127, r := 773292, t := 590100, hrt := by decide, hc1 := Block73728.hc1937127, hpExp := Block73728.hpExp937127, ht := by decide },
  { original := ⟨73905, by norm_num⟩, p := 937147, hp := Block73728.hp937147, r := 458393, t := 828059, hrt := by decide, hc1 := Block73728.hc1937147, hpExp := Block73728.hpExp937147, ht := by decide },
  { original := ⟨73906, by norm_num⟩, p := 937171, hp := Block73728.hp937171, r := 755757, t := 762756, hrt := by decide, hc1 := Block73728.hc1937171, hpExp := Block73728.hpExp937171, ht := by decide },
  { original := ⟨73907, by norm_num⟩, p := 937187, hp := Block73728.hp937187, r := 810449, t := 426879, hrt := by decide, hc1 := Block73728.hc1937187, hpExp := Block73728.hpExp937187, ht := by decide },
  { original := ⟨73908, by norm_num⟩, p := 937229, hp := Block73728.hp937229, r := 307313, t := 603722, hrt := by decide, hc1 := Block73728.hc1937229, hpExp := Block73728.hpExp937229, ht := by decide },
  { original := ⟨73909, by norm_num⟩, p := 937331, hp := Block73728.hp937331, r := 783949, t := 409953, hrt := by decide, hc1 := Block73728.hc1937331, hpExp := Block73728.hpExp937331, ht := by decide },
  { original := ⟨73910, by norm_num⟩, p := 937373, hp := Block73728.hp937373, r := 143757, t := 449296, hrt := by decide, hc1 := Block73728.hc1937373, hpExp := Block73728.hpExp937373, ht := by decide },
  { original := ⟨73911, by norm_num⟩, p := 937429, hp := Block73728.hp937429, r := 695959, t := 549730, hrt := by decide, hc1 := Block73728.hc1937429, hpExp := Block73728.hpExp937429, ht := by decide },
  { original := ⟨73912, by norm_num⟩, p := 937459, hp := Block73728.hp937459, r := 606336, t := 462384, hrt := by decide, hc1 := Block73728.hc1937459, hpExp := Block73728.hpExp937459, ht := by decide },
  { original := ⟨73913, by norm_num⟩, p := 937463, hp := Block73728.hp937463, r := 523088, t := 238283, hrt := by decide, hc1 := Block73728.hc1937463, hpExp := Block73728.hpExp937463, ht := by decide },
  { original := ⟨73914, by norm_num⟩, p := 937463, hp := Block73728.hp937463, r := 732543, t := 502808, hrt := by decide, hc1 := Block73728.hc1937463, hpExp := Block73728.hpExp937463, ht := by decide },
  { original := ⟨73915, by norm_num⟩, p := 937463, hp := Block73728.hp937463, r := 811108, t := 196372, hrt := by decide, hc1 := Block73728.hc1937463, hpExp := Block73728.hpExp937463, ht := by decide },
  { original := ⟨73916, by norm_num⟩, p := 937477, hp := Block73728.hp937477, r := 81526, t := 793360, hrt := by decide, hc1 := Block73728.hc1937477, hpExp := Block73728.hpExp937477, ht := by decide },
  { original := ⟨73917, by norm_num⟩, p := 937481, hp := Block73728.hp937481, r := 774902, t := 604946, hrt := by decide, hc1 := Block73728.hc1937481, hpExp := Block73728.hpExp937481, ht := by decide },
  { original := ⟨73918, by norm_num⟩, p := 937501, hp := Block73728.hp937501, r := 67490, t := 591173, hrt := by decide, hc1 := Block73728.hc1937501, hpExp := Block73728.hpExp937501, ht := by decide },
  { original := ⟨73919, by norm_num⟩, p := 937511, hp := Block73728.hp937511, r := 448053, t := 511286, hrt := by decide, hc1 := Block73728.hc1937511, hpExp := Block73728.hpExp937511, ht := by decide },
  { original := ⟨73920, by norm_num⟩, p := 937537, hp := Block73728.hp937537, r := 303623, t := 548768, hrt := by decide, hc1 := Block73728.hc1937537, hpExp := Block73728.hpExp937537, ht := by decide },
  { original := ⟨73921, by norm_num⟩, p := 937571, hp := Block73728.hp937571, r := 270719, t := 635103, hrt := by decide, hc1 := Block73728.hc1937571, hpExp := Block73728.hpExp937571, ht := by decide },
  { original := ⟨73922, by norm_num⟩, p := 937571, hp := Block73728.hp937571, r := 470200, t := 535859, hrt := by decide, hc1 := Block73728.hc1937571, hpExp := Block73728.hpExp937571, ht := by decide },
  { original := ⟨73923, by norm_num⟩, p := 937571, hp := Block73728.hp937571, r := 844896, t := 704180, hrt := by decide, hc1 := Block73728.hc1937571, hpExp := Block73728.hpExp937571, ht := by decide },
  { original := ⟨73924, by norm_num⟩, p := 937577, hp := Block73728.hp937577, r := 693167, t := 801648, hrt := by decide, hc1 := Block73728.hc1937577, hpExp := Block73728.hpExp937577, ht := by decide },
  { original := ⟨73925, by norm_num⟩, p := 937627, hp := Block73728.hp937627, r := 233170, t := 903445, hrt := by decide, hc1 := Block73728.hc1937627, hpExp := Block73728.hpExp937627, ht := by decide },
  { original := ⟨73926, by norm_num⟩, p := 937661, hp := Block73728.hp937661, r := 570889, t := 286208, hrt := by decide, hc1 := Block73728.hc1937661, hpExp := Block73728.hpExp937661, ht := by decide },
  { original := ⟨73927, by norm_num⟩, p := 937663, hp := Block73728.hp937663, r := 640234, t := 795937, hrt := by decide, hc1 := Block73728.hc1937663, hpExp := Block73728.hpExp937663, ht := by decide },
  { original := ⟨73928, by norm_num⟩, p := 937667, hp := Block73728.hp937667, r := 684337, t := 424087, hrt := by decide, hc1 := Block73728.hc1937667, hpExp := Block73728.hpExp937667, ht := by decide },
  { original := ⟨73929, by norm_num⟩, p := 937679, hp := Block73728.hp937679, r := 495192, t := 895972, hrt := by decide, hc1 := Block73728.hc1937679, hpExp := Block73728.hpExp937679, ht := by decide },
  { original := ⟨73930, by norm_num⟩, p := 937679, hp := Block73728.hp937679, r := 664840, t := 770787, hrt := by decide, hc1 := Block73728.hc1937679, hpExp := Block73728.hpExp937679, ht := by decide },
  { original := ⟨73931, by norm_num⟩, p := 937679, hp := Block73728.hp937679, r := 695415, t := 208599, hrt := by decide, hc1 := Block73728.hc1937679, hpExp := Block73728.hpExp937679, ht := by decide },
  { original := ⟨73932, by norm_num⟩, p := 937681, hp := Block73728.hp937681, r := 99063, t := 661270, hrt := by decide, hc1 := Block73728.hc1937681, hpExp := Block73728.hpExp937681, ht := by decide },
  { original := ⟨73933, by norm_num⟩, p := 937721, hp := Block73728.hp937721, r := 287746, t := 482981, hrt := by decide, hc1 := Block73728.hc1937721, hpExp := Block73728.hpExp937721, ht := by decide },
  { original := ⟨73934, by norm_num⟩, p := 937747, hp := Block73728.hp937747, r := 761939, t := 10409, hrt := by decide, hc1 := Block73728.hc1937747, hpExp := Block73728.hpExp937747, ht := by decide },
  { original := ⟨73935, by norm_num⟩, p := 937751, hp := Block73728.hp937751, r := 604480, t := 805182, hrt := by decide, hc1 := Block73728.hc1937751, hpExp := Block73728.hpExp937751, ht := by decide },
  { original := ⟨73936, by norm_num⟩, p := 937789, hp := Block73728.hp937789, r := 51440, t := 95363, hrt := by decide, hc1 := Block73728.hc1937789, hpExp := Block73728.hpExp937789, ht := by decide },
  { original := ⟨73937, by norm_num⟩, p := 937847, hp := Block73728.hp937847, r := 528749, t := 781833, hrt := by decide, hc1 := Block73728.hc1937847, hpExp := Block73728.hpExp937847, ht := by decide },
  { original := ⟨73938, by norm_num⟩, p := 937883, hp := Block73728.hp937883, r := 96064, t := 134650, hrt := by decide, hc1 := Block73728.hc1937883, hpExp := Block73728.hpExp937883, ht := by decide },
  { original := ⟨73939, by norm_num⟩, p := 937891, hp := Block73728.hp937891, r := 354576, t := 760294, hrt := by decide, hc1 := Block73728.hc1937891, hpExp := Block73728.hpExp937891, ht := by decide },
  { original := ⟨73940, by norm_num⟩, p := 937919, hp := Block73728.hp937919, r := 65477, t := 556668, hrt := by decide, hc1 := Block73728.hc1937919, hpExp := Block73728.hpExp937919, ht := by decide },
  { original := ⟨73941, by norm_num⟩, p := 937949, hp := Block73728.hp937949, r := 3957, t := 870913, hrt := by decide, hc1 := Block73728.hc1937949, hpExp := Block73728.hpExp937949, ht := by decide },
  { original := ⟨73942, by norm_num⟩, p := 937949, hp := Block73728.hp937949, r := 620484, t := 332279, hrt := by decide, hc1 := Block73728.hc1937949, hpExp := Block73728.hpExp937949, ht := by decide },
  { original := ⟨73943, by norm_num⟩, p := 937949, hp := Block73728.hp937949, r := 876329, t := 672706, hrt := by decide, hc1 := Block73728.hc1937949, hpExp := Block73728.hpExp937949, ht := by decide },
  { original := ⟨73944, by norm_num⟩, p := 937969, hp := Block73728.hp937969, r := 421057, t := 481240, hrt := by decide, hc1 := Block73728.hc1937969, hpExp := Block73728.hpExp937969, ht := by decide },
  { original := ⟨73945, by norm_num⟩, p := 937969, hp := Block73728.hp937969, r := 545151, t := 537357, hrt := by decide, hc1 := Block73728.hc1937969, hpExp := Block73728.hpExp937969, ht := by decide },
  { original := ⟨73946, by norm_num⟩, p := 937969, hp := Block73728.hp937969, r := 721508, t := 857341, hrt := by decide, hc1 := Block73728.hc1937969, hpExp := Block73728.hpExp937969, ht := by decide },
  { original := ⟨73947, by norm_num⟩, p := 937991, hp := Block73728.hp937991, r := 597508, t := 9102, hrt := by decide, hc1 := Block73728.hc1937991, hpExp := Block73728.hpExp937991, ht := by decide },
  { original := ⟨73948, by norm_num⟩, p := 938017, hp := Block73728.hp938017, r := 302537, t := 599725, hrt := by decide, hc1 := Block73728.hc1938017, hpExp := Block73728.hpExp938017, ht := by decide },
  { original := ⟨73949, by norm_num⟩, p := 938023, hp := Block73728.hp938023, r := 45668, t := 515250, hrt := by decide, hc1 := Block73728.hc1938023, hpExp := Block73728.hpExp938023, ht := by decide },
  { original := ⟨73950, by norm_num⟩, p := 938051, hp := Block73728.hp938051, r := 391434, t := 664283, hrt := by decide, hc1 := Block73728.hc1938051, hpExp := Block73728.hpExp938051, ht := by decide },
  { original := ⟨73951, by norm_num⟩, p := 938053, hp := Block73728.hp938053, r := 10268, t := 747607, hrt := by decide, hc1 := Block73728.hc1938053, hpExp := Block73728.hpExp938053, ht := by decide },
  { original := ⟨73952, by norm_num⟩, p := 938057, hp := Block73728.hp938057, r := 188795, t := 327635, hrt := by decide, hc1 := Block73728.hc1938057, hpExp := Block73728.hpExp938057, ht := by decide },
  { original := ⟨73953, by norm_num⟩, p := 938059, hp := Block73728.hp938059, r := 55439, t := 446035, hrt := by decide, hc1 := Block73728.hc1938059, hpExp := Block73728.hpExp938059, ht := by decide },
  { original := ⟨73954, by norm_num⟩, p := 938059, hp := Block73728.hp938059, r := 411040, t := 557119, hrt := by decide, hc1 := Block73728.hc1938059, hpExp := Block73728.hpExp938059, ht := by decide },
  { original := ⟨73955, by norm_num⟩, p := 938059, hp := Block73728.hp938059, r := 554531, t := 872964, hrt := by decide, hc1 := Block73728.hc1938059, hpExp := Block73728.hpExp938059, ht := by decide },
  { original := ⟨73956, by norm_num⟩, p := 938071, hp := Block73728.hp938071, r := 61969, t := 700000, hrt := by decide, hc1 := Block73728.hc1938071, hpExp := Block73728.hpExp938071, ht := by decide },
  { original := ⟨73957, by norm_num⟩, p := 938071, hp := Block73728.hp938071, r := 125912, t := 661500, hrt := by decide, hc1 := Block73728.hc1938071, hpExp := Block73728.hpExp938071, ht := by decide },
  { original := ⟨73958, by norm_num⟩, p := 938071, hp := Block73728.hp938071, r := 671613, t := 514642, hrt := by decide, hc1 := Block73728.hc1938071, hpExp := Block73728.hpExp938071, ht := by decide },
  { original := ⟨73959, by norm_num⟩, p := 938089, hp := Block73728.hp938089, r := 745896, t := 922298, hrt := by decide, hc1 := Block73728.hc1938089, hpExp := Block73728.hpExp938089, ht := by decide },
  { original := ⟨73960, by norm_num⟩, p := 938129, hp := Block73728.hp938129, r := 203382, t := 76726, hrt := by decide, hc1 := Block73728.hc1938129, hpExp := Block73728.hpExp938129, ht := by decide },
  { original := ⟨73961, by norm_num⟩, p := 938183, hp := Block73728.hp938183, r := 121758, t := 556376, hrt := by decide, hc1 := Block73728.hc1938183, hpExp := Block73728.hpExp938183, ht := by decide },
  { original := ⟨73962, by norm_num⟩, p := 938183, hp := Block73728.hp938183, r := 130483, t := 192279, hrt := by decide, hc1 := Block73728.hc1938183, hpExp := Block73728.hpExp938183, ht := by decide },
  { original := ⟨73963, by norm_num⟩, p := 938183, hp := Block73728.hp938183, r := 191445, t := 189528, hrt := by decide, hc1 := Block73728.hc1938183, hpExp := Block73728.hpExp938183, ht := by decide },
  { original := ⟨73964, by norm_num⟩, p := 938219, hp := Block73728.hp938219, r := 69048, t := 16001, hrt := by decide, hc1 := Block73728.hc1938219, hpExp := Block73728.hpExp938219, ht := by decide },
  { original := ⟨73965, by norm_num⟩, p := 938219, hp := Block73728.hp938219, r := 389235, t := 791809, hrt := by decide, hc1 := Block73728.hc1938219, hpExp := Block73728.hpExp938219, ht := by decide },
  { original := ⟨73966, by norm_num⟩, p := 938219, hp := Block73728.hp938219, r := 772011, t := 130409, hrt := by decide, hc1 := Block73728.hc1938219, hpExp := Block73728.hpExp938219, ht := by decide },
  { original := ⟨73967, by norm_num⟩, p := 938243, hp := Block73728.hp938243, r := 130673, t := 616326, hrt := by decide, hc1 := Block73728.hc1938243, hpExp := Block73728.hpExp938243, ht := by decide },
  { original := ⟨73968, by norm_num⟩, p := 938251, hp := Block73728.hp938251, r := 189748, t := 262021, hrt := by decide, hc1 := Block73728.hc1938251, hpExp := Block73728.hpExp938251, ht := by decide },
  { original := ⟨73969, by norm_num⟩, p := 938257, hp := Block73728.hp938257, r := 757561, t := 183714, hrt := by decide, hc1 := Block73728.hc1938257, hpExp := Block73728.hpExp938257, ht := by decide },
  { original := ⟨73970, by norm_num⟩, p := 938263, hp := Block73728.hp938263, r := 252927, t := 352537, hrt := by decide, hc1 := Block73728.hc1938263, hpExp := Block73728.hpExp938263, ht := by decide },
  { original := ⟨73971, by norm_num⟩, p := 938309, hp := Block73728.hp938309, r := 144533, t := 921843, hrt := by decide, hc1 := Block73728.hc1938309, hpExp := Block73728.hpExp938309, ht := by decide },
  { original := ⟨73972, by norm_num⟩, p := 938323, hp := Block73728.hp938323, r := 415490, t := 668705, hrt := by decide, hc1 := Block73728.hc1938323, hpExp := Block73728.hpExp938323, ht := by decide },
  { original := ⟨73973, by norm_num⟩, p := 938323, hp := Block73728.hp938323, r := 629245, t := 931903, hrt := by decide, hc1 := Block73728.hc1938323, hpExp := Block73728.hpExp938323, ht := by decide },
  { original := ⟨73974, by norm_num⟩, p := 938323, hp := Block73728.hp938323, r := 741315, t := 276038, hrt := by decide, hc1 := Block73728.hc1938323, hpExp := Block73728.hpExp938323, ht := by decide },
  { original := ⟨73975, by norm_num⟩, p := 938341, hp := Block73728.hp938341, r := 925756, t := 510473, hrt := by decide, hc1 := Block73728.hc1938341, hpExp := Block73728.hpExp938341, ht := by decide },
  { original := ⟨73976, by norm_num⟩, p := 938347, hp := Block73728.hp938347, r := 51545, t := 370147, hrt := by decide, hc1 := Block73728.hc1938347, hpExp := Block73728.hpExp938347, ht := by decide },
  { original := ⟨73977, by norm_num⟩, p := 938347, hp := Block73728.hp938347, r := 655275, t := 509565, hrt := by decide, hc1 := Block73728.hc1938347, hpExp := Block73728.hpExp938347, ht := by decide },
  { original := ⟨73978, by norm_num⟩, p := 938347, hp := Block73728.hp938347, r := 731402, t := 58635, hrt := by decide, hc1 := Block73728.hc1938347, hpExp := Block73728.hpExp938347, ht := by decide },
  { original := ⟨73979, by norm_num⟩, p := 938351, hp := Block73728.hp938351, r := 316739, t := 471643, hrt := by decide, hc1 := Block73728.hc1938351, hpExp := Block73728.hpExp938351, ht := by decide },
  { original := ⟨73980, by norm_num⟩, p := 938351, hp := Block73728.hp938351, r := 504313, t := 12664, hrt := by decide, hc1 := Block73728.hc1938351, hpExp := Block73728.hpExp938351, ht := by decide },
  { original := ⟨73981, by norm_num⟩, p := 938351, hp := Block73728.hp938351, r := 827534, t := 454044, hrt := by decide, hc1 := Block73728.hc1938351, hpExp := Block73728.hpExp938351, ht := by decide },
  { original := ⟨73982, by norm_num⟩, p := 938359, hp := Block73728.hp938359, r := 156172, t := 474847, hrt := by decide, hc1 := Block73728.hc1938359, hpExp := Block73728.hpExp938359, ht := by decide },
  { original := ⟨73983, by norm_num⟩, p := 938359, hp := Block73728.hp938359, r := 372184, t := 789462, hrt := by decide, hc1 := Block73728.hc1938359, hpExp := Block73728.hpExp938359, ht := by decide },
  { original := ⟨73984, by norm_num⟩, p := 938359, hp := Block73728.hp938359, r := 632893, t := 612409, hrt := by decide, hc1 := Block73728.hc1938359, hpExp := Block73728.hpExp938359, ht := by decide },
  { original := ⟨73985, by norm_num⟩, p := 938369, hp := Block73728.hp938369, r := 74044, t := 548390, hrt := by decide, hc1 := Block73728.hc1938369, hpExp := Block73728.hpExp938369, ht := by decide },
  { original := ⟨73986, by norm_num⟩, p := 938387, hp := Block73728.hp938387, r := 515274, t := 281957, hrt := by decide, hc1 := Block73728.hc1938387, hpExp := Block73728.hpExp938387, ht := by decide },
  { original := ⟨73987, by norm_num⟩, p := 938393, hp := Block73728.hp938393, r := 682332, t := 709879, hrt := by decide, hc1 := Block73728.hc1938393, hpExp := Block73728.hpExp938393, ht := by decide },
  { original := ⟨73988, by norm_num⟩, p := 938437, hp := Block73728.hp938437, r := 165067, t := 856019, hrt := by decide, hc1 := Block73728.hc1938437, hpExp := Block73728.hpExp938437, ht := by decide },
  { original := ⟨73989, by norm_num⟩, p := 938437, hp := Block73728.hp938437, r := 668989, t := 377832, hrt := by decide, hc1 := Block73728.hc1938437, hpExp := Block73728.hpExp938437, ht := by decide },
  { original := ⟨73990, by norm_num⟩, p := 938437, hp := Block73728.hp938437, r := 777781, t := 643023, hrt := by decide, hc1 := Block73728.hc1938437, hpExp := Block73728.hpExp938437, ht := by decide },
  { original := ⟨73991, by norm_num⟩, p := 938447, hp := Block73728.hp938447, r := 477471, t := 136157, hrt := by decide, hc1 := Block73728.hc1938447, hpExp := Block73728.hpExp938447, ht := by decide },
  { original := ⟨73992, by norm_num⟩, p := 938459, hp := Block73728.hp938459, r := 520646, t := 477818, hrt := by decide, hc1 := Block73728.hc1938459, hpExp := Block73728.hpExp938459, ht := by decide },
  { original := ⟨73993, by norm_num⟩, p := 938491, hp := Block73728.hp938491, r := 65333, t := 337077, hrt := by decide, hc1 := Block73728.hc1938491, hpExp := Block73728.hpExp938491, ht := by decide },
  { original := ⟨73994, by norm_num⟩, p := 938491, hp := Block73728.hp938491, r := 403827, t := 420603, hrt := by decide, hc1 := Block73728.hc1938491, hpExp := Block73728.hpExp938491, ht := by decide },
  { original := ⟨73995, by norm_num⟩, p := 938491, hp := Block73728.hp938491, r := 644074, t := 180811, hrt := by decide, hc1 := Block73728.hc1938491, hpExp := Block73728.hpExp938491, ht := by decide },
  { original := ⟨73996, by norm_num⟩, p := 938533, hp := Block73728.hp938533, r := 70636, t := 161184, hrt := by decide, hc1 := Block73728.hc1938533, hpExp := Block73728.hpExp938533, ht := by decide },
  { original := ⟨73997, by norm_num⟩, p := 938533, hp := Block73728.hp938533, r := 469352, t := 118375, hrt := by decide, hc1 := Block73728.hc1938533, hpExp := Block73728.hpExp938533, ht := by decide },
  { original := ⟨73998, by norm_num⟩, p := 938533, hp := Block73728.hp938533, r := 855843, t := 658974, hrt := by decide, hc1 := Block73728.hc1938533, hpExp := Block73728.hpExp938533, ht := by decide },
  { original := ⟨73999, by norm_num⟩, p := 938537, hp := Block73728.hp938537, r := 132654, t := 148627, hrt := by decide, hc1 := Block73728.hc1938537, hpExp := Block73728.hpExp938537, ht := by decide },
  { original := ⟨74000, by norm_num⟩, p := 938537, hp := Block73728.hp938537, r := 135316, t := 165405, hrt := by decide, hc1 := Block73728.hc1938537, hpExp := Block73728.hpExp938537, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime73728 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert73728 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert73728_original : CertSeq 73728 cert73728 := by intro i; fin_cases i <;> rfl

theorem cert73728_rawRoot (i : Fin 256) : rawEval (cert73728 i).p (cert73728 i).r = 0 := by
  exact cert_rawRoot (cert73728 i)

@[simp] theorem prime73728_absNorm (i : Fin 256) :
    (prime73728 i).asIdeal.absNorm = (cert73728 i).p := by
  simp [prime73728]

@[simp] theorem prime73728_inertiaDeg (i : Fin 256) :
    (prime73728 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime73728]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert73728_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert73728_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73728_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73728_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
