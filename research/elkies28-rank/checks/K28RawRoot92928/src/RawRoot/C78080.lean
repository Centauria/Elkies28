import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block78080
theorem hp994813 : Nat.Prime 994813 := by norm_num
theorem hc1994813 : (K28Cubic.c1 : ZMod 994813) ≠ 0 := by decide
theorem hpExp994813 : ¬ 994813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994831 : Nat.Prime 994831 := by norm_num
theorem hc1994831 : (K28Cubic.c1 : ZMod 994831) ≠ 0 := by decide
theorem hpExp994831 : ¬ 994831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994837 : Nat.Prime 994837 := by norm_num
theorem hc1994837 : (K28Cubic.c1 : ZMod 994837) ≠ 0 := by decide
theorem hpExp994837 : ¬ 994837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994867 : Nat.Prime 994867 := by norm_num
theorem hc1994867 : (K28Cubic.c1 : ZMod 994867) ≠ 0 := by decide
theorem hpExp994867 : ¬ 994867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994871 : Nat.Prime 994871 := by norm_num
theorem hc1994871 : (K28Cubic.c1 : ZMod 994871) ≠ 0 := by decide
theorem hpExp994871 : ¬ 994871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994879 : Nat.Prime 994879 := by norm_num
theorem hc1994879 : (K28Cubic.c1 : ZMod 994879) ≠ 0 := by decide
theorem hpExp994879 : ¬ 994879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994901 : Nat.Prime 994901 := by norm_num
theorem hc1994901 : (K28Cubic.c1 : ZMod 994901) ≠ 0 := by decide
theorem hpExp994901 : ¬ 994901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994913 : Nat.Prime 994913 := by norm_num
theorem hc1994913 : (K28Cubic.c1 : ZMod 994913) ≠ 0 := by decide
theorem hpExp994913 : ¬ 994913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994949 : Nat.Prime 994949 := by norm_num
theorem hc1994949 : (K28Cubic.c1 : ZMod 994949) ≠ 0 := by decide
theorem hpExp994949 : ¬ 994949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994963 : Nat.Prime 994963 := by norm_num
theorem hc1994963 : (K28Cubic.c1 : ZMod 994963) ≠ 0 := by decide
theorem hpExp994963 : ¬ 994963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995009 : Nat.Prime 995009 := by norm_num
theorem hc1995009 : (K28Cubic.c1 : ZMod 995009) ≠ 0 := by decide
theorem hpExp995009 : ¬ 995009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995023 : Nat.Prime 995023 := by norm_num
theorem hc1995023 : (K28Cubic.c1 : ZMod 995023) ≠ 0 := by decide
theorem hpExp995023 : ¬ 995023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995053 : Nat.Prime 995053 := by norm_num
theorem hc1995053 : (K28Cubic.c1 : ZMod 995053) ≠ 0 := by decide
theorem hpExp995053 : ¬ 995053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995117 : Nat.Prime 995117 := by norm_num
theorem hc1995117 : (K28Cubic.c1 : ZMod 995117) ≠ 0 := by decide
theorem hpExp995117 : ¬ 995117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995147 : Nat.Prime 995147 := by norm_num
theorem hc1995147 : (K28Cubic.c1 : ZMod 995147) ≠ 0 := by decide
theorem hpExp995147 : ¬ 995147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995167 : Nat.Prime 995167 := by norm_num
theorem hc1995167 : (K28Cubic.c1 : ZMod 995167) ≠ 0 := by decide
theorem hpExp995167 : ¬ 995167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995173 : Nat.Prime 995173 := by norm_num
theorem hc1995173 : (K28Cubic.c1 : ZMod 995173) ≠ 0 := by decide
theorem hpExp995173 : ¬ 995173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995219 : Nat.Prime 995219 := by norm_num
theorem hc1995219 : (K28Cubic.c1 : ZMod 995219) ≠ 0 := by decide
theorem hpExp995219 : ¬ 995219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995237 : Nat.Prime 995237 := by norm_num
theorem hc1995237 : (K28Cubic.c1 : ZMod 995237) ≠ 0 := by decide
theorem hpExp995237 : ¬ 995237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995243 : Nat.Prime 995243 := by norm_num
theorem hc1995243 : (K28Cubic.c1 : ZMod 995243) ≠ 0 := by decide
theorem hpExp995243 : ¬ 995243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995273 : Nat.Prime 995273 := by norm_num
theorem hc1995273 : (K28Cubic.c1 : ZMod 995273) ≠ 0 := by decide
theorem hpExp995273 : ¬ 995273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995327 : Nat.Prime 995327 := by norm_num
theorem hc1995327 : (K28Cubic.c1 : ZMod 995327) ≠ 0 := by decide
theorem hpExp995327 : ¬ 995327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995329 : Nat.Prime 995329 := by norm_num
theorem hc1995329 : (K28Cubic.c1 : ZMod 995329) ≠ 0 := by decide
theorem hpExp995329 : ¬ 995329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995339 : Nat.Prime 995339 := by norm_num
theorem hc1995339 : (K28Cubic.c1 : ZMod 995339) ≠ 0 := by decide
theorem hpExp995339 : ¬ 995339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995341 : Nat.Prime 995341 := by norm_num
theorem hc1995341 : (K28Cubic.c1 : ZMod 995341) ≠ 0 := by decide
theorem hpExp995341 : ¬ 995341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995369 : Nat.Prime 995369 := by norm_num
theorem hc1995369 : (K28Cubic.c1 : ZMod 995369) ≠ 0 := by decide
theorem hpExp995369 : ¬ 995369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995377 : Nat.Prime 995377 := by norm_num
theorem hc1995377 : (K28Cubic.c1 : ZMod 995377) ≠ 0 := by decide
theorem hpExp995377 : ¬ 995377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995387 : Nat.Prime 995387 := by norm_num
theorem hc1995387 : (K28Cubic.c1 : ZMod 995387) ≠ 0 := by decide
theorem hpExp995387 : ¬ 995387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995399 : Nat.Prime 995399 := by norm_num
theorem hc1995399 : (K28Cubic.c1 : ZMod 995399) ≠ 0 := by decide
theorem hpExp995399 : ¬ 995399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995431 : Nat.Prime 995431 := by norm_num
theorem hc1995431 : (K28Cubic.c1 : ZMod 995431) ≠ 0 := by decide
theorem hpExp995431 : ¬ 995431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995443 : Nat.Prime 995443 := by norm_num
theorem hc1995443 : (K28Cubic.c1 : ZMod 995443) ≠ 0 := by decide
theorem hpExp995443 : ¬ 995443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995447 : Nat.Prime 995447 := by norm_num
theorem hc1995447 : (K28Cubic.c1 : ZMod 995447) ≠ 0 := by decide
theorem hpExp995447 : ¬ 995447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995471 : Nat.Prime 995471 := by norm_num
theorem hc1995471 : (K28Cubic.c1 : ZMod 995471) ≠ 0 := by decide
theorem hpExp995471 : ¬ 995471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995531 : Nat.Prime 995531 := by norm_num
theorem hc1995531 : (K28Cubic.c1 : ZMod 995531) ≠ 0 := by decide
theorem hpExp995531 : ¬ 995531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995539 : Nat.Prime 995539 := by norm_num
theorem hc1995539 : (K28Cubic.c1 : ZMod 995539) ≠ 0 := by decide
theorem hpExp995539 : ¬ 995539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995549 : Nat.Prime 995549 := by norm_num
theorem hc1995549 : (K28Cubic.c1 : ZMod 995549) ≠ 0 := by decide
theorem hpExp995549 : ¬ 995549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995587 : Nat.Prime 995587 := by norm_num
theorem hc1995587 : (K28Cubic.c1 : ZMod 995587) ≠ 0 := by decide
theorem hpExp995587 : ¬ 995587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995591 : Nat.Prime 995591 := by norm_num
theorem hc1995591 : (K28Cubic.c1 : ZMod 995591) ≠ 0 := by decide
theorem hpExp995591 : ¬ 995591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995611 : Nat.Prime 995611 := by norm_num
theorem hc1995611 : (K28Cubic.c1 : ZMod 995611) ≠ 0 := by decide
theorem hpExp995611 : ¬ 995611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995641 : Nat.Prime 995641 := by norm_num
theorem hc1995641 : (K28Cubic.c1 : ZMod 995641) ≠ 0 := by decide
theorem hpExp995641 : ¬ 995641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995651 : Nat.Prime 995651 := by norm_num
theorem hc1995651 : (K28Cubic.c1 : ZMod 995651) ≠ 0 := by decide
theorem hpExp995651 : ¬ 995651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995663 : Nat.Prime 995663 := by norm_num
theorem hc1995663 : (K28Cubic.c1 : ZMod 995663) ≠ 0 := by decide
theorem hpExp995663 : ¬ 995663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995669 : Nat.Prime 995669 := by norm_num
theorem hc1995669 : (K28Cubic.c1 : ZMod 995669) ≠ 0 := by decide
theorem hpExp995669 : ¬ 995669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995677 : Nat.Prime 995677 := by norm_num
theorem hc1995677 : (K28Cubic.c1 : ZMod 995677) ≠ 0 := by decide
theorem hpExp995677 : ¬ 995677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995699 : Nat.Prime 995699 := by norm_num
theorem hc1995699 : (K28Cubic.c1 : ZMod 995699) ≠ 0 := by decide
theorem hpExp995699 : ¬ 995699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995713 : Nat.Prime 995713 := by norm_num
theorem hc1995713 : (K28Cubic.c1 : ZMod 995713) ≠ 0 := by decide
theorem hpExp995713 : ¬ 995713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995737 : Nat.Prime 995737 := by norm_num
theorem hc1995737 : (K28Cubic.c1 : ZMod 995737) ≠ 0 := by decide
theorem hpExp995737 : ¬ 995737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995747 : Nat.Prime 995747 := by norm_num
theorem hc1995747 : (K28Cubic.c1 : ZMod 995747) ≠ 0 := by decide
theorem hpExp995747 : ¬ 995747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995791 : Nat.Prime 995791 := by norm_num
theorem hc1995791 : (K28Cubic.c1 : ZMod 995791) ≠ 0 := by decide
theorem hpExp995791 : ¬ 995791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995801 : Nat.Prime 995801 := by norm_num
theorem hc1995801 : (K28Cubic.c1 : ZMod 995801) ≠ 0 := by decide
theorem hpExp995801 : ¬ 995801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995833 : Nat.Prime 995833 := by norm_num
theorem hc1995833 : (K28Cubic.c1 : ZMod 995833) ≠ 0 := by decide
theorem hpExp995833 : ¬ 995833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995881 : Nat.Prime 995881 := by norm_num
theorem hc1995881 : (K28Cubic.c1 : ZMod 995881) ≠ 0 := by decide
theorem hpExp995881 : ¬ 995881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995927 : Nat.Prime 995927 := by norm_num
theorem hc1995927 : (K28Cubic.c1 : ZMod 995927) ≠ 0 := by decide
theorem hpExp995927 : ¬ 995927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995941 : Nat.Prime 995941 := by norm_num
theorem hc1995941 : (K28Cubic.c1 : ZMod 995941) ≠ 0 := by decide
theorem hpExp995941 : ¬ 995941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995957 : Nat.Prime 995957 := by norm_num
theorem hc1995957 : (K28Cubic.c1 : ZMod 995957) ≠ 0 := by decide
theorem hpExp995957 : ¬ 995957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995959 : Nat.Prime 995959 := by norm_num
theorem hc1995959 : (K28Cubic.c1 : ZMod 995959) ≠ 0 := by decide
theorem hpExp995959 : ¬ 995959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995983 : Nat.Prime 995983 := by norm_num
theorem hc1995983 : (K28Cubic.c1 : ZMod 995983) ≠ 0 := by decide
theorem hpExp995983 : ¬ 995983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995987 : Nat.Prime 995987 := by norm_num
theorem hc1995987 : (K28Cubic.c1 : ZMod 995987) ≠ 0 := by decide
theorem hpExp995987 : ¬ 995987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp995989 : Nat.Prime 995989 := by norm_num
theorem hc1995989 : (K28Cubic.c1 : ZMod 995989) ≠ 0 := by decide
theorem hpExp995989 : ¬ 995989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 995989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996011 : Nat.Prime 996011 := by norm_num
theorem hc1996011 : (K28Cubic.c1 : ZMod 996011) ≠ 0 := by decide
theorem hpExp996011 : ¬ 996011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996019 : Nat.Prime 996019 := by norm_num
theorem hc1996019 : (K28Cubic.c1 : ZMod 996019) ≠ 0 := by decide
theorem hpExp996019 : ¬ 996019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996103 : Nat.Prime 996103 := by norm_num
theorem hc1996103 : (K28Cubic.c1 : ZMod 996103) ≠ 0 := by decide
theorem hpExp996103 : ¬ 996103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996109 : Nat.Prime 996109 := by norm_num
theorem hc1996109 : (K28Cubic.c1 : ZMod 996109) ≠ 0 := by decide
theorem hpExp996109 : ¬ 996109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996143 : Nat.Prime 996143 := by norm_num
theorem hc1996143 : (K28Cubic.c1 : ZMod 996143) ≠ 0 := by decide
theorem hpExp996143 : ¬ 996143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996161 : Nat.Prime 996161 := by norm_num
theorem hc1996161 : (K28Cubic.c1 : ZMod 996161) ≠ 0 := by decide
theorem hpExp996161 : ¬ 996161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996173 : Nat.Prime 996173 := by norm_num
theorem hc1996173 : (K28Cubic.c1 : ZMod 996173) ≠ 0 := by decide
theorem hpExp996173 : ¬ 996173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996187 : Nat.Prime 996187 := by norm_num
theorem hc1996187 : (K28Cubic.c1 : ZMod 996187) ≠ 0 := by decide
theorem hpExp996187 : ¬ 996187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996209 : Nat.Prime 996209 := by norm_num
theorem hc1996209 : (K28Cubic.c1 : ZMod 996209) ≠ 0 := by decide
theorem hpExp996209 : ¬ 996209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996253 : Nat.Prime 996253 := by norm_num
theorem hc1996253 : (K28Cubic.c1 : ZMod 996253) ≠ 0 := by decide
theorem hpExp996253 : ¬ 996253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996257 : Nat.Prime 996257 := by norm_num
theorem hc1996257 : (K28Cubic.c1 : ZMod 996257) ≠ 0 := by decide
theorem hpExp996257 : ¬ 996257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996271 : Nat.Prime 996271 := by norm_num
theorem hc1996271 : (K28Cubic.c1 : ZMod 996271) ≠ 0 := by decide
theorem hpExp996271 : ¬ 996271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996293 : Nat.Prime 996293 := by norm_num
theorem hc1996293 : (K28Cubic.c1 : ZMod 996293) ≠ 0 := by decide
theorem hpExp996293 : ¬ 996293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996301 : Nat.Prime 996301 := by norm_num
theorem hc1996301 : (K28Cubic.c1 : ZMod 996301) ≠ 0 := by decide
theorem hpExp996301 : ¬ 996301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996311 : Nat.Prime 996311 := by norm_num
theorem hc1996311 : (K28Cubic.c1 : ZMod 996311) ≠ 0 := by decide
theorem hpExp996311 : ¬ 996311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996323 : Nat.Prime 996323 := by norm_num
theorem hc1996323 : (K28Cubic.c1 : ZMod 996323) ≠ 0 := by decide
theorem hpExp996323 : ¬ 996323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996329 : Nat.Prime 996329 := by norm_num
theorem hc1996329 : (K28Cubic.c1 : ZMod 996329) ≠ 0 := by decide
theorem hpExp996329 : ¬ 996329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996361 : Nat.Prime 996361 := by norm_num
theorem hc1996361 : (K28Cubic.c1 : ZMod 996361) ≠ 0 := by decide
theorem hpExp996361 : ¬ 996361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996403 : Nat.Prime 996403 := by norm_num
theorem hc1996403 : (K28Cubic.c1 : ZMod 996403) ≠ 0 := by decide
theorem hpExp996403 : ¬ 996403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996407 : Nat.Prime 996407 := by norm_num
theorem hc1996407 : (K28Cubic.c1 : ZMod 996407) ≠ 0 := by decide
theorem hpExp996407 : ¬ 996407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996409 : Nat.Prime 996409 := by norm_num
theorem hc1996409 : (K28Cubic.c1 : ZMod 996409) ≠ 0 := by decide
theorem hpExp996409 : ¬ 996409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996431 : Nat.Prime 996431 := by norm_num
theorem hc1996431 : (K28Cubic.c1 : ZMod 996431) ≠ 0 := by decide
theorem hpExp996431 : ¬ 996431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996461 : Nat.Prime 996461 := by norm_num
theorem hc1996461 : (K28Cubic.c1 : ZMod 996461) ≠ 0 := by decide
theorem hpExp996461 : ¬ 996461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996487 : Nat.Prime 996487 := by norm_num
theorem hc1996487 : (K28Cubic.c1 : ZMod 996487) ≠ 0 := by decide
theorem hpExp996487 : ¬ 996487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996511 : Nat.Prime 996511 := by norm_num
theorem hc1996511 : (K28Cubic.c1 : ZMod 996511) ≠ 0 := by decide
theorem hpExp996511 : ¬ 996511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996529 : Nat.Prime 996529 := by norm_num
theorem hc1996529 : (K28Cubic.c1 : ZMod 996529) ≠ 0 := by decide
theorem hpExp996529 : ¬ 996529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996563 : Nat.Prime 996563 := by norm_num
theorem hc1996563 : (K28Cubic.c1 : ZMod 996563) ≠ 0 := by decide
theorem hpExp996563 : ¬ 996563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996599 : Nat.Prime 996599 := by norm_num
theorem hc1996599 : (K28Cubic.c1 : ZMod 996599) ≠ 0 := by decide
theorem hpExp996599 : ¬ 996599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996617 : Nat.Prime 996617 := by norm_num
theorem hc1996617 : (K28Cubic.c1 : ZMod 996617) ≠ 0 := by decide
theorem hpExp996617 : ¬ 996617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996629 : Nat.Prime 996629 := by norm_num
theorem hc1996629 : (K28Cubic.c1 : ZMod 996629) ≠ 0 := by decide
theorem hpExp996629 : ¬ 996629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996631 : Nat.Prime 996631 := by norm_num
theorem hc1996631 : (K28Cubic.c1 : ZMod 996631) ≠ 0 := by decide
theorem hpExp996631 : ¬ 996631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996637 : Nat.Prime 996637 := by norm_num
theorem hc1996637 : (K28Cubic.c1 : ZMod 996637) ≠ 0 := by decide
theorem hpExp996637 : ¬ 996637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996739 : Nat.Prime 996739 := by norm_num
theorem hc1996739 : (K28Cubic.c1 : ZMod 996739) ≠ 0 := by decide
theorem hpExp996739 : ¬ 996739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996763 : Nat.Prime 996763 := by norm_num
theorem hc1996763 : (K28Cubic.c1 : ZMod 996763) ≠ 0 := by decide
theorem hpExp996763 : ¬ 996763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996803 : Nat.Prime 996803 := by norm_num
theorem hc1996803 : (K28Cubic.c1 : ZMod 996803) ≠ 0 := by decide
theorem hpExp996803 : ¬ 996803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996811 : Nat.Prime 996811 := by norm_num
theorem hc1996811 : (K28Cubic.c1 : ZMod 996811) ≠ 0 := by decide
theorem hpExp996811 : ¬ 996811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996841 : Nat.Prime 996841 := by norm_num
theorem hc1996841 : (K28Cubic.c1 : ZMod 996841) ≠ 0 := by decide
theorem hpExp996841 : ¬ 996841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996871 : Nat.Prime 996871 := by norm_num
theorem hc1996871 : (K28Cubic.c1 : ZMod 996871) ≠ 0 := by decide
theorem hpExp996871 : ¬ 996871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996881 : Nat.Prime 996881 := by norm_num
theorem hc1996881 : (K28Cubic.c1 : ZMod 996881) ≠ 0 := by decide
theorem hpExp996881 : ¬ 996881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996883 : Nat.Prime 996883 := by norm_num
theorem hc1996883 : (K28Cubic.c1 : ZMod 996883) ≠ 0 := by decide
theorem hpExp996883 : ¬ 996883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996899 : Nat.Prime 996899 := by norm_num
theorem hc1996899 : (K28Cubic.c1 : ZMod 996899) ≠ 0 := by decide
theorem hpExp996899 : ¬ 996899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996953 : Nat.Prime 996953 := by norm_num
theorem hc1996953 : (K28Cubic.c1 : ZMod 996953) ≠ 0 := by decide
theorem hpExp996953 : ¬ 996953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996967 : Nat.Prime 996967 := by norm_num
theorem hc1996967 : (K28Cubic.c1 : ZMod 996967) ≠ 0 := by decide
theorem hpExp996967 : ¬ 996967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996973 : Nat.Prime 996973 := by norm_num
theorem hc1996973 : (K28Cubic.c1 : ZMod 996973) ≠ 0 := by decide
theorem hpExp996973 : ¬ 996973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp996979 : Nat.Prime 996979 := by norm_num
theorem hc1996979 : (K28Cubic.c1 : ZMod 996979) ≠ 0 := by decide
theorem hpExp996979 : ¬ 996979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 996979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997013 : Nat.Prime 997013 := by norm_num
theorem hc1997013 : (K28Cubic.c1 : ZMod 997013) ≠ 0 := by decide
theorem hpExp997013 : ¬ 997013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997043 : Nat.Prime 997043 := by norm_num
theorem hc1997043 : (K28Cubic.c1 : ZMod 997043) ≠ 0 := by decide
theorem hpExp997043 : ¬ 997043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997057 : Nat.Prime 997057 := by norm_num
theorem hc1997057 : (K28Cubic.c1 : ZMod 997057) ≠ 0 := by decide
theorem hpExp997057 : ¬ 997057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997069 : Nat.Prime 997069 := by norm_num
theorem hc1997069 : (K28Cubic.c1 : ZMod 997069) ≠ 0 := by decide
theorem hpExp997069 : ¬ 997069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997081 : Nat.Prime 997081 := by norm_num
theorem hc1997081 : (K28Cubic.c1 : ZMod 997081) ≠ 0 := by decide
theorem hpExp997081 : ¬ 997081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997091 : Nat.Prime 997091 := by norm_num
theorem hc1997091 : (K28Cubic.c1 : ZMod 997091) ≠ 0 := by decide
theorem hpExp997091 : ¬ 997091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997099 : Nat.Prime 997099 := by norm_num
theorem hc1997099 : (K28Cubic.c1 : ZMod 997099) ≠ 0 := by decide
theorem hpExp997099 : ¬ 997099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997103 : Nat.Prime 997103 := by norm_num
theorem hc1997103 : (K28Cubic.c1 : ZMod 997103) ≠ 0 := by decide
theorem hpExp997103 : ¬ 997103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997109 : Nat.Prime 997109 := by norm_num
theorem hc1997109 : (K28Cubic.c1 : ZMod 997109) ≠ 0 := by decide
theorem hpExp997109 : ¬ 997109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997111 : Nat.Prime 997111 := by norm_num
theorem hc1997111 : (K28Cubic.c1 : ZMod 997111) ≠ 0 := by decide
theorem hpExp997111 : ¬ 997111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997121 : Nat.Prime 997121 := by norm_num
theorem hc1997121 : (K28Cubic.c1 : ZMod 997121) ≠ 0 := by decide
theorem hpExp997121 : ¬ 997121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997123 : Nat.Prime 997123 := by norm_num
theorem hc1997123 : (K28Cubic.c1 : ZMod 997123) ≠ 0 := by decide
theorem hpExp997123 : ¬ 997123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997147 : Nat.Prime 997147 := by norm_num
theorem hc1997147 : (K28Cubic.c1 : ZMod 997147) ≠ 0 := by decide
theorem hpExp997147 : ¬ 997147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997151 : Nat.Prime 997151 := by norm_num
theorem hc1997151 : (K28Cubic.c1 : ZMod 997151) ≠ 0 := by decide
theorem hpExp997151 : ¬ 997151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997153 : Nat.Prime 997153 := by norm_num
theorem hc1997153 : (K28Cubic.c1 : ZMod 997153) ≠ 0 := by decide
theorem hpExp997153 : ¬ 997153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997163 : Nat.Prime 997163 := by norm_num
theorem hc1997163 : (K28Cubic.c1 : ZMod 997163) ≠ 0 := by decide
theorem hpExp997163 : ¬ 997163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997201 : Nat.Prime 997201 := by norm_num
theorem hc1997201 : (K28Cubic.c1 : ZMod 997201) ≠ 0 := by decide
theorem hpExp997201 : ¬ 997201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997207 : Nat.Prime 997207 := by norm_num
theorem hc1997207 : (K28Cubic.c1 : ZMod 997207) ≠ 0 := by decide
theorem hpExp997207 : ¬ 997207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997219 : Nat.Prime 997219 := by norm_num
theorem hc1997219 : (K28Cubic.c1 : ZMod 997219) ≠ 0 := by decide
theorem hpExp997219 : ¬ 997219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997247 : Nat.Prime 997247 := by norm_num
theorem hc1997247 : (K28Cubic.c1 : ZMod 997247) ≠ 0 := by decide
theorem hpExp997247 : ¬ 997247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997259 : Nat.Prime 997259 := by norm_num
theorem hc1997259 : (K28Cubic.c1 : ZMod 997259) ≠ 0 := by decide
theorem hpExp997259 : ¬ 997259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997267 : Nat.Prime 997267 := by norm_num
theorem hc1997267 : (K28Cubic.c1 : ZMod 997267) ≠ 0 := by decide
theorem hpExp997267 : ¬ 997267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997273 : Nat.Prime 997273 := by norm_num
theorem hc1997273 : (K28Cubic.c1 : ZMod 997273) ≠ 0 := by decide
theorem hpExp997273 : ¬ 997273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997279 : Nat.Prime 997279 := by norm_num
theorem hc1997279 : (K28Cubic.c1 : ZMod 997279) ≠ 0 := by decide
theorem hpExp997279 : ¬ 997279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997307 : Nat.Prime 997307 := by norm_num
theorem hc1997307 : (K28Cubic.c1 : ZMod 997307) ≠ 0 := by decide
theorem hpExp997307 : ¬ 997307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997309 : Nat.Prime 997309 := by norm_num
theorem hc1997309 : (K28Cubic.c1 : ZMod 997309) ≠ 0 := by decide
theorem hpExp997309 : ¬ 997309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997319 : Nat.Prime 997319 := by norm_num
theorem hc1997319 : (K28Cubic.c1 : ZMod 997319) ≠ 0 := by decide
theorem hpExp997319 : ¬ 997319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997327 : Nat.Prime 997327 := by norm_num
theorem hc1997327 : (K28Cubic.c1 : ZMod 997327) ≠ 0 := by decide
theorem hpExp997327 : ¬ 997327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997369 : Nat.Prime 997369 := by norm_num
theorem hc1997369 : (K28Cubic.c1 : ZMod 997369) ≠ 0 := by decide
theorem hpExp997369 : ¬ 997369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997379 : Nat.Prime 997379 := by norm_num
theorem hc1997379 : (K28Cubic.c1 : ZMod 997379) ≠ 0 := by decide
theorem hpExp997379 : ¬ 997379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997427 : Nat.Prime 997427 := by norm_num
theorem hc1997427 : (K28Cubic.c1 : ZMod 997427) ≠ 0 := by decide
theorem hpExp997427 : ¬ 997427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997439 : Nat.Prime 997439 := by norm_num
theorem hc1997439 : (K28Cubic.c1 : ZMod 997439) ≠ 0 := by decide
theorem hpExp997439 : ¬ 997439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997453 : Nat.Prime 997453 := by norm_num
theorem hc1997453 : (K28Cubic.c1 : ZMod 997453) ≠ 0 := by decide
theorem hpExp997453 : ¬ 997453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997463 : Nat.Prime 997463 := by norm_num
theorem hc1997463 : (K28Cubic.c1 : ZMod 997463) ≠ 0 := by decide
theorem hpExp997463 : ¬ 997463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997511 : Nat.Prime 997511 := by norm_num
theorem hc1997511 : (K28Cubic.c1 : ZMod 997511) ≠ 0 := by decide
theorem hpExp997511 : ¬ 997511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997541 : Nat.Prime 997541 := by norm_num
theorem hc1997541 : (K28Cubic.c1 : ZMod 997541) ≠ 0 := by decide
theorem hpExp997541 : ¬ 997541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997547 : Nat.Prime 997547 := by norm_num
theorem hc1997547 : (K28Cubic.c1 : ZMod 997547) ≠ 0 := by decide
theorem hpExp997547 : ¬ 997547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997553 : Nat.Prime 997553 := by norm_num
theorem hc1997553 : (K28Cubic.c1 : ZMod 997553) ≠ 0 := by decide
theorem hpExp997553 : ¬ 997553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997573 : Nat.Prime 997573 := by norm_num
theorem hc1997573 : (K28Cubic.c1 : ZMod 997573) ≠ 0 := by decide
theorem hpExp997573 : ¬ 997573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997583 : Nat.Prime 997583 := by norm_num
theorem hc1997583 : (K28Cubic.c1 : ZMod 997583) ≠ 0 := by decide
theorem hpExp997583 : ¬ 997583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997597 : Nat.Prime 997597 := by norm_num
theorem hc1997597 : (K28Cubic.c1 : ZMod 997597) ≠ 0 := by decide
theorem hpExp997597 : ¬ 997597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997609 : Nat.Prime 997609 := by norm_num
theorem hc1997609 : (K28Cubic.c1 : ZMod 997609) ≠ 0 := by decide
theorem hpExp997609 : ¬ 997609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997649 : Nat.Prime 997649 := by norm_num
theorem hc1997649 : (K28Cubic.c1 : ZMod 997649) ≠ 0 := by decide
theorem hpExp997649 : ¬ 997649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997693 : Nat.Prime 997693 := by norm_num
theorem hc1997693 : (K28Cubic.c1 : ZMod 997693) ≠ 0 := by decide
theorem hpExp997693 : ¬ 997693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997727 : Nat.Prime 997727 := by norm_num
theorem hc1997727 : (K28Cubic.c1 : ZMod 997727) ≠ 0 := by decide
theorem hpExp997727 : ¬ 997727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997741 : Nat.Prime 997741 := by norm_num
theorem hc1997741 : (K28Cubic.c1 : ZMod 997741) ≠ 0 := by decide
theorem hpExp997741 : ¬ 997741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997769 : Nat.Prime 997769 := by norm_num
theorem hc1997769 : (K28Cubic.c1 : ZMod 997769) ≠ 0 := by decide
theorem hpExp997769 : ¬ 997769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997783 : Nat.Prime 997783 := by norm_num
theorem hc1997783 : (K28Cubic.c1 : ZMod 997783) ≠ 0 := by decide
theorem hpExp997783 : ¬ 997783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997807 : Nat.Prime 997807 := by norm_num
theorem hc1997807 : (K28Cubic.c1 : ZMod 997807) ≠ 0 := by decide
theorem hpExp997807 : ¬ 997807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997811 : Nat.Prime 997811 := by norm_num
theorem hc1997811 : (K28Cubic.c1 : ZMod 997811) ≠ 0 := by decide
theorem hpExp997811 : ¬ 997811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997813 : Nat.Prime 997813 := by norm_num
theorem hc1997813 : (K28Cubic.c1 : ZMod 997813) ≠ 0 := by decide
theorem hpExp997813 : ¬ 997813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997877 : Nat.Prime 997877 := by norm_num
theorem hc1997877 : (K28Cubic.c1 : ZMod 997877) ≠ 0 := by decide
theorem hpExp997877 : ¬ 997877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997879 : Nat.Prime 997879 := by norm_num
theorem hc1997879 : (K28Cubic.c1 : ZMod 997879) ≠ 0 := by decide
theorem hpExp997879 : ¬ 997879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997889 : Nat.Prime 997889 := by norm_num
theorem hc1997889 : (K28Cubic.c1 : ZMod 997889) ≠ 0 := by decide
theorem hpExp997889 : ¬ 997889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997891 : Nat.Prime 997891 := by norm_num
theorem hc1997891 : (K28Cubic.c1 : ZMod 997891) ≠ 0 := by decide
theorem hpExp997891 : ¬ 997891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997933 : Nat.Prime 997933 := by norm_num
theorem hc1997933 : (K28Cubic.c1 : ZMod 997933) ≠ 0 := by decide
theorem hpExp997933 : ¬ 997933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997961 : Nat.Prime 997961 := by norm_num
theorem hc1997961 : (K28Cubic.c1 : ZMod 997961) ≠ 0 := by decide
theorem hpExp997961 : ¬ 997961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997973 : Nat.Prime 997973 := by norm_num
theorem hc1997973 : (K28Cubic.c1 : ZMod 997973) ≠ 0 := by decide
theorem hpExp997973 : ¬ 997973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp997991 : Nat.Prime 997991 := by norm_num
theorem hc1997991 : (K28Cubic.c1 : ZMod 997991) ≠ 0 := by decide
theorem hpExp997991 : ¬ 997991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998009 : Nat.Prime 998009 := by norm_num
theorem hc1998009 : (K28Cubic.c1 : ZMod 998009) ≠ 0 := by decide
theorem hpExp998009 : ¬ 998009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998029 : Nat.Prime 998029 := by norm_num
theorem hc1998029 : (K28Cubic.c1 : ZMod 998029) ≠ 0 := by decide
theorem hpExp998029 : ¬ 998029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998069 : Nat.Prime 998069 := by norm_num
theorem hc1998069 : (K28Cubic.c1 : ZMod 998069) ≠ 0 := by decide
theorem hpExp998069 : ¬ 998069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998071 : Nat.Prime 998071 := by norm_num
theorem hc1998071 : (K28Cubic.c1 : ZMod 998071) ≠ 0 := by decide
theorem hpExp998071 : ¬ 998071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998117 : Nat.Prime 998117 := by norm_num
theorem hc1998117 : (K28Cubic.c1 : ZMod 998117) ≠ 0 := by decide
theorem hpExp998117 : ¬ 998117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998161 : Nat.Prime 998161 := by norm_num
theorem hc1998161 : (K28Cubic.c1 : ZMod 998161) ≠ 0 := by decide
theorem hpExp998161 : ¬ 998161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998197 : Nat.Prime 998197 := by norm_num
theorem hc1998197 : (K28Cubic.c1 : ZMod 998197) ≠ 0 := by decide
theorem hpExp998197 : ¬ 998197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998213 : Nat.Prime 998213 := by norm_num
theorem hc1998213 : (K28Cubic.c1 : ZMod 998213) ≠ 0 := by decide
theorem hpExp998213 : ¬ 998213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998219 : Nat.Prime 998219 := by norm_num
theorem hc1998219 : (K28Cubic.c1 : ZMod 998219) ≠ 0 := by decide
theorem hpExp998219 : ¬ 998219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998237 : Nat.Prime 998237 := by norm_num
theorem hc1998237 : (K28Cubic.c1 : ZMod 998237) ≠ 0 := by decide
theorem hpExp998237 : ¬ 998237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998273 : Nat.Prime 998273 := by norm_num
theorem hc1998273 : (K28Cubic.c1 : ZMod 998273) ≠ 0 := by decide
theorem hpExp998273 : ¬ 998273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block78080

/-- Raw-root certificates 78080 through 78335; original columns are stored explicitly. -/
def cert78080 : Fin 256 → RootCert := ![
  { original := ⟨78097, by norm_num⟩, p := 994813, hp := Block78080.hp994813, r := 30321, t := 611606, hrt := by decide, hc1 := Block78080.hc1994813, hpExp := Block78080.hpExp994813, ht := by decide },
  { original := ⟨78098, by norm_num⟩, p := 994813, hp := Block78080.hp994813, r := 130043, t := 888973, hrt := by decide, hc1 := Block78080.hc1994813, hpExp := Block78080.hpExp994813, ht := by decide },
  { original := ⟨78099, by norm_num⟩, p := 994813, hp := Block78080.hp994813, r := 780470, t := 489047, hrt := by decide, hc1 := Block78080.hc1994813, hpExp := Block78080.hpExp994813, ht := by decide },
  { original := ⟨78100, by norm_num⟩, p := 994831, hp := Block78080.hp994831, r := 758989, t := 422756, hrt := by decide, hc1 := Block78080.hc1994831, hpExp := Block78080.hpExp994831, ht := by decide },
  { original := ⟨78101, by norm_num⟩, p := 994837, hp := Block78080.hp994837, r := 692947, t := 206740, hrt := by decide, hc1 := Block78080.hc1994837, hpExp := Block78080.hpExp994837, ht := by decide },
  { original := ⟨78102, by norm_num⟩, p := 994867, hp := Block78080.hp994867, r := 643952, t := 613982, hrt := by decide, hc1 := Block78080.hc1994867, hpExp := Block78080.hpExp994867, ht := by decide },
  { original := ⟨78103, by norm_num⟩, p := 994871, hp := Block78080.hp994871, r := 341184, t := 125777, hrt := by decide, hc1 := Block78080.hc1994871, hpExp := Block78080.hpExp994871, ht := by decide },
  { original := ⟨78104, by norm_num⟩, p := 994871, hp := Block78080.hp994871, r := 691300, t := 273095, hrt := by decide, hc1 := Block78080.hc1994871, hpExp := Block78080.hpExp994871, ht := by decide },
  { original := ⟨78105, by norm_num⟩, p := 994871, hp := Block78080.hp994871, r := 795669, t := 595999, hrt := by decide, hc1 := Block78080.hc1994871, hpExp := Block78080.hpExp994871, ht := by decide },
  { original := ⟨78106, by norm_num⟩, p := 994879, hp := Block78080.hp994879, r := 141053, t := 452323, hrt := by decide, hc1 := Block78080.hc1994879, hpExp := Block78080.hpExp994879, ht := by decide },
  { original := ⟨78107, by norm_num⟩, p := 994901, hp := Block78080.hp994901, r := 464149, t := 907574, hrt := by decide, hc1 := Block78080.hc1994901, hpExp := Block78080.hpExp994901, ht := by decide },
  { original := ⟨78108, by norm_num⟩, p := 994913, hp := Block78080.hp994913, r := 937470, t := 476618, hrt := by decide, hc1 := Block78080.hc1994913, hpExp := Block78080.hpExp994913, ht := by decide },
  { original := ⟨78109, by norm_num⟩, p := 994949, hp := Block78080.hp994949, r := 761373, t := 602085, hrt := by decide, hc1 := Block78080.hc1994949, hpExp := Block78080.hpExp994949, ht := by decide },
  { original := ⟨78110, by norm_num⟩, p := 994949, hp := Block78080.hp994949, r := 948877, t := 184138, hrt := by decide, hc1 := Block78080.hc1994949, hpExp := Block78080.hpExp994949, ht := by decide },
  { original := ⟨78111, by norm_num⟩, p := 994949, hp := Block78080.hp994949, r := 983291, t := 208726, hrt := by decide, hc1 := Block78080.hc1994949, hpExp := Block78080.hpExp994949, ht := by decide },
  { original := ⟨78112, by norm_num⟩, p := 994963, hp := Block78080.hp994963, r := 166079, t := 644070, hrt := by decide, hc1 := Block78080.hc1994963, hpExp := Block78080.hpExp994963, ht := by decide },
  { original := ⟨78113, by norm_num⟩, p := 995009, hp := Block78080.hp995009, r := 533616, t := 41901, hrt := by decide, hc1 := Block78080.hc1995009, hpExp := Block78080.hpExp995009, ht := by decide },
  { original := ⟨78114, by norm_num⟩, p := 995023, hp := Block78080.hp995023, r := 623536, t := 508551, hrt := by decide, hc1 := Block78080.hc1995023, hpExp := Block78080.hpExp995023, ht := by decide },
  { original := ⟨78115, by norm_num⟩, p := 995053, hp := Block78080.hp995053, r := 86233, t := 290812, hrt := by decide, hc1 := Block78080.hc1995053, hpExp := Block78080.hpExp995053, ht := by decide },
  { original := ⟨78116, by norm_num⟩, p := 995053, hp := Block78080.hp995053, r := 423319, t := 149117, hrt := by decide, hc1 := Block78080.hc1995053, hpExp := Block78080.hpExp995053, ht := by decide },
  { original := ⟨78117, by norm_num⟩, p := 995053, hp := Block78080.hp995053, r := 920156, t := 555124, hrt := by decide, hc1 := Block78080.hc1995053, hpExp := Block78080.hpExp995053, ht := by decide },
  { original := ⟨78118, by norm_num⟩, p := 995117, hp := Block78080.hp995117, r := 825355, t := 117228, hrt := by decide, hc1 := Block78080.hc1995117, hpExp := Block78080.hpExp995117, ht := by decide },
  { original := ⟨78119, by norm_num⟩, p := 995147, hp := Block78080.hp995147, r := 112910, t := 249705, hrt := by decide, hc1 := Block78080.hc1995147, hpExp := Block78080.hpExp995147, ht := by decide },
  { original := ⟨78120, by norm_num⟩, p := 995167, hp := Block78080.hp995167, r := 149684, t := 826505, hrt := by decide, hc1 := Block78080.hc1995167, hpExp := Block78080.hpExp995167, ht := by decide },
  { original := ⟨78121, by norm_num⟩, p := 995167, hp := Block78080.hp995167, r := 399944, t := 263595, hrt := by decide, hc1 := Block78080.hc1995167, hpExp := Block78080.hpExp995167, ht := by decide },
  { original := ⟨78122, by norm_num⟩, p := 995167, hp := Block78080.hp995167, r := 734644, t := 900234, hrt := by decide, hc1 := Block78080.hc1995167, hpExp := Block78080.hpExp995167, ht := by decide },
  { original := ⟨78123, by norm_num⟩, p := 995173, hp := Block78080.hp995173, r := 797604, t := 549913, hrt := by decide, hc1 := Block78080.hc1995173, hpExp := Block78080.hpExp995173, ht := by decide },
  { original := ⟨78124, by norm_num⟩, p := 995219, hp := Block78080.hp995219, r := 487607, t := 345983, hrt := by decide, hc1 := Block78080.hc1995219, hpExp := Block78080.hpExp995219, ht := by decide },
  { original := ⟨78125, by norm_num⟩, p := 995219, hp := Block78080.hp995219, r := 705911, t := 536209, hrt := by decide, hc1 := Block78080.hc1995219, hpExp := Block78080.hpExp995219, ht := by decide },
  { original := ⟨78126, by norm_num⟩, p := 995219, hp := Block78080.hp995219, r := 757098, t := 113027, hrt := by decide, hc1 := Block78080.hc1995219, hpExp := Block78080.hpExp995219, ht := by decide },
  { original := ⟨78127, by norm_num⟩, p := 995237, hp := Block78080.hp995237, r := 394304, t := 604180, hrt := by decide, hc1 := Block78080.hc1995237, hpExp := Block78080.hpExp995237, ht := by decide },
  { original := ⟨78128, by norm_num⟩, p := 995243, hp := Block78080.hp995243, r := 790962, t := 689662, hrt := by decide, hc1 := Block78080.hc1995243, hpExp := Block78080.hpExp995243, ht := by decide },
  { original := ⟨78129, by norm_num⟩, p := 995273, hp := Block78080.hp995273, r := 497166, t := 40483, hrt := by decide, hc1 := Block78080.hc1995273, hpExp := Block78080.hpExp995273, ht := by decide },
  { original := ⟨78130, by norm_num⟩, p := 995327, hp := Block78080.hp995327, r := 211124, t := 957118, hrt := by decide, hc1 := Block78080.hc1995327, hpExp := Block78080.hpExp995327, ht := by decide },
  { original := ⟨78131, by norm_num⟩, p := 995329, hp := Block78080.hp995329, r := 962861, t := 475604, hrt := by decide, hc1 := Block78080.hc1995329, hpExp := Block78080.hpExp995329, ht := by decide },
  { original := ⟨78132, by norm_num⟩, p := 995339, hp := Block78080.hp995339, r := 655373, t := 332814, hrt := by decide, hc1 := Block78080.hc1995339, hpExp := Block78080.hpExp995339, ht := by decide },
  { original := ⟨78133, by norm_num⟩, p := 995341, hp := Block78080.hp995341, r := 127724, t := 955039, hrt := by decide, hc1 := Block78080.hc1995341, hpExp := Block78080.hpExp995341, ht := by decide },
  { original := ⟨78134, by norm_num⟩, p := 995341, hp := Block78080.hp995341, r := 672386, t := 641319, hrt := by decide, hc1 := Block78080.hc1995341, hpExp := Block78080.hpExp995341, ht := by decide },
  { original := ⟨78135, by norm_num⟩, p := 995341, hp := Block78080.hp995341, r := 910810, t := 394324, hrt := by decide, hc1 := Block78080.hc1995341, hpExp := Block78080.hpExp995341, ht := by decide },
  { original := ⟨78136, by norm_num⟩, p := 995369, hp := Block78080.hp995369, r := 133437, t := 825996, hrt := by decide, hc1 := Block78080.hc1995369, hpExp := Block78080.hpExp995369, ht := by decide },
  { original := ⟨78137, by norm_num⟩, p := 995377, hp := Block78080.hp995377, r := 19805, t := 482765, hrt := by decide, hc1 := Block78080.hc1995377, hpExp := Block78080.hpExp995377, ht := by decide },
  { original := ⟨78138, by norm_num⟩, p := 995387, hp := Block78080.hp995387, r := 372927, t := 240498, hrt := by decide, hc1 := Block78080.hc1995387, hpExp := Block78080.hpExp995387, ht := by decide },
  { original := ⟨78139, by norm_num⟩, p := 995399, hp := Block78080.hp995399, r := 164601, t := 771236, hrt := by decide, hc1 := Block78080.hc1995399, hpExp := Block78080.hpExp995399, ht := by decide },
  { original := ⟨78140, by norm_num⟩, p := 995431, hp := Block78080.hp995431, r := 274055, t := 975215, hrt := by decide, hc1 := Block78080.hc1995431, hpExp := Block78080.hpExp995431, ht := by decide },
  { original := ⟨78141, by norm_num⟩, p := 995431, hp := Block78080.hp995431, r := 691688, t := 779852, hrt := by decide, hc1 := Block78080.hc1995431, hpExp := Block78080.hpExp995431, ht := by decide },
  { original := ⟨78142, by norm_num⟩, p := 995431, hp := Block78080.hp995431, r := 815937, t := 235795, hrt := by decide, hc1 := Block78080.hc1995431, hpExp := Block78080.hpExp995431, ht := by decide },
  { original := ⟨78143, by norm_num⟩, p := 995443, hp := Block78080.hp995443, r := 428570, t := 847151, hrt := by decide, hc1 := Block78080.hc1995443, hpExp := Block78080.hpExp995443, ht := by decide },
  { original := ⟨78144, by norm_num⟩, p := 995447, hp := Block78080.hp995447, r := 857425, t := 184220, hrt := by decide, hc1 := Block78080.hc1995447, hpExp := Block78080.hpExp995447, ht := by decide },
  { original := ⟨78145, by norm_num⟩, p := 995471, hp := Block78080.hp995471, r := 148159, t := 377251, hrt := by decide, hc1 := Block78080.hc1995471, hpExp := Block78080.hpExp995471, ht := by decide },
  { original := ⟨78146, by norm_num⟩, p := 995531, hp := Block78080.hp995531, r := 258432, t := 889547, hrt := by decide, hc1 := Block78080.hc1995531, hpExp := Block78080.hpExp995531, ht := by decide },
  { original := ⟨78147, by norm_num⟩, p := 995531, hp := Block78080.hp995531, r := 427055, t := 502639, hrt := by decide, hc1 := Block78080.hc1995531, hpExp := Block78080.hpExp995531, ht := by decide },
  { original := ⟨78148, by norm_num⟩, p := 995531, hp := Block78080.hp995531, r := 843467, t := 598876, hrt := by decide, hc1 := Block78080.hc1995531, hpExp := Block78080.hpExp995531, ht := by decide },
  { original := ⟨78149, by norm_num⟩, p := 995539, hp := Block78080.hp995539, r := 21258, t := 724636, hrt := by decide, hc1 := Block78080.hc1995539, hpExp := Block78080.hpExp995539, ht := by decide },
  { original := ⟨78150, by norm_num⟩, p := 995539, hp := Block78080.hp995539, r := 675752, t := 504542, hrt := by decide, hc1 := Block78080.hc1995539, hpExp := Block78080.hpExp995539, ht := by decide },
  { original := ⟨78151, by norm_num⟩, p := 995539, hp := Block78080.hp995539, r := 759658, t := 761900, hrt := by decide, hc1 := Block78080.hc1995539, hpExp := Block78080.hpExp995539, ht := by decide },
  { original := ⟨78152, by norm_num⟩, p := 995549, hp := Block78080.hp995549, r := 720434, t := 123182, hrt := by decide, hc1 := Block78080.hc1995549, hpExp := Block78080.hpExp995549, ht := by decide },
  { original := ⟨78153, by norm_num⟩, p := 995587, hp := Block78080.hp995587, r := 473407, t := 686937, hrt := by decide, hc1 := Block78080.hc1995587, hpExp := Block78080.hpExp995587, ht := by decide },
  { original := ⟨78154, by norm_num⟩, p := 995591, hp := Block78080.hp995591, r := 914881, t := 261717, hrt := by decide, hc1 := Block78080.hc1995591, hpExp := Block78080.hpExp995591, ht := by decide },
  { original := ⟨78155, by norm_num⟩, p := 995611, hp := Block78080.hp995611, r := 727726, t := 140369, hrt := by decide, hc1 := Block78080.hc1995611, hpExp := Block78080.hpExp995611, ht := by decide },
  { original := ⟨78156, by norm_num⟩, p := 995641, hp := Block78080.hp995641, r := 682750, t := 697470, hrt := by decide, hc1 := Block78080.hc1995641, hpExp := Block78080.hpExp995641, ht := by decide },
  { original := ⟨78157, by norm_num⟩, p := 995651, hp := Block78080.hp995651, r := 234645, t := 532743, hrt := by decide, hc1 := Block78080.hc1995651, hpExp := Block78080.hpExp995651, ht := by decide },
  { original := ⟨78158, by norm_num⟩, p := 995651, hp := Block78080.hp995651, r := 277933, t := 7516, hrt := by decide, hc1 := Block78080.hc1995651, hpExp := Block78080.hpExp995651, ht := by decide },
  { original := ⟨78159, by norm_num⟩, p := 995651, hp := Block78080.hp995651, r := 667911, t := 455392, hrt := by decide, hc1 := Block78080.hc1995651, hpExp := Block78080.hpExp995651, ht := by decide },
  { original := ⟨78160, by norm_num⟩, p := 995663, hp := Block78080.hp995663, r := 910260, t := 641546, hrt := by decide, hc1 := Block78080.hc1995663, hpExp := Block78080.hpExp995663, ht := by decide },
  { original := ⟨78161, by norm_num⟩, p := 995669, hp := Block78080.hp995669, r := 173120, t := 984907, hrt := by decide, hc1 := Block78080.hc1995669, hpExp := Block78080.hpExp995669, ht := by decide },
  { original := ⟨78162, by norm_num⟩, p := 995669, hp := Block78080.hp995669, r := 229739, t := 529918, hrt := by decide, hc1 := Block78080.hc1995669, hpExp := Block78080.hpExp995669, ht := by decide },
  { original := ⟨78163, by norm_num⟩, p := 995669, hp := Block78080.hp995669, r := 638183, t := 476513, hrt := by decide, hc1 := Block78080.hc1995669, hpExp := Block78080.hpExp995669, ht := by decide },
  { original := ⟨78164, by norm_num⟩, p := 995677, hp := Block78080.hp995677, r := 652545, t := 60622, hrt := by decide, hc1 := Block78080.hc1995677, hpExp := Block78080.hpExp995677, ht := by decide },
  { original := ⟨78165, by norm_num⟩, p := 995699, hp := Block78080.hp995699, r := 17945, t := 775764, hrt := by decide, hc1 := Block78080.hc1995699, hpExp := Block78080.hpExp995699, ht := by decide },
  { original := ⟨78166, by norm_num⟩, p := 995713, hp := Block78080.hp995713, r := 324220, t := 699311, hrt := by decide, hc1 := Block78080.hc1995713, hpExp := Block78080.hpExp995713, ht := by decide },
  { original := ⟨78167, by norm_num⟩, p := 995737, hp := Block78080.hp995737, r := 104046, t := 166510, hrt := by decide, hc1 := Block78080.hc1995737, hpExp := Block78080.hpExp995737, ht := by decide },
  { original := ⟨78168, by norm_num⟩, p := 995747, hp := Block78080.hp995747, r := 464806, t := 589262, hrt := by decide, hc1 := Block78080.hc1995747, hpExp := Block78080.hpExp995747, ht := by decide },
  { original := ⟨78169, by norm_num⟩, p := 995791, hp := Block78080.hp995791, r := 412688, t := 359509, hrt := by decide, hc1 := Block78080.hc1995791, hpExp := Block78080.hpExp995791, ht := by decide },
  { original := ⟨78170, by norm_num⟩, p := 995801, hp := Block78080.hp995801, r := 43742, t := 744125, hrt := by decide, hc1 := Block78080.hc1995801, hpExp := Block78080.hpExp995801, ht := by decide },
  { original := ⟨78171, by norm_num⟩, p := 995833, hp := Block78080.hp995833, r := 861184, t := 503833, hrt := by decide, hc1 := Block78080.hc1995833, hpExp := Block78080.hpExp995833, ht := by decide },
  { original := ⟨78172, by norm_num⟩, p := 995881, hp := Block78080.hp995881, r := 337140, t := 713777, hrt := by decide, hc1 := Block78080.hc1995881, hpExp := Block78080.hpExp995881, ht := by decide },
  { original := ⟨78173, by norm_num⟩, p := 995881, hp := Block78080.hp995881, r := 438872, t := 969758, hrt := by decide, hc1 := Block78080.hc1995881, hpExp := Block78080.hpExp995881, ht := by decide },
  { original := ⟨78174, by norm_num⟩, p := 995881, hp := Block78080.hp995881, r := 523325, t := 308227, hrt := by decide, hc1 := Block78080.hc1995881, hpExp := Block78080.hpExp995881, ht := by decide },
  { original := ⟨78175, by norm_num⟩, p := 995927, hp := Block78080.hp995927, r := 163706, t := 43879, hrt := by decide, hc1 := Block78080.hc1995927, hpExp := Block78080.hpExp995927, ht := by decide },
  { original := ⟨78176, by norm_num⟩, p := 995927, hp := Block78080.hp995927, r := 447392, t := 30153, hrt := by decide, hc1 := Block78080.hc1995927, hpExp := Block78080.hpExp995927, ht := by decide },
  { original := ⟨78177, by norm_num⟩, p := 995927, hp := Block78080.hp995927, r := 825033, t := 921895, hrt := by decide, hc1 := Block78080.hc1995927, hpExp := Block78080.hpExp995927, ht := by decide },
  { original := ⟨78178, by norm_num⟩, p := 995941, hp := Block78080.hp995941, r := 619957, t := 654748, hrt := by decide, hc1 := Block78080.hc1995941, hpExp := Block78080.hpExp995941, ht := by decide },
  { original := ⟨78179, by norm_num⟩, p := 995957, hp := Block78080.hp995957, r := 597980, t := 292514, hrt := by decide, hc1 := Block78080.hc1995957, hpExp := Block78080.hpExp995957, ht := by decide },
  { original := ⟨78180, by norm_num⟩, p := 995959, hp := Block78080.hp995959, r := 193498, t := 911480, hrt := by decide, hc1 := Block78080.hc1995959, hpExp := Block78080.hpExp995959, ht := by decide },
  { original := ⟨78181, by norm_num⟩, p := 995983, hp := Block78080.hp995983, r := 136128, t := 375354, hrt := by decide, hc1 := Block78080.hc1995983, hpExp := Block78080.hpExp995983, ht := by decide },
  { original := ⟨78182, by norm_num⟩, p := 995987, hp := Block78080.hp995987, r := 33377, t := 345942, hrt := by decide, hc1 := Block78080.hc1995987, hpExp := Block78080.hpExp995987, ht := by decide },
  { original := ⟨78183, by norm_num⟩, p := 995989, hp := Block78080.hp995989, r := 326379, t := 568528, hrt := by decide, hc1 := Block78080.hc1995989, hpExp := Block78080.hpExp995989, ht := by decide },
  { original := ⟨78184, by norm_num⟩, p := 996011, hp := Block78080.hp996011, r := 370920, t := 756291, hrt := by decide, hc1 := Block78080.hc1996011, hpExp := Block78080.hpExp996011, ht := by decide },
  { original := ⟨78185, by norm_num⟩, p := 996019, hp := Block78080.hp996019, r := 112274, t := 822114, hrt := by decide, hc1 := Block78080.hc1996019, hpExp := Block78080.hpExp996019, ht := by decide },
  { original := ⟨78186, by norm_num⟩, p := 996103, hp := Block78080.hp996103, r := 815530, t := 528129, hrt := by decide, hc1 := Block78080.hc1996103, hpExp := Block78080.hpExp996103, ht := by decide },
  { original := ⟨78187, by norm_num⟩, p := 996109, hp := Block78080.hp996109, r := 211489, t := 763255, hrt := by decide, hc1 := Block78080.hc1996109, hpExp := Block78080.hpExp996109, ht := by decide },
  { original := ⟨78188, by norm_num⟩, p := 996143, hp := Block78080.hp996143, r := 850819, t := 12077, hrt := by decide, hc1 := Block78080.hc1996143, hpExp := Block78080.hpExp996143, ht := by decide },
  { original := ⟨78189, by norm_num⟩, p := 996161, hp := Block78080.hp996161, r := 943385, t := 276471, hrt := by decide, hc1 := Block78080.hc1996161, hpExp := Block78080.hpExp996161, ht := by decide },
  { original := ⟨78190, by norm_num⟩, p := 996173, hp := Block78080.hp996173, r := 224234, t := 462295, hrt := by decide, hc1 := Block78080.hc1996173, hpExp := Block78080.hpExp996173, ht := by decide },
  { original := ⟨78191, by norm_num⟩, p := 996173, hp := Block78080.hp996173, r := 477307, t := 508941, hrt := by decide, hc1 := Block78080.hc1996173, hpExp := Block78080.hpExp996173, ht := by decide },
  { original := ⟨78192, by norm_num⟩, p := 996173, hp := Block78080.hp996173, r := 905305, t := 24937, hrt := by decide, hc1 := Block78080.hc1996173, hpExp := Block78080.hpExp996173, ht := by decide },
  { original := ⟨78193, by norm_num⟩, p := 996187, hp := Block78080.hp996187, r := 306172, t := 352483, hrt := by decide, hc1 := Block78080.hc1996187, hpExp := Block78080.hpExp996187, ht := by decide },
  { original := ⟨78194, by norm_num⟩, p := 996209, hp := Block78080.hp996209, r := 981738, t := 119838, hrt := by decide, hc1 := Block78080.hc1996209, hpExp := Block78080.hpExp996209, ht := by decide },
  { original := ⟨78195, by norm_num⟩, p := 996253, hp := Block78080.hp996253, r := 511486, t := 272277, hrt := by decide, hc1 := Block78080.hc1996253, hpExp := Block78080.hpExp996253, ht := by decide },
  { original := ⟨78196, by norm_num⟩, p := 996257, hp := Block78080.hp996257, r := 526216, t := 410993, hrt := by decide, hc1 := Block78080.hc1996257, hpExp := Block78080.hpExp996257, ht := by decide },
  { original := ⟨78197, by norm_num⟩, p := 996271, hp := Block78080.hp996271, r := 18212, t := 787290, hrt := by decide, hc1 := Block78080.hc1996271, hpExp := Block78080.hpExp996271, ht := by decide },
  { original := ⟨78198, by norm_num⟩, p := 996293, hp := Block78080.hp996293, r := 459010, t := 872883, hrt := by decide, hc1 := Block78080.hc1996293, hpExp := Block78080.hpExp996293, ht := by decide },
  { original := ⟨78199, by norm_num⟩, p := 996293, hp := Block78080.hp996293, r := 479121, t := 251409, hrt := by decide, hc1 := Block78080.hc1996293, hpExp := Block78080.hpExp996293, ht := by decide },
  { original := ⟨78200, by norm_num⟩, p := 996293, hp := Block78080.hp996293, r := 711862, t := 868294, hrt := by decide, hc1 := Block78080.hc1996293, hpExp := Block78080.hpExp996293, ht := by decide },
  { original := ⟨78201, by norm_num⟩, p := 996301, hp := Block78080.hp996301, r := 439953, t := 309882, hrt := by decide, hc1 := Block78080.hc1996301, hpExp := Block78080.hpExp996301, ht := by decide },
  { original := ⟨78202, by norm_num⟩, p := 996311, hp := Block78080.hp996311, r := 570709, t := 293029, hrt := by decide, hc1 := Block78080.hc1996311, hpExp := Block78080.hpExp996311, ht := by decide },
  { original := ⟨78203, by norm_num⟩, p := 996323, hp := Block78080.hp996323, r := 419497, t := 596478, hrt := by decide, hc1 := Block78080.hc1996323, hpExp := Block78080.hpExp996323, ht := by decide },
  { original := ⟨78204, by norm_num⟩, p := 996329, hp := Block78080.hp996329, r := 285158, t := 104703, hrt := by decide, hc1 := Block78080.hc1996329, hpExp := Block78080.hpExp996329, ht := by decide },
  { original := ⟨78205, by norm_num⟩, p := 996361, hp := Block78080.hp996361, r := 99208, t := 226574, hrt := by decide, hc1 := Block78080.hc1996361, hpExp := Block78080.hpExp996361, ht := by decide },
  { original := ⟨78206, by norm_num⟩, p := 996403, hp := Block78080.hp996403, r := 104652, t := 597142, hrt := by decide, hc1 := Block78080.hc1996403, hpExp := Block78080.hpExp996403, ht := by decide },
  { original := ⟨78207, by norm_num⟩, p := 996403, hp := Block78080.hp996403, r := 253669, t := 917249, hrt := by decide, hc1 := Block78080.hc1996403, hpExp := Block78080.hpExp996403, ht := by decide },
  { original := ⟨78208, by norm_num⟩, p := 996403, hp := Block78080.hp996403, r := 508483, t := 478415, hrt := by decide, hc1 := Block78080.hc1996403, hpExp := Block78080.hpExp996403, ht := by decide },
  { original := ⟨78209, by norm_num⟩, p := 996407, hp := Block78080.hp996407, r := 53115, t := 241474, hrt := by decide, hc1 := Block78080.hc1996407, hpExp := Block78080.hpExp996407, ht := by decide },
  { original := ⟨78210, by norm_num⟩, p := 996407, hp := Block78080.hp996407, r := 185509, t := 491756, hrt := by decide, hc1 := Block78080.hc1996407, hpExp := Block78080.hpExp996407, ht := by decide },
  { original := ⟨78211, by norm_num⟩, p := 996407, hp := Block78080.hp996407, r := 956832, t := 263177, hrt := by decide, hc1 := Block78080.hc1996407, hpExp := Block78080.hpExp996407, ht := by decide },
  { original := ⟨78212, by norm_num⟩, p := 996409, hp := Block78080.hp996409, r := 550583, t := 99903, hrt := by decide, hc1 := Block78080.hc1996409, hpExp := Block78080.hpExp996409, ht := by decide },
  { original := ⟨78213, by norm_num⟩, p := 996431, hp := Block78080.hp996431, r := 583806, t := 967761, hrt := by decide, hc1 := Block78080.hc1996431, hpExp := Block78080.hpExp996431, ht := by decide },
  { original := ⟨78214, by norm_num⟩, p := 996461, hp := Block78080.hp996461, r := 878995, t := 556238, hrt := by decide, hc1 := Block78080.hc1996461, hpExp := Block78080.hpExp996461, ht := by decide },
  { original := ⟨78215, by norm_num⟩, p := 996487, hp := Block78080.hp996487, r := 338892, t := 366307, hrt := by decide, hc1 := Block78080.hc1996487, hpExp := Block78080.hpExp996487, ht := by decide },
  { original := ⟨78216, by norm_num⟩, p := 996511, hp := Block78080.hp996511, r := 879187, t := 570995, hrt := by decide, hc1 := Block78080.hc1996511, hpExp := Block78080.hpExp996511, ht := by decide },
  { original := ⟨78217, by norm_num⟩, p := 996529, hp := Block78080.hp996529, r := 2586, t := 978937, hrt := by decide, hc1 := Block78080.hc1996529, hpExp := Block78080.hpExp996529, ht := by decide },
  { original := ⟨78218, by norm_num⟩, p := 996529, hp := Block78080.hp996529, r := 588560, t := 462580, hrt := by decide, hc1 := Block78080.hc1996529, hpExp := Block78080.hpExp996529, ht := by decide },
  { original := ⟨78219, by norm_num⟩, p := 996529, hp := Block78080.hp996529, r := 827501, t := 551541, hrt := by decide, hc1 := Block78080.hc1996529, hpExp := Block78080.hpExp996529, ht := by decide },
  { original := ⟨78220, by norm_num⟩, p := 996563, hp := Block78080.hp996563, r := 385179, t := 616500, hrt := by decide, hc1 := Block78080.hc1996563, hpExp := Block78080.hpExp996563, ht := by decide },
  { original := ⟨78221, by norm_num⟩, p := 996599, hp := Block78080.hp996599, r := 699032, t := 299748, hrt := by decide, hc1 := Block78080.hc1996599, hpExp := Block78080.hpExp996599, ht := by decide },
  { original := ⟨78222, by norm_num⟩, p := 996617, hp := Block78080.hp996617, r := 393063, t := 368236, hrt := by decide, hc1 := Block78080.hc1996617, hpExp := Block78080.hpExp996617, ht := by decide },
  { original := ⟨78223, by norm_num⟩, p := 996617, hp := Block78080.hp996617, r := 560670, t := 305552, hrt := by decide, hc1 := Block78080.hc1996617, hpExp := Block78080.hpExp996617, ht := by decide },
  { original := ⟨78224, by norm_num⟩, p := 996617, hp := Block78080.hp996617, r := 680508, t := 322829, hrt := by decide, hc1 := Block78080.hc1996617, hpExp := Block78080.hpExp996617, ht := by decide },
  { original := ⟨78225, by norm_num⟩, p := 996629, hp := Block78080.hp996629, r := 361753, t := 710727, hrt := by decide, hc1 := Block78080.hc1996629, hpExp := Block78080.hpExp996629, ht := by decide },
  { original := ⟨78226, by norm_num⟩, p := 996631, hp := Block78080.hp996631, r := 644671, t := 82355, hrt := by decide, hc1 := Block78080.hc1996631, hpExp := Block78080.hpExp996631, ht := by decide },
  { original := ⟨78227, by norm_num⟩, p := 996637, hp := Block78080.hp996637, r := 738074, t := 786886, hrt := by decide, hc1 := Block78080.hc1996637, hpExp := Block78080.hpExp996637, ht := by decide },
  { original := ⟨78228, by norm_num⟩, p := 996739, hp := Block78080.hp996739, r := 707086, t := 767401, hrt := by decide, hc1 := Block78080.hc1996739, hpExp := Block78080.hpExp996739, ht := by decide },
  { original := ⟨78229, by norm_num⟩, p := 996763, hp := Block78080.hp996763, r := 425880, t := 334108, hrt := by decide, hc1 := Block78080.hc1996763, hpExp := Block78080.hpExp996763, ht := by decide },
  { original := ⟨78230, by norm_num⟩, p := 996803, hp := Block78080.hp996803, r := 762737, t := 479639, hrt := by decide, hc1 := Block78080.hc1996803, hpExp := Block78080.hpExp996803, ht := by decide },
  { original := ⟨78231, by norm_num⟩, p := 996811, hp := Block78080.hp996811, r := 236765, t := 962210, hrt := by decide, hc1 := Block78080.hc1996811, hpExp := Block78080.hpExp996811, ht := by decide },
  { original := ⟨78232, by norm_num⟩, p := 996841, hp := Block78080.hp996841, r := 632639, t := 326567, hrt := by decide, hc1 := Block78080.hc1996841, hpExp := Block78080.hpExp996841, ht := by decide },
  { original := ⟨78233, by norm_num⟩, p := 996871, hp := Block78080.hp996871, r := 680427, t := 328731, hrt := by decide, hc1 := Block78080.hc1996871, hpExp := Block78080.hpExp996871, ht := by decide },
  { original := ⟨78234, by norm_num⟩, p := 996881, hp := Block78080.hp996881, r := 679361, t := 836977, hrt := by decide, hc1 := Block78080.hc1996881, hpExp := Block78080.hpExp996881, ht := by decide },
  { original := ⟨78235, by norm_num⟩, p := 996883, hp := Block78080.hp996883, r := 954439, t := 611985, hrt := by decide, hc1 := Block78080.hc1996883, hpExp := Block78080.hpExp996883, ht := by decide },
  { original := ⟨78236, by norm_num⟩, p := 996899, hp := Block78080.hp996899, r := 280591, t := 76747, hrt := by decide, hc1 := Block78080.hc1996899, hpExp := Block78080.hpExp996899, ht := by decide },
  { original := ⟨78237, by norm_num⟩, p := 996899, hp := Block78080.hp996899, r := 768676, t := 692971, hrt := by decide, hc1 := Block78080.hc1996899, hpExp := Block78080.hpExp996899, ht := by decide },
  { original := ⟨78238, by norm_num⟩, p := 996899, hp := Block78080.hp996899, r := 916315, t := 227181, hrt := by decide, hc1 := Block78080.hc1996899, hpExp := Block78080.hpExp996899, ht := by decide },
  { original := ⟨78239, by norm_num⟩, p := 996953, hp := Block78080.hp996953, r := 34560, t := 167834, hrt := by decide, hc1 := Block78080.hc1996953, hpExp := Block78080.hpExp996953, ht := by decide },
  { original := ⟨78240, by norm_num⟩, p := 996953, hp := Block78080.hp996953, r := 637242, t := 556795, hrt := by decide, hc1 := Block78080.hc1996953, hpExp := Block78080.hpExp996953, ht := by decide },
  { original := ⟨78241, by norm_num⟩, p := 996953, hp := Block78080.hp996953, r := 731894, t := 272324, hrt := by decide, hc1 := Block78080.hc1996953, hpExp := Block78080.hpExp996953, ht := by decide },
  { original := ⟨78242, by norm_num⟩, p := 996967, hp := Block78080.hp996967, r := 531777, t := 272278, hrt := by decide, hc1 := Block78080.hc1996967, hpExp := Block78080.hpExp996967, ht := by decide },
  { original := ⟨78243, by norm_num⟩, p := 996973, hp := Block78080.hp996973, r := 509076, t := 858172, hrt := by decide, hc1 := Block78080.hc1996973, hpExp := Block78080.hpExp996973, ht := by decide },
  { original := ⟨78244, by norm_num⟩, p := 996979, hp := Block78080.hp996979, r := 491054, t := 883982, hrt := by decide, hc1 := Block78080.hc1996979, hpExp := Block78080.hpExp996979, ht := by decide },
  { original := ⟨78245, by norm_num⟩, p := 997013, hp := Block78080.hp997013, r := 651353, t := 65055, hrt := by decide, hc1 := Block78080.hc1997013, hpExp := Block78080.hpExp997013, ht := by decide },
  { original := ⟨78246, by norm_num⟩, p := 997013, hp := Block78080.hp997013, r := 763721, t := 104453, hrt := by decide, hc1 := Block78080.hc1997013, hpExp := Block78080.hpExp997013, ht := by decide },
  { original := ⟨78247, by norm_num⟩, p := 997013, hp := Block78080.hp997013, r := 951830, t := 827505, hrt := by decide, hc1 := Block78080.hc1997013, hpExp := Block78080.hpExp997013, ht := by decide },
  { original := ⟨78248, by norm_num⟩, p := 997043, hp := Block78080.hp997043, r := 658723, t := 185797, hrt := by decide, hc1 := Block78080.hc1997043, hpExp := Block78080.hpExp997043, ht := by decide },
  { original := ⟨78249, by norm_num⟩, p := 997057, hp := Block78080.hp997057, r := 681887, t := 474207, hrt := by decide, hc1 := Block78080.hc1997057, hpExp := Block78080.hpExp997057, ht := by decide },
  { original := ⟨78250, by norm_num⟩, p := 997057, hp := Block78080.hp997057, r := 696909, t := 855850, hrt := by decide, hc1 := Block78080.hc1997057, hpExp := Block78080.hpExp997057, ht := by decide },
  { original := ⟨78251, by norm_num⟩, p := 997057, hp := Block78080.hp997057, r := 819553, t := 664057, hrt := by decide, hc1 := Block78080.hc1997057, hpExp := Block78080.hpExp997057, ht := by decide },
  { original := ⟨78252, by norm_num⟩, p := 997069, hp := Block78080.hp997069, r := 451919, t := 426339, hrt := by decide, hc1 := Block78080.hc1997069, hpExp := Block78080.hpExp997069, ht := by decide },
  { original := ⟨78253, by norm_num⟩, p := 997069, hp := Block78080.hp997069, r := 572104, t := 642391, hrt := by decide, hc1 := Block78080.hc1997069, hpExp := Block78080.hpExp997069, ht := by decide },
  { original := ⟨78254, by norm_num⟩, p := 997069, hp := Block78080.hp997069, r := 619589, t := 925408, hrt := by decide, hc1 := Block78080.hc1997069, hpExp := Block78080.hpExp997069, ht := by decide },
  { original := ⟨78255, by norm_num⟩, p := 997081, hp := Block78080.hp997081, r := 685242, t := 668957, hrt := by decide, hc1 := Block78080.hc1997081, hpExp := Block78080.hpExp997081, ht := by decide },
  { original := ⟨78256, by norm_num⟩, p := 997091, hp := Block78080.hp997091, r := 130865, t := 477960, hrt := by decide, hc1 := Block78080.hc1997091, hpExp := Block78080.hpExp997091, ht := by decide },
  { original := ⟨78257, by norm_num⟩, p := 997099, hp := Block78080.hp997099, r := 668292, t := 410676, hrt := by decide, hc1 := Block78080.hc1997099, hpExp := Block78080.hpExp997099, ht := by decide },
  { original := ⟨78258, by norm_num⟩, p := 997103, hp := Block78080.hp997103, r := 895879, t := 828743, hrt := by decide, hc1 := Block78080.hc1997103, hpExp := Block78080.hpExp997103, ht := by decide },
  { original := ⟨78259, by norm_num⟩, p := 997109, hp := Block78080.hp997109, r := 168203, t := 650247, hrt := by decide, hc1 := Block78080.hc1997109, hpExp := Block78080.hpExp997109, ht := by decide },
  { original := ⟨78260, by norm_num⟩, p := 997111, hp := Block78080.hp997111, r := 824721, t := 572860, hrt := by decide, hc1 := Block78080.hc1997111, hpExp := Block78080.hpExp997111, ht := by decide },
  { original := ⟨78261, by norm_num⟩, p := 997121, hp := Block78080.hp997121, r := 421205, t := 5947, hrt := by decide, hc1 := Block78080.hc1997121, hpExp := Block78080.hpExp997121, ht := by decide },
  { original := ⟨78262, by norm_num⟩, p := 997121, hp := Block78080.hp997121, r := 531353, t := 574999, hrt := by decide, hc1 := Block78080.hc1997121, hpExp := Block78080.hpExp997121, ht := by decide },
  { original := ⟨78263, by norm_num⟩, p := 997121, hp := Block78080.hp997121, r := 848523, t := 416175, hrt := by decide, hc1 := Block78080.hc1997121, hpExp := Block78080.hpExp997121, ht := by decide },
  { original := ⟨78264, by norm_num⟩, p := 997123, hp := Block78080.hp997123, r := 314686, t := 602315, hrt := by decide, hc1 := Block78080.hc1997123, hpExp := Block78080.hpExp997123, ht := by decide },
  { original := ⟨78265, by norm_num⟩, p := 997123, hp := Block78080.hp997123, r := 435155, t := 346029, hrt := by decide, hc1 := Block78080.hc1997123, hpExp := Block78080.hpExp997123, ht := by decide },
  { original := ⟨78266, by norm_num⟩, p := 997123, hp := Block78080.hp997123, r := 962413, t := 48779, hrt := by decide, hc1 := Block78080.hc1997123, hpExp := Block78080.hpExp997123, ht := by decide },
  { original := ⟨78267, by norm_num⟩, p := 997147, hp := Block78080.hp997147, r := 168049, t := 758907, hrt := by decide, hc1 := Block78080.hc1997147, hpExp := Block78080.hpExp997147, ht := by decide },
  { original := ⟨78268, by norm_num⟩, p := 997151, hp := Block78080.hp997151, r := 467748, t := 550710, hrt := by decide, hc1 := Block78080.hc1997151, hpExp := Block78080.hpExp997151, ht := by decide },
  { original := ⟨78269, by norm_num⟩, p := 997153, hp := Block78080.hp997153, r := 841975, t := 524555, hrt := by decide, hc1 := Block78080.hc1997153, hpExp := Block78080.hpExp997153, ht := by decide },
  { original := ⟨78270, by norm_num⟩, p := 997163, hp := Block78080.hp997163, r := 120191, t := 86953, hrt := by decide, hc1 := Block78080.hc1997163, hpExp := Block78080.hpExp997163, ht := by decide },
  { original := ⟨78271, by norm_num⟩, p := 997201, hp := Block78080.hp997201, r := 827228, t := 462376, hrt := by decide, hc1 := Block78080.hc1997201, hpExp := Block78080.hpExp997201, ht := by decide },
  { original := ⟨78272, by norm_num⟩, p := 997201, hp := Block78080.hp997201, r := 866389, t := 937725, hrt := by decide, hc1 := Block78080.hc1997201, hpExp := Block78080.hpExp997201, ht := by decide },
  { original := ⟨78273, by norm_num⟩, p := 997201, hp := Block78080.hp997201, r := 956542, t := 594301, hrt := by decide, hc1 := Block78080.hc1997201, hpExp := Block78080.hpExp997201, ht := by decide },
  { original := ⟨78274, by norm_num⟩, p := 997207, hp := Block78080.hp997207, r := 839869, t := 624603, hrt := by decide, hc1 := Block78080.hc1997207, hpExp := Block78080.hpExp997207, ht := by decide },
  { original := ⟨78275, by norm_num⟩, p := 997219, hp := Block78080.hp997219, r := 714534, t := 474098, hrt := by decide, hc1 := Block78080.hc1997219, hpExp := Block78080.hpExp997219, ht := by decide },
  { original := ⟨78276, by norm_num⟩, p := 997247, hp := Block78080.hp997247, r := 116021, t := 876485, hrt := by decide, hc1 := Block78080.hc1997247, hpExp := Block78080.hpExp997247, ht := by decide },
  { original := ⟨78277, by norm_num⟩, p := 997247, hp := Block78080.hp997247, r := 582719, t := 355638, hrt := by decide, hc1 := Block78080.hc1997247, hpExp := Block78080.hpExp997247, ht := by decide },
  { original := ⟨78278, by norm_num⟩, p := 997247, hp := Block78080.hp997247, r := 867666, t := 762371, hrt := by decide, hc1 := Block78080.hc1997247, hpExp := Block78080.hpExp997247, ht := by decide },
  { original := ⟨78279, by norm_num⟩, p := 997259, hp := Block78080.hp997259, r := 268847, t := 451966, hrt := by decide, hc1 := Block78080.hc1997259, hpExp := Block78080.hpExp997259, ht := by decide },
  { original := ⟨78280, by norm_num⟩, p := 997267, hp := Block78080.hp997267, r := 412760, t := 730096, hrt := by decide, hc1 := Block78080.hc1997267, hpExp := Block78080.hpExp997267, ht := by decide },
  { original := ⟨78281, by norm_num⟩, p := 997273, hp := Block78080.hp997273, r := 127227, t := 31047, hrt := by decide, hc1 := Block78080.hc1997273, hpExp := Block78080.hpExp997273, ht := by decide },
  { original := ⟨78282, by norm_num⟩, p := 997279, hp := Block78080.hp997279, r := 608958, t := 783153, hrt := by decide, hc1 := Block78080.hc1997279, hpExp := Block78080.hpExp997279, ht := by decide },
  { original := ⟨78283, by norm_num⟩, p := 997307, hp := Block78080.hp997307, r := 450596, t := 352894, hrt := by decide, hc1 := Block78080.hc1997307, hpExp := Block78080.hpExp997307, ht := by decide },
  { original := ⟨78284, by norm_num⟩, p := 997309, hp := Block78080.hp997309, r := 604033, t := 734124, hrt := by decide, hc1 := Block78080.hc1997309, hpExp := Block78080.hpExp997309, ht := by decide },
  { original := ⟨78285, by norm_num⟩, p := 997319, hp := Block78080.hp997319, r := 1828, t := 138276, hrt := by decide, hc1 := Block78080.hc1997319, hpExp := Block78080.hpExp997319, ht := by decide },
  { original := ⟨78286, by norm_num⟩, p := 997327, hp := Block78080.hp997327, r := 720058, t := 606557, hrt := by decide, hc1 := Block78080.hc1997327, hpExp := Block78080.hpExp997327, ht := by decide },
  { original := ⟨78287, by norm_num⟩, p := 997369, hp := Block78080.hp997369, r := 535660, t := 309983, hrt := by decide, hc1 := Block78080.hc1997369, hpExp := Block78080.hpExp997369, ht := by decide },
  { original := ⟨78288, by norm_num⟩, p := 997369, hp := Block78080.hp997369, r := 653576, t := 764937, hrt := by decide, hc1 := Block78080.hc1997369, hpExp := Block78080.hpExp997369, ht := by decide },
  { original := ⟨78289, by norm_num⟩, p := 997369, hp := Block78080.hp997369, r := 666425, t := 919818, hrt := by decide, hc1 := Block78080.hc1997369, hpExp := Block78080.hpExp997369, ht := by decide },
  { original := ⟨78290, by norm_num⟩, p := 997379, hp := Block78080.hp997379, r := 549605, t := 641401, hrt := by decide, hc1 := Block78080.hc1997379, hpExp := Block78080.hpExp997379, ht := by decide },
  { original := ⟨78291, by norm_num⟩, p := 997427, hp := Block78080.hp997427, r := 56441, t := 244147, hrt := by decide, hc1 := Block78080.hc1997427, hpExp := Block78080.hpExp997427, ht := by decide },
  { original := ⟨78292, by norm_num⟩, p := 997439, hp := Block78080.hp997439, r := 436076, t := 666471, hrt := by decide, hc1 := Block78080.hc1997439, hpExp := Block78080.hpExp997439, ht := by decide },
  { original := ⟨78293, by norm_num⟩, p := 997439, hp := Block78080.hp997439, r := 455461, t := 109320, hrt := by decide, hc1 := Block78080.hc1997439, hpExp := Block78080.hpExp997439, ht := by decide },
  { original := ⟨78294, by norm_num⟩, p := 997439, hp := Block78080.hp997439, r := 890964, t := 221648, hrt := by decide, hc1 := Block78080.hc1997439, hpExp := Block78080.hpExp997439, ht := by decide },
  { original := ⟨78295, by norm_num⟩, p := 997453, hp := Block78080.hp997453, r := 3199, t := 627413, hrt := by decide, hc1 := Block78080.hc1997453, hpExp := Block78080.hpExp997453, ht := by decide },
  { original := ⟨78296, by norm_num⟩, p := 997463, hp := Block78080.hp997463, r := 171190, t := 132883, hrt := by decide, hc1 := Block78080.hc1997463, hpExp := Block78080.hpExp997463, ht := by decide },
  { original := ⟨78297, by norm_num⟩, p := 997511, hp := Block78080.hp997511, r := 474896, t := 870426, hrt := by decide, hc1 := Block78080.hc1997511, hpExp := Block78080.hpExp997511, ht := by decide },
  { original := ⟨78298, by norm_num⟩, p := 997511, hp := Block78080.hp997511, r := 554995, t := 507900, hrt := by decide, hc1 := Block78080.hc1997511, hpExp := Block78080.hpExp997511, ht := by decide },
  { original := ⟨78299, by norm_num⟩, p := 997511, hp := Block78080.hp997511, r := 769759, t := 616696, hrt := by decide, hc1 := Block78080.hc1997511, hpExp := Block78080.hpExp997511, ht := by decide },
  { original := ⟨78300, by norm_num⟩, p := 997541, hp := Block78080.hp997541, r := 203174, t := 929283, hrt := by decide, hc1 := Block78080.hc1997541, hpExp := Block78080.hpExp997541, ht := by decide },
  { original := ⟨78301, by norm_num⟩, p := 997541, hp := Block78080.hp997541, r := 367278, t := 700073, hrt := by decide, hc1 := Block78080.hc1997541, hpExp := Block78080.hpExp997541, ht := by decide },
  { original := ⟨78302, by norm_num⟩, p := 997541, hp := Block78080.hp997541, r := 723561, t := 365726, hrt := by decide, hc1 := Block78080.hc1997541, hpExp := Block78080.hpExp997541, ht := by decide },
  { original := ⟨78303, by norm_num⟩, p := 997547, hp := Block78080.hp997547, r := 54369, t := 130693, hrt := by decide, hc1 := Block78080.hc1997547, hpExp := Block78080.hpExp997547, ht := by decide },
  { original := ⟨78304, by norm_num⟩, p := 997547, hp := Block78080.hp997547, r := 66490, t := 41231, hrt := by decide, hc1 := Block78080.hc1997547, hpExp := Block78080.hpExp997547, ht := by decide },
  { original := ⟨78305, by norm_num⟩, p := 997547, hp := Block78080.hp997547, r := 201690, t := 825623, hrt := by decide, hc1 := Block78080.hc1997547, hpExp := Block78080.hpExp997547, ht := by decide },
  { original := ⟨78306, by norm_num⟩, p := 997553, hp := Block78080.hp997553, r := 704502, t := 30582, hrt := by decide, hc1 := Block78080.hc1997553, hpExp := Block78080.hpExp997553, ht := by decide },
  { original := ⟨78307, by norm_num⟩, p := 997573, hp := Block78080.hp997573, r := 65178, t := 632601, hrt := by decide, hc1 := Block78080.hc1997573, hpExp := Block78080.hpExp997573, ht := by decide },
  { original := ⟨78308, by norm_num⟩, p := 997583, hp := Block78080.hp997583, r := 564697, t := 223403, hrt := by decide, hc1 := Block78080.hc1997583, hpExp := Block78080.hpExp997583, ht := by decide },
  { original := ⟨78309, by norm_num⟩, p := 997597, hp := Block78080.hp997597, r := 939387, t := 916543, hrt := by decide, hc1 := Block78080.hc1997597, hpExp := Block78080.hpExp997597, ht := by decide },
  { original := ⟨78310, by norm_num⟩, p := 997609, hp := Block78080.hp997609, r := 944747, t := 221314, hrt := by decide, hc1 := Block78080.hc1997609, hpExp := Block78080.hpExp997609, ht := by decide },
  { original := ⟨78311, by norm_num⟩, p := 997649, hp := Block78080.hp997649, r := 49182, t := 48632, hrt := by decide, hc1 := Block78080.hc1997649, hpExp := Block78080.hpExp997649, ht := by decide },
  { original := ⟨78312, by norm_num⟩, p := 997693, hp := Block78080.hp997693, r := 701948, t := 84835, hrt := by decide, hc1 := Block78080.hc1997693, hpExp := Block78080.hpExp997693, ht := by decide },
  { original := ⟨78313, by norm_num⟩, p := 997727, hp := Block78080.hp997727, r := 403661, t := 801774, hrt := by decide, hc1 := Block78080.hc1997727, hpExp := Block78080.hpExp997727, ht := by decide },
  { original := ⟨78314, by norm_num⟩, p := 997727, hp := Block78080.hp997727, r := 955086, t := 179596, hrt := by decide, hc1 := Block78080.hc1997727, hpExp := Block78080.hpExp997727, ht := by decide },
  { original := ⟨78315, by norm_num⟩, p := 997727, hp := Block78080.hp997727, r := 971010, t := 16357, hrt := by decide, hc1 := Block78080.hc1997727, hpExp := Block78080.hpExp997727, ht := by decide },
  { original := ⟨78316, by norm_num⟩, p := 997741, hp := Block78080.hp997741, r := 756262, t := 160684, hrt := by decide, hc1 := Block78080.hc1997741, hpExp := Block78080.hpExp997741, ht := by decide },
  { original := ⟨78317, by norm_num⟩, p := 997769, hp := Block78080.hp997769, r := 135396, t := 348318, hrt := by decide, hc1 := Block78080.hc1997769, hpExp := Block78080.hpExp997769, ht := by decide },
  { original := ⟨78318, by norm_num⟩, p := 997769, hp := Block78080.hp997769, r := 453809, t := 162592, hrt := by decide, hc1 := Block78080.hc1997769, hpExp := Block78080.hpExp997769, ht := by decide },
  { original := ⟨78319, by norm_num⟩, p := 997769, hp := Block78080.hp997769, r := 583395, t := 486859, hrt := by decide, hc1 := Block78080.hc1997769, hpExp := Block78080.hpExp997769, ht := by decide },
  { original := ⟨78320, by norm_num⟩, p := 997783, hp := Block78080.hp997783, r := 161848, t := 815104, hrt := by decide, hc1 := Block78080.hc1997783, hpExp := Block78080.hpExp997783, ht := by decide },
  { original := ⟨78321, by norm_num⟩, p := 997807, hp := Block78080.hp997807, r := 92507, t := 971716, hrt := by decide, hc1 := Block78080.hc1997807, hpExp := Block78080.hpExp997807, ht := by decide },
  { original := ⟨78322, by norm_num⟩, p := 997807, hp := Block78080.hp997807, r := 373840, t := 608118, hrt := by decide, hc1 := Block78080.hc1997807, hpExp := Block78080.hpExp997807, ht := by decide },
  { original := ⟨78323, by norm_num⟩, p := 997807, hp := Block78080.hp997807, r := 706938, t := 415780, hrt := by decide, hc1 := Block78080.hc1997807, hpExp := Block78080.hpExp997807, ht := by decide },
  { original := ⟨78324, by norm_num⟩, p := 997811, hp := Block78080.hp997811, r := 971130, t := 810593, hrt := by decide, hc1 := Block78080.hc1997811, hpExp := Block78080.hpExp997811, ht := by decide },
  { original := ⟨78325, by norm_num⟩, p := 997813, hp := Block78080.hp997813, r := 482493, t := 624563, hrt := by decide, hc1 := Block78080.hc1997813, hpExp := Block78080.hpExp997813, ht := by decide },
  { original := ⟨78326, by norm_num⟩, p := 997877, hp := Block78080.hp997877, r := 573174, t := 286985, hrt := by decide, hc1 := Block78080.hc1997877, hpExp := Block78080.hpExp997877, ht := by decide },
  { original := ⟨78327, by norm_num⟩, p := 997879, hp := Block78080.hp997879, r := 906347, t := 116285, hrt := by decide, hc1 := Block78080.hc1997879, hpExp := Block78080.hpExp997879, ht := by decide },
  { original := ⟨78328, by norm_num⟩, p := 997889, hp := Block78080.hp997889, r := 238219, t := 81140, hrt := by decide, hc1 := Block78080.hc1997889, hpExp := Block78080.hpExp997889, ht := by decide },
  { original := ⟨78329, by norm_num⟩, p := 997891, hp := Block78080.hp997891, r := 985664, t := 16719, hrt := by decide, hc1 := Block78080.hc1997891, hpExp := Block78080.hpExp997891, ht := by decide },
  { original := ⟨78330, by norm_num⟩, p := 997933, hp := Block78080.hp997933, r := 69627, t := 547856, hrt := by decide, hc1 := Block78080.hc1997933, hpExp := Block78080.hpExp997933, ht := by decide },
  { original := ⟨78331, by norm_num⟩, p := 997933, hp := Block78080.hp997933, r := 231354, t := 415997, hrt := by decide, hc1 := Block78080.hc1997933, hpExp := Block78080.hpExp997933, ht := by decide },
  { original := ⟨78332, by norm_num⟩, p := 997933, hp := Block78080.hp997933, r := 577426, t := 34080, hrt := by decide, hc1 := Block78080.hc1997933, hpExp := Block78080.hpExp997933, ht := by decide },
  { original := ⟨78333, by norm_num⟩, p := 997961, hp := Block78080.hp997961, r := 148619, t := 18016, hrt := by decide, hc1 := Block78080.hc1997961, hpExp := Block78080.hpExp997961, ht := by decide },
  { original := ⟨78334, by norm_num⟩, p := 997973, hp := Block78080.hp997973, r := 904570, t := 473900, hrt := by decide, hc1 := Block78080.hc1997973, hpExp := Block78080.hpExp997973, ht := by decide },
  { original := ⟨78335, by norm_num⟩, p := 997991, hp := Block78080.hp997991, r := 112453, t := 670211, hrt := by decide, hc1 := Block78080.hc1997991, hpExp := Block78080.hpExp997991, ht := by decide },
  { original := ⟨78336, by norm_num⟩, p := 997991, hp := Block78080.hp997991, r := 421739, t := 805791, hrt := by decide, hc1 := Block78080.hc1997991, hpExp := Block78080.hpExp997991, ht := by decide },
  { original := ⟨78337, by norm_num⟩, p := 997991, hp := Block78080.hp997991, r := 619090, t := 519980, hrt := by decide, hc1 := Block78080.hc1997991, hpExp := Block78080.hpExp997991, ht := by decide },
  { original := ⟨78338, by norm_num⟩, p := 998009, hp := Block78080.hp998009, r := 718916, t := 62979, hrt := by decide, hc1 := Block78080.hc1998009, hpExp := Block78080.hpExp998009, ht := by decide },
  { original := ⟨78339, by norm_num⟩, p := 998029, hp := Block78080.hp998029, r := 152594, t := 177801, hrt := by decide, hc1 := Block78080.hc1998029, hpExp := Block78080.hpExp998029, ht := by decide },
  { original := ⟨78340, by norm_num⟩, p := 998069, hp := Block78080.hp998069, r := 506418, t := 926629, hrt := by decide, hc1 := Block78080.hc1998069, hpExp := Block78080.hpExp998069, ht := by decide },
  { original := ⟨78341, by norm_num⟩, p := 998071, hp := Block78080.hp998071, r := 338708, t := 691811, hrt := by decide, hc1 := Block78080.hc1998071, hpExp := Block78080.hpExp998071, ht := by decide },
  { original := ⟨78342, by norm_num⟩, p := 998117, hp := Block78080.hp998117, r := 134770, t := 804670, hrt := by decide, hc1 := Block78080.hc1998117, hpExp := Block78080.hpExp998117, ht := by decide },
  { original := ⟨78343, by norm_num⟩, p := 998161, hp := Block78080.hp998161, r := 495369, t := 117511, hrt := by decide, hc1 := Block78080.hc1998161, hpExp := Block78080.hpExp998161, ht := by decide },
  { original := ⟨78344, by norm_num⟩, p := 998161, hp := Block78080.hp998161, r := 623171, t := 828937, hrt := by decide, hc1 := Block78080.hc1998161, hpExp := Block78080.hpExp998161, ht := by decide },
  { original := ⟨78345, by norm_num⟩, p := 998161, hp := Block78080.hp998161, r := 761096, t := 51713, hrt := by decide, hc1 := Block78080.hc1998161, hpExp := Block78080.hpExp998161, ht := by decide },
  { original := ⟨78346, by norm_num⟩, p := 998197, hp := Block78080.hp998197, r := 599717, t := 25363, hrt := by decide, hc1 := Block78080.hc1998197, hpExp := Block78080.hpExp998197, ht := by decide },
  { original := ⟨78347, by norm_num⟩, p := 998213, hp := Block78080.hp998213, r := 64999, t := 244255, hrt := by decide, hc1 := Block78080.hc1998213, hpExp := Block78080.hpExp998213, ht := by decide },
  { original := ⟨78348, by norm_num⟩, p := 998213, hp := Block78080.hp998213, r := 670820, t := 267985, hrt := by decide, hc1 := Block78080.hc1998213, hpExp := Block78080.hpExp998213, ht := by decide },
  { original := ⟨78349, by norm_num⟩, p := 998213, hp := Block78080.hp998213, r := 913627, t := 485973, hrt := by decide, hc1 := Block78080.hc1998213, hpExp := Block78080.hpExp998213, ht := by decide },
  { original := ⟨78350, by norm_num⟩, p := 998219, hp := Block78080.hp998219, r := 792293, t := 250354, hrt := by decide, hc1 := Block78080.hc1998219, hpExp := Block78080.hpExp998219, ht := by decide },
  { original := ⟨78351, by norm_num⟩, p := 998237, hp := Block78080.hp998237, r := 941010, t := 179381, hrt := by decide, hc1 := Block78080.hc1998237, hpExp := Block78080.hpExp998237, ht := by decide },
  { original := ⟨78352, by norm_num⟩, p := 998273, hp := Block78080.hp998273, r := 314227, t := 660996, hrt := by decide, hc1 := Block78080.hc1998273, hpExp := Block78080.hpExp998273, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime78080 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert78080 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert78080_original : CertSeq 78080 cert78080 := by intro i; fin_cases i <;> rfl

theorem cert78080_rawRoot (i : Fin 256) : rawEval (cert78080 i).p (cert78080 i).r = 0 := by
  exact cert_rawRoot (cert78080 i)

@[simp] theorem prime78080_absNorm (i : Fin 256) :
    (prime78080 i).asIdeal.absNorm = (cert78080 i).p := by
  simp [prime78080]

@[simp] theorem prime78080_inertiaDeg (i : Fin 256) :
    (prime78080 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime78080]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert78080_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert78080_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78080_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78080_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
