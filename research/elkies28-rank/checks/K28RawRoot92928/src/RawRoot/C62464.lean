import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block62464
theorem hp782921 : Nat.Prime 782921 := by norm_num
theorem hc1782921 : (K28Cubic.c1 : ZMod 782921) ≠ 0 := by decide
theorem hpExp782921 : ¬ 782921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782963 : Nat.Prime 782963 := by norm_num
theorem hc1782963 : (K28Cubic.c1 : ZMod 782963) ≠ 0 := by decide
theorem hpExp782963 : ¬ 782963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782981 : Nat.Prime 782981 := by norm_num
theorem hc1782981 : (K28Cubic.c1 : ZMod 782981) ≠ 0 := by decide
theorem hpExp782981 : ¬ 782981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782983 : Nat.Prime 782983 := by norm_num
theorem hc1782983 : (K28Cubic.c1 : ZMod 782983) ≠ 0 := by decide
theorem hpExp782983 : ¬ 782983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783011 : Nat.Prime 783011 := by norm_num
theorem hc1783011 : (K28Cubic.c1 : ZMod 783011) ≠ 0 := by decide
theorem hpExp783011 : ¬ 783011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783023 : Nat.Prime 783023 := by norm_num
theorem hc1783023 : (K28Cubic.c1 : ZMod 783023) ≠ 0 := by decide
theorem hpExp783023 : ¬ 783023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783043 : Nat.Prime 783043 := by norm_num
theorem hc1783043 : (K28Cubic.c1 : ZMod 783043) ≠ 0 := by decide
theorem hpExp783043 : ¬ 783043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783077 : Nat.Prime 783077 := by norm_num
theorem hc1783077 : (K28Cubic.c1 : ZMod 783077) ≠ 0 := by decide
theorem hpExp783077 : ¬ 783077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783089 : Nat.Prime 783089 := by norm_num
theorem hc1783089 : (K28Cubic.c1 : ZMod 783089) ≠ 0 := by decide
theorem hpExp783089 : ¬ 783089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783119 : Nat.Prime 783119 := by norm_num
theorem hc1783119 : (K28Cubic.c1 : ZMod 783119) ≠ 0 := by decide
theorem hpExp783119 : ¬ 783119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783131 : Nat.Prime 783131 := by norm_num
theorem hc1783131 : (K28Cubic.c1 : ZMod 783131) ≠ 0 := by decide
theorem hpExp783131 : ¬ 783131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783149 : Nat.Prime 783149 := by norm_num
theorem hc1783149 : (K28Cubic.c1 : ZMod 783149) ≠ 0 := by decide
theorem hpExp783149 : ¬ 783149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783151 : Nat.Prime 783151 := by norm_num
theorem hc1783151 : (K28Cubic.c1 : ZMod 783151) ≠ 0 := by decide
theorem hpExp783151 : ¬ 783151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783191 : Nat.Prime 783191 := by norm_num
theorem hc1783191 : (K28Cubic.c1 : ZMod 783191) ≠ 0 := by decide
theorem hpExp783191 : ¬ 783191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783193 : Nat.Prime 783193 := by norm_num
theorem hc1783193 : (K28Cubic.c1 : ZMod 783193) ≠ 0 := by decide
theorem hpExp783193 : ¬ 783193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783197 : Nat.Prime 783197 := by norm_num
theorem hc1783197 : (K28Cubic.c1 : ZMod 783197) ≠ 0 := by decide
theorem hpExp783197 : ¬ 783197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783247 : Nat.Prime 783247 := by norm_num
theorem hc1783247 : (K28Cubic.c1 : ZMod 783247) ≠ 0 := by decide
theorem hpExp783247 : ¬ 783247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783257 : Nat.Prime 783257 := by norm_num
theorem hc1783257 : (K28Cubic.c1 : ZMod 783257) ≠ 0 := by decide
theorem hpExp783257 : ¬ 783257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783259 : Nat.Prime 783259 := by norm_num
theorem hc1783259 : (K28Cubic.c1 : ZMod 783259) ≠ 0 := by decide
theorem hpExp783259 : ¬ 783259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783269 : Nat.Prime 783269 := by norm_num
theorem hc1783269 : (K28Cubic.c1 : ZMod 783269) ≠ 0 := by decide
theorem hpExp783269 : ¬ 783269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783323 : Nat.Prime 783323 := by norm_num
theorem hc1783323 : (K28Cubic.c1 : ZMod 783323) ≠ 0 := by decide
theorem hpExp783323 : ¬ 783323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783329 : Nat.Prime 783329 := by norm_num
theorem hc1783329 : (K28Cubic.c1 : ZMod 783329) ≠ 0 := by decide
theorem hpExp783329 : ¬ 783329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783359 : Nat.Prime 783359 := by norm_num
theorem hc1783359 : (K28Cubic.c1 : ZMod 783359) ≠ 0 := by decide
theorem hpExp783359 : ¬ 783359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783361 : Nat.Prime 783361 := by norm_num
theorem hc1783361 : (K28Cubic.c1 : ZMod 783361) ≠ 0 := by decide
theorem hpExp783361 : ¬ 783361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783373 : Nat.Prime 783373 := by norm_num
theorem hc1783373 : (K28Cubic.c1 : ZMod 783373) ≠ 0 := by decide
theorem hpExp783373 : ¬ 783373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783379 : Nat.Prime 783379 := by norm_num
theorem hc1783379 : (K28Cubic.c1 : ZMod 783379) ≠ 0 := by decide
theorem hpExp783379 : ¬ 783379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783407 : Nat.Prime 783407 := by norm_num
theorem hc1783407 : (K28Cubic.c1 : ZMod 783407) ≠ 0 := by decide
theorem hpExp783407 : ¬ 783407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783421 : Nat.Prime 783421 := by norm_num
theorem hc1783421 : (K28Cubic.c1 : ZMod 783421) ≠ 0 := by decide
theorem hpExp783421 : ¬ 783421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783473 : Nat.Prime 783473 := by norm_num
theorem hc1783473 : (K28Cubic.c1 : ZMod 783473) ≠ 0 := by decide
theorem hpExp783473 : ¬ 783473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783527 : Nat.Prime 783527 := by norm_num
theorem hc1783527 : (K28Cubic.c1 : ZMod 783527) ≠ 0 := by decide
theorem hpExp783527 : ¬ 783527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783529 : Nat.Prime 783529 := by norm_num
theorem hc1783529 : (K28Cubic.c1 : ZMod 783529) ≠ 0 := by decide
theorem hpExp783529 : ¬ 783529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783533 : Nat.Prime 783533 := by norm_num
theorem hc1783533 : (K28Cubic.c1 : ZMod 783533) ≠ 0 := by decide
theorem hpExp783533 : ¬ 783533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783553 : Nat.Prime 783553 := by norm_num
theorem hc1783553 : (K28Cubic.c1 : ZMod 783553) ≠ 0 := by decide
theorem hpExp783553 : ¬ 783553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783557 : Nat.Prime 783557 := by norm_num
theorem hc1783557 : (K28Cubic.c1 : ZMod 783557) ≠ 0 := by decide
theorem hpExp783557 : ¬ 783557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783641 : Nat.Prime 783641 := by norm_num
theorem hc1783641 : (K28Cubic.c1 : ZMod 783641) ≠ 0 := by decide
theorem hpExp783641 : ¬ 783641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783661 : Nat.Prime 783661 := by norm_num
theorem hc1783661 : (K28Cubic.c1 : ZMod 783661) ≠ 0 := by decide
theorem hpExp783661 : ¬ 783661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783677 : Nat.Prime 783677 := by norm_num
theorem hc1783677 : (K28Cubic.c1 : ZMod 783677) ≠ 0 := by decide
theorem hpExp783677 : ¬ 783677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783689 : Nat.Prime 783689 := by norm_num
theorem hc1783689 : (K28Cubic.c1 : ZMod 783689) ≠ 0 := by decide
theorem hpExp783689 : ¬ 783689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783691 : Nat.Prime 783691 := by norm_num
theorem hc1783691 : (K28Cubic.c1 : ZMod 783691) ≠ 0 := by decide
theorem hpExp783691 : ¬ 783691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783703 : Nat.Prime 783703 := by norm_num
theorem hc1783703 : (K28Cubic.c1 : ZMod 783703) ≠ 0 := by decide
theorem hpExp783703 : ¬ 783703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783733 : Nat.Prime 783733 := by norm_num
theorem hc1783733 : (K28Cubic.c1 : ZMod 783733) ≠ 0 := by decide
theorem hpExp783733 : ¬ 783733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783737 : Nat.Prime 783737 := by norm_num
theorem hc1783737 : (K28Cubic.c1 : ZMod 783737) ≠ 0 := by decide
theorem hpExp783737 : ¬ 783737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783743 : Nat.Prime 783743 := by norm_num
theorem hc1783743 : (K28Cubic.c1 : ZMod 783743) ≠ 0 := by decide
theorem hpExp783743 : ¬ 783743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783749 : Nat.Prime 783749 := by norm_num
theorem hc1783749 : (K28Cubic.c1 : ZMod 783749) ≠ 0 := by decide
theorem hpExp783749 : ¬ 783749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783781 : Nat.Prime 783781 := by norm_num
theorem hc1783781 : (K28Cubic.c1 : ZMod 783781) ≠ 0 := by decide
theorem hpExp783781 : ¬ 783781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783787 : Nat.Prime 783787 := by norm_num
theorem hc1783787 : (K28Cubic.c1 : ZMod 783787) ≠ 0 := by decide
theorem hpExp783787 : ¬ 783787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783791 : Nat.Prime 783791 := by norm_num
theorem hc1783791 : (K28Cubic.c1 : ZMod 783791) ≠ 0 := by decide
theorem hpExp783791 : ¬ 783791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783793 : Nat.Prime 783793 := by norm_num
theorem hc1783793 : (K28Cubic.c1 : ZMod 783793) ≠ 0 := by decide
theorem hpExp783793 : ¬ 783793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783799 : Nat.Prime 783799 := by norm_num
theorem hc1783799 : (K28Cubic.c1 : ZMod 783799) ≠ 0 := by decide
theorem hpExp783799 : ¬ 783799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783803 : Nat.Prime 783803 := by norm_num
theorem hc1783803 : (K28Cubic.c1 : ZMod 783803) ≠ 0 := by decide
theorem hpExp783803 : ¬ 783803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783829 : Nat.Prime 783829 := by norm_num
theorem hc1783829 : (K28Cubic.c1 : ZMod 783829) ≠ 0 := by decide
theorem hpExp783829 : ¬ 783829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783869 : Nat.Prime 783869 := by norm_num
theorem hc1783869 : (K28Cubic.c1 : ZMod 783869) ≠ 0 := by decide
theorem hpExp783869 : ¬ 783869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783931 : Nat.Prime 783931 := by norm_num
theorem hc1783931 : (K28Cubic.c1 : ZMod 783931) ≠ 0 := by decide
theorem hpExp783931 : ¬ 783931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp783953 : Nat.Prime 783953 := by norm_num
theorem hc1783953 : (K28Cubic.c1 : ZMod 783953) ≠ 0 := by decide
theorem hpExp783953 : ¬ 783953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 783953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784009 : Nat.Prime 784009 := by norm_num
theorem hc1784009 : (K28Cubic.c1 : ZMod 784009) ≠ 0 := by decide
theorem hpExp784009 : ¬ 784009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784061 : Nat.Prime 784061 := by norm_num
theorem hc1784061 : (K28Cubic.c1 : ZMod 784061) ≠ 0 := by decide
theorem hpExp784061 : ¬ 784061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784081 : Nat.Prime 784081 := by norm_num
theorem hc1784081 : (K28Cubic.c1 : ZMod 784081) ≠ 0 := by decide
theorem hpExp784081 : ¬ 784081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784097 : Nat.Prime 784097 := by norm_num
theorem hc1784097 : (K28Cubic.c1 : ZMod 784097) ≠ 0 := by decide
theorem hpExp784097 : ¬ 784097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784103 : Nat.Prime 784103 := by norm_num
theorem hc1784103 : (K28Cubic.c1 : ZMod 784103) ≠ 0 := by decide
theorem hpExp784103 : ¬ 784103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784117 : Nat.Prime 784117 := by norm_num
theorem hc1784117 : (K28Cubic.c1 : ZMod 784117) ≠ 0 := by decide
theorem hpExp784117 : ¬ 784117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784129 : Nat.Prime 784129 := by norm_num
theorem hc1784129 : (K28Cubic.c1 : ZMod 784129) ≠ 0 := by decide
theorem hpExp784129 : ¬ 784129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784171 : Nat.Prime 784171 := by norm_num
theorem hc1784171 : (K28Cubic.c1 : ZMod 784171) ≠ 0 := by decide
theorem hpExp784171 : ¬ 784171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784219 : Nat.Prime 784219 := by norm_num
theorem hc1784219 : (K28Cubic.c1 : ZMod 784219) ≠ 0 := by decide
theorem hpExp784219 : ¬ 784219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784243 : Nat.Prime 784243 := by norm_num
theorem hc1784243 : (K28Cubic.c1 : ZMod 784243) ≠ 0 := by decide
theorem hpExp784243 : ¬ 784243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784249 : Nat.Prime 784249 := by norm_num
theorem hc1784249 : (K28Cubic.c1 : ZMod 784249) ≠ 0 := by decide
theorem hpExp784249 : ¬ 784249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784283 : Nat.Prime 784283 := by norm_num
theorem hc1784283 : (K28Cubic.c1 : ZMod 784283) ≠ 0 := by decide
theorem hpExp784283 : ¬ 784283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784307 : Nat.Prime 784307 := by norm_num
theorem hc1784307 : (K28Cubic.c1 : ZMod 784307) ≠ 0 := by decide
theorem hpExp784307 : ¬ 784307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784309 : Nat.Prime 784309 := by norm_num
theorem hc1784309 : (K28Cubic.c1 : ZMod 784309) ≠ 0 := by decide
theorem hpExp784309 : ¬ 784309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784321 : Nat.Prime 784321 := by norm_num
theorem hc1784321 : (K28Cubic.c1 : ZMod 784321) ≠ 0 := by decide
theorem hpExp784321 : ¬ 784321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784351 : Nat.Prime 784351 := by norm_num
theorem hc1784351 : (K28Cubic.c1 : ZMod 784351) ≠ 0 := by decide
theorem hpExp784351 : ¬ 784351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784367 : Nat.Prime 784367 := by norm_num
theorem hc1784367 : (K28Cubic.c1 : ZMod 784367) ≠ 0 := by decide
theorem hpExp784367 : ¬ 784367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784373 : Nat.Prime 784373 := by norm_num
theorem hc1784373 : (K28Cubic.c1 : ZMod 784373) ≠ 0 := by decide
theorem hpExp784373 : ¬ 784373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784411 : Nat.Prime 784411 := by norm_num
theorem hc1784411 : (K28Cubic.c1 : ZMod 784411) ≠ 0 := by decide
theorem hpExp784411 : ¬ 784411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784447 : Nat.Prime 784447 := by norm_num
theorem hc1784447 : (K28Cubic.c1 : ZMod 784447) ≠ 0 := by decide
theorem hpExp784447 : ¬ 784447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784451 : Nat.Prime 784451 := by norm_num
theorem hc1784451 : (K28Cubic.c1 : ZMod 784451) ≠ 0 := by decide
theorem hpExp784451 : ¬ 784451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784457 : Nat.Prime 784457 := by norm_num
theorem hc1784457 : (K28Cubic.c1 : ZMod 784457) ≠ 0 := by decide
theorem hpExp784457 : ¬ 784457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784463 : Nat.Prime 784463 := by norm_num
theorem hc1784463 : (K28Cubic.c1 : ZMod 784463) ≠ 0 := by decide
theorem hpExp784463 : ¬ 784463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784471 : Nat.Prime 784471 := by norm_num
theorem hc1784471 : (K28Cubic.c1 : ZMod 784471) ≠ 0 := by decide
theorem hpExp784471 : ¬ 784471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784501 : Nat.Prime 784501 := by norm_num
theorem hc1784501 : (K28Cubic.c1 : ZMod 784501) ≠ 0 := by decide
theorem hpExp784501 : ¬ 784501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784513 : Nat.Prime 784513 := by norm_num
theorem hc1784513 : (K28Cubic.c1 : ZMod 784513) ≠ 0 := by decide
theorem hpExp784513 : ¬ 784513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784541 : Nat.Prime 784541 := by norm_num
theorem hc1784541 : (K28Cubic.c1 : ZMod 784541) ≠ 0 := by decide
theorem hpExp784541 : ¬ 784541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784543 : Nat.Prime 784543 := by norm_num
theorem hc1784543 : (K28Cubic.c1 : ZMod 784543) ≠ 0 := by decide
theorem hpExp784543 : ¬ 784543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784547 : Nat.Prime 784547 := by norm_num
theorem hc1784547 : (K28Cubic.c1 : ZMod 784547) ≠ 0 := by decide
theorem hpExp784547 : ¬ 784547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784573 : Nat.Prime 784573 := by norm_num
theorem hc1784573 : (K28Cubic.c1 : ZMod 784573) ≠ 0 := by decide
theorem hpExp784573 : ¬ 784573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784577 : Nat.Prime 784577 := by norm_num
theorem hc1784577 : (K28Cubic.c1 : ZMod 784577) ≠ 0 := by decide
theorem hpExp784577 : ¬ 784577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784627 : Nat.Prime 784627 := by norm_num
theorem hc1784627 : (K28Cubic.c1 : ZMod 784627) ≠ 0 := by decide
theorem hpExp784627 : ¬ 784627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784649 : Nat.Prime 784649 := by norm_num
theorem hc1784649 : (K28Cubic.c1 : ZMod 784649) ≠ 0 := by decide
theorem hpExp784649 : ¬ 784649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784661 : Nat.Prime 784661 := by norm_num
theorem hc1784661 : (K28Cubic.c1 : ZMod 784661) ≠ 0 := by decide
theorem hpExp784661 : ¬ 784661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784723 : Nat.Prime 784723 := by norm_num
theorem hc1784723 : (K28Cubic.c1 : ZMod 784723) ≠ 0 := by decide
theorem hpExp784723 : ¬ 784723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784753 : Nat.Prime 784753 := by norm_num
theorem hc1784753 : (K28Cubic.c1 : ZMod 784753) ≠ 0 := by decide
theorem hpExp784753 : ¬ 784753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784799 : Nat.Prime 784799 := by norm_num
theorem hc1784799 : (K28Cubic.c1 : ZMod 784799) ≠ 0 := by decide
theorem hpExp784799 : ¬ 784799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784831 : Nat.Prime 784831 := by norm_num
theorem hc1784831 : (K28Cubic.c1 : ZMod 784831) ≠ 0 := by decide
theorem hpExp784831 : ¬ 784831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784837 : Nat.Prime 784837 := by norm_num
theorem hc1784837 : (K28Cubic.c1 : ZMod 784837) ≠ 0 := by decide
theorem hpExp784837 : ¬ 784837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784841 : Nat.Prime 784841 := by norm_num
theorem hc1784841 : (K28Cubic.c1 : ZMod 784841) ≠ 0 := by decide
theorem hpExp784841 : ¬ 784841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784867 : Nat.Prime 784867 := by norm_num
theorem hc1784867 : (K28Cubic.c1 : ZMod 784867) ≠ 0 := by decide
theorem hpExp784867 : ¬ 784867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784897 : Nat.Prime 784897 := by norm_num
theorem hc1784897 : (K28Cubic.c1 : ZMod 784897) ≠ 0 := by decide
theorem hpExp784897 : ¬ 784897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784957 : Nat.Prime 784957 := by norm_num
theorem hc1784957 : (K28Cubic.c1 : ZMod 784957) ≠ 0 := by decide
theorem hpExp784957 : ¬ 784957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp784981 : Nat.Prime 784981 := by norm_num
theorem hc1784981 : (K28Cubic.c1 : ZMod 784981) ≠ 0 := by decide
theorem hpExp784981 : ¬ 784981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 784981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785003 : Nat.Prime 785003 := by norm_num
theorem hc1785003 : (K28Cubic.c1 : ZMod 785003) ≠ 0 := by decide
theorem hpExp785003 : ¬ 785003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785033 : Nat.Prime 785033 := by norm_num
theorem hc1785033 : (K28Cubic.c1 : ZMod 785033) ≠ 0 := by decide
theorem hpExp785033 : ¬ 785033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785093 : Nat.Prime 785093 := by norm_num
theorem hc1785093 : (K28Cubic.c1 : ZMod 785093) ≠ 0 := by decide
theorem hpExp785093 : ¬ 785093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785101 : Nat.Prime 785101 := by norm_num
theorem hc1785101 : (K28Cubic.c1 : ZMod 785101) ≠ 0 := by decide
theorem hpExp785101 : ¬ 785101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785107 : Nat.Prime 785107 := by norm_num
theorem hc1785107 : (K28Cubic.c1 : ZMod 785107) ≠ 0 := by decide
theorem hpExp785107 : ¬ 785107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785119 : Nat.Prime 785119 := by norm_num
theorem hc1785119 : (K28Cubic.c1 : ZMod 785119) ≠ 0 := by decide
theorem hpExp785119 : ¬ 785119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785123 : Nat.Prime 785123 := by norm_num
theorem hc1785123 : (K28Cubic.c1 : ZMod 785123) ≠ 0 := by decide
theorem hpExp785123 : ¬ 785123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785129 : Nat.Prime 785129 := by norm_num
theorem hc1785129 : (K28Cubic.c1 : ZMod 785129) ≠ 0 := by decide
theorem hpExp785129 : ¬ 785129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785143 : Nat.Prime 785143 := by norm_num
theorem hc1785143 : (K28Cubic.c1 : ZMod 785143) ≠ 0 := by decide
theorem hpExp785143 : ¬ 785143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785153 : Nat.Prime 785153 := by norm_num
theorem hc1785153 : (K28Cubic.c1 : ZMod 785153) ≠ 0 := by decide
theorem hpExp785153 : ¬ 785153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785159 : Nat.Prime 785159 := by norm_num
theorem hc1785159 : (K28Cubic.c1 : ZMod 785159) ≠ 0 := by decide
theorem hpExp785159 : ¬ 785159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785167 : Nat.Prime 785167 := by norm_num
theorem hc1785167 : (K28Cubic.c1 : ZMod 785167) ≠ 0 := by decide
theorem hpExp785167 : ¬ 785167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785203 : Nat.Prime 785203 := by norm_num
theorem hc1785203 : (K28Cubic.c1 : ZMod 785203) ≠ 0 := by decide
theorem hpExp785203 : ¬ 785203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785207 : Nat.Prime 785207 := by norm_num
theorem hc1785207 : (K28Cubic.c1 : ZMod 785207) ≠ 0 := by decide
theorem hpExp785207 : ¬ 785207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785219 : Nat.Prime 785219 := by norm_num
theorem hc1785219 : (K28Cubic.c1 : ZMod 785219) ≠ 0 := by decide
theorem hpExp785219 : ¬ 785219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785221 : Nat.Prime 785221 := by norm_num
theorem hc1785221 : (K28Cubic.c1 : ZMod 785221) ≠ 0 := by decide
theorem hpExp785221 : ¬ 785221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785287 : Nat.Prime 785287 := by norm_num
theorem hc1785287 : (K28Cubic.c1 : ZMod 785287) ≠ 0 := by decide
theorem hpExp785287 : ¬ 785287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785293 : Nat.Prime 785293 := by norm_num
theorem hc1785293 : (K28Cubic.c1 : ZMod 785293) ≠ 0 := by decide
theorem hpExp785293 : ¬ 785293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785321 : Nat.Prime 785321 := by norm_num
theorem hc1785321 : (K28Cubic.c1 : ZMod 785321) ≠ 0 := by decide
theorem hpExp785321 : ¬ 785321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785333 : Nat.Prime 785333 := by norm_num
theorem hc1785333 : (K28Cubic.c1 : ZMod 785333) ≠ 0 := by decide
theorem hpExp785333 : ¬ 785333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785341 : Nat.Prime 785341 := by norm_num
theorem hc1785341 : (K28Cubic.c1 : ZMod 785341) ≠ 0 := by decide
theorem hpExp785341 : ¬ 785341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785347 : Nat.Prime 785347 := by norm_num
theorem hc1785347 : (K28Cubic.c1 : ZMod 785347) ≠ 0 := by decide
theorem hpExp785347 : ¬ 785347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785353 : Nat.Prime 785353 := by norm_num
theorem hc1785353 : (K28Cubic.c1 : ZMod 785353) ≠ 0 := by decide
theorem hpExp785353 : ¬ 785353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785357 : Nat.Prime 785357 := by norm_num
theorem hc1785357 : (K28Cubic.c1 : ZMod 785357) ≠ 0 := by decide
theorem hpExp785357 : ¬ 785357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785363 : Nat.Prime 785363 := by norm_num
theorem hc1785363 : (K28Cubic.c1 : ZMod 785363) ≠ 0 := by decide
theorem hpExp785363 : ¬ 785363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785377 : Nat.Prime 785377 := by norm_num
theorem hc1785377 : (K28Cubic.c1 : ZMod 785377) ≠ 0 := by decide
theorem hpExp785377 : ¬ 785377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785431 : Nat.Prime 785431 := by norm_num
theorem hc1785431 : (K28Cubic.c1 : ZMod 785431) ≠ 0 := by decide
theorem hpExp785431 : ¬ 785431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785459 : Nat.Prime 785459 := by norm_num
theorem hc1785459 : (K28Cubic.c1 : ZMod 785459) ≠ 0 := by decide
theorem hpExp785459 : ¬ 785459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785461 : Nat.Prime 785461 := by norm_num
theorem hc1785461 : (K28Cubic.c1 : ZMod 785461) ≠ 0 := by decide
theorem hpExp785461 : ¬ 785461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785483 : Nat.Prime 785483 := by norm_num
theorem hc1785483 : (K28Cubic.c1 : ZMod 785483) ≠ 0 := by decide
theorem hpExp785483 : ¬ 785483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785503 : Nat.Prime 785503 := by norm_num
theorem hc1785503 : (K28Cubic.c1 : ZMod 785503) ≠ 0 := by decide
theorem hpExp785503 : ¬ 785503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785527 : Nat.Prime 785527 := by norm_num
theorem hc1785527 : (K28Cubic.c1 : ZMod 785527) ≠ 0 := by decide
theorem hpExp785527 : ¬ 785527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785537 : Nat.Prime 785537 := by norm_num
theorem hc1785537 : (K28Cubic.c1 : ZMod 785537) ≠ 0 := by decide
theorem hpExp785537 : ¬ 785537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785549 : Nat.Prime 785549 := by norm_num
theorem hc1785549 : (K28Cubic.c1 : ZMod 785549) ≠ 0 := by decide
theorem hpExp785549 : ¬ 785549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785573 : Nat.Prime 785573 := by norm_num
theorem hc1785573 : (K28Cubic.c1 : ZMod 785573) ≠ 0 := by decide
theorem hpExp785573 : ¬ 785573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785591 : Nat.Prime 785591 := by norm_num
theorem hc1785591 : (K28Cubic.c1 : ZMod 785591) ≠ 0 := by decide
theorem hpExp785591 : ¬ 785591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785623 : Nat.Prime 785623 := by norm_num
theorem hc1785623 : (K28Cubic.c1 : ZMod 785623) ≠ 0 := by decide
theorem hpExp785623 : ¬ 785623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785651 : Nat.Prime 785651 := by norm_num
theorem hc1785651 : (K28Cubic.c1 : ZMod 785651) ≠ 0 := by decide
theorem hpExp785651 : ¬ 785651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785671 : Nat.Prime 785671 := by norm_num
theorem hc1785671 : (K28Cubic.c1 : ZMod 785671) ≠ 0 := by decide
theorem hpExp785671 : ¬ 785671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785717 : Nat.Prime 785717 := by norm_num
theorem hc1785717 : (K28Cubic.c1 : ZMod 785717) ≠ 0 := by decide
theorem hpExp785717 : ¬ 785717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785731 : Nat.Prime 785731 := by norm_num
theorem hc1785731 : (K28Cubic.c1 : ZMod 785731) ≠ 0 := by decide
theorem hpExp785731 : ¬ 785731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785737 : Nat.Prime 785737 := by norm_num
theorem hc1785737 : (K28Cubic.c1 : ZMod 785737) ≠ 0 := by decide
theorem hpExp785737 : ¬ 785737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785773 : Nat.Prime 785773 := by norm_num
theorem hc1785773 : (K28Cubic.c1 : ZMod 785773) ≠ 0 := by decide
theorem hpExp785773 : ¬ 785773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785777 : Nat.Prime 785777 := by norm_num
theorem hc1785777 : (K28Cubic.c1 : ZMod 785777) ≠ 0 := by decide
theorem hpExp785777 : ¬ 785777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785779 : Nat.Prime 785779 := by norm_num
theorem hc1785779 : (K28Cubic.c1 : ZMod 785779) ≠ 0 := by decide
theorem hpExp785779 : ¬ 785779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785801 : Nat.Prime 785801 := by norm_num
theorem hc1785801 : (K28Cubic.c1 : ZMod 785801) ≠ 0 := by decide
theorem hpExp785801 : ¬ 785801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785803 : Nat.Prime 785803 := by norm_num
theorem hc1785803 : (K28Cubic.c1 : ZMod 785803) ≠ 0 := by decide
theorem hpExp785803 : ¬ 785803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785839 : Nat.Prime 785839 := by norm_num
theorem hc1785839 : (K28Cubic.c1 : ZMod 785839) ≠ 0 := by decide
theorem hpExp785839 : ¬ 785839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785857 : Nat.Prime 785857 := by norm_num
theorem hc1785857 : (K28Cubic.c1 : ZMod 785857) ≠ 0 := by decide
theorem hpExp785857 : ¬ 785857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785861 : Nat.Prime 785861 := by norm_num
theorem hc1785861 : (K28Cubic.c1 : ZMod 785861) ≠ 0 := by decide
theorem hpExp785861 : ¬ 785861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785879 : Nat.Prime 785879 := by norm_num
theorem hc1785879 : (K28Cubic.c1 : ZMod 785879) ≠ 0 := by decide
theorem hpExp785879 : ¬ 785879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785921 : Nat.Prime 785921 := by norm_num
theorem hc1785921 : (K28Cubic.c1 : ZMod 785921) ≠ 0 := by decide
theorem hpExp785921 : ¬ 785921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785947 : Nat.Prime 785947 := by norm_num
theorem hc1785947 : (K28Cubic.c1 : ZMod 785947) ≠ 0 := by decide
theorem hpExp785947 : ¬ 785947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp785963 : Nat.Prime 785963 := by norm_num
theorem hc1785963 : (K28Cubic.c1 : ZMod 785963) ≠ 0 := by decide
theorem hpExp785963 : ¬ 785963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 785963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786001 : Nat.Prime 786001 := by norm_num
theorem hc1786001 : (K28Cubic.c1 : ZMod 786001) ≠ 0 := by decide
theorem hpExp786001 : ¬ 786001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786017 : Nat.Prime 786017 := by norm_num
theorem hc1786017 : (K28Cubic.c1 : ZMod 786017) ≠ 0 := by decide
theorem hpExp786017 : ¬ 786017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block62464

/-- Raw-root certificates 62464 through 62719; original columns are stored explicitly. -/
def cert62464 : Fin 256 → RootCert := ![
  { original := ⟨62481, by norm_num⟩, p := 782921, hp := Block62464.hp782921, r := 108971, t := 735540, hrt := by decide, hc1 := Block62464.hc1782921, hpExp := Block62464.hpExp782921, ht := by decide },
  { original := ⟨62482, by norm_num⟩, p := 782963, hp := Block62464.hp782963, r := 207128, t := 454566, hrt := by decide, hc1 := Block62464.hc1782963, hpExp := Block62464.hpExp782963, ht := by decide },
  { original := ⟨62483, by norm_num⟩, p := 782981, hp := Block62464.hp782981, r := 673167, t := 338955, hrt := by decide, hc1 := Block62464.hc1782981, hpExp := Block62464.hpExp782981, ht := by decide },
  { original := ⟨62484, by norm_num⟩, p := 782983, hp := Block62464.hp782983, r := 82919, t := 610064, hrt := by decide, hc1 := Block62464.hc1782983, hpExp := Block62464.hpExp782983, ht := by decide },
  { original := ⟨62485, by norm_num⟩, p := 783011, hp := Block62464.hp783011, r := 544323, t := 718127, hrt := by decide, hc1 := Block62464.hc1783011, hpExp := Block62464.hpExp783011, ht := by decide },
  { original := ⟨62486, by norm_num⟩, p := 783023, hp := Block62464.hp783023, r := 509929, t := 296734, hrt := by decide, hc1 := Block62464.hc1783023, hpExp := Block62464.hpExp783023, ht := by decide },
  { original := ⟨62487, by norm_num⟩, p := 783043, hp := Block62464.hp783043, r := 555987, t := 218578, hrt := by decide, hc1 := Block62464.hc1783043, hpExp := Block62464.hpExp783043, ht := by decide },
  { original := ⟨62488, by norm_num⟩, p := 783077, hp := Block62464.hp783077, r := 301993, t := 57483, hrt := by decide, hc1 := Block62464.hc1783077, hpExp := Block62464.hpExp783077, ht := by decide },
  { original := ⟨62489, by norm_num⟩, p := 783089, hp := Block62464.hp783089, r := 547832, t := 459787, hrt := by decide, hc1 := Block62464.hc1783089, hpExp := Block62464.hpExp783089, ht := by decide },
  { original := ⟨62490, by norm_num⟩, p := 783119, hp := Block62464.hp783119, r := 148601, t := 90358, hrt := by decide, hc1 := Block62464.hc1783119, hpExp := Block62464.hpExp783119, ht := by decide },
  { original := ⟨62491, by norm_num⟩, p := 783131, hp := Block62464.hp783131, r := 91820, t := 73653, hrt := by decide, hc1 := Block62464.hc1783131, hpExp := Block62464.hpExp783131, ht := by decide },
  { original := ⟨62492, by norm_num⟩, p := 783131, hp := Block62464.hp783131, r := 730329, t := 139499, hrt := by decide, hc1 := Block62464.hc1783131, hpExp := Block62464.hpExp783131, ht := by decide },
  { original := ⟨62493, by norm_num⟩, p := 783131, hp := Block62464.hp783131, r := 775079, t := 569979, hrt := by decide, hc1 := Block62464.hc1783131, hpExp := Block62464.hpExp783131, ht := by decide },
  { original := ⟨62494, by norm_num⟩, p := 783149, hp := Block62464.hp783149, r := 53499, t := 493071, hrt := by decide, hc1 := Block62464.hc1783149, hpExp := Block62464.hpExp783149, ht := by decide },
  { original := ⟨62495, by norm_num⟩, p := 783151, hp := Block62464.hp783151, r := 353843, t := 642241, hrt := by decide, hc1 := Block62464.hc1783151, hpExp := Block62464.hpExp783151, ht := by decide },
  { original := ⟨62496, by norm_num⟩, p := 783191, hp := Block62464.hp783191, r := 536505, t := 352044, hrt := by decide, hc1 := Block62464.hc1783191, hpExp := Block62464.hpExp783191, ht := by decide },
  { original := ⟨62497, by norm_num⟩, p := 783193, hp := Block62464.hp783193, r := 95552, t := 51974, hrt := by decide, hc1 := Block62464.hc1783193, hpExp := Block62464.hpExp783193, ht := by decide },
  { original := ⟨62498, by norm_num⟩, p := 783193, hp := Block62464.hp783193, r := 251172, t := 163834, hrt := by decide, hc1 := Block62464.hc1783193, hpExp := Block62464.hpExp783193, ht := by decide },
  { original := ⟨62499, by norm_num⟩, p := 783193, hp := Block62464.hp783193, r := 638395, t := 567385, hrt := by decide, hc1 := Block62464.hc1783193, hpExp := Block62464.hpExp783193, ht := by decide },
  { original := ⟨62500, by norm_num⟩, p := 783197, hp := Block62464.hp783197, r := 184074, t := 77035, hrt := by decide, hc1 := Block62464.hc1783197, hpExp := Block62464.hpExp783197, ht := by decide },
  { original := ⟨62501, by norm_num⟩, p := 783247, hp := Block62464.hp783247, r := 682839, t := 439987, hrt := by decide, hc1 := Block62464.hc1783247, hpExp := Block62464.hpExp783247, ht := by decide },
  { original := ⟨62502, by norm_num⟩, p := 783257, hp := Block62464.hp783257, r := 116248, t := 421504, hrt := by decide, hc1 := Block62464.hc1783257, hpExp := Block62464.hpExp783257, ht := by decide },
  { original := ⟨62503, by norm_num⟩, p := 783257, hp := Block62464.hp783257, r := 181481, t := 587259, hrt := by decide, hc1 := Block62464.hc1783257, hpExp := Block62464.hpExp783257, ht := by decide },
  { original := ⟨62504, by norm_num⟩, p := 783257, hp := Block62464.hp783257, r := 526739, t := 557751, hrt := by decide, hc1 := Block62464.hc1783257, hpExp := Block62464.hpExp783257, ht := by decide },
  { original := ⟨62505, by norm_num⟩, p := 783259, hp := Block62464.hp783259, r := 3510, t := 476949, hrt := by decide, hc1 := Block62464.hc1783259, hpExp := Block62464.hpExp783259, ht := by decide },
  { original := ⟨62506, by norm_num⟩, p := 783269, hp := Block62464.hp783269, r := 251388, t := 462082, hrt := by decide, hc1 := Block62464.hc1783269, hpExp := Block62464.hpExp783269, ht := by decide },
  { original := ⟨62507, by norm_num⟩, p := 783269, hp := Block62464.hp783269, r := 596771, t := 771013, hrt := by decide, hc1 := Block62464.hc1783269, hpExp := Block62464.hpExp783269, ht := by decide },
  { original := ⟨62508, by norm_num⟩, p := 783269, hp := Block62464.hp783269, r := 719004, t := 333443, hrt := by decide, hc1 := Block62464.hc1783269, hpExp := Block62464.hpExp783269, ht := by decide },
  { original := ⟨62509, by norm_num⟩, p := 783323, hp := Block62464.hp783323, r := 585943, t := 143794, hrt := by decide, hc1 := Block62464.hc1783323, hpExp := Block62464.hpExp783323, ht := by decide },
  { original := ⟨62510, by norm_num⟩, p := 783329, hp := Block62464.hp783329, r := 270920, t := 525698, hrt := by decide, hc1 := Block62464.hc1783329, hpExp := Block62464.hpExp783329, ht := by decide },
  { original := ⟨62511, by norm_num⟩, p := 783359, hp := Block62464.hp783359, r := 35914, t := 597662, hrt := by decide, hc1 := Block62464.hc1783359, hpExp := Block62464.hpExp783359, ht := by decide },
  { original := ⟨62512, by norm_num⟩, p := 783361, hp := Block62464.hp783361, r := 755441, t := 293910, hrt := by decide, hc1 := Block62464.hc1783361, hpExp := Block62464.hpExp783361, ht := by decide },
  { original := ⟨62513, by norm_num⟩, p := 783373, hp := Block62464.hp783373, r := 451346, t := 639367, hrt := by decide, hc1 := Block62464.hc1783373, hpExp := Block62464.hpExp783373, ht := by decide },
  { original := ⟨62514, by norm_num⟩, p := 783373, hp := Block62464.hp783373, r := 462822, t := 349406, hrt := by decide, hc1 := Block62464.hc1783373, hpExp := Block62464.hpExp783373, ht := by decide },
  { original := ⟨62515, by norm_num⟩, p := 783373, hp := Block62464.hp783373, r := 484345, t := 577973, hrt := by decide, hc1 := Block62464.hc1783373, hpExp := Block62464.hpExp783373, ht := by decide },
  { original := ⟨62516, by norm_num⟩, p := 783379, hp := Block62464.hp783379, r := 364250, t := 180229, hrt := by decide, hc1 := Block62464.hc1783379, hpExp := Block62464.hpExp783379, ht := by decide },
  { original := ⟨62517, by norm_num⟩, p := 783379, hp := Block62464.hp783379, r := 488121, t := 95354, hrt := by decide, hc1 := Block62464.hc1783379, hpExp := Block62464.hpExp783379, ht := by decide },
  { original := ⟨62518, by norm_num⟩, p := 783379, hp := Block62464.hp783379, r := 657405, t := 507796, hrt := by decide, hc1 := Block62464.hc1783379, hpExp := Block62464.hpExp783379, ht := by decide },
  { original := ⟨62519, by norm_num⟩, p := 783407, hp := Block62464.hp783407, r := 236152, t := 769935, hrt := by decide, hc1 := Block62464.hc1783407, hpExp := Block62464.hpExp783407, ht := by decide },
  { original := ⟨62520, by norm_num⟩, p := 783421, hp := Block62464.hp783421, r := 630784, t := 434768, hrt := by decide, hc1 := Block62464.hc1783421, hpExp := Block62464.hpExp783421, ht := by decide },
  { original := ⟨62521, by norm_num⟩, p := 783473, hp := Block62464.hp783473, r := 417877, t := 379956, hrt := by decide, hc1 := Block62464.hc1783473, hpExp := Block62464.hpExp783473, ht := by decide },
  { original := ⟨62522, by norm_num⟩, p := 783527, hp := Block62464.hp783527, r := 190278, t := 404250, hrt := by decide, hc1 := Block62464.hc1783527, hpExp := Block62464.hpExp783527, ht := by decide },
  { original := ⟨62523, by norm_num⟩, p := 783529, hp := Block62464.hp783529, r := 668581, t := 307754, hrt := by decide, hc1 := Block62464.hc1783529, hpExp := Block62464.hpExp783529, ht := by decide },
  { original := ⟨62524, by norm_num⟩, p := 783533, hp := Block62464.hp783533, r := 709109, t := 353699, hrt := by decide, hc1 := Block62464.hc1783533, hpExp := Block62464.hpExp783533, ht := by decide },
  { original := ⟨62525, by norm_num⟩, p := 783553, hp := Block62464.hp783553, r := 388330, t := 634443, hrt := by decide, hc1 := Block62464.hc1783553, hpExp := Block62464.hpExp783553, ht := by decide },
  { original := ⟨62526, by norm_num⟩, p := 783557, hp := Block62464.hp783557, r := 339792, t := 392827, hrt := by decide, hc1 := Block62464.hc1783557, hpExp := Block62464.hpExp783557, ht := by decide },
  { original := ⟨62527, by norm_num⟩, p := 783641, hp := Block62464.hp783641, r := 47870, t := 676101, hrt := by decide, hc1 := Block62464.hc1783641, hpExp := Block62464.hpExp783641, ht := by decide },
  { original := ⟨62528, by norm_num⟩, p := 783661, hp := Block62464.hp783661, r := 425490, t := 711770, hrt := by decide, hc1 := Block62464.hc1783661, hpExp := Block62464.hpExp783661, ht := by decide },
  { original := ⟨62529, by norm_num⟩, p := 783677, hp := Block62464.hp783677, r := 776407, t := 385324, hrt := by decide, hc1 := Block62464.hc1783677, hpExp := Block62464.hpExp783677, ht := by decide },
  { original := ⟨62530, by norm_num⟩, p := 783689, hp := Block62464.hp783689, r := 551964, t := 100830, hrt := by decide, hc1 := Block62464.hc1783689, hpExp := Block62464.hpExp783689, ht := by decide },
  { original := ⟨62531, by norm_num⟩, p := 783691, hp := Block62464.hp783691, r := 402110, t := 350852, hrt := by decide, hc1 := Block62464.hc1783691, hpExp := Block62464.hpExp783691, ht := by decide },
  { original := ⟨62532, by norm_num⟩, p := 783703, hp := Block62464.hp783703, r := 148, t := 128487, hrt := by decide, hc1 := Block62464.hc1783703, hpExp := Block62464.hpExp783703, ht := by decide },
  { original := ⟨62533, by norm_num⟩, p := 783733, hp := Block62464.hp783733, r := 361869, t := 571858, hrt := by decide, hc1 := Block62464.hc1783733, hpExp := Block62464.hpExp783733, ht := by decide },
  { original := ⟨62534, by norm_num⟩, p := 783737, hp := Block62464.hp783737, r := 230371, t := 630865, hrt := by decide, hc1 := Block62464.hc1783737, hpExp := Block62464.hpExp783737, ht := by decide },
  { original := ⟨62535, by norm_num⟩, p := 783737, hp := Block62464.hp783737, r := 415458, t := 62177, hrt := by decide, hc1 := Block62464.hc1783737, hpExp := Block62464.hpExp783737, ht := by decide },
  { original := ⟨62536, by norm_num⟩, p := 783737, hp := Block62464.hp783737, r := 634081, t := 90695, hrt := by decide, hc1 := Block62464.hc1783737, hpExp := Block62464.hpExp783737, ht := by decide },
  { original := ⟨62537, by norm_num⟩, p := 783743, hp := Block62464.hp783743, r := 453545, t := 148218, hrt := by decide, hc1 := Block62464.hc1783743, hpExp := Block62464.hpExp783743, ht := by decide },
  { original := ⟨62538, by norm_num⟩, p := 783743, hp := Block62464.hp783743, r := 502790, t := 589207, hrt := by decide, hc1 := Block62464.hc1783743, hpExp := Block62464.hpExp783743, ht := by decide },
  { original := ⟨62539, by norm_num⟩, p := 783743, hp := Block62464.hp783743, r := 507794, t := 46318, hrt := by decide, hc1 := Block62464.hc1783743, hpExp := Block62464.hpExp783743, ht := by decide },
  { original := ⟨62540, by norm_num⟩, p := 783749, hp := Block62464.hp783749, r := 165529, t := 39383, hrt := by decide, hc1 := Block62464.hc1783749, hpExp := Block62464.hpExp783749, ht := by decide },
  { original := ⟨62541, by norm_num⟩, p := 783781, hp := Block62464.hp783781, r := 463650, t := 207455, hrt := by decide, hc1 := Block62464.hc1783781, hpExp := Block62464.hpExp783781, ht := by decide },
  { original := ⟨62542, by norm_num⟩, p := 783787, hp := Block62464.hp783787, r := 1731, t := 309672, hrt := by decide, hc1 := Block62464.hc1783787, hpExp := Block62464.hpExp783787, ht := by decide },
  { original := ⟨62543, by norm_num⟩, p := 783787, hp := Block62464.hp783787, r := 510962, t := 304399, hrt := by decide, hc1 := Block62464.hc1783787, hpExp := Block62464.hpExp783787, ht := by decide },
  { original := ⟨62544, by norm_num⟩, p := 783787, hp := Block62464.hp783787, r := 620709, t := 169716, hrt := by decide, hc1 := Block62464.hc1783787, hpExp := Block62464.hpExp783787, ht := by decide },
  { original := ⟨62545, by norm_num⟩, p := 783791, hp := Block62464.hp783791, r := 783089, t := 511647, hrt := by decide, hc1 := Block62464.hc1783791, hpExp := Block62464.hpExp783791, ht := by decide },
  { original := ⟨62546, by norm_num⟩, p := 783793, hp := Block62464.hp783793, r := 596277, t := 777708, hrt := by decide, hc1 := Block62464.hc1783793, hpExp := Block62464.hpExp783793, ht := by decide },
  { original := ⟨62547, by norm_num⟩, p := 783799, hp := Block62464.hp783799, r := 22179, t := 684733, hrt := by decide, hc1 := Block62464.hc1783799, hpExp := Block62464.hpExp783799, ht := by decide },
  { original := ⟨62548, by norm_num⟩, p := 783799, hp := Block62464.hp783799, r := 280295, t := 587489, hrt := by decide, hc1 := Block62464.hc1783799, hpExp := Block62464.hpExp783799, ht := by decide },
  { original := ⟨62549, by norm_num⟩, p := 783799, hp := Block62464.hp783799, r := 435895, t := 295376, hrt := by decide, hc1 := Block62464.hc1783799, hpExp := Block62464.hpExp783799, ht := by decide },
  { original := ⟨62550, by norm_num⟩, p := 783803, hp := Block62464.hp783803, r := 252498, t := 506366, hrt := by decide, hc1 := Block62464.hc1783803, hpExp := Block62464.hpExp783803, ht := by decide },
  { original := ⟨62551, by norm_num⟩, p := 783829, hp := Block62464.hp783829, r := 677842, t := 31001, hrt := by decide, hc1 := Block62464.hc1783829, hpExp := Block62464.hpExp783829, ht := by decide },
  { original := ⟨62552, by norm_num⟩, p := 783869, hp := Block62464.hp783869, r := 650301, t := 285617, hrt := by decide, hc1 := Block62464.hc1783869, hpExp := Block62464.hpExp783869, ht := by decide },
  { original := ⟨62553, by norm_num⟩, p := 783931, hp := Block62464.hp783931, r := 694839, t := 436450, hrt := by decide, hc1 := Block62464.hc1783931, hpExp := Block62464.hpExp783931, ht := by decide },
  { original := ⟨62554, by norm_num⟩, p := 783953, hp := Block62464.hp783953, r := 121867, t := 266038, hrt := by decide, hc1 := Block62464.hc1783953, hpExp := Block62464.hpExp783953, ht := by decide },
  { original := ⟨62555, by norm_num⟩, p := 784009, hp := Block62464.hp784009, r := 504643, t := 630237, hrt := by decide, hc1 := Block62464.hc1784009, hpExp := Block62464.hpExp784009, ht := by decide },
  { original := ⟨62556, by norm_num⟩, p := 784009, hp := Block62464.hp784009, r := 623298, t := 731553, hrt := by decide, hc1 := Block62464.hc1784009, hpExp := Block62464.hpExp784009, ht := by decide },
  { original := ⟨62557, by norm_num⟩, p := 784009, hp := Block62464.hp784009, r := 701998, t := 206228, hrt := by decide, hc1 := Block62464.hc1784009, hpExp := Block62464.hpExp784009, ht := by decide },
  { original := ⟨62558, by norm_num⟩, p := 784061, hp := Block62464.hp784061, r := 27426, t := 537247, hrt := by decide, hc1 := Block62464.hc1784061, hpExp := Block62464.hpExp784061, ht := by decide },
  { original := ⟨62559, by norm_num⟩, p := 784061, hp := Block62464.hp784061, r := 244903, t := 136364, hrt := by decide, hc1 := Block62464.hc1784061, hpExp := Block62464.hpExp784061, ht := by decide },
  { original := ⟨62560, by norm_num⟩, p := 784061, hp := Block62464.hp784061, r := 327922, t := 110450, hrt := by decide, hc1 := Block62464.hc1784061, hpExp := Block62464.hpExp784061, ht := by decide },
  { original := ⟨62561, by norm_num⟩, p := 784081, hp := Block62464.hp784081, r := 556131, t := 574148, hrt := by decide, hc1 := Block62464.hc1784081, hpExp := Block62464.hpExp784081, ht := by decide },
  { original := ⟨62562, by norm_num⟩, p := 784097, hp := Block62464.hp784097, r := 734645, t := 343202, hrt := by decide, hc1 := Block62464.hc1784097, hpExp := Block62464.hpExp784097, ht := by decide },
  { original := ⟨62563, by norm_num⟩, p := 784103, hp := Block62464.hp784103, r := 766880, t := 575645, hrt := by decide, hc1 := Block62464.hc1784103, hpExp := Block62464.hpExp784103, ht := by decide },
  { original := ⟨62564, by norm_num⟩, p := 784117, hp := Block62464.hp784117, r := 620009, t := 419311, hrt := by decide, hc1 := Block62464.hc1784117, hpExp := Block62464.hpExp784117, ht := by decide },
  { original := ⟨62565, by norm_num⟩, p := 784129, hp := Block62464.hp784129, r := 24169, t := 726725, hrt := by decide, hc1 := Block62464.hc1784129, hpExp := Block62464.hpExp784129, ht := by decide },
  { original := ⟨62566, by norm_num⟩, p := 784129, hp := Block62464.hp784129, r := 226694, t := 396330, hrt := by decide, hc1 := Block62464.hc1784129, hpExp := Block62464.hpExp784129, ht := by decide },
  { original := ⟨62567, by norm_num⟩, p := 784129, hp := Block62464.hp784129, r := 515305, t := 445203, hrt := by decide, hc1 := Block62464.hc1784129, hpExp := Block62464.hpExp784129, ht := by decide },
  { original := ⟨62568, by norm_num⟩, p := 784171, hp := Block62464.hp784171, r := 660688, t := 248175, hrt := by decide, hc1 := Block62464.hc1784171, hpExp := Block62464.hpExp784171, ht := by decide },
  { original := ⟨62569, by norm_num⟩, p := 784219, hp := Block62464.hp784219, r := 318071, t := 68075, hrt := by decide, hc1 := Block62464.hc1784219, hpExp := Block62464.hpExp784219, ht := by decide },
  { original := ⟨62570, by norm_num⟩, p := 784243, hp := Block62464.hp784243, r := 97199, t := 610688, hrt := by decide, hc1 := Block62464.hc1784243, hpExp := Block62464.hpExp784243, ht := by decide },
  { original := ⟨62571, by norm_num⟩, p := 784249, hp := Block62464.hp784249, r := 218011, t := 547926, hrt := by decide, hc1 := Block62464.hc1784249, hpExp := Block62464.hpExp784249, ht := by decide },
  { original := ⟨62572, by norm_num⟩, p := 784249, hp := Block62464.hp784249, r := 739419, t := 441875, hrt := by decide, hc1 := Block62464.hc1784249, hpExp := Block62464.hpExp784249, ht := by decide },
  { original := ⟨62573, by norm_num⟩, p := 784249, hp := Block62464.hp784249, r := 765456, t := 578697, hrt := by decide, hc1 := Block62464.hc1784249, hpExp := Block62464.hpExp784249, ht := by decide },
  { original := ⟨62574, by norm_num⟩, p := 784283, hp := Block62464.hp784283, r := 97246, t := 689843, hrt := by decide, hc1 := Block62464.hc1784283, hpExp := Block62464.hpExp784283, ht := by decide },
  { original := ⟨62575, by norm_num⟩, p := 784283, hp := Block62464.hp784283, r := 257290, t := 228181, hrt := by decide, hc1 := Block62464.hc1784283, hpExp := Block62464.hpExp784283, ht := by decide },
  { original := ⟨62576, by norm_num⟩, p := 784283, hp := Block62464.hp784283, r := 441771, t := 650542, hrt := by decide, hc1 := Block62464.hc1784283, hpExp := Block62464.hpExp784283, ht := by decide },
  { original := ⟨62577, by norm_num⟩, p := 784307, hp := Block62464.hp784307, r := 738475, t := 565514, hrt := by decide, hc1 := Block62464.hc1784307, hpExp := Block62464.hpExp784307, ht := by decide },
  { original := ⟨62578, by norm_num⟩, p := 784309, hp := Block62464.hp784309, r := 726068, t := 528567, hrt := by decide, hc1 := Block62464.hc1784309, hpExp := Block62464.hpExp784309, ht := by decide },
  { original := ⟨62579, by norm_num⟩, p := 784321, hp := Block62464.hp784321, r := 124350, t := 507627, hrt := by decide, hc1 := Block62464.hc1784321, hpExp := Block62464.hpExp784321, ht := by decide },
  { original := ⟨62580, by norm_num⟩, p := 784321, hp := Block62464.hp784321, r := 533478, t := 250057, hrt := by decide, hc1 := Block62464.hc1784321, hpExp := Block62464.hpExp784321, ht := by decide },
  { original := ⟨62581, by norm_num⟩, p := 784321, hp := Block62464.hp784321, r := 723227, t := 26637, hrt := by decide, hc1 := Block62464.hc1784321, hpExp := Block62464.hpExp784321, ht := by decide },
  { original := ⟨62582, by norm_num⟩, p := 784351, hp := Block62464.hp784351, r := 324656, t := 614894, hrt := by decide, hc1 := Block62464.hc1784351, hpExp := Block62464.hpExp784351, ht := by decide },
  { original := ⟨62583, by norm_num⟩, p := 784351, hp := Block62464.hp784351, r := 497898, t := 173369, hrt := by decide, hc1 := Block62464.hc1784351, hpExp := Block62464.hpExp784351, ht := by decide },
  { original := ⟨62584, by norm_num⟩, p := 784351, hp := Block62464.hp784351, r := 576248, t := 780439, hrt := by decide, hc1 := Block62464.hc1784351, hpExp := Block62464.hpExp784351, ht := by decide },
  { original := ⟨62585, by norm_num⟩, p := 784367, hp := Block62464.hp784367, r := 14713, t := 8936, hrt := by decide, hc1 := Block62464.hc1784367, hpExp := Block62464.hpExp784367, ht := by decide },
  { original := ⟨62586, by norm_num⟩, p := 784373, hp := Block62464.hp784373, r := 287081, t := 334148, hrt := by decide, hc1 := Block62464.hc1784373, hpExp := Block62464.hpExp784373, ht := by decide },
  { original := ⟨62587, by norm_num⟩, p := 784411, hp := Block62464.hp784411, r := 9959, t := 248005, hrt := by decide, hc1 := Block62464.hc1784411, hpExp := Block62464.hpExp784411, ht := by decide },
  { original := ⟨62588, by norm_num⟩, p := 784411, hp := Block62464.hp784411, r := 243904, t := 486084, hrt := by decide, hc1 := Block62464.hc1784411, hpExp := Block62464.hpExp784411, ht := by decide },
  { original := ⟨62589, by norm_num⟩, p := 784411, hp := Block62464.hp784411, r := 245835, t := 50322, hrt := by decide, hc1 := Block62464.hc1784411, hpExp := Block62464.hpExp784411, ht := by decide },
  { original := ⟨62590, by norm_num⟩, p := 784447, hp := Block62464.hp784447, r := 254471, t := 477831, hrt := by decide, hc1 := Block62464.hc1784447, hpExp := Block62464.hpExp784447, ht := by decide },
  { original := ⟨62591, by norm_num⟩, p := 784447, hp := Block62464.hp784447, r := 775718, t := 383554, hrt := by decide, hc1 := Block62464.hc1784447, hpExp := Block62464.hpExp784447, ht := by decide },
  { original := ⟨62592, by norm_num⟩, p := 784447, hp := Block62464.hp784447, r := 778941, t := 707509, hrt := by decide, hc1 := Block62464.hc1784447, hpExp := Block62464.hpExp784447, ht := by decide },
  { original := ⟨62593, by norm_num⟩, p := 784451, hp := Block62464.hp784451, r := 290714, t := 314924, hrt := by decide, hc1 := Block62464.hc1784451, hpExp := Block62464.hpExp784451, ht := by decide },
  { original := ⟨62594, by norm_num⟩, p := 784457, hp := Block62464.hp784457, r := 105864, t := 587832, hrt := by decide, hc1 := Block62464.hc1784457, hpExp := Block62464.hpExp784457, ht := by decide },
  { original := ⟨62595, by norm_num⟩, p := 784457, hp := Block62464.hp784457, r := 315188, t := 350814, hrt := by decide, hc1 := Block62464.hc1784457, hpExp := Block62464.hpExp784457, ht := by decide },
  { original := ⟨62596, by norm_num⟩, p := 784457, hp := Block62464.hp784457, r := 754797, t := 630268, hrt := by decide, hc1 := Block62464.hc1784457, hpExp := Block62464.hpExp784457, ht := by decide },
  { original := ⟨62597, by norm_num⟩, p := 784463, hp := Block62464.hp784463, r := 153353, t := 778760, hrt := by decide, hc1 := Block62464.hc1784463, hpExp := Block62464.hpExp784463, ht := by decide },
  { original := ⟨62598, by norm_num⟩, p := 784471, hp := Block62464.hp784471, r := 211486, t := 558383, hrt := by decide, hc1 := Block62464.hc1784471, hpExp := Block62464.hpExp784471, ht := by decide },
  { original := ⟨62599, by norm_num⟩, p := 784471, hp := Block62464.hp784471, r := 591887, t := 307403, hrt := by decide, hc1 := Block62464.hc1784471, hpExp := Block62464.hpExp784471, ht := by decide },
  { original := ⟨62600, by norm_num⟩, p := 784471, hp := Block62464.hp784471, r := 606505, t := 703156, hrt := by decide, hc1 := Block62464.hc1784471, hpExp := Block62464.hpExp784471, ht := by decide },
  { original := ⟨62601, by norm_num⟩, p := 784501, hp := Block62464.hp784501, r := 354184, t := 265386, hrt := by decide, hc1 := Block62464.hc1784501, hpExp := Block62464.hpExp784501, ht := by decide },
  { original := ⟨62602, by norm_num⟩, p := 784513, hp := Block62464.hp784513, r := 49774, t := 534658, hrt := by decide, hc1 := Block62464.hc1784513, hpExp := Block62464.hpExp784513, ht := by decide },
  { original := ⟨62603, by norm_num⟩, p := 784513, hp := Block62464.hp784513, r := 509817, t := 406447, hrt := by decide, hc1 := Block62464.hc1784513, hpExp := Block62464.hpExp784513, ht := by decide },
  { original := ⟨62604, by norm_num⟩, p := 784513, hp := Block62464.hp784513, r := 759875, t := 627921, hrt := by decide, hc1 := Block62464.hc1784513, hpExp := Block62464.hpExp784513, ht := by decide },
  { original := ⟨62605, by norm_num⟩, p := 784541, hp := Block62464.hp784541, r := 171200, t := 271669, hrt := by decide, hc1 := Block62464.hc1784541, hpExp := Block62464.hpExp784541, ht := by decide },
  { original := ⟨62606, by norm_num⟩, p := 784543, hp := Block62464.hp784543, r := 2822, t := 692201, hrt := by decide, hc1 := Block62464.hc1784543, hpExp := Block62464.hpExp784543, ht := by decide },
  { original := ⟨62607, by norm_num⟩, p := 784543, hp := Block62464.hp784543, r := 416087, t := 529033, hrt := by decide, hc1 := Block62464.hc1784543, hpExp := Block62464.hpExp784543, ht := by decide },
  { original := ⟨62608, by norm_num⟩, p := 784543, hp := Block62464.hp784543, r := 436530, t := 347852, hrt := by decide, hc1 := Block62464.hc1784543, hpExp := Block62464.hpExp784543, ht := by decide },
  { original := ⟨62609, by norm_num⟩, p := 784547, hp := Block62464.hp784547, r := 570233, t := 730529, hrt := by decide, hc1 := Block62464.hc1784547, hpExp := Block62464.hpExp784547, ht := by decide },
  { original := ⟨62610, by norm_num⟩, p := 784573, hp := Block62464.hp784573, r := 115998, t := 463734, hrt := by decide, hc1 := Block62464.hc1784573, hpExp := Block62464.hpExp784573, ht := by decide },
  { original := ⟨62611, by norm_num⟩, p := 784577, hp := Block62464.hp784577, r := 186945, t := 64832, hrt := by decide, hc1 := Block62464.hc1784577, hpExp := Block62464.hpExp784577, ht := by decide },
  { original := ⟨62612, by norm_num⟩, p := 784627, hp := Block62464.hp784627, r := 424183, t := 400801, hrt := by decide, hc1 := Block62464.hc1784627, hpExp := Block62464.hpExp784627, ht := by decide },
  { original := ⟨62613, by norm_num⟩, p := 784627, hp := Block62464.hp784627, r := 575005, t := 179211, hrt := by decide, hc1 := Block62464.hc1784627, hpExp := Block62464.hpExp784627, ht := by decide },
  { original := ⟨62614, by norm_num⟩, p := 784627, hp := Block62464.hp784627, r := 682297, t := 204615, hrt := by decide, hc1 := Block62464.hc1784627, hpExp := Block62464.hpExp784627, ht := by decide },
  { original := ⟨62615, by norm_num⟩, p := 784649, hp := Block62464.hp784649, r := 583394, t := 303653, hrt := by decide, hc1 := Block62464.hc1784649, hpExp := Block62464.hpExp784649, ht := by decide },
  { original := ⟨62616, by norm_num⟩, p := 784661, hp := Block62464.hp784661, r := 532434, t := 371827, hrt := by decide, hc1 := Block62464.hc1784661, hpExp := Block62464.hpExp784661, ht := by decide },
  { original := ⟨62617, by norm_num⟩, p := 784661, hp := Block62464.hp784661, r := 721589, t := 374495, hrt := by decide, hc1 := Block62464.hc1784661, hpExp := Block62464.hpExp784661, ht := by decide },
  { original := ⟨62618, by norm_num⟩, p := 784661, hp := Block62464.hp784661, r := 724017, t := 38339, hrt := by decide, hc1 := Block62464.hc1784661, hpExp := Block62464.hpExp784661, ht := by decide },
  { original := ⟨62619, by norm_num⟩, p := 784723, hp := Block62464.hp784723, r := 72796, t := 318905, hrt := by decide, hc1 := Block62464.hc1784723, hpExp := Block62464.hpExp784723, ht := by decide },
  { original := ⟨62620, by norm_num⟩, p := 784753, hp := Block62464.hp784753, r := 3109, t := 287232, hrt := by decide, hc1 := Block62464.hc1784753, hpExp := Block62464.hpExp784753, ht := by decide },
  { original := ⟨62621, by norm_num⟩, p := 784753, hp := Block62464.hp784753, r := 367395, t := 188594, hrt := by decide, hc1 := Block62464.hc1784753, hpExp := Block62464.hpExp784753, ht := by decide },
  { original := ⟨62622, by norm_num⟩, p := 784753, hp := Block62464.hp784753, r := 477034, t := 308927, hrt := by decide, hc1 := Block62464.hc1784753, hpExp := Block62464.hpExp784753, ht := by decide },
  { original := ⟨62623, by norm_num⟩, p := 784799, hp := Block62464.hp784799, r := 397337, t := 266292, hrt := by decide, hc1 := Block62464.hc1784799, hpExp := Block62464.hpExp784799, ht := by decide },
  { original := ⟨62624, by norm_num⟩, p := 784831, hp := Block62464.hp784831, r := 375960, t := 508065, hrt := by decide, hc1 := Block62464.hc1784831, hpExp := Block62464.hpExp784831, ht := by decide },
  { original := ⟨62625, by norm_num⟩, p := 784831, hp := Block62464.hp784831, r := 387651, t := 264280, hrt := by decide, hc1 := Block62464.hc1784831, hpExp := Block62464.hpExp784831, ht := by decide },
  { original := ⟨62626, by norm_num⟩, p := 784831, hp := Block62464.hp784831, r := 734800, t := 12486, hrt := by decide, hc1 := Block62464.hc1784831, hpExp := Block62464.hpExp784831, ht := by decide },
  { original := ⟨62627, by norm_num⟩, p := 784837, hp := Block62464.hp784837, r := 636111, t := 498051, hrt := by decide, hc1 := Block62464.hc1784837, hpExp := Block62464.hpExp784837, ht := by decide },
  { original := ⟨62628, by norm_num⟩, p := 784841, hp := Block62464.hp784841, r := 254125, t := 281504, hrt := by decide, hc1 := Block62464.hc1784841, hpExp := Block62464.hpExp784841, ht := by decide },
  { original := ⟨62629, by norm_num⟩, p := 784841, hp := Block62464.hp784841, r := 546013, t := 282490, hrt := by decide, hc1 := Block62464.hc1784841, hpExp := Block62464.hpExp784841, ht := by decide },
  { original := ⟨62630, by norm_num⟩, p := 784841, hp := Block62464.hp784841, r := 632398, t := 220847, hrt := by decide, hc1 := Block62464.hc1784841, hpExp := Block62464.hpExp784841, ht := by decide },
  { original := ⟨62631, by norm_num⟩, p := 784867, hp := Block62464.hp784867, r := 352101, t := 466627, hrt := by decide, hc1 := Block62464.hc1784867, hpExp := Block62464.hpExp784867, ht := by decide },
  { original := ⟨62632, by norm_num⟩, p := 784897, hp := Block62464.hp784897, r := 340898, t := 705525, hrt := by decide, hc1 := Block62464.hc1784897, hpExp := Block62464.hpExp784897, ht := by decide },
  { original := ⟨62633, by norm_num⟩, p := 784897, hp := Block62464.hp784897, r := 499242, t := 689736, hrt := by decide, hc1 := Block62464.hc1784897, hpExp := Block62464.hpExp784897, ht := by decide },
  { original := ⟨62634, by norm_num⟩, p := 784897, hp := Block62464.hp784897, r := 570246, t := 174533, hrt := by decide, hc1 := Block62464.hc1784897, hpExp := Block62464.hpExp784897, ht := by decide },
  { original := ⟨62635, by norm_num⟩, p := 784957, hp := Block62464.hp784957, r := 167214, t := 311706, hrt := by decide, hc1 := Block62464.hc1784957, hpExp := Block62464.hpExp784957, ht := by decide },
  { original := ⟨62636, by norm_num⟩, p := 784981, hp := Block62464.hp784981, r := 312894, t := 632245, hrt := by decide, hc1 := Block62464.hc1784981, hpExp := Block62464.hpExp784981, ht := by decide },
  { original := ⟨62637, by norm_num⟩, p := 785003, hp := Block62464.hp785003, r := 55504, t := 150340, hrt := by decide, hc1 := Block62464.hc1785003, hpExp := Block62464.hpExp785003, ht := by decide },
  { original := ⟨62638, by norm_num⟩, p := 785033, hp := Block62464.hp785033, r := 103977, t := 676199, hrt := by decide, hc1 := Block62464.hc1785033, hpExp := Block62464.hpExp785033, ht := by decide },
  { original := ⟨62639, by norm_num⟩, p := 785033, hp := Block62464.hp785033, r := 293340, t := 626642, hrt := by decide, hc1 := Block62464.hc1785033, hpExp := Block62464.hpExp785033, ht := by decide },
  { original := ⟨62640, by norm_num⟩, p := 785033, hp := Block62464.hp785033, r := 450029, t := 267225, hrt := by decide, hc1 := Block62464.hc1785033, hpExp := Block62464.hpExp785033, ht := by decide },
  { original := ⟨62641, by norm_num⟩, p := 785093, hp := Block62464.hp785093, r := 90143, t := 574513, hrt := by decide, hc1 := Block62464.hc1785093, hpExp := Block62464.hpExp785093, ht := by decide },
  { original := ⟨62642, by norm_num⟩, p := 785101, hp := Block62464.hp785101, r := 13172, t := 214251, hrt := by decide, hc1 := Block62464.hc1785101, hpExp := Block62464.hpExp785101, ht := by decide },
  { original := ⟨62643, by norm_num⟩, p := 785107, hp := Block62464.hp785107, r := 310038, t := 576171, hrt := by decide, hc1 := Block62464.hc1785107, hpExp := Block62464.hpExp785107, ht := by decide },
  { original := ⟨62644, by norm_num⟩, p := 785119, hp := Block62464.hp785119, r := 29792, t := 533553, hrt := by decide, hc1 := Block62464.hc1785119, hpExp := Block62464.hpExp785119, ht := by decide },
  { original := ⟨62645, by norm_num⟩, p := 785119, hp := Block62464.hp785119, r := 537418, t := 316632, hrt := by decide, hc1 := Block62464.hc1785119, hpExp := Block62464.hpExp785119, ht := by decide },
  { original := ⟨62646, by norm_num⟩, p := 785119, hp := Block62464.hp785119, r := 623557, t := 720053, hrt := by decide, hc1 := Block62464.hc1785119, hpExp := Block62464.hpExp785119, ht := by decide },
  { original := ⟨62647, by norm_num⟩, p := 785123, hp := Block62464.hp785123, r := 417405, t := 646855, hrt := by decide, hc1 := Block62464.hc1785123, hpExp := Block62464.hpExp785123, ht := by decide },
  { original := ⟨62648, by norm_num⟩, p := 785123, hp := Block62464.hp785123, r := 608028, t := 379193, hrt := by decide, hc1 := Block62464.hc1785123, hpExp := Block62464.hpExp785123, ht := by decide },
  { original := ⟨62649, by norm_num⟩, p := 785123, hp := Block62464.hp785123, r := 648439, t := 544198, hrt := by decide, hc1 := Block62464.hc1785123, hpExp := Block62464.hpExp785123, ht := by decide },
  { original := ⟨62650, by norm_num⟩, p := 785129, hp := Block62464.hp785129, r := 514196, t := 627308, hrt := by decide, hc1 := Block62464.hc1785129, hpExp := Block62464.hpExp785129, ht := by decide },
  { original := ⟨62651, by norm_num⟩, p := 785143, hp := Block62464.hp785143, r := 520824, t := 266950, hrt := by decide, hc1 := Block62464.hc1785143, hpExp := Block62464.hpExp785143, ht := by decide },
  { original := ⟨62652, by norm_num⟩, p := 785153, hp := Block62464.hp785153, r := 264165, t := 161045, hrt := by decide, hc1 := Block62464.hc1785153, hpExp := Block62464.hpExp785153, ht := by decide },
  { original := ⟨62653, by norm_num⟩, p := 785159, hp := Block62464.hp785159, r := 612455, t := 104319, hrt := by decide, hc1 := Block62464.hc1785159, hpExp := Block62464.hpExp785159, ht := by decide },
  { original := ⟨62654, by norm_num⟩, p := 785167, hp := Block62464.hp785167, r := 555649, t := 615133, hrt := by decide, hc1 := Block62464.hc1785167, hpExp := Block62464.hpExp785167, ht := by decide },
  { original := ⟨62655, by norm_num⟩, p := 785203, hp := Block62464.hp785203, r := 410678, t := 334405, hrt := by decide, hc1 := Block62464.hc1785203, hpExp := Block62464.hpExp785203, ht := by decide },
  { original := ⟨62656, by norm_num⟩, p := 785207, hp := Block62464.hp785207, r := 156434, t := 762641, hrt := by decide, hc1 := Block62464.hc1785207, hpExp := Block62464.hpExp785207, ht := by decide },
  { original := ⟨62657, by norm_num⟩, p := 785207, hp := Block62464.hp785207, r := 700036, t := 189423, hrt := by decide, hc1 := Block62464.hc1785207, hpExp := Block62464.hpExp785207, ht := by decide },
  { original := ⟨62658, by norm_num⟩, p := 785207, hp := Block62464.hp785207, r := 769919, t := 618350, hrt := by decide, hc1 := Block62464.hc1785207, hpExp := Block62464.hpExp785207, ht := by decide },
  { original := ⟨62659, by norm_num⟩, p := 785219, hp := Block62464.hp785219, r := 573052, t := 214972, hrt := by decide, hc1 := Block62464.hc1785219, hpExp := Block62464.hpExp785219, ht := by decide },
  { original := ⟨62660, by norm_num⟩, p := 785221, hp := Block62464.hp785221, r := 2601, t := 282722, hrt := by decide, hc1 := Block62464.hc1785221, hpExp := Block62464.hpExp785221, ht := by decide },
  { original := ⟨62661, by norm_num⟩, p := 785221, hp := Block62464.hp785221, r := 66120, t := 215271, hrt := by decide, hc1 := Block62464.hc1785221, hpExp := Block62464.hpExp785221, ht := by decide },
  { original := ⟨62662, by norm_num⟩, p := 785221, hp := Block62464.hp785221, r := 210533, t := 287228, hrt := by decide, hc1 := Block62464.hc1785221, hpExp := Block62464.hpExp785221, ht := by decide },
  { original := ⟨62663, by norm_num⟩, p := 785287, hp := Block62464.hp785287, r := 80169, t := 446421, hrt := by decide, hc1 := Block62464.hc1785287, hpExp := Block62464.hpExp785287, ht := by decide },
  { original := ⟨62664, by norm_num⟩, p := 785287, hp := Block62464.hp785287, r := 447293, t := 511960, hrt := by decide, hc1 := Block62464.hc1785287, hpExp := Block62464.hpExp785287, ht := by decide },
  { original := ⟨62665, by norm_num⟩, p := 785287, hp := Block62464.hp785287, r := 488981, t := 612193, hrt := by decide, hc1 := Block62464.hc1785287, hpExp := Block62464.hpExp785287, ht := by decide },
  { original := ⟨62666, by norm_num⟩, p := 785293, hp := Block62464.hp785293, r := 24634, t := 484195, hrt := by decide, hc1 := Block62464.hc1785293, hpExp := Block62464.hpExp785293, ht := by decide },
  { original := ⟨62667, by norm_num⟩, p := 785293, hp := Block62464.hp785293, r := 256267, t := 745065, hrt := by decide, hc1 := Block62464.hc1785293, hpExp := Block62464.hpExp785293, ht := by decide },
  { original := ⟨62668, by norm_num⟩, p := 785293, hp := Block62464.hp785293, r := 707059, t := 341326, hrt := by decide, hc1 := Block62464.hc1785293, hpExp := Block62464.hpExp785293, ht := by decide },
  { original := ⟨62669, by norm_num⟩, p := 785321, hp := Block62464.hp785321, r := 181444, t := 9060, hrt := by decide, hc1 := Block62464.hc1785321, hpExp := Block62464.hpExp785321, ht := by decide },
  { original := ⟨62670, by norm_num⟩, p := 785333, hp := Block62464.hp785333, r := 215955, t := 481212, hrt := by decide, hc1 := Block62464.hc1785333, hpExp := Block62464.hpExp785333, ht := by decide },
  { original := ⟨62671, by norm_num⟩, p := 785333, hp := Block62464.hp785333, r := 266896, t := 713408, hrt := by decide, hc1 := Block62464.hc1785333, hpExp := Block62464.hpExp785333, ht := by decide },
  { original := ⟨62672, by norm_num⟩, p := 785333, hp := Block62464.hp785333, r := 502929, t := 376046, hrt := by decide, hc1 := Block62464.hc1785333, hpExp := Block62464.hpExp785333, ht := by decide },
  { original := ⟨62673, by norm_num⟩, p := 785341, hp := Block62464.hp785341, r := 380996, t := 765615, hrt := by decide, hc1 := Block62464.hc1785341, hpExp := Block62464.hpExp785341, ht := by decide },
  { original := ⟨62674, by norm_num⟩, p := 785347, hp := Block62464.hp785347, r := 525397, t := 286908, hrt := by decide, hc1 := Block62464.hc1785347, hpExp := Block62464.hpExp785347, ht := by decide },
  { original := ⟨62675, by norm_num⟩, p := 785353, hp := Block62464.hp785353, r := 702258, t := 250720, hrt := by decide, hc1 := Block62464.hc1785353, hpExp := Block62464.hpExp785353, ht := by decide },
  { original := ⟨62676, by norm_num⟩, p := 785357, hp := Block62464.hp785357, r := 79648, t := 379815, hrt := by decide, hc1 := Block62464.hc1785357, hpExp := Block62464.hpExp785357, ht := by decide },
  { original := ⟨62677, by norm_num⟩, p := 785357, hp := Block62464.hp785357, r := 439920, t := 96862, hrt := by decide, hc1 := Block62464.hc1785357, hpExp := Block62464.hpExp785357, ht := by decide },
  { original := ⟨62678, by norm_num⟩, p := 785357, hp := Block62464.hp785357, r := 729219, t := 308680, hrt := by decide, hc1 := Block62464.hc1785357, hpExp := Block62464.hpExp785357, ht := by decide },
  { original := ⟨62679, by norm_num⟩, p := 785363, hp := Block62464.hp785363, r := 477793, t := 224399, hrt := by decide, hc1 := Block62464.hc1785363, hpExp := Block62464.hpExp785363, ht := by decide },
  { original := ⟨62680, by norm_num⟩, p := 785377, hp := Block62464.hp785377, r := 233898, t := 764108, hrt := by decide, hc1 := Block62464.hc1785377, hpExp := Block62464.hpExp785377, ht := by decide },
  { original := ⟨62681, by norm_num⟩, p := 785431, hp := Block62464.hp785431, r := 53160, t := 211291, hrt := by decide, hc1 := Block62464.hc1785431, hpExp := Block62464.hpExp785431, ht := by decide },
  { original := ⟨62682, by norm_num⟩, p := 785431, hp := Block62464.hp785431, r := 710029, t := 455302, hrt := by decide, hc1 := Block62464.hc1785431, hpExp := Block62464.hpExp785431, ht := by decide },
  { original := ⟨62683, by norm_num⟩, p := 785431, hp := Block62464.hp785431, r := 758735, t := 118838, hrt := by decide, hc1 := Block62464.hc1785431, hpExp := Block62464.hpExp785431, ht := by decide },
  { original := ⟨62684, by norm_num⟩, p := 785459, hp := Block62464.hp785459, r := 440516, t := 551423, hrt := by decide, hc1 := Block62464.hc1785459, hpExp := Block62464.hpExp785459, ht := by decide },
  { original := ⟨62685, by norm_num⟩, p := 785461, hp := Block62464.hp785461, r := 33328, t := 531475, hrt := by decide, hc1 := Block62464.hc1785461, hpExp := Block62464.hpExp785461, ht := by decide },
  { original := ⟨62686, by norm_num⟩, p := 785461, hp := Block62464.hp785461, r := 337458, t := 674805, hrt := by decide, hc1 := Block62464.hc1785461, hpExp := Block62464.hpExp785461, ht := by decide },
  { original := ⟨62687, by norm_num⟩, p := 785461, hp := Block62464.hp785461, r := 583213, t := 364642, hrt := by decide, hc1 := Block62464.hc1785461, hpExp := Block62464.hpExp785461, ht := by decide },
  { original := ⟨62688, by norm_num⟩, p := 785483, hp := Block62464.hp785483, r := 192945, t := 759741, hrt := by decide, hc1 := Block62464.hc1785483, hpExp := Block62464.hpExp785483, ht := by decide },
  { original := ⟨62689, by norm_num⟩, p := 785503, hp := Block62464.hp785503, r := 413650, t := 137091, hrt := by decide, hc1 := Block62464.hc1785503, hpExp := Block62464.hpExp785503, ht := by decide },
  { original := ⟨62690, by norm_num⟩, p := 785527, hp := Block62464.hp785527, r := 496641, t := 17089, hrt := by decide, hc1 := Block62464.hc1785527, hpExp := Block62464.hpExp785527, ht := by decide },
  { original := ⟨62691, by norm_num⟩, p := 785537, hp := Block62464.hp785537, r := 164985, t := 292893, hrt := by decide, hc1 := Block62464.hc1785537, hpExp := Block62464.hpExp785537, ht := by decide },
  { original := ⟨62692, by norm_num⟩, p := 785549, hp := Block62464.hp785549, r := 707236, t := 454636, hrt := by decide, hc1 := Block62464.hc1785549, hpExp := Block62464.hpExp785549, ht := by decide },
  { original := ⟨62693, by norm_num⟩, p := 785573, hp := Block62464.hp785573, r := 117968, t := 755159, hrt := by decide, hc1 := Block62464.hc1785573, hpExp := Block62464.hpExp785573, ht := by decide },
  { original := ⟨62694, by norm_num⟩, p := 785591, hp := Block62464.hp785591, r := 141786, t := 188915, hrt := by decide, hc1 := Block62464.hc1785591, hpExp := Block62464.hpExp785591, ht := by decide },
  { original := ⟨62695, by norm_num⟩, p := 785623, hp := Block62464.hp785623, r := 81080, t := 225361, hrt := by decide, hc1 := Block62464.hc1785623, hpExp := Block62464.hpExp785623, ht := by decide },
  { original := ⟨62696, by norm_num⟩, p := 785623, hp := Block62464.hp785623, r := 106349, t := 103841, hrt := by decide, hc1 := Block62464.hc1785623, hpExp := Block62464.hpExp785623, ht := by decide },
  { original := ⟨62697, by norm_num⟩, p := 785623, hp := Block62464.hp785623, r := 743016, t := 456421, hrt := by decide, hc1 := Block62464.hc1785623, hpExp := Block62464.hpExp785623, ht := by decide },
  { original := ⟨62698, by norm_num⟩, p := 785651, hp := Block62464.hp785651, r := 399869, t := 217514, hrt := by decide, hc1 := Block62464.hc1785651, hpExp := Block62464.hpExp785651, ht := by decide },
  { original := ⟨62699, by norm_num⟩, p := 785671, hp := Block62464.hp785671, r := 4901, t := 666464, hrt := by decide, hc1 := Block62464.hc1785671, hpExp := Block62464.hpExp785671, ht := by decide },
  { original := ⟨62700, by norm_num⟩, p := 785671, hp := Block62464.hp785671, r := 541053, t := 277976, hrt := by decide, hc1 := Block62464.hc1785671, hpExp := Block62464.hpExp785671, ht := by decide },
  { original := ⟨62701, by norm_num⟩, p := 785671, hp := Block62464.hp785671, r := 669289, t := 626902, hrt := by decide, hc1 := Block62464.hc1785671, hpExp := Block62464.hpExp785671, ht := by decide },
  { original := ⟨62702, by norm_num⟩, p := 785717, hp := Block62464.hp785717, r := 69995, t := 146060, hrt := by decide, hc1 := Block62464.hc1785717, hpExp := Block62464.hpExp785717, ht := by decide },
  { original := ⟨62703, by norm_num⟩, p := 785717, hp := Block62464.hp785717, r := 480130, t := 371152, hrt := by decide, hc1 := Block62464.hc1785717, hpExp := Block62464.hpExp785717, ht := by decide },
  { original := ⟨62704, by norm_num⟩, p := 785717, hp := Block62464.hp785717, r := 674477, t := 268505, hrt := by decide, hc1 := Block62464.hc1785717, hpExp := Block62464.hpExp785717, ht := by decide },
  { original := ⟨62705, by norm_num⟩, p := 785731, hp := Block62464.hp785731, r := 230473, t := 65905, hrt := by decide, hc1 := Block62464.hc1785731, hpExp := Block62464.hpExp785731, ht := by decide },
  { original := ⟨62706, by norm_num⟩, p := 785737, hp := Block62464.hp785737, r := 530371, t := 750907, hrt := by decide, hc1 := Block62464.hc1785737, hpExp := Block62464.hpExp785737, ht := by decide },
  { original := ⟨62707, by norm_num⟩, p := 785737, hp := Block62464.hp785737, r := 624502, t := 688518, hrt := by decide, hc1 := Block62464.hc1785737, hpExp := Block62464.hpExp785737, ht := by decide },
  { original := ⟨62708, by norm_num⟩, p := 785737, hp := Block62464.hp785737, r := 749597, t := 132049, hrt := by decide, hc1 := Block62464.hc1785737, hpExp := Block62464.hpExp785737, ht := by decide },
  { original := ⟨62709, by norm_num⟩, p := 785773, hp := Block62464.hp785773, r := 118032, t := 424263, hrt := by decide, hc1 := Block62464.hc1785773, hpExp := Block62464.hpExp785773, ht := by decide },
  { original := ⟨62710, by norm_num⟩, p := 785773, hp := Block62464.hp785773, r := 256302, t := 18659, hrt := by decide, hc1 := Block62464.hc1785773, hpExp := Block62464.hpExp785773, ht := by decide },
  { original := ⟨62711, by norm_num⟩, p := 785773, hp := Block62464.hp785773, r := 329084, t := 342851, hrt := by decide, hc1 := Block62464.hc1785773, hpExp := Block62464.hpExp785773, ht := by decide },
  { original := ⟨62712, by norm_num⟩, p := 785777, hp := Block62464.hp785777, r := 255237, t := 498, hrt := by decide, hc1 := Block62464.hc1785777, hpExp := Block62464.hpExp785777, ht := by decide },
  { original := ⟨62713, by norm_num⟩, p := 785777, hp := Block62464.hp785777, r := 291554, t := 176946, hrt := by decide, hc1 := Block62464.hc1785777, hpExp := Block62464.hpExp785777, ht := by decide },
  { original := ⟨62714, by norm_num⟩, p := 785777, hp := Block62464.hp785777, r := 314510, t := 608333, hrt := by decide, hc1 := Block62464.hc1785777, hpExp := Block62464.hpExp785777, ht := by decide },
  { original := ⟨62715, by norm_num⟩, p := 785779, hp := Block62464.hp785779, r := 449023, t := 712742, hrt := by decide, hc1 := Block62464.hc1785779, hpExp := Block62464.hpExp785779, ht := by decide },
  { original := ⟨62716, by norm_num⟩, p := 785779, hp := Block62464.hp785779, r := 518816, t := 626753, hrt := by decide, hc1 := Block62464.hc1785779, hpExp := Block62464.hpExp785779, ht := by decide },
  { original := ⟨62717, by norm_num⟩, p := 785779, hp := Block62464.hp785779, r := 768099, t := 232063, hrt := by decide, hc1 := Block62464.hc1785779, hpExp := Block62464.hpExp785779, ht := by decide },
  { original := ⟨62718, by norm_num⟩, p := 785801, hp := Block62464.hp785801, r := 71669, t := 158668, hrt := by decide, hc1 := Block62464.hc1785801, hpExp := Block62464.hpExp785801, ht := by decide },
  { original := ⟨62719, by norm_num⟩, p := 785803, hp := Block62464.hp785803, r := 31608, t := 214328, hrt := by decide, hc1 := Block62464.hc1785803, hpExp := Block62464.hpExp785803, ht := by decide },
  { original := ⟨62720, by norm_num⟩, p := 785803, hp := Block62464.hp785803, r := 81280, t := 366318, hrt := by decide, hc1 := Block62464.hc1785803, hpExp := Block62464.hpExp785803, ht := by decide },
  { original := ⟨62721, by norm_num⟩, p := 785803, hp := Block62464.hp785803, r := 189163, t := 205157, hrt := by decide, hc1 := Block62464.hc1785803, hpExp := Block62464.hpExp785803, ht := by decide },
  { original := ⟨62722, by norm_num⟩, p := 785839, hp := Block62464.hp785839, r := 139590, t := 50915, hrt := by decide, hc1 := Block62464.hc1785839, hpExp := Block62464.hpExp785839, ht := by decide },
  { original := ⟨62723, by norm_num⟩, p := 785857, hp := Block62464.hp785857, r := 405072, t := 753105, hrt := by decide, hc1 := Block62464.hc1785857, hpExp := Block62464.hpExp785857, ht := by decide },
  { original := ⟨62724, by norm_num⟩, p := 785857, hp := Block62464.hp785857, r := 466352, t := 323068, hrt := by decide, hc1 := Block62464.hc1785857, hpExp := Block62464.hpExp785857, ht := by decide },
  { original := ⟨62725, by norm_num⟩, p := 785857, hp := Block62464.hp785857, r := 697699, t := 495541, hrt := by decide, hc1 := Block62464.hc1785857, hpExp := Block62464.hpExp785857, ht := by decide },
  { original := ⟨62726, by norm_num⟩, p := 785861, hp := Block62464.hp785861, r := 301801, t := 256964, hrt := by decide, hc1 := Block62464.hc1785861, hpExp := Block62464.hpExp785861, ht := by decide },
  { original := ⟨62727, by norm_num⟩, p := 785879, hp := Block62464.hp785879, r := 664923, t := 243202, hrt := by decide, hc1 := Block62464.hc1785879, hpExp := Block62464.hpExp785879, ht := by decide },
  { original := ⟨62728, by norm_num⟩, p := 785921, hp := Block62464.hp785921, r := 264345, t := 783045, hrt := by decide, hc1 := Block62464.hc1785921, hpExp := Block62464.hpExp785921, ht := by decide },
  { original := ⟨62729, by norm_num⟩, p := 785921, hp := Block62464.hp785921, r := 451539, t := 744421, hrt := by decide, hc1 := Block62464.hc1785921, hpExp := Block62464.hpExp785921, ht := by decide },
  { original := ⟨62730, by norm_num⟩, p := 785921, hp := Block62464.hp785921, r := 780397, t := 44376, hrt := by decide, hc1 := Block62464.hc1785921, hpExp := Block62464.hpExp785921, ht := by decide },
  { original := ⟨62731, by norm_num⟩, p := 785947, hp := Block62464.hp785947, r := 696626, t := 429807, hrt := by decide, hc1 := Block62464.hc1785947, hpExp := Block62464.hpExp785947, ht := by decide },
  { original := ⟨62732, by norm_num⟩, p := 785947, hp := Block62464.hp785947, r := 712047, t := 417329, hrt := by decide, hc1 := Block62464.hc1785947, hpExp := Block62464.hpExp785947, ht := by decide },
  { original := ⟨62733, by norm_num⟩, p := 785947, hp := Block62464.hp785947, r := 742971, t := 724758, hrt := by decide, hc1 := Block62464.hc1785947, hpExp := Block62464.hpExp785947, ht := by decide },
  { original := ⟨62734, by norm_num⟩, p := 785963, hp := Block62464.hp785963, r := 262271, t := 601227, hrt := by decide, hc1 := Block62464.hc1785963, hpExp := Block62464.hpExp785963, ht := by decide },
  { original := ⟨62735, by norm_num⟩, p := 786001, hp := Block62464.hp786001, r := 27887, t := 176138, hrt := by decide, hc1 := Block62464.hc1786001, hpExp := Block62464.hpExp786001, ht := by decide },
  { original := ⟨62736, by norm_num⟩, p := 786017, hp := Block62464.hp786017, r := 16896, t := 322459, hrt := by decide, hc1 := Block62464.hc1786017, hpExp := Block62464.hpExp786017, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime62464 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert62464 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert62464_original : CertSeq 62464 cert62464 := by intro i; fin_cases i <;> rfl

theorem cert62464_rawRoot (i : Fin 256) : rawEval (cert62464 i).p (cert62464 i).r = 0 := by
  exact cert_rawRoot (cert62464 i)

@[simp] theorem prime62464_absNorm (i : Fin 256) :
    (prime62464 i).asIdeal.absNorm = (cert62464 i).p := by
  simp [prime62464]

@[simp] theorem prime62464_inertiaDeg (i : Fin 256) :
    (prime62464 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime62464]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert62464_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert62464_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62464_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62464_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
