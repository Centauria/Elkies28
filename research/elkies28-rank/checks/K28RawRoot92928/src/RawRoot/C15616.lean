import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block15616
theorem hp170371 : Nat.Prime 170371 := by norm_num
theorem hc1170371 : (K28Cubic.c1 : ZMod 170371) ≠ 0 := by decide
theorem hpExp170371 : ¬ 170371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170389 : Nat.Prime 170389 := by norm_num
theorem hc1170389 : (K28Cubic.c1 : ZMod 170389) ≠ 0 := by decide
theorem hpExp170389 : ¬ 170389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170413 : Nat.Prime 170413 := by norm_num
theorem hc1170413 : (K28Cubic.c1 : ZMod 170413) ≠ 0 := by decide
theorem hpExp170413 : ¬ 170413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170441 : Nat.Prime 170441 := by norm_num
theorem hc1170441 : (K28Cubic.c1 : ZMod 170441) ≠ 0 := by decide
theorem hpExp170441 : ¬ 170441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170473 : Nat.Prime 170473 := by norm_num
theorem hc1170473 : (K28Cubic.c1 : ZMod 170473) ≠ 0 := by decide
theorem hpExp170473 : ¬ 170473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170483 : Nat.Prime 170483 := by norm_num
theorem hc1170483 : (K28Cubic.c1 : ZMod 170483) ≠ 0 := by decide
theorem hpExp170483 : ¬ 170483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170497 : Nat.Prime 170497 := by norm_num
theorem hc1170497 : (K28Cubic.c1 : ZMod 170497) ≠ 0 := by decide
theorem hpExp170497 : ¬ 170497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170503 : Nat.Prime 170503 := by norm_num
theorem hc1170503 : (K28Cubic.c1 : ZMod 170503) ≠ 0 := by decide
theorem hpExp170503 : ¬ 170503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170509 : Nat.Prime 170509 := by norm_num
theorem hc1170509 : (K28Cubic.c1 : ZMod 170509) ≠ 0 := by decide
theorem hpExp170509 : ¬ 170509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170537 : Nat.Prime 170537 := by norm_num
theorem hc1170537 : (K28Cubic.c1 : ZMod 170537) ≠ 0 := by decide
theorem hpExp170537 : ¬ 170537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170539 : Nat.Prime 170539 := by norm_num
theorem hc1170539 : (K28Cubic.c1 : ZMod 170539) ≠ 0 := by decide
theorem hpExp170539 : ¬ 170539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170551 : Nat.Prime 170551 := by norm_num
theorem hc1170551 : (K28Cubic.c1 : ZMod 170551) ≠ 0 := by decide
theorem hpExp170551 : ¬ 170551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170557 : Nat.Prime 170557 := by norm_num
theorem hc1170557 : (K28Cubic.c1 : ZMod 170557) ≠ 0 := by decide
theorem hpExp170557 : ¬ 170557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170603 : Nat.Prime 170603 := by norm_num
theorem hc1170603 : (K28Cubic.c1 : ZMod 170603) ≠ 0 := by decide
theorem hpExp170603 : ¬ 170603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170627 : Nat.Prime 170627 := by norm_num
theorem hc1170627 : (K28Cubic.c1 : ZMod 170627) ≠ 0 := by decide
theorem hpExp170627 : ¬ 170627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170641 : Nat.Prime 170641 := by norm_num
theorem hc1170641 : (K28Cubic.c1 : ZMod 170641) ≠ 0 := by decide
theorem hpExp170641 : ¬ 170641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170647 : Nat.Prime 170647 := by norm_num
theorem hc1170647 : (K28Cubic.c1 : ZMod 170647) ≠ 0 := by decide
theorem hpExp170647 : ¬ 170647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170669 : Nat.Prime 170669 := by norm_num
theorem hc1170669 : (K28Cubic.c1 : ZMod 170669) ≠ 0 := by decide
theorem hpExp170669 : ¬ 170669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170707 : Nat.Prime 170707 := by norm_num
theorem hc1170707 : (K28Cubic.c1 : ZMod 170707) ≠ 0 := by decide
theorem hpExp170707 : ¬ 170707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170741 : Nat.Prime 170741 := by norm_num
theorem hc1170741 : (K28Cubic.c1 : ZMod 170741) ≠ 0 := by decide
theorem hpExp170741 : ¬ 170741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170749 : Nat.Prime 170749 := by norm_num
theorem hc1170749 : (K28Cubic.c1 : ZMod 170749) ≠ 0 := by decide
theorem hpExp170749 : ¬ 170749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170759 : Nat.Prime 170759 := by norm_num
theorem hc1170759 : (K28Cubic.c1 : ZMod 170759) ≠ 0 := by decide
theorem hpExp170759 : ¬ 170759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170767 : Nat.Prime 170767 := by norm_num
theorem hc1170767 : (K28Cubic.c1 : ZMod 170767) ≠ 0 := by decide
theorem hpExp170767 : ¬ 170767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170777 : Nat.Prime 170777 := by norm_num
theorem hc1170777 : (K28Cubic.c1 : ZMod 170777) ≠ 0 := by decide
theorem hpExp170777 : ¬ 170777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170809 : Nat.Prime 170809 := by norm_num
theorem hc1170809 : (K28Cubic.c1 : ZMod 170809) ≠ 0 := by decide
theorem hpExp170809 : ¬ 170809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170827 : Nat.Prime 170827 := by norm_num
theorem hc1170827 : (K28Cubic.c1 : ZMod 170827) ≠ 0 := by decide
theorem hpExp170827 : ¬ 170827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170837 : Nat.Prime 170837 := by norm_num
theorem hc1170837 : (K28Cubic.c1 : ZMod 170837) ≠ 0 := by decide
theorem hpExp170837 : ¬ 170837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170851 : Nat.Prime 170851 := by norm_num
theorem hc1170851 : (K28Cubic.c1 : ZMod 170851) ≠ 0 := by decide
theorem hpExp170851 : ¬ 170851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170881 : Nat.Prime 170881 := by norm_num
theorem hc1170881 : (K28Cubic.c1 : ZMod 170881) ≠ 0 := by decide
theorem hpExp170881 : ¬ 170881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170899 : Nat.Prime 170899 := by norm_num
theorem hc1170899 : (K28Cubic.c1 : ZMod 170899) ≠ 0 := by decide
theorem hpExp170899 : ¬ 170899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170921 : Nat.Prime 170921 := by norm_num
theorem hc1170921 : (K28Cubic.c1 : ZMod 170921) ≠ 0 := by decide
theorem hpExp170921 : ¬ 170921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170957 : Nat.Prime 170957 := by norm_num
theorem hc1170957 : (K28Cubic.c1 : ZMod 170957) ≠ 0 := by decide
theorem hpExp170957 : ¬ 170957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170971 : Nat.Prime 170971 := by norm_num
theorem hc1170971 : (K28Cubic.c1 : ZMod 170971) ≠ 0 := by decide
theorem hpExp170971 : ¬ 170971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171023 : Nat.Prime 171023 := by norm_num
theorem hc1171023 : (K28Cubic.c1 : ZMod 171023) ≠ 0 := by decide
theorem hpExp171023 : ¬ 171023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171043 : Nat.Prime 171043 := by norm_num
theorem hc1171043 : (K28Cubic.c1 : ZMod 171043) ≠ 0 := by decide
theorem hpExp171043 : ¬ 171043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171047 : Nat.Prime 171047 := by norm_num
theorem hc1171047 : (K28Cubic.c1 : ZMod 171047) ≠ 0 := by decide
theorem hpExp171047 : ¬ 171047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171053 : Nat.Prime 171053 := by norm_num
theorem hc1171053 : (K28Cubic.c1 : ZMod 171053) ≠ 0 := by decide
theorem hpExp171053 : ¬ 171053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171077 : Nat.Prime 171077 := by norm_num
theorem hc1171077 : (K28Cubic.c1 : ZMod 171077) ≠ 0 := by decide
theorem hpExp171077 : ¬ 171077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171079 : Nat.Prime 171079 := by norm_num
theorem hc1171079 : (K28Cubic.c1 : ZMod 171079) ≠ 0 := by decide
theorem hpExp171079 : ¬ 171079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171131 : Nat.Prime 171131 := by norm_num
theorem hc1171131 : (K28Cubic.c1 : ZMod 171131) ≠ 0 := by decide
theorem hpExp171131 : ¬ 171131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171163 : Nat.Prime 171163 := by norm_num
theorem hc1171163 : (K28Cubic.c1 : ZMod 171163) ≠ 0 := by decide
theorem hpExp171163 : ¬ 171163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171167 : Nat.Prime 171167 := by norm_num
theorem hc1171167 : (K28Cubic.c1 : ZMod 171167) ≠ 0 := by decide
theorem hpExp171167 : ¬ 171167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171169 : Nat.Prime 171169 := by norm_num
theorem hc1171169 : (K28Cubic.c1 : ZMod 171169) ≠ 0 := by decide
theorem hpExp171169 : ¬ 171169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171179 : Nat.Prime 171179 := by norm_num
theorem hc1171179 : (K28Cubic.c1 : ZMod 171179) ≠ 0 := by decide
theorem hpExp171179 : ¬ 171179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171203 : Nat.Prime 171203 := by norm_num
theorem hc1171203 : (K28Cubic.c1 : ZMod 171203) ≠ 0 := by decide
theorem hpExp171203 : ¬ 171203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171233 : Nat.Prime 171233 := by norm_num
theorem hc1171233 : (K28Cubic.c1 : ZMod 171233) ≠ 0 := by decide
theorem hpExp171233 : ¬ 171233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171251 : Nat.Prime 171251 := by norm_num
theorem hc1171251 : (K28Cubic.c1 : ZMod 171251) ≠ 0 := by decide
theorem hpExp171251 : ¬ 171251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171253 : Nat.Prime 171253 := by norm_num
theorem hc1171253 : (K28Cubic.c1 : ZMod 171253) ≠ 0 := by decide
theorem hpExp171253 : ¬ 171253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171263 : Nat.Prime 171263 := by norm_num
theorem hc1171263 : (K28Cubic.c1 : ZMod 171263) ≠ 0 := by decide
theorem hpExp171263 : ¬ 171263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171299 : Nat.Prime 171299 := by norm_num
theorem hc1171299 : (K28Cubic.c1 : ZMod 171299) ≠ 0 := by decide
theorem hpExp171299 : ¬ 171299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171317 : Nat.Prime 171317 := by norm_num
theorem hc1171317 : (K28Cubic.c1 : ZMod 171317) ≠ 0 := by decide
theorem hpExp171317 : ¬ 171317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171383 : Nat.Prime 171383 := by norm_num
theorem hc1171383 : (K28Cubic.c1 : ZMod 171383) ≠ 0 := by decide
theorem hpExp171383 : ¬ 171383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171401 : Nat.Prime 171401 := by norm_num
theorem hc1171401 : (K28Cubic.c1 : ZMod 171401) ≠ 0 := by decide
theorem hpExp171401 : ¬ 171401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171403 : Nat.Prime 171403 := by norm_num
theorem hc1171403 : (K28Cubic.c1 : ZMod 171403) ≠ 0 := by decide
theorem hpExp171403 : ¬ 171403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171427 : Nat.Prime 171427 := by norm_num
theorem hc1171427 : (K28Cubic.c1 : ZMod 171427) ≠ 0 := by decide
theorem hpExp171427 : ¬ 171427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171439 : Nat.Prime 171439 := by norm_num
theorem hc1171439 : (K28Cubic.c1 : ZMod 171439) ≠ 0 := by decide
theorem hpExp171439 : ¬ 171439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171449 : Nat.Prime 171449 := by norm_num
theorem hc1171449 : (K28Cubic.c1 : ZMod 171449) ≠ 0 := by decide
theorem hpExp171449 : ¬ 171449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171467 : Nat.Prime 171467 := by norm_num
theorem hc1171467 : (K28Cubic.c1 : ZMod 171467) ≠ 0 := by decide
theorem hpExp171467 : ¬ 171467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171481 : Nat.Prime 171481 := by norm_num
theorem hc1171481 : (K28Cubic.c1 : ZMod 171481) ≠ 0 := by decide
theorem hpExp171481 : ¬ 171481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171491 : Nat.Prime 171491 := by norm_num
theorem hc1171491 : (K28Cubic.c1 : ZMod 171491) ≠ 0 := by decide
theorem hpExp171491 : ¬ 171491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171529 : Nat.Prime 171529 := by norm_num
theorem hc1171529 : (K28Cubic.c1 : ZMod 171529) ≠ 0 := by decide
theorem hpExp171529 : ¬ 171529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171541 : Nat.Prime 171541 := by norm_num
theorem hc1171541 : (K28Cubic.c1 : ZMod 171541) ≠ 0 := by decide
theorem hpExp171541 : ¬ 171541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171553 : Nat.Prime 171553 := by norm_num
theorem hc1171553 : (K28Cubic.c1 : ZMod 171553) ≠ 0 := by decide
theorem hpExp171553 : ¬ 171553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171571 : Nat.Prime 171571 := by norm_num
theorem hc1171571 : (K28Cubic.c1 : ZMod 171571) ≠ 0 := by decide
theorem hpExp171571 : ¬ 171571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171583 : Nat.Prime 171583 := by norm_num
theorem hc1171583 : (K28Cubic.c1 : ZMod 171583) ≠ 0 := by decide
theorem hpExp171583 : ¬ 171583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171629 : Nat.Prime 171629 := by norm_num
theorem hc1171629 : (K28Cubic.c1 : ZMod 171629) ≠ 0 := by decide
theorem hpExp171629 : ¬ 171629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171653 : Nat.Prime 171653 := by norm_num
theorem hc1171653 : (K28Cubic.c1 : ZMod 171653) ≠ 0 := by decide
theorem hpExp171653 : ¬ 171653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171659 : Nat.Prime 171659 := by norm_num
theorem hc1171659 : (K28Cubic.c1 : ZMod 171659) ≠ 0 := by decide
theorem hpExp171659 : ¬ 171659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171671 : Nat.Prime 171671 := by norm_num
theorem hc1171671 : (K28Cubic.c1 : ZMod 171671) ≠ 0 := by decide
theorem hpExp171671 : ¬ 171671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171697 : Nat.Prime 171697 := by norm_num
theorem hc1171697 : (K28Cubic.c1 : ZMod 171697) ≠ 0 := by decide
theorem hpExp171697 : ¬ 171697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171719 : Nat.Prime 171719 := by norm_num
theorem hc1171719 : (K28Cubic.c1 : ZMod 171719) ≠ 0 := by decide
theorem hpExp171719 : ¬ 171719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171733 : Nat.Prime 171733 := by norm_num
theorem hc1171733 : (K28Cubic.c1 : ZMod 171733) ≠ 0 := by decide
theorem hpExp171733 : ¬ 171733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171757 : Nat.Prime 171757 := by norm_num
theorem hc1171757 : (K28Cubic.c1 : ZMod 171757) ≠ 0 := by decide
theorem hpExp171757 : ¬ 171757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171761 : Nat.Prime 171761 := by norm_num
theorem hc1171761 : (K28Cubic.c1 : ZMod 171761) ≠ 0 := by decide
theorem hpExp171761 : ¬ 171761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171763 : Nat.Prime 171763 := by norm_num
theorem hc1171763 : (K28Cubic.c1 : ZMod 171763) ≠ 0 := by decide
theorem hpExp171763 : ¬ 171763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171793 : Nat.Prime 171793 := by norm_num
theorem hc1171793 : (K28Cubic.c1 : ZMod 171793) ≠ 0 := by decide
theorem hpExp171793 : ¬ 171793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171803 : Nat.Prime 171803 := by norm_num
theorem hc1171803 : (K28Cubic.c1 : ZMod 171803) ≠ 0 := by decide
theorem hpExp171803 : ¬ 171803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171811 : Nat.Prime 171811 := by norm_num
theorem hc1171811 : (K28Cubic.c1 : ZMod 171811) ≠ 0 := by decide
theorem hpExp171811 : ¬ 171811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171869 : Nat.Prime 171869 := by norm_num
theorem hc1171869 : (K28Cubic.c1 : ZMod 171869) ≠ 0 := by decide
theorem hpExp171869 : ¬ 171869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171877 : Nat.Prime 171877 := by norm_num
theorem hc1171877 : (K28Cubic.c1 : ZMod 171877) ≠ 0 := by decide
theorem hpExp171877 : ¬ 171877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171881 : Nat.Prime 171881 := by norm_num
theorem hc1171881 : (K28Cubic.c1 : ZMod 171881) ≠ 0 := by decide
theorem hpExp171881 : ¬ 171881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171889 : Nat.Prime 171889 := by norm_num
theorem hc1171889 : (K28Cubic.c1 : ZMod 171889) ≠ 0 := by decide
theorem hpExp171889 : ¬ 171889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171917 : Nat.Prime 171917 := by norm_num
theorem hc1171917 : (K28Cubic.c1 : ZMod 171917) ≠ 0 := by decide
theorem hpExp171917 : ¬ 171917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171923 : Nat.Prime 171923 := by norm_num
theorem hc1171923 : (K28Cubic.c1 : ZMod 171923) ≠ 0 := by decide
theorem hpExp171923 : ¬ 171923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp171929 : Nat.Prime 171929 := by norm_num
theorem hc1171929 : (K28Cubic.c1 : ZMod 171929) ≠ 0 := by decide
theorem hpExp171929 : ¬ 171929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 171929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172001 : Nat.Prime 172001 := by norm_num
theorem hc1172001 : (K28Cubic.c1 : ZMod 172001) ≠ 0 := by decide
theorem hpExp172001 : ¬ 172001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172009 : Nat.Prime 172009 := by norm_num
theorem hc1172009 : (K28Cubic.c1 : ZMod 172009) ≠ 0 := by decide
theorem hpExp172009 : ¬ 172009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172021 : Nat.Prime 172021 := by norm_num
theorem hc1172021 : (K28Cubic.c1 : ZMod 172021) ≠ 0 := by decide
theorem hpExp172021 : ¬ 172021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172027 : Nat.Prime 172027 := by norm_num
theorem hc1172027 : (K28Cubic.c1 : ZMod 172027) ≠ 0 := by decide
theorem hpExp172027 : ¬ 172027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172031 : Nat.Prime 172031 := by norm_num
theorem hc1172031 : (K28Cubic.c1 : ZMod 172031) ≠ 0 := by decide
theorem hpExp172031 : ¬ 172031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172069 : Nat.Prime 172069 := by norm_num
theorem hc1172069 : (K28Cubic.c1 : ZMod 172069) ≠ 0 := by decide
theorem hpExp172069 : ¬ 172069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172079 : Nat.Prime 172079 := by norm_num
theorem hc1172079 : (K28Cubic.c1 : ZMod 172079) ≠ 0 := by decide
theorem hpExp172079 : ¬ 172079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172093 : Nat.Prime 172093 := by norm_num
theorem hc1172093 : (K28Cubic.c1 : ZMod 172093) ≠ 0 := by decide
theorem hpExp172093 : ¬ 172093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172153 : Nat.Prime 172153 := by norm_num
theorem hc1172153 : (K28Cubic.c1 : ZMod 172153) ≠ 0 := by decide
theorem hpExp172153 : ¬ 172153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172181 : Nat.Prime 172181 := by norm_num
theorem hc1172181 : (K28Cubic.c1 : ZMod 172181) ≠ 0 := by decide
theorem hpExp172181 : ¬ 172181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172213 : Nat.Prime 172213 := by norm_num
theorem hc1172213 : (K28Cubic.c1 : ZMod 172213) ≠ 0 := by decide
theorem hpExp172213 : ¬ 172213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172217 : Nat.Prime 172217 := by norm_num
theorem hc1172217 : (K28Cubic.c1 : ZMod 172217) ≠ 0 := by decide
theorem hpExp172217 : ¬ 172217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172219 : Nat.Prime 172219 := by norm_num
theorem hc1172219 : (K28Cubic.c1 : ZMod 172219) ≠ 0 := by decide
theorem hpExp172219 : ¬ 172219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172223 : Nat.Prime 172223 := by norm_num
theorem hc1172223 : (K28Cubic.c1 : ZMod 172223) ≠ 0 := by decide
theorem hpExp172223 : ¬ 172223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172279 : Nat.Prime 172279 := by norm_num
theorem hc1172279 : (K28Cubic.c1 : ZMod 172279) ≠ 0 := by decide
theorem hpExp172279 : ¬ 172279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172307 : Nat.Prime 172307 := by norm_num
theorem hc1172307 : (K28Cubic.c1 : ZMod 172307) ≠ 0 := by decide
theorem hpExp172307 : ¬ 172307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172313 : Nat.Prime 172313 := by norm_num
theorem hc1172313 : (K28Cubic.c1 : ZMod 172313) ≠ 0 := by decide
theorem hpExp172313 : ¬ 172313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172321 : Nat.Prime 172321 := by norm_num
theorem hc1172321 : (K28Cubic.c1 : ZMod 172321) ≠ 0 := by decide
theorem hpExp172321 : ¬ 172321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172331 : Nat.Prime 172331 := by norm_num
theorem hc1172331 : (K28Cubic.c1 : ZMod 172331) ≠ 0 := by decide
theorem hpExp172331 : ¬ 172331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172373 : Nat.Prime 172373 := by norm_num
theorem hc1172373 : (K28Cubic.c1 : ZMod 172373) ≠ 0 := by decide
theorem hpExp172373 : ¬ 172373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172399 : Nat.Prime 172399 := by norm_num
theorem hc1172399 : (K28Cubic.c1 : ZMod 172399) ≠ 0 := by decide
theorem hpExp172399 : ¬ 172399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172411 : Nat.Prime 172411 := by norm_num
theorem hc1172411 : (K28Cubic.c1 : ZMod 172411) ≠ 0 := by decide
theorem hpExp172411 : ¬ 172411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172421 : Nat.Prime 172421 := by norm_num
theorem hc1172421 : (K28Cubic.c1 : ZMod 172421) ≠ 0 := by decide
theorem hpExp172421 : ¬ 172421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172423 : Nat.Prime 172423 := by norm_num
theorem hc1172423 : (K28Cubic.c1 : ZMod 172423) ≠ 0 := by decide
theorem hpExp172423 : ¬ 172423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172433 : Nat.Prime 172433 := by norm_num
theorem hc1172433 : (K28Cubic.c1 : ZMod 172433) ≠ 0 := by decide
theorem hpExp172433 : ¬ 172433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172439 : Nat.Prime 172439 := by norm_num
theorem hc1172439 : (K28Cubic.c1 : ZMod 172439) ≠ 0 := by decide
theorem hpExp172439 : ¬ 172439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172489 : Nat.Prime 172489 := by norm_num
theorem hc1172489 : (K28Cubic.c1 : ZMod 172489) ≠ 0 := by decide
theorem hpExp172489 : ¬ 172489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172507 : Nat.Prime 172507 := by norm_num
theorem hc1172507 : (K28Cubic.c1 : ZMod 172507) ≠ 0 := by decide
theorem hpExp172507 : ¬ 172507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172517 : Nat.Prime 172517 := by norm_num
theorem hc1172517 : (K28Cubic.c1 : ZMod 172517) ≠ 0 := by decide
theorem hpExp172517 : ¬ 172517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172519 : Nat.Prime 172519 := by norm_num
theorem hc1172519 : (K28Cubic.c1 : ZMod 172519) ≠ 0 := by decide
theorem hpExp172519 : ¬ 172519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172541 : Nat.Prime 172541 := by norm_num
theorem hc1172541 : (K28Cubic.c1 : ZMod 172541) ≠ 0 := by decide
theorem hpExp172541 : ¬ 172541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172553 : Nat.Prime 172553 := by norm_num
theorem hc1172553 : (K28Cubic.c1 : ZMod 172553) ≠ 0 := by decide
theorem hpExp172553 : ¬ 172553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172561 : Nat.Prime 172561 := by norm_num
theorem hc1172561 : (K28Cubic.c1 : ZMod 172561) ≠ 0 := by decide
theorem hpExp172561 : ¬ 172561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172573 : Nat.Prime 172573 := by norm_num
theorem hc1172573 : (K28Cubic.c1 : ZMod 172573) ≠ 0 := by decide
theorem hpExp172573 : ¬ 172573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172589 : Nat.Prime 172589 := by norm_num
theorem hc1172589 : (K28Cubic.c1 : ZMod 172589) ≠ 0 := by decide
theorem hpExp172589 : ¬ 172589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172603 : Nat.Prime 172603 := by norm_num
theorem hc1172603 : (K28Cubic.c1 : ZMod 172603) ≠ 0 := by decide
theorem hpExp172603 : ¬ 172603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172607 : Nat.Prime 172607 := by norm_num
theorem hc1172607 : (K28Cubic.c1 : ZMod 172607) ≠ 0 := by decide
theorem hpExp172607 : ¬ 172607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172619 : Nat.Prime 172619 := by norm_num
theorem hc1172619 : (K28Cubic.c1 : ZMod 172619) ≠ 0 := by decide
theorem hpExp172619 : ¬ 172619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172633 : Nat.Prime 172633 := by norm_num
theorem hc1172633 : (K28Cubic.c1 : ZMod 172633) ≠ 0 := by decide
theorem hpExp172633 : ¬ 172633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172643 : Nat.Prime 172643 := by norm_num
theorem hc1172643 : (K28Cubic.c1 : ZMod 172643) ≠ 0 := by decide
theorem hpExp172643 : ¬ 172643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172657 : Nat.Prime 172657 := by norm_num
theorem hc1172657 : (K28Cubic.c1 : ZMod 172657) ≠ 0 := by decide
theorem hpExp172657 : ¬ 172657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172673 : Nat.Prime 172673 := by norm_num
theorem hc1172673 : (K28Cubic.c1 : ZMod 172673) ≠ 0 := by decide
theorem hpExp172673 : ¬ 172673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172681 : Nat.Prime 172681 := by norm_num
theorem hc1172681 : (K28Cubic.c1 : ZMod 172681) ≠ 0 := by decide
theorem hpExp172681 : ¬ 172681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172687 : Nat.Prime 172687 := by norm_num
theorem hc1172687 : (K28Cubic.c1 : ZMod 172687) ≠ 0 := by decide
theorem hpExp172687 : ¬ 172687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172709 : Nat.Prime 172709 := by norm_num
theorem hc1172709 : (K28Cubic.c1 : ZMod 172709) ≠ 0 := by decide
theorem hpExp172709 : ¬ 172709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172717 : Nat.Prime 172717 := by norm_num
theorem hc1172717 : (K28Cubic.c1 : ZMod 172717) ≠ 0 := by decide
theorem hpExp172717 : ¬ 172717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172741 : Nat.Prime 172741 := by norm_num
theorem hc1172741 : (K28Cubic.c1 : ZMod 172741) ≠ 0 := by decide
theorem hpExp172741 : ¬ 172741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172751 : Nat.Prime 172751 := by norm_num
theorem hc1172751 : (K28Cubic.c1 : ZMod 172751) ≠ 0 := by decide
theorem hpExp172751 : ¬ 172751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172759 : Nat.Prime 172759 := by norm_num
theorem hc1172759 : (K28Cubic.c1 : ZMod 172759) ≠ 0 := by decide
theorem hpExp172759 : ¬ 172759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172787 : Nat.Prime 172787 := by norm_num
theorem hc1172787 : (K28Cubic.c1 : ZMod 172787) ≠ 0 := by decide
theorem hpExp172787 : ¬ 172787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172801 : Nat.Prime 172801 := by norm_num
theorem hc1172801 : (K28Cubic.c1 : ZMod 172801) ≠ 0 := by decide
theorem hpExp172801 : ¬ 172801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172829 : Nat.Prime 172829 := by norm_num
theorem hc1172829 : (K28Cubic.c1 : ZMod 172829) ≠ 0 := by decide
theorem hpExp172829 : ¬ 172829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172853 : Nat.Prime 172853 := by norm_num
theorem hc1172853 : (K28Cubic.c1 : ZMod 172853) ≠ 0 := by decide
theorem hpExp172853 : ¬ 172853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172859 : Nat.Prime 172859 := by norm_num
theorem hc1172859 : (K28Cubic.c1 : ZMod 172859) ≠ 0 := by decide
theorem hpExp172859 : ¬ 172859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172867 : Nat.Prime 172867 := by norm_num
theorem hc1172867 : (K28Cubic.c1 : ZMod 172867) ≠ 0 := by decide
theorem hpExp172867 : ¬ 172867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172871 : Nat.Prime 172871 := by norm_num
theorem hc1172871 : (K28Cubic.c1 : ZMod 172871) ≠ 0 := by decide
theorem hpExp172871 : ¬ 172871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172877 : Nat.Prime 172877 := by norm_num
theorem hc1172877 : (K28Cubic.c1 : ZMod 172877) ≠ 0 := by decide
theorem hpExp172877 : ¬ 172877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172883 : Nat.Prime 172883 := by norm_num
theorem hc1172883 : (K28Cubic.c1 : ZMod 172883) ≠ 0 := by decide
theorem hpExp172883 : ¬ 172883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172933 : Nat.Prime 172933 := by norm_num
theorem hc1172933 : (K28Cubic.c1 : ZMod 172933) ≠ 0 := by decide
theorem hpExp172933 : ¬ 172933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172969 : Nat.Prime 172969 := by norm_num
theorem hc1172969 : (K28Cubic.c1 : ZMod 172969) ≠ 0 := by decide
theorem hpExp172969 : ¬ 172969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172987 : Nat.Prime 172987 := by norm_num
theorem hc1172987 : (K28Cubic.c1 : ZMod 172987) ≠ 0 := by decide
theorem hpExp172987 : ¬ 172987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172993 : Nat.Prime 172993 := by norm_num
theorem hc1172993 : (K28Cubic.c1 : ZMod 172993) ≠ 0 := by decide
theorem hpExp172993 : ¬ 172993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp172999 : Nat.Prime 172999 := by norm_num
theorem hc1172999 : (K28Cubic.c1 : ZMod 172999) ≠ 0 := by decide
theorem hpExp172999 : ¬ 172999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 172999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173021 : Nat.Prime 173021 := by norm_num
theorem hc1173021 : (K28Cubic.c1 : ZMod 173021) ≠ 0 := by decide
theorem hpExp173021 : ¬ 173021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173023 : Nat.Prime 173023 := by norm_num
theorem hc1173023 : (K28Cubic.c1 : ZMod 173023) ≠ 0 := by decide
theorem hpExp173023 : ¬ 173023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173039 : Nat.Prime 173039 := by norm_num
theorem hc1173039 : (K28Cubic.c1 : ZMod 173039) ≠ 0 := by decide
theorem hpExp173039 : ¬ 173039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173053 : Nat.Prime 173053 := by norm_num
theorem hc1173053 : (K28Cubic.c1 : ZMod 173053) ≠ 0 := by decide
theorem hpExp173053 : ¬ 173053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173059 : Nat.Prime 173059 := by norm_num
theorem hc1173059 : (K28Cubic.c1 : ZMod 173059) ≠ 0 := by decide
theorem hpExp173059 : ¬ 173059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173081 : Nat.Prime 173081 := by norm_num
theorem hc1173081 : (K28Cubic.c1 : ZMod 173081) ≠ 0 := by decide
theorem hpExp173081 : ¬ 173081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173099 : Nat.Prime 173099 := by norm_num
theorem hc1173099 : (K28Cubic.c1 : ZMod 173099) ≠ 0 := by decide
theorem hpExp173099 : ¬ 173099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173137 : Nat.Prime 173137 := by norm_num
theorem hc1173137 : (K28Cubic.c1 : ZMod 173137) ≠ 0 := by decide
theorem hpExp173137 : ¬ 173137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173141 : Nat.Prime 173141 := by norm_num
theorem hc1173141 : (K28Cubic.c1 : ZMod 173141) ≠ 0 := by decide
theorem hpExp173141 : ¬ 173141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173149 : Nat.Prime 173149 := by norm_num
theorem hc1173149 : (K28Cubic.c1 : ZMod 173149) ≠ 0 := by decide
theorem hpExp173149 : ¬ 173149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173183 : Nat.Prime 173183 := by norm_num
theorem hc1173183 : (K28Cubic.c1 : ZMod 173183) ≠ 0 := by decide
theorem hpExp173183 : ¬ 173183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173189 : Nat.Prime 173189 := by norm_num
theorem hc1173189 : (K28Cubic.c1 : ZMod 173189) ≠ 0 := by decide
theorem hpExp173189 : ¬ 173189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173191 : Nat.Prime 173191 := by norm_num
theorem hc1173191 : (K28Cubic.c1 : ZMod 173191) ≠ 0 := by decide
theorem hpExp173191 : ¬ 173191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173207 : Nat.Prime 173207 := by norm_num
theorem hc1173207 : (K28Cubic.c1 : ZMod 173207) ≠ 0 := by decide
theorem hpExp173207 : ¬ 173207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173209 : Nat.Prime 173209 := by norm_num
theorem hc1173209 : (K28Cubic.c1 : ZMod 173209) ≠ 0 := by decide
theorem hpExp173209 : ¬ 173209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173249 : Nat.Prime 173249 := by norm_num
theorem hc1173249 : (K28Cubic.c1 : ZMod 173249) ≠ 0 := by decide
theorem hpExp173249 : ¬ 173249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173263 : Nat.Prime 173263 := by norm_num
theorem hc1173263 : (K28Cubic.c1 : ZMod 173263) ≠ 0 := by decide
theorem hpExp173263 : ¬ 173263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173267 : Nat.Prime 173267 := by norm_num
theorem hc1173267 : (K28Cubic.c1 : ZMod 173267) ≠ 0 := by decide
theorem hpExp173267 : ¬ 173267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp173273 : Nat.Prime 173273 := by norm_num
theorem hc1173273 : (K28Cubic.c1 : ZMod 173273) ≠ 0 := by decide
theorem hpExp173273 : ¬ 173273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block15616

/-- Raw-root certificates 15616 through 15871; original columns are stored explicitly. -/
def cert15616 : Fin 256 → RootCert := ![
  { original := ⟨15633, by norm_num⟩, p := 170371, hp := Block15616.hp170371, r := 67689, t := 24734, hrt := by decide, hc1 := Block15616.hc1170371, hpExp := Block15616.hpExp170371, ht := by decide },
  { original := ⟨15634, by norm_num⟩, p := 170371, hp := Block15616.hp170371, r := 152643, t := 124329, hrt := by decide, hc1 := Block15616.hc1170371, hpExp := Block15616.hpExp170371, ht := by decide },
  { original := ⟨15635, by norm_num⟩, p := 170389, hp := Block15616.hp170389, r := 78204, t := 73575, hrt := by decide, hc1 := Block15616.hc1170389, hpExp := Block15616.hpExp170389, ht := by decide },
  { original := ⟨15636, by norm_num⟩, p := 170413, hp := Block15616.hp170413, r := 13371, t := 97732, hrt := by decide, hc1 := Block15616.hc1170413, hpExp := Block15616.hpExp170413, ht := by decide },
  { original := ⟨15637, by norm_num⟩, p := 170413, hp := Block15616.hp170413, r := 23782, t := 48277, hrt := by decide, hc1 := Block15616.hc1170413, hpExp := Block15616.hpExp170413, ht := by decide },
  { original := ⟨15638, by norm_num⟩, p := 170413, hp := Block15616.hp170413, r := 143102, t := 24404, hrt := by decide, hc1 := Block15616.hc1170413, hpExp := Block15616.hpExp170413, ht := by decide },
  { original := ⟨15639, by norm_num⟩, p := 170441, hp := Block15616.hp170441, r := 52856, t := 67160, hrt := by decide, hc1 := Block15616.hc1170441, hpExp := Block15616.hpExp170441, ht := by decide },
  { original := ⟨15640, by norm_num⟩, p := 170473, hp := Block15616.hp170473, r := 7434, t := 130115, hrt := by decide, hc1 := Block15616.hc1170473, hpExp := Block15616.hpExp170473, ht := by decide },
  { original := ⟨15641, by norm_num⟩, p := 170473, hp := Block15616.hp170473, r := 59290, t := 91705, hrt := by decide, hc1 := Block15616.hc1170473, hpExp := Block15616.hpExp170473, ht := by decide },
  { original := ⟨15642, by norm_num⟩, p := 170473, hp := Block15616.hp170473, r := 124314, t := 119126, hrt := by decide, hc1 := Block15616.hc1170473, hpExp := Block15616.hpExp170473, ht := by decide },
  { original := ⟨15643, by norm_num⟩, p := 170483, hp := Block15616.hp170483, r := 43778, t := 1132, hrt := by decide, hc1 := Block15616.hc1170483, hpExp := Block15616.hpExp170483, ht := by decide },
  { original := ⟨15644, by norm_num⟩, p := 170497, hp := Block15616.hp170497, r := 39807, t := 94114, hrt := by decide, hc1 := Block15616.hc1170497, hpExp := Block15616.hpExp170497, ht := by decide },
  { original := ⟨15645, by norm_num⟩, p := 170503, hp := Block15616.hp170503, r := 7382, t := 140162, hrt := by decide, hc1 := Block15616.hc1170503, hpExp := Block15616.hpExp170503, ht := by decide },
  { original := ⟨15646, by norm_num⟩, p := 170503, hp := Block15616.hp170503, r := 159900, t := 97809, hrt := by decide, hc1 := Block15616.hc1170503, hpExp := Block15616.hpExp170503, ht := by decide },
  { original := ⟨15647, by norm_num⟩, p := 170503, hp := Block15616.hp170503, r := 166777, t := 103035, hrt := by decide, hc1 := Block15616.hc1170503, hpExp := Block15616.hpExp170503, ht := by decide },
  { original := ⟨15648, by norm_num⟩, p := 170509, hp := Block15616.hp170509, r := 23751, t := 165335, hrt := by decide, hc1 := Block15616.hc1170509, hpExp := Block15616.hpExp170509, ht := by decide },
  { original := ⟨15649, by norm_num⟩, p := 170537, hp := Block15616.hp170537, r := 16045, t := 23737, hrt := by decide, hc1 := Block15616.hc1170537, hpExp := Block15616.hpExp170537, ht := by decide },
  { original := ⟨15650, by norm_num⟩, p := 170537, hp := Block15616.hp170537, r := 41575, t := 133379, hrt := by decide, hc1 := Block15616.hc1170537, hpExp := Block15616.hpExp170537, ht := by decide },
  { original := ⟨15651, by norm_num⟩, p := 170537, hp := Block15616.hp170537, r := 59185, t := 13421, hrt := by decide, hc1 := Block15616.hc1170537, hpExp := Block15616.hpExp170537, ht := by decide },
  { original := ⟨15652, by norm_num⟩, p := 170539, hp := Block15616.hp170539, r := 131879, t := 49586, hrt := by decide, hc1 := Block15616.hc1170539, hpExp := Block15616.hpExp170539, ht := by decide },
  { original := ⟨15653, by norm_num⟩, p := 170539, hp := Block15616.hp170539, r := 165702, t := 123912, hrt := by decide, hc1 := Block15616.hc1170539, hpExp := Block15616.hpExp170539, ht := by decide },
  { original := ⟨15654, by norm_num⟩, p := 170539, hp := Block15616.hp170539, r := 166346, t := 167580, hrt := by decide, hc1 := Block15616.hc1170539, hpExp := Block15616.hpExp170539, ht := by decide },
  { original := ⟨15655, by norm_num⟩, p := 170551, hp := Block15616.hp170551, r := 37395, t := 54068, hrt := by decide, hc1 := Block15616.hc1170551, hpExp := Block15616.hpExp170551, ht := by decide },
  { original := ⟨15656, by norm_num⟩, p := 170557, hp := Block15616.hp170557, r := 155409, t := 112384, hrt := by decide, hc1 := Block15616.hc1170557, hpExp := Block15616.hpExp170557, ht := by decide },
  { original := ⟨15657, by norm_num⟩, p := 170603, hp := Block15616.hp170603, r := 21285, t := 157245, hrt := by decide, hc1 := Block15616.hc1170603, hpExp := Block15616.hpExp170603, ht := by decide },
  { original := ⟨15658, by norm_num⟩, p := 170627, hp := Block15616.hp170627, r := 8017, t := 90777, hrt := by decide, hc1 := Block15616.hc1170627, hpExp := Block15616.hpExp170627, ht := by decide },
  { original := ⟨15659, by norm_num⟩, p := 170627, hp := Block15616.hp170627, r := 118966, t := 129475, hrt := by decide, hc1 := Block15616.hc1170627, hpExp := Block15616.hpExp170627, ht := by decide },
  { original := ⟨15660, by norm_num⟩, p := 170627, hp := Block15616.hp170627, r := 164158, t := 121002, hrt := by decide, hc1 := Block15616.hc1170627, hpExp := Block15616.hpExp170627, ht := by decide },
  { original := ⟨15661, by norm_num⟩, p := 170641, hp := Block15616.hp170641, r := 16766, t := 23365, hrt := by decide, hc1 := Block15616.hc1170641, hpExp := Block15616.hpExp170641, ht := by decide },
  { original := ⟨15662, by norm_num⟩, p := 170647, hp := Block15616.hp170647, r := 169450, t := 48467, hrt := by decide, hc1 := Block15616.hc1170647, hpExp := Block15616.hpExp170647, ht := by decide },
  { original := ⟨15663, by norm_num⟩, p := 170669, hp := Block15616.hp170669, r := 54894, t := 77909, hrt := by decide, hc1 := Block15616.hc1170669, hpExp := Block15616.hpExp170669, ht := by decide },
  { original := ⟨15664, by norm_num⟩, p := 170669, hp := Block15616.hp170669, r := 110478, t := 23636, hrt := by decide, hc1 := Block15616.hc1170669, hpExp := Block15616.hpExp170669, ht := by decide },
  { original := ⟨15665, by norm_num⟩, p := 170669, hp := Block15616.hp170669, r := 147221, t := 69124, hrt := by decide, hc1 := Block15616.hc1170669, hpExp := Block15616.hpExp170669, ht := by decide },
  { original := ⟨15666, by norm_num⟩, p := 170707, hp := Block15616.hp170707, r := 55815, t := 150052, hrt := by decide, hc1 := Block15616.hc1170707, hpExp := Block15616.hpExp170707, ht := by decide },
  { original := ⟨15667, by norm_num⟩, p := 170707, hp := Block15616.hp170707, r := 93558, t := 133616, hrt := by decide, hc1 := Block15616.hc1170707, hpExp := Block15616.hpExp170707, ht := by decide },
  { original := ⟨15668, by norm_num⟩, p := 170707, hp := Block15616.hp170707, r := 101999, t := 57746, hrt := by decide, hc1 := Block15616.hc1170707, hpExp := Block15616.hpExp170707, ht := by decide },
  { original := ⟨15669, by norm_num⟩, p := 170741, hp := Block15616.hp170741, r := 43029, t := 108109, hrt := by decide, hc1 := Block15616.hc1170741, hpExp := Block15616.hpExp170741, ht := by decide },
  { original := ⟨15670, by norm_num⟩, p := 170749, hp := Block15616.hp170749, r := 32835, t := 75996, hrt := by decide, hc1 := Block15616.hc1170749, hpExp := Block15616.hpExp170749, ht := by decide },
  { original := ⟨15671, by norm_num⟩, p := 170749, hp := Block15616.hp170749, r := 97861, t := 91603, hrt := by decide, hc1 := Block15616.hc1170749, hpExp := Block15616.hpExp170749, ht := by decide },
  { original := ⟨15672, by norm_num⟩, p := 170749, hp := Block15616.hp170749, r := 149901, t := 3150, hrt := by decide, hc1 := Block15616.hc1170749, hpExp := Block15616.hpExp170749, ht := by decide },
  { original := ⟨15673, by norm_num⟩, p := 170759, hp := Block15616.hp170759, r := 165783, t := 70599, hrt := by decide, hc1 := Block15616.hc1170759, hpExp := Block15616.hpExp170759, ht := by decide },
  { original := ⟨15674, by norm_num⟩, p := 170767, hp := Block15616.hp170767, r := 136495, t := 160262, hrt := by decide, hc1 := Block15616.hc1170767, hpExp := Block15616.hpExp170767, ht := by decide },
  { original := ⟨15675, by norm_num⟩, p := 170777, hp := Block15616.hp170777, r := 66757, t := 158882, hrt := by decide, hc1 := Block15616.hc1170777, hpExp := Block15616.hpExp170777, ht := by decide },
  { original := ⟨15676, by norm_num⟩, p := 170809, hp := Block15616.hp170809, r := 97046, t := 23762, hrt := by decide, hc1 := Block15616.hc1170809, hpExp := Block15616.hpExp170809, ht := by decide },
  { original := ⟨15677, by norm_num⟩, p := 170827, hp := Block15616.hp170827, r := 158122, t := 35137, hrt := by decide, hc1 := Block15616.hc1170827, hpExp := Block15616.hpExp170827, ht := by decide },
  { original := ⟨15678, by norm_num⟩, p := 170837, hp := Block15616.hp170837, r := 76523, t := 90639, hrt := by decide, hc1 := Block15616.hc1170837, hpExp := Block15616.hpExp170837, ht := by decide },
  { original := ⟨15679, by norm_num⟩, p := 170851, hp := Block15616.hp170851, r := 10988, t := 35678, hrt := by decide, hc1 := Block15616.hc1170851, hpExp := Block15616.hpExp170851, ht := by decide },
  { original := ⟨15680, by norm_num⟩, p := 170881, hp := Block15616.hp170881, r := 121854, t := 70389, hrt := by decide, hc1 := Block15616.hc1170881, hpExp := Block15616.hpExp170881, ht := by decide },
  { original := ⟨15681, by norm_num⟩, p := 170899, hp := Block15616.hp170899, r := 130434, t := 114312, hrt := by decide, hc1 := Block15616.hc1170899, hpExp := Block15616.hpExp170899, ht := by decide },
  { original := ⟨15682, by norm_num⟩, p := 170921, hp := Block15616.hp170921, r := 81654, t := 47497, hrt := by decide, hc1 := Block15616.hc1170921, hpExp := Block15616.hpExp170921, ht := by decide },
  { original := ⟨15683, by norm_num⟩, p := 170957, hp := Block15616.hp170957, r := 23144, t := 67532, hrt := by decide, hc1 := Block15616.hc1170957, hpExp := Block15616.hpExp170957, ht := by decide },
  { original := ⟨15684, by norm_num⟩, p := 170971, hp := Block15616.hp170971, r := 37918, t := 125883, hrt := by decide, hc1 := Block15616.hc1170971, hpExp := Block15616.hpExp170971, ht := by decide },
  { original := ⟨15685, by norm_num⟩, p := 171023, hp := Block15616.hp171023, r := 133336, t := 53168, hrt := by decide, hc1 := Block15616.hc1171023, hpExp := Block15616.hpExp171023, ht := by decide },
  { original := ⟨15686, by norm_num⟩, p := 171043, hp := Block15616.hp171043, r := 20684, t := 158475, hrt := by decide, hc1 := Block15616.hc1171043, hpExp := Block15616.hpExp171043, ht := by decide },
  { original := ⟨15687, by norm_num⟩, p := 171043, hp := Block15616.hp171043, r := 64953, t := 61313, hrt := by decide, hc1 := Block15616.hc1171043, hpExp := Block15616.hpExp171043, ht := by decide },
  { original := ⟨15688, by norm_num⟩, p := 171043, hp := Block15616.hp171043, r := 131163, t := 122298, hrt := by decide, hc1 := Block15616.hc1171043, hpExp := Block15616.hpExp171043, ht := by decide },
  { original := ⟨15689, by norm_num⟩, p := 171047, hp := Block15616.hp171047, r := 54806, t := 30342, hrt := by decide, hc1 := Block15616.hc1171047, hpExp := Block15616.hpExp171047, ht := by decide },
  { original := ⟨15690, by norm_num⟩, p := 171053, hp := Block15616.hp171053, r := 141506, t := 78182, hrt := by decide, hc1 := Block15616.hc1171053, hpExp := Block15616.hpExp171053, ht := by decide },
  { original := ⟨15691, by norm_num⟩, p := 171077, hp := Block15616.hp171077, r := 29837, t := 145649, hrt := by decide, hc1 := Block15616.hc1171077, hpExp := Block15616.hpExp171077, ht := by decide },
  { original := ⟨15692, by norm_num⟩, p := 171079, hp := Block15616.hp171079, r := 99086, t := 124017, hrt := by decide, hc1 := Block15616.hc1171079, hpExp := Block15616.hpExp171079, ht := by decide },
  { original := ⟨15693, by norm_num⟩, p := 171131, hp := Block15616.hp171131, r := 81972, t := 124872, hrt := by decide, hc1 := Block15616.hc1171131, hpExp := Block15616.hpExp171131, ht := by decide },
  { original := ⟨15694, by norm_num⟩, p := 171163, hp := Block15616.hp171163, r := 3207, t := 26085, hrt := by decide, hc1 := Block15616.hc1171163, hpExp := Block15616.hpExp171163, ht := by decide },
  { original := ⟨15695, by norm_num⟩, p := 171167, hp := Block15616.hp171167, r := 12991, t := 139993, hrt := by decide, hc1 := Block15616.hc1171167, hpExp := Block15616.hpExp171167, ht := by decide },
  { original := ⟨15696, by norm_num⟩, p := 171167, hp := Block15616.hp171167, r := 92331, t := 22973, hrt := by decide, hc1 := Block15616.hc1171167, hpExp := Block15616.hpExp171167, ht := by decide },
  { original := ⟨15697, by norm_num⟩, p := 171167, hp := Block15616.hp171167, r := 141518, t := 8201, hrt := by decide, hc1 := Block15616.hc1171167, hpExp := Block15616.hpExp171167, ht := by decide },
  { original := ⟨15698, by norm_num⟩, p := 171169, hp := Block15616.hp171169, r := 57906, t := 106018, hrt := by decide, hc1 := Block15616.hc1171169, hpExp := Block15616.hpExp171169, ht := by decide },
  { original := ⟨15699, by norm_num⟩, p := 171179, hp := Block15616.hp171179, r := 78978, t := 106650, hrt := by decide, hc1 := Block15616.hc1171179, hpExp := Block15616.hpExp171179, ht := by decide },
  { original := ⟨15700, by norm_num⟩, p := 171203, hp := Block15616.hp171203, r := 147601, t := 133605, hrt := by decide, hc1 := Block15616.hc1171203, hpExp := Block15616.hpExp171203, ht := by decide },
  { original := ⟨15701, by norm_num⟩, p := 171233, hp := Block15616.hp171233, r := 131947, t := 118035, hrt := by decide, hc1 := Block15616.hc1171233, hpExp := Block15616.hpExp171233, ht := by decide },
  { original := ⟨15702, by norm_num⟩, p := 171251, hp := Block15616.hp171251, r := 115690, t := 52765, hrt := by decide, hc1 := Block15616.hc1171251, hpExp := Block15616.hpExp171251, ht := by decide },
  { original := ⟨15703, by norm_num⟩, p := 171253, hp := Block15616.hp171253, r := 38390, t := 89003, hrt := by decide, hc1 := Block15616.hc1171253, hpExp := Block15616.hpExp171253, ht := by decide },
  { original := ⟨15704, by norm_num⟩, p := 171263, hp := Block15616.hp171263, r := 118130, t := 76728, hrt := by decide, hc1 := Block15616.hc1171263, hpExp := Block15616.hpExp171263, ht := by decide },
  { original := ⟨15705, by norm_num⟩, p := 171299, hp := Block15616.hp171299, r := 120138, t := 92412, hrt := by decide, hc1 := Block15616.hc1171299, hpExp := Block15616.hpExp171299, ht := by decide },
  { original := ⟨15706, by norm_num⟩, p := 171317, hp := Block15616.hp171317, r := 23916, t := 7439, hrt := by decide, hc1 := Block15616.hc1171317, hpExp := Block15616.hpExp171317, ht := by decide },
  { original := ⟨15707, by norm_num⟩, p := 171383, hp := Block15616.hp171383, r := 152264, t := 118257, hrt := by decide, hc1 := Block15616.hc1171383, hpExp := Block15616.hpExp171383, ht := by decide },
  { original := ⟨15708, by norm_num⟩, p := 171401, hp := Block15616.hp171401, r := 84524, t := 4427, hrt := by decide, hc1 := Block15616.hc1171401, hpExp := Block15616.hpExp171401, ht := by decide },
  { original := ⟨15709, by norm_num⟩, p := 171403, hp := Block15616.hp171403, r := 145778, t := 160875, hrt := by decide, hc1 := Block15616.hc1171403, hpExp := Block15616.hpExp171403, ht := by decide },
  { original := ⟨15710, by norm_num⟩, p := 171427, hp := Block15616.hp171427, r := 89747, t := 136748, hrt := by decide, hc1 := Block15616.hc1171427, hpExp := Block15616.hpExp171427, ht := by decide },
  { original := ⟨15711, by norm_num⟩, p := 171427, hp := Block15616.hp171427, r := 90864, t := 116236, hrt := by decide, hc1 := Block15616.hc1171427, hpExp := Block15616.hpExp171427, ht := by decide },
  { original := ⟨15712, by norm_num⟩, p := 171427, hp := Block15616.hp171427, r := 168770, t := 89870, hrt := by decide, hc1 := Block15616.hc1171427, hpExp := Block15616.hpExp171427, ht := by decide },
  { original := ⟨15713, by norm_num⟩, p := 171439, hp := Block15616.hp171439, r := 139469, t := 75312, hrt := by decide, hc1 := Block15616.hc1171439, hpExp := Block15616.hpExp171439, ht := by decide },
  { original := ⟨15714, by norm_num⟩, p := 171449, hp := Block15616.hp171449, r := 7604, t := 70408, hrt := by decide, hc1 := Block15616.hc1171449, hpExp := Block15616.hpExp171449, ht := by decide },
  { original := ⟨15715, by norm_num⟩, p := 171467, hp := Block15616.hp171467, r := 18139, t := 153417, hrt := by decide, hc1 := Block15616.hc1171467, hpExp := Block15616.hpExp171467, ht := by decide },
  { original := ⟨15716, by norm_num⟩, p := 171481, hp := Block15616.hp171481, r := 67570, t := 69409, hrt := by decide, hc1 := Block15616.hc1171481, hpExp := Block15616.hpExp171481, ht := by decide },
  { original := ⟨15717, by norm_num⟩, p := 171491, hp := Block15616.hp171491, r := 11006, t := 63411, hrt := by decide, hc1 := Block15616.hc1171491, hpExp := Block15616.hpExp171491, ht := by decide },
  { original := ⟨15718, by norm_num⟩, p := 171529, hp := Block15616.hp171529, r := 24620, t := 61306, hrt := by decide, hc1 := Block15616.hc1171529, hpExp := Block15616.hpExp171529, ht := by decide },
  { original := ⟨15719, by norm_num⟩, p := 171529, hp := Block15616.hp171529, r := 110679, t := 124324, hrt := by decide, hc1 := Block15616.hc1171529, hpExp := Block15616.hpExp171529, ht := by decide },
  { original := ⟨15720, by norm_num⟩, p := 171529, hp := Block15616.hp171529, r := 137835, t := 157428, hrt := by decide, hc1 := Block15616.hc1171529, hpExp := Block15616.hpExp171529, ht := by decide },
  { original := ⟨15721, by norm_num⟩, p := 171541, hp := Block15616.hp171541, r := 140023, t := 34802, hrt := by decide, hc1 := Block15616.hc1171541, hpExp := Block15616.hpExp171541, ht := by decide },
  { original := ⟨15722, by norm_num⟩, p := 171553, hp := Block15616.hp171553, r := 30690, t := 152324, hrt := by decide, hc1 := Block15616.hc1171553, hpExp := Block15616.hpExp171553, ht := by decide },
  { original := ⟨15723, by norm_num⟩, p := 171553, hp := Block15616.hp171553, r := 93206, t := 25399, hrt := by decide, hc1 := Block15616.hc1171553, hpExp := Block15616.hpExp171553, ht := by decide },
  { original := ⟨15724, by norm_num⟩, p := 171553, hp := Block15616.hp171553, r := 96127, t := 165383, hrt := by decide, hc1 := Block15616.hc1171553, hpExp := Block15616.hpExp171553, ht := by decide },
  { original := ⟨15725, by norm_num⟩, p := 171571, hp := Block15616.hp171571, r := 5565, t := 164427, hrt := by decide, hc1 := Block15616.hc1171571, hpExp := Block15616.hpExp171571, ht := by decide },
  { original := ⟨15726, by norm_num⟩, p := 171571, hp := Block15616.hp171571, r := 38763, t := 14234, hrt := by decide, hc1 := Block15616.hc1171571, hpExp := Block15616.hpExp171571, ht := by decide },
  { original := ⟨15727, by norm_num⟩, p := 171571, hp := Block15616.hp171571, r := 155936, t := 164481, hrt := by decide, hc1 := Block15616.hc1171571, hpExp := Block15616.hpExp171571, ht := by decide },
  { original := ⟨15728, by norm_num⟩, p := 171583, hp := Block15616.hp171583, r := 136991, t := 74087, hrt := by decide, hc1 := Block15616.hc1171583, hpExp := Block15616.hpExp171583, ht := by decide },
  { original := ⟨15729, by norm_num⟩, p := 171629, hp := Block15616.hp171629, r := 44310, t := 5386, hrt := by decide, hc1 := Block15616.hc1171629, hpExp := Block15616.hpExp171629, ht := by decide },
  { original := ⟨15730, by norm_num⟩, p := 171629, hp := Block15616.hp171629, r := 75633, t := 114261, hrt := by decide, hc1 := Block15616.hc1171629, hpExp := Block15616.hpExp171629, ht := by decide },
  { original := ⟨15731, by norm_num⟩, p := 171629, hp := Block15616.hp171629, r := 154266, t := 51982, hrt := by decide, hc1 := Block15616.hc1171629, hpExp := Block15616.hpExp171629, ht := by decide },
  { original := ⟨15732, by norm_num⟩, p := 171653, hp := Block15616.hp171653, r := 144457, t := 123779, hrt := by decide, hc1 := Block15616.hc1171653, hpExp := Block15616.hpExp171653, ht := by decide },
  { original := ⟨15733, by norm_num⟩, p := 171659, hp := Block15616.hp171659, r := 97315, t := 21156, hrt := by decide, hc1 := Block15616.hc1171659, hpExp := Block15616.hpExp171659, ht := by decide },
  { original := ⟨15734, by norm_num⟩, p := 171671, hp := Block15616.hp171671, r := 128556, t := 51328, hrt := by decide, hc1 := Block15616.hc1171671, hpExp := Block15616.hpExp171671, ht := by decide },
  { original := ⟨15735, by norm_num⟩, p := 171697, hp := Block15616.hp171697, r := 40469, t := 49808, hrt := by decide, hc1 := Block15616.hc1171697, hpExp := Block15616.hpExp171697, ht := by decide },
  { original := ⟨15736, by norm_num⟩, p := 171719, hp := Block15616.hp171719, r := 11319, t := 30624, hrt := by decide, hc1 := Block15616.hc1171719, hpExp := Block15616.hpExp171719, ht := by decide },
  { original := ⟨15737, by norm_num⟩, p := 171719, hp := Block15616.hp171719, r := 98097, t := 117351, hrt := by decide, hc1 := Block15616.hc1171719, hpExp := Block15616.hpExp171719, ht := by decide },
  { original := ⟨15738, by norm_num⟩, p := 171719, hp := Block15616.hp171719, r := 136659, t := 23744, hrt := by decide, hc1 := Block15616.hc1171719, hpExp := Block15616.hpExp171719, ht := by decide },
  { original := ⟨15739, by norm_num⟩, p := 171733, hp := Block15616.hp171733, r := 23679, t := 132479, hrt := by decide, hc1 := Block15616.hc1171733, hpExp := Block15616.hpExp171733, ht := by decide },
  { original := ⟨15740, by norm_num⟩, p := 171733, hp := Block15616.hp171733, r := 33642, t := 39960, hrt := by decide, hc1 := Block15616.hc1171733, hpExp := Block15616.hpExp171733, ht := by decide },
  { original := ⟨15741, by norm_num⟩, p := 171733, hp := Block15616.hp171733, r := 93809, t := 171027, hrt := by decide, hc1 := Block15616.hc1171733, hpExp := Block15616.hpExp171733, ht := by decide },
  { original := ⟨15742, by norm_num⟩, p := 171757, hp := Block15616.hp171757, r := 3022, t := 147387, hrt := by decide, hc1 := Block15616.hc1171757, hpExp := Block15616.hpExp171757, ht := by decide },
  { original := ⟨15743, by norm_num⟩, p := 171761, hp := Block15616.hp171761, r := 77607, t := 151057, hrt := by decide, hc1 := Block15616.hc1171761, hpExp := Block15616.hpExp171761, ht := by decide },
  { original := ⟨15744, by norm_num⟩, p := 171763, hp := Block15616.hp171763, r := 128249, t := 36062, hrt := by decide, hc1 := Block15616.hc1171763, hpExp := Block15616.hpExp171763, ht := by decide },
  { original := ⟨15745, by norm_num⟩, p := 171793, hp := Block15616.hp171793, r := 27949, t := 124426, hrt := by decide, hc1 := Block15616.hc1171793, hpExp := Block15616.hpExp171793, ht := by decide },
  { original := ⟨15746, by norm_num⟩, p := 171803, hp := Block15616.hp171803, r := 330, t := 21539, hrt := by decide, hc1 := Block15616.hc1171803, hpExp := Block15616.hpExp171803, ht := by decide },
  { original := ⟨15747, by norm_num⟩, p := 171811, hp := Block15616.hp171811, r := 82264, t := 133761, hrt := by decide, hc1 := Block15616.hc1171811, hpExp := Block15616.hpExp171811, ht := by decide },
  { original := ⟨15748, by norm_num⟩, p := 171869, hp := Block15616.hp171869, r := 23194, t := 156197, hrt := by decide, hc1 := Block15616.hc1171869, hpExp := Block15616.hpExp171869, ht := by decide },
  { original := ⟨15749, by norm_num⟩, p := 171877, hp := Block15616.hp171877, r := 77316, t := 98109, hrt := by decide, hc1 := Block15616.hc1171877, hpExp := Block15616.hpExp171877, ht := by decide },
  { original := ⟨15750, by norm_num⟩, p := 171881, hp := Block15616.hp171881, r := 57773, t := 15722, hrt := by decide, hc1 := Block15616.hc1171881, hpExp := Block15616.hpExp171881, ht := by decide },
  { original := ⟨15751, by norm_num⟩, p := 171881, hp := Block15616.hp171881, r := 116144, t := 112870, hrt := by decide, hc1 := Block15616.hc1171881, hpExp := Block15616.hpExp171881, ht := by decide },
  { original := ⟨15752, by norm_num⟩, p := 171881, hp := Block15616.hp171881, r := 155615, t := 43289, hrt := by decide, hc1 := Block15616.hc1171881, hpExp := Block15616.hpExp171881, ht := by decide },
  { original := ⟨15753, by norm_num⟩, p := 171889, hp := Block15616.hp171889, r := 39041, t := 143825, hrt := by decide, hc1 := Block15616.hc1171889, hpExp := Block15616.hpExp171889, ht := by decide },
  { original := ⟨15754, by norm_num⟩, p := 171917, hp := Block15616.hp171917, r := 13640, t := 134235, hrt := by decide, hc1 := Block15616.hc1171917, hpExp := Block15616.hpExp171917, ht := by decide },
  { original := ⟨15755, by norm_num⟩, p := 171923, hp := Block15616.hp171923, r := 105080, t := 93975, hrt := by decide, hc1 := Block15616.hc1171923, hpExp := Block15616.hpExp171923, ht := by decide },
  { original := ⟨15756, by norm_num⟩, p := 171929, hp := Block15616.hp171929, r := 35541, t := 56861, hrt := by decide, hc1 := Block15616.hc1171929, hpExp := Block15616.hpExp171929, ht := by decide },
  { original := ⟨15757, by norm_num⟩, p := 172001, hp := Block15616.hp172001, r := 48250, t := 167395, hrt := by decide, hc1 := Block15616.hc1172001, hpExp := Block15616.hpExp172001, ht := by decide },
  { original := ⟨15758, by norm_num⟩, p := 172001, hp := Block15616.hp172001, r := 59108, t := 93811, hrt := by decide, hc1 := Block15616.hc1172001, hpExp := Block15616.hpExp172001, ht := by decide },
  { original := ⟨15759, by norm_num⟩, p := 172001, hp := Block15616.hp172001, r := 118801, t := 82796, hrt := by decide, hc1 := Block15616.hc1172001, hpExp := Block15616.hpExp172001, ht := by decide },
  { original := ⟨15760, by norm_num⟩, p := 172009, hp := Block15616.hp172009, r := 9743, t := 158756, hrt := by decide, hc1 := Block15616.hc1172009, hpExp := Block15616.hpExp172009, ht := by decide },
  { original := ⟨15761, by norm_num⟩, p := 172009, hp := Block15616.hp172009, r := 93852, t := 94218, hrt := by decide, hc1 := Block15616.hc1172009, hpExp := Block15616.hpExp172009, ht := by decide },
  { original := ⟨15762, by norm_num⟩, p := 172009, hp := Block15616.hp172009, r := 168484, t := 91044, hrt := by decide, hc1 := Block15616.hc1172009, hpExp := Block15616.hpExp172009, ht := by decide },
  { original := ⟨15763, by norm_num⟩, p := 172021, hp := Block15616.hp172021, r := 139143, t := 129694, hrt := by decide, hc1 := Block15616.hc1172021, hpExp := Block15616.hpExp172021, ht := by decide },
  { original := ⟨15764, by norm_num⟩, p := 172027, hp := Block15616.hp172027, r := 19868, t := 65322, hrt := by decide, hc1 := Block15616.hc1172027, hpExp := Block15616.hpExp172027, ht := by decide },
  { original := ⟨15765, by norm_num⟩, p := 172031, hp := Block15616.hp172031, r := 134627, t := 166974, hrt := by decide, hc1 := Block15616.hc1172031, hpExp := Block15616.hpExp172031, ht := by decide },
  { original := ⟨15766, by norm_num⟩, p := 172069, hp := Block15616.hp172069, r := 119455, t := 155929, hrt := by decide, hc1 := Block15616.hc1172069, hpExp := Block15616.hpExp172069, ht := by decide },
  { original := ⟨15767, by norm_num⟩, p := 172079, hp := Block15616.hp172079, r := 113916, t := 29301, hrt := by decide, hc1 := Block15616.hc1172079, hpExp := Block15616.hpExp172079, ht := by decide },
  { original := ⟨15768, by norm_num⟩, p := 172093, hp := Block15616.hp172093, r := 167981, t := 122479, hrt := by decide, hc1 := Block15616.hc1172093, hpExp := Block15616.hpExp172093, ht := by decide },
  { original := ⟨15769, by norm_num⟩, p := 172153, hp := Block15616.hp172153, r := 93102, t := 95808, hrt := by decide, hc1 := Block15616.hc1172153, hpExp := Block15616.hpExp172153, ht := by decide },
  { original := ⟨15770, by norm_num⟩, p := 172181, hp := Block15616.hp172181, r := 143420, t := 100601, hrt := by decide, hc1 := Block15616.hc1172181, hpExp := Block15616.hpExp172181, ht := by decide },
  { original := ⟨15771, by norm_num⟩, p := 172213, hp := Block15616.hp172213, r := 41800, t := 107925, hrt := by decide, hc1 := Block15616.hc1172213, hpExp := Block15616.hpExp172213, ht := by decide },
  { original := ⟨15772, by norm_num⟩, p := 172217, hp := Block15616.hp172217, r := 157307, t := 91206, hrt := by decide, hc1 := Block15616.hc1172217, hpExp := Block15616.hpExp172217, ht := by decide },
  { original := ⟨15773, by norm_num⟩, p := 172219, hp := Block15616.hp172219, r := 132447, t := 100112, hrt := by decide, hc1 := Block15616.hc1172219, hpExp := Block15616.hpExp172219, ht := by decide },
  { original := ⟨15774, by norm_num⟩, p := 172223, hp := Block15616.hp172223, r := 17055, t := 32207, hrt := by decide, hc1 := Block15616.hc1172223, hpExp := Block15616.hpExp172223, ht := by decide },
  { original := ⟨15775, by norm_num⟩, p := 172279, hp := Block15616.hp172279, r := 21705, t := 34848, hrt := by decide, hc1 := Block15616.hc1172279, hpExp := Block15616.hpExp172279, ht := by decide },
  { original := ⟨15776, by norm_num⟩, p := 172279, hp := Block15616.hp172279, r := 41331, t := 157901, hrt := by decide, hc1 := Block15616.hc1172279, hpExp := Block15616.hpExp172279, ht := by decide },
  { original := ⟨15777, by norm_num⟩, p := 172279, hp := Block15616.hp172279, r := 113104, t := 151809, hrt := by decide, hc1 := Block15616.hc1172279, hpExp := Block15616.hpExp172279, ht := by decide },
  { original := ⟨15778, by norm_num⟩, p := 172307, hp := Block15616.hp172307, r := 107262, t := 39576, hrt := by decide, hc1 := Block15616.hc1172307, hpExp := Block15616.hpExp172307, ht := by decide },
  { original := ⟨15779, by norm_num⟩, p := 172307, hp := Block15616.hp172307, r := 123973, t := 143626, hrt := by decide, hc1 := Block15616.hc1172307, hpExp := Block15616.hpExp172307, ht := by decide },
  { original := ⟨15780, by norm_num⟩, p := 172307, hp := Block15616.hp172307, r := 160400, t := 161412, hrt := by decide, hc1 := Block15616.hc1172307, hpExp := Block15616.hpExp172307, ht := by decide },
  { original := ⟨15781, by norm_num⟩, p := 172313, hp := Block15616.hp172313, r := 143557, t := 6608, hrt := by decide, hc1 := Block15616.hc1172313, hpExp := Block15616.hpExp172313, ht := by decide },
  { original := ⟨15782, by norm_num⟩, p := 172321, hp := Block15616.hp172321, r := 33397, t := 35333, hrt := by decide, hc1 := Block15616.hc1172321, hpExp := Block15616.hpExp172321, ht := by decide },
  { original := ⟨15783, by norm_num⟩, p := 172321, hp := Block15616.hp172321, r := 109073, t := 41452, hrt := by decide, hc1 := Block15616.hc1172321, hpExp := Block15616.hpExp172321, ht := by decide },
  { original := ⟨15784, by norm_num⟩, p := 172321, hp := Block15616.hp172321, r := 133725, t := 95536, hrt := by decide, hc1 := Block15616.hc1172321, hpExp := Block15616.hpExp172321, ht := by decide },
  { original := ⟨15785, by norm_num⟩, p := 172331, hp := Block15616.hp172331, r := 55769, t := 20709, hrt := by decide, hc1 := Block15616.hc1172331, hpExp := Block15616.hpExp172331, ht := by decide },
  { original := ⟨15786, by norm_num⟩, p := 172331, hp := Block15616.hp172331, r := 141977, t := 99700, hrt := by decide, hc1 := Block15616.hc1172331, hpExp := Block15616.hpExp172331, ht := by decide },
  { original := ⟨15787, by norm_num⟩, p := 172331, hp := Block15616.hp172331, r := 168742, t := 51922, hrt := by decide, hc1 := Block15616.hc1172331, hpExp := Block15616.hpExp172331, ht := by decide },
  { original := ⟨15788, by norm_num⟩, p := 172373, hp := Block15616.hp172373, r := 14725, t := 54721, hrt := by decide, hc1 := Block15616.hc1172373, hpExp := Block15616.hpExp172373, ht := by decide },
  { original := ⟨15789, by norm_num⟩, p := 172373, hp := Block15616.hp172373, r := 42435, t := 25705, hrt := by decide, hc1 := Block15616.hc1172373, hpExp := Block15616.hpExp172373, ht := by decide },
  { original := ⟨15790, by norm_num⟩, p := 172373, hp := Block15616.hp172373, r := 143397, t := 91947, hrt := by decide, hc1 := Block15616.hc1172373, hpExp := Block15616.hpExp172373, ht := by decide },
  { original := ⟨15791, by norm_num⟩, p := 172399, hp := Block15616.hp172399, r := 147618, t := 17076, hrt := by decide, hc1 := Block15616.hc1172399, hpExp := Block15616.hpExp172399, ht := by decide },
  { original := ⟨15792, by norm_num⟩, p := 172411, hp := Block15616.hp172411, r := 15690, t := 156172, hrt := by decide, hc1 := Block15616.hc1172411, hpExp := Block15616.hpExp172411, ht := by decide },
  { original := ⟨15793, by norm_num⟩, p := 172411, hp := Block15616.hp172411, r := 24591, t := 27640, hrt := by decide, hc1 := Block15616.hc1172411, hpExp := Block15616.hpExp172411, ht := by decide },
  { original := ⟨15794, by norm_num⟩, p := 172411, hp := Block15616.hp172411, r := 117142, t := 161010, hrt := by decide, hc1 := Block15616.hc1172411, hpExp := Block15616.hpExp172411, ht := by decide },
  { original := ⟨15795, by norm_num⟩, p := 172421, hp := Block15616.hp172421, r := 17672, t := 116135, hrt := by decide, hc1 := Block15616.hc1172421, hpExp := Block15616.hpExp172421, ht := by decide },
  { original := ⟨15796, by norm_num⟩, p := 172423, hp := Block15616.hp172423, r := 134031, t := 161225, hrt := by decide, hc1 := Block15616.hc1172423, hpExp := Block15616.hpExp172423, ht := by decide },
  { original := ⟨15797, by norm_num⟩, p := 172423, hp := Block15616.hp172423, r := 157717, t := 137439, hrt := by decide, hc1 := Block15616.hc1172423, hpExp := Block15616.hpExp172423, ht := by decide },
  { original := ⟨15798, by norm_num⟩, p := 172423, hp := Block15616.hp172423, r := 159617, t := 46182, hrt := by decide, hc1 := Block15616.hc1172423, hpExp := Block15616.hpExp172423, ht := by decide },
  { original := ⟨15799, by norm_num⟩, p := 172433, hp := Block15616.hp172433, r := 101896, t := 99697, hrt := by decide, hc1 := Block15616.hc1172433, hpExp := Block15616.hpExp172433, ht := by decide },
  { original := ⟨15800, by norm_num⟩, p := 172439, hp := Block15616.hp172439, r := 165082, t := 157862, hrt := by decide, hc1 := Block15616.hc1172439, hpExp := Block15616.hpExp172439, ht := by decide },
  { original := ⟨15801, by norm_num⟩, p := 172489, hp := Block15616.hp172489, r := 14144, t := 81687, hrt := by decide, hc1 := Block15616.hc1172489, hpExp := Block15616.hpExp172489, ht := by decide },
  { original := ⟨15802, by norm_num⟩, p := 172507, hp := Block15616.hp172507, r := 83151, t := 66657, hrt := by decide, hc1 := Block15616.hc1172507, hpExp := Block15616.hpExp172507, ht := by decide },
  { original := ⟨15803, by norm_num⟩, p := 172517, hp := Block15616.hp172517, r := 27037, t := 123005, hrt := by decide, hc1 := Block15616.hc1172517, hpExp := Block15616.hpExp172517, ht := by decide },
  { original := ⟨15804, by norm_num⟩, p := 172517, hp := Block15616.hp172517, r := 38643, t := 51092, hrt := by decide, hc1 := Block15616.hc1172517, hpExp := Block15616.hpExp172517, ht := by decide },
  { original := ⟨15805, by norm_num⟩, p := 172517, hp := Block15616.hp172517, r := 141320, t := 170937, hrt := by decide, hc1 := Block15616.hc1172517, hpExp := Block15616.hpExp172517, ht := by decide },
  { original := ⟨15806, by norm_num⟩, p := 172519, hp := Block15616.hp172519, r := 7486, t := 124418, hrt := by decide, hc1 := Block15616.hc1172519, hpExp := Block15616.hpExp172519, ht := by decide },
  { original := ⟨15807, by norm_num⟩, p := 172541, hp := Block15616.hp172541, r := 74635, t := 136075, hrt := by decide, hc1 := Block15616.hc1172541, hpExp := Block15616.hpExp172541, ht := by decide },
  { original := ⟨15808, by norm_num⟩, p := 172553, hp := Block15616.hp172553, r := 97500, t := 56717, hrt := by decide, hc1 := Block15616.hc1172553, hpExp := Block15616.hpExp172553, ht := by decide },
  { original := ⟨15809, by norm_num⟩, p := 172561, hp := Block15616.hp172561, r := 63720, t := 164024, hrt := by decide, hc1 := Block15616.hc1172561, hpExp := Block15616.hpExp172561, ht := by decide },
  { original := ⟨15810, by norm_num⟩, p := 172573, hp := Block15616.hp172573, r := 15317, t := 16567, hrt := by decide, hc1 := Block15616.hc1172573, hpExp := Block15616.hpExp172573, ht := by decide },
  { original := ⟨15811, by norm_num⟩, p := 172589, hp := Block15616.hp172589, r := 41553, t := 34198, hrt := by decide, hc1 := Block15616.hc1172589, hpExp := Block15616.hpExp172589, ht := by decide },
  { original := ⟨15812, by norm_num⟩, p := 172589, hp := Block15616.hp172589, r := 105154, t := 146736, hrt := by decide, hc1 := Block15616.hc1172589, hpExp := Block15616.hpExp172589, ht := by decide },
  { original := ⟨15813, by norm_num⟩, p := 172589, hp := Block15616.hp172589, r := 121772, t := 164244, hrt := by decide, hc1 := Block15616.hc1172589, hpExp := Block15616.hpExp172589, ht := by decide },
  { original := ⟨15814, by norm_num⟩, p := 172603, hp := Block15616.hp172603, r := 105462, t := 144921, hrt := by decide, hc1 := Block15616.hc1172603, hpExp := Block15616.hpExp172603, ht := by decide },
  { original := ⟨15815, by norm_num⟩, p := 172607, hp := Block15616.hp172607, r := 108011, t := 14432, hrt := by decide, hc1 := Block15616.hc1172607, hpExp := Block15616.hpExp172607, ht := by decide },
  { original := ⟨15816, by norm_num⟩, p := 172619, hp := Block15616.hp172619, r := 6447, t := 107535, hrt := by decide, hc1 := Block15616.hc1172619, hpExp := Block15616.hpExp172619, ht := by decide },
  { original := ⟨15817, by norm_num⟩, p := 172619, hp := Block15616.hp172619, r := 28288, t := 171472, hrt := by decide, hc1 := Block15616.hc1172619, hpExp := Block15616.hpExp172619, ht := by decide },
  { original := ⟨15818, by norm_num⟩, p := 172619, hp := Block15616.hp172619, r := 110725, t := 66231, hrt := by decide, hc1 := Block15616.hc1172619, hpExp := Block15616.hpExp172619, ht := by decide },
  { original := ⟨15819, by norm_num⟩, p := 172633, hp := Block15616.hp172633, r := 111302, t := 138580, hrt := by decide, hc1 := Block15616.hc1172633, hpExp := Block15616.hpExp172633, ht := by decide },
  { original := ⟨15820, by norm_num⟩, p := 172643, hp := Block15616.hp172643, r := 293, t := 38931, hrt := by decide, hc1 := Block15616.hc1172643, hpExp := Block15616.hpExp172643, ht := by decide },
  { original := ⟨15821, by norm_num⟩, p := 172657, hp := Block15616.hp172657, r := 82955, t := 23821, hrt := by decide, hc1 := Block15616.hc1172657, hpExp := Block15616.hpExp172657, ht := by decide },
  { original := ⟨15822, by norm_num⟩, p := 172673, hp := Block15616.hp172673, r := 137026, t := 76041, hrt := by decide, hc1 := Block15616.hc1172673, hpExp := Block15616.hpExp172673, ht := by decide },
  { original := ⟨15823, by norm_num⟩, p := 172681, hp := Block15616.hp172681, r := 40912, t := 134727, hrt := by decide, hc1 := Block15616.hc1172681, hpExp := Block15616.hpExp172681, ht := by decide },
  { original := ⟨15824, by norm_num⟩, p := 172687, hp := Block15616.hp172687, r := 166605, t := 26558, hrt := by decide, hc1 := Block15616.hc1172687, hpExp := Block15616.hpExp172687, ht := by decide },
  { original := ⟨15825, by norm_num⟩, p := 172709, hp := Block15616.hp172709, r := 161897, t := 36525, hrt := by decide, hc1 := Block15616.hc1172709, hpExp := Block15616.hpExp172709, ht := by decide },
  { original := ⟨15826, by norm_num⟩, p := 172717, hp := Block15616.hp172717, r := 10101, t := 33279, hrt := by decide, hc1 := Block15616.hc1172717, hpExp := Block15616.hpExp172717, ht := by decide },
  { original := ⟨15827, by norm_num⟩, p := 172717, hp := Block15616.hp172717, r := 18612, t := 130652, hrt := by decide, hc1 := Block15616.hc1172717, hpExp := Block15616.hpExp172717, ht := by decide },
  { original := ⟨15828, by norm_num⟩, p := 172717, hp := Block15616.hp172717, r := 51272, t := 8786, hrt := by decide, hc1 := Block15616.hc1172717, hpExp := Block15616.hpExp172717, ht := by decide },
  { original := ⟨15829, by norm_num⟩, p := 172741, hp := Block15616.hp172741, r := 15267, t := 99807, hrt := by decide, hc1 := Block15616.hc1172741, hpExp := Block15616.hpExp172741, ht := by decide },
  { original := ⟨15830, by norm_num⟩, p := 172751, hp := Block15616.hp172751, r := 46909, t := 156862, hrt := by decide, hc1 := Block15616.hc1172751, hpExp := Block15616.hpExp172751, ht := by decide },
  { original := ⟨15831, by norm_num⟩, p := 172759, hp := Block15616.hp172759, r := 43689, t := 13060, hrt := by decide, hc1 := Block15616.hc1172759, hpExp := Block15616.hpExp172759, ht := by decide },
  { original := ⟨15832, by norm_num⟩, p := 172759, hp := Block15616.hp172759, r := 44498, t := 95061, hrt := by decide, hc1 := Block15616.hc1172759, hpExp := Block15616.hpExp172759, ht := by decide },
  { original := ⟨15833, by norm_num⟩, p := 172759, hp := Block15616.hp172759, r := 70301, t := 64638, hrt := by decide, hc1 := Block15616.hc1172759, hpExp := Block15616.hpExp172759, ht := by decide },
  { original := ⟨15834, by norm_num⟩, p := 172787, hp := Block15616.hp172787, r := 57300, t := 144982, hrt := by decide, hc1 := Block15616.hc1172787, hpExp := Block15616.hpExp172787, ht := by decide },
  { original := ⟨15835, by norm_num⟩, p := 172787, hp := Block15616.hp172787, r := 142394, t := 69498, hrt := by decide, hc1 := Block15616.hc1172787, hpExp := Block15616.hpExp172787, ht := by decide },
  { original := ⟨15836, by norm_num⟩, p := 172787, hp := Block15616.hp172787, r := 149145, t := 131094, hrt := by decide, hc1 := Block15616.hc1172787, hpExp := Block15616.hpExp172787, ht := by decide },
  { original := ⟨15837, by norm_num⟩, p := 172801, hp := Block15616.hp172801, r := 147010, t := 25505, hrt := by decide, hc1 := Block15616.hc1172801, hpExp := Block15616.hpExp172801, ht := by decide },
  { original := ⟨15838, by norm_num⟩, p := 172829, hp := Block15616.hp172829, r := 32815, t := 122586, hrt := by decide, hc1 := Block15616.hc1172829, hpExp := Block15616.hpExp172829, ht := by decide },
  { original := ⟨15839, by norm_num⟩, p := 172829, hp := Block15616.hp172829, r := 60348, t := 62669, hrt := by decide, hc1 := Block15616.hc1172829, hpExp := Block15616.hpExp172829, ht := by decide },
  { original := ⟨15840, by norm_num⟩, p := 172829, hp := Block15616.hp172829, r := 144956, t := 160403, hrt := by decide, hc1 := Block15616.hc1172829, hpExp := Block15616.hpExp172829, ht := by decide },
  { original := ⟨15841, by norm_num⟩, p := 172853, hp := Block15616.hp172853, r := 157400, t := 13594, hrt := by decide, hc1 := Block15616.hc1172853, hpExp := Block15616.hpExp172853, ht := by decide },
  { original := ⟨15842, by norm_num⟩, p := 172859, hp := Block15616.hp172859, r := 146682, t := 61904, hrt := by decide, hc1 := Block15616.hc1172859, hpExp := Block15616.hpExp172859, ht := by decide },
  { original := ⟨15843, by norm_num⟩, p := 172867, hp := Block15616.hp172867, r := 40980, t := 45679, hrt := by decide, hc1 := Block15616.hc1172867, hpExp := Block15616.hpExp172867, ht := by decide },
  { original := ⟨15844, by norm_num⟩, p := 172871, hp := Block15616.hp172871, r := 126997, t := 71376, hrt := by decide, hc1 := Block15616.hc1172871, hpExp := Block15616.hpExp172871, ht := by decide },
  { original := ⟨15845, by norm_num⟩, p := 172877, hp := Block15616.hp172877, r := 121932, t := 107224, hrt := by decide, hc1 := Block15616.hc1172877, hpExp := Block15616.hpExp172877, ht := by decide },
  { original := ⟨15846, by norm_num⟩, p := 172883, hp := Block15616.hp172883, r := 151693, t := 11101, hrt := by decide, hc1 := Block15616.hc1172883, hpExp := Block15616.hpExp172883, ht := by decide },
  { original := ⟨15847, by norm_num⟩, p := 172933, hp := Block15616.hp172933, r := 9834, t := 76242, hrt := by decide, hc1 := Block15616.hc1172933, hpExp := Block15616.hpExp172933, ht := by decide },
  { original := ⟨15848, by norm_num⟩, p := 172969, hp := Block15616.hp172969, r := 78667, t := 59169, hrt := by decide, hc1 := Block15616.hc1172969, hpExp := Block15616.hpExp172969, ht := by decide },
  { original := ⟨15849, by norm_num⟩, p := 172969, hp := Block15616.hp172969, r := 105797, t := 74573, hrt := by decide, hc1 := Block15616.hc1172969, hpExp := Block15616.hpExp172969, ht := by decide },
  { original := ⟨15850, by norm_num⟩, p := 172969, hp := Block15616.hp172969, r := 129782, t := 39227, hrt := by decide, hc1 := Block15616.hc1172969, hpExp := Block15616.hpExp172969, ht := by decide },
  { original := ⟨15851, by norm_num⟩, p := 172987, hp := Block15616.hp172987, r := 114679, t := 11314, hrt := by decide, hc1 := Block15616.hc1172987, hpExp := Block15616.hpExp172987, ht := by decide },
  { original := ⟨15852, by norm_num⟩, p := 172993, hp := Block15616.hp172993, r := 24896, t := 157311, hrt := by decide, hc1 := Block15616.hc1172993, hpExp := Block15616.hpExp172993, ht := by decide },
  { original := ⟨15853, by norm_num⟩, p := 172993, hp := Block15616.hp172993, r := 80668, t := 93428, hrt := by decide, hc1 := Block15616.hc1172993, hpExp := Block15616.hpExp172993, ht := by decide },
  { original := ⟨15854, by norm_num⟩, p := 172993, hp := Block15616.hp172993, r := 117135, t := 95247, hrt := by decide, hc1 := Block15616.hc1172993, hpExp := Block15616.hpExp172993, ht := by decide },
  { original := ⟨15855, by norm_num⟩, p := 172999, hp := Block15616.hp172999, r := 39771, t := 156241, hrt := by decide, hc1 := Block15616.hc1172999, hpExp := Block15616.hpExp172999, ht := by decide },
  { original := ⟨15856, by norm_num⟩, p := 173021, hp := Block15616.hp173021, r := 140964, t := 31849, hrt := by decide, hc1 := Block15616.hc1173021, hpExp := Block15616.hpExp173021, ht := by decide },
  { original := ⟨15857, by norm_num⟩, p := 173023, hp := Block15616.hp173023, r := 25485, t := 88796, hrt := by decide, hc1 := Block15616.hc1173023, hpExp := Block15616.hpExp173023, ht := by decide },
  { original := ⟨15858, by norm_num⟩, p := 173023, hp := Block15616.hp173023, r := 87855, t := 9419, hrt := by decide, hc1 := Block15616.hc1173023, hpExp := Block15616.hpExp173023, ht := by decide },
  { original := ⟨15859, by norm_num⟩, p := 173023, hp := Block15616.hp173023, r := 110298, t := 74808, hrt := by decide, hc1 := Block15616.hc1173023, hpExp := Block15616.hpExp173023, ht := by decide },
  { original := ⟨15860, by norm_num⟩, p := 173039, hp := Block15616.hp173039, r := 81459, t := 89916, hrt := by decide, hc1 := Block15616.hc1173039, hpExp := Block15616.hpExp173039, ht := by decide },
  { original := ⟨15861, by norm_num⟩, p := 173053, hp := Block15616.hp173053, r := 137091, t := 52504, hrt := by decide, hc1 := Block15616.hc1173053, hpExp := Block15616.hpExp173053, ht := by decide },
  { original := ⟨15862, by norm_num⟩, p := 173059, hp := Block15616.hp173059, r := 131557, t := 134808, hrt := by decide, hc1 := Block15616.hc1173059, hpExp := Block15616.hpExp173059, ht := by decide },
  { original := ⟨15863, by norm_num⟩, p := 173081, hp := Block15616.hp173081, r := 72271, t := 59729, hrt := by decide, hc1 := Block15616.hc1173081, hpExp := Block15616.hpExp173081, ht := by decide },
  { original := ⟨15864, by norm_num⟩, p := 173081, hp := Block15616.hp173081, r := 81095, t := 164141, hrt := by decide, hc1 := Block15616.hc1173081, hpExp := Block15616.hpExp173081, ht := by decide },
  { original := ⟨15865, by norm_num⟩, p := 173081, hp := Block15616.hp173081, r := 168790, t := 122292, hrt := by decide, hc1 := Block15616.hc1173081, hpExp := Block15616.hpExp173081, ht := by decide },
  { original := ⟨15866, by norm_num⟩, p := 173099, hp := Block15616.hp173099, r := 7651, t := 126285, hrt := by decide, hc1 := Block15616.hc1173099, hpExp := Block15616.hpExp173099, ht := by decide },
  { original := ⟨15867, by norm_num⟩, p := 173099, hp := Block15616.hp173099, r := 7737, t := 63392, hrt := by decide, hc1 := Block15616.hc1173099, hpExp := Block15616.hpExp173099, ht := by decide },
  { original := ⟨15868, by norm_num⟩, p := 173099, hp := Block15616.hp173099, r := 46392, t := 156521, hrt := by decide, hc1 := Block15616.hc1173099, hpExp := Block15616.hpExp173099, ht := by decide },
  { original := ⟨15869, by norm_num⟩, p := 173137, hp := Block15616.hp173137, r := 128485, t := 20203, hrt := by decide, hc1 := Block15616.hc1173137, hpExp := Block15616.hpExp173137, ht := by decide },
  { original := ⟨15870, by norm_num⟩, p := 173141, hp := Block15616.hp173141, r := 54055, t := 138069, hrt := by decide, hc1 := Block15616.hc1173141, hpExp := Block15616.hpExp173141, ht := by decide },
  { original := ⟨15871, by norm_num⟩, p := 173141, hp := Block15616.hp173141, r := 120616, t := 70513, hrt := by decide, hc1 := Block15616.hc1173141, hpExp := Block15616.hpExp173141, ht := by decide },
  { original := ⟨15872, by norm_num⟩, p := 173141, hp := Block15616.hp173141, r := 126670, t := 137700, hrt := by decide, hc1 := Block15616.hc1173141, hpExp := Block15616.hpExp173141, ht := by decide },
  { original := ⟨15873, by norm_num⟩, p := 173149, hp := Block15616.hp173149, r := 92095, t := 133059, hrt := by decide, hc1 := Block15616.hc1173149, hpExp := Block15616.hpExp173149, ht := by decide },
  { original := ⟨15874, by norm_num⟩, p := 173149, hp := Block15616.hp173149, r := 139675, t := 9022, hrt := by decide, hc1 := Block15616.hc1173149, hpExp := Block15616.hpExp173149, ht := by decide },
  { original := ⟨15875, by norm_num⟩, p := 173149, hp := Block15616.hp173149, r := 169946, t := 31068, hrt := by decide, hc1 := Block15616.hc1173149, hpExp := Block15616.hpExp173149, ht := by decide },
  { original := ⟨15876, by norm_num⟩, p := 173183, hp := Block15616.hp173183, r := 109487, t := 109323, hrt := by decide, hc1 := Block15616.hc1173183, hpExp := Block15616.hpExp173183, ht := by decide },
  { original := ⟨15877, by norm_num⟩, p := 173189, hp := Block15616.hp173189, r := 32278, t := 33882, hrt := by decide, hc1 := Block15616.hc1173189, hpExp := Block15616.hpExp173189, ht := by decide },
  { original := ⟨15878, by norm_num⟩, p := 173191, hp := Block15616.hp173191, r := 79762, t := 25249, hrt := by decide, hc1 := Block15616.hc1173191, hpExp := Block15616.hpExp173191, ht := by decide },
  { original := ⟨15879, by norm_num⟩, p := 173207, hp := Block15616.hp173207, r := 64097, t := 69402, hrt := by decide, hc1 := Block15616.hc1173207, hpExp := Block15616.hpExp173207, ht := by decide },
  { original := ⟨15880, by norm_num⟩, p := 173207, hp := Block15616.hp173207, r := 73258, t := 53387, hrt := by decide, hc1 := Block15616.hc1173207, hpExp := Block15616.hpExp173207, ht := by decide },
  { original := ⟨15881, by norm_num⟩, p := 173207, hp := Block15616.hp173207, r := 97052, t := 50418, hrt := by decide, hc1 := Block15616.hc1173207, hpExp := Block15616.hpExp173207, ht := by decide },
  { original := ⟨15882, by norm_num⟩, p := 173209, hp := Block15616.hp173209, r := 61234, t := 109143, hrt := by decide, hc1 := Block15616.hc1173209, hpExp := Block15616.hpExp173209, ht := by decide },
  { original := ⟨15883, by norm_num⟩, p := 173249, hp := Block15616.hp173249, r := 95919, t := 43907, hrt := by decide, hc1 := Block15616.hc1173249, hpExp := Block15616.hpExp173249, ht := by decide },
  { original := ⟨15884, by norm_num⟩, p := 173263, hp := Block15616.hp173263, r := 79991, t := 25509, hrt := by decide, hc1 := Block15616.hc1173263, hpExp := Block15616.hpExp173263, ht := by decide },
  { original := ⟨15885, by norm_num⟩, p := 173263, hp := Block15616.hp173263, r := 81334, t := 96219, hrt := by decide, hc1 := Block15616.hc1173263, hpExp := Block15616.hpExp173263, ht := by decide },
  { original := ⟨15886, by norm_num⟩, p := 173263, hp := Block15616.hp173263, r := 142317, t := 51535, hrt := by decide, hc1 := Block15616.hc1173263, hpExp := Block15616.hpExp173263, ht := by decide },
  { original := ⟨15887, by norm_num⟩, p := 173267, hp := Block15616.hp173267, r := 10536, t := 151493, hrt := by decide, hc1 := Block15616.hc1173267, hpExp := Block15616.hpExp173267, ht := by decide },
  { original := ⟨15888, by norm_num⟩, p := 173273, hp := Block15616.hp173273, r := 164493, t := 131949, hrt := by decide, hc1 := Block15616.hc1173273, hpExp := Block15616.hpExp173273, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime15616 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert15616 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert15616_original : CertSeq 15616 cert15616 := by intro i; fin_cases i <;> rfl

theorem cert15616_rawRoot (i : Fin 256) : rawEval (cert15616 i).p (cert15616 i).r = 0 := by
  exact cert_rawRoot (cert15616 i)

@[simp] theorem prime15616_absNorm (i : Fin 256) :
    (prime15616 i).asIdeal.absNorm = (cert15616 i).p := by
  simp [prime15616]

@[simp] theorem prime15616_inertiaDeg (i : Fin 256) :
    (prime15616 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime15616]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert15616_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert15616_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime15616_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime15616_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
