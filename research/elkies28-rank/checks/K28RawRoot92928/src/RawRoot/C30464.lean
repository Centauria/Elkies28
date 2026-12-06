import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block30464
theorem hp357083 : Nat.Prime 357083 := by norm_num
theorem hc1357083 : (K28Cubic.c1 : ZMod 357083) ≠ 0 := by decide
theorem hpExp357083 : ¬ 357083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357103 : Nat.Prime 357103 := by norm_num
theorem hc1357103 : (K28Cubic.c1 : ZMod 357103) ≠ 0 := by decide
theorem hpExp357103 : ¬ 357103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357107 : Nat.Prime 357107 := by norm_num
theorem hc1357107 : (K28Cubic.c1 : ZMod 357107) ≠ 0 := by decide
theorem hpExp357107 : ¬ 357107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357109 : Nat.Prime 357109 := by norm_num
theorem hc1357109 : (K28Cubic.c1 : ZMod 357109) ≠ 0 := by decide
theorem hpExp357109 : ¬ 357109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357131 : Nat.Prime 357131 := by norm_num
theorem hc1357131 : (K28Cubic.c1 : ZMod 357131) ≠ 0 := by decide
theorem hpExp357131 : ¬ 357131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357169 : Nat.Prime 357169 := by norm_num
theorem hc1357169 : (K28Cubic.c1 : ZMod 357169) ≠ 0 := by decide
theorem hpExp357169 : ¬ 357169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357197 : Nat.Prime 357197 := by norm_num
theorem hc1357197 : (K28Cubic.c1 : ZMod 357197) ≠ 0 := by decide
theorem hpExp357197 : ¬ 357197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357199 : Nat.Prime 357199 := by norm_num
theorem hc1357199 : (K28Cubic.c1 : ZMod 357199) ≠ 0 := by decide
theorem hpExp357199 : ¬ 357199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357211 : Nat.Prime 357211 := by norm_num
theorem hc1357211 : (K28Cubic.c1 : ZMod 357211) ≠ 0 := by decide
theorem hpExp357211 : ¬ 357211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357239 : Nat.Prime 357239 := by norm_num
theorem hc1357239 : (K28Cubic.c1 : ZMod 357239) ≠ 0 := by decide
theorem hpExp357239 : ¬ 357239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357241 : Nat.Prime 357241 := by norm_num
theorem hc1357241 : (K28Cubic.c1 : ZMod 357241) ≠ 0 := by decide
theorem hpExp357241 : ¬ 357241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357263 : Nat.Prime 357263 := by norm_num
theorem hc1357263 : (K28Cubic.c1 : ZMod 357263) ≠ 0 := by decide
theorem hpExp357263 : ¬ 357263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357281 : Nat.Prime 357281 := by norm_num
theorem hc1357281 : (K28Cubic.c1 : ZMod 357281) ≠ 0 := by decide
theorem hpExp357281 : ¬ 357281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357293 : Nat.Prime 357293 := by norm_num
theorem hc1357293 : (K28Cubic.c1 : ZMod 357293) ≠ 0 := by decide
theorem hpExp357293 : ¬ 357293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357349 : Nat.Prime 357349 := by norm_num
theorem hc1357349 : (K28Cubic.c1 : ZMod 357349) ≠ 0 := by decide
theorem hpExp357349 : ¬ 357349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357353 : Nat.Prime 357353 := by norm_num
theorem hc1357353 : (K28Cubic.c1 : ZMod 357353) ≠ 0 := by decide
theorem hpExp357353 : ¬ 357353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357359 : Nat.Prime 357359 := by norm_num
theorem hc1357359 : (K28Cubic.c1 : ZMod 357359) ≠ 0 := by decide
theorem hpExp357359 : ¬ 357359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357389 : Nat.Prime 357389 := by norm_num
theorem hc1357389 : (K28Cubic.c1 : ZMod 357389) ≠ 0 := by decide
theorem hpExp357389 : ¬ 357389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357421 : Nat.Prime 357421 := by norm_num
theorem hc1357421 : (K28Cubic.c1 : ZMod 357421) ≠ 0 := by decide
theorem hpExp357421 : ¬ 357421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357437 : Nat.Prime 357437 := by norm_num
theorem hc1357437 : (K28Cubic.c1 : ZMod 357437) ≠ 0 := by decide
theorem hpExp357437 : ¬ 357437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357503 : Nat.Prime 357503 := by norm_num
theorem hc1357503 : (K28Cubic.c1 : ZMod 357503) ≠ 0 := by decide
theorem hpExp357503 : ¬ 357503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357509 : Nat.Prime 357509 := by norm_num
theorem hc1357509 : (K28Cubic.c1 : ZMod 357509) ≠ 0 := by decide
theorem hpExp357509 : ¬ 357509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357517 : Nat.Prime 357517 := by norm_num
theorem hc1357517 : (K28Cubic.c1 : ZMod 357517) ≠ 0 := by decide
theorem hpExp357517 : ¬ 357517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357551 : Nat.Prime 357551 := by norm_num
theorem hc1357551 : (K28Cubic.c1 : ZMod 357551) ≠ 0 := by decide
theorem hpExp357551 : ¬ 357551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357559 : Nat.Prime 357559 := by norm_num
theorem hc1357559 : (K28Cubic.c1 : ZMod 357559) ≠ 0 := by decide
theorem hpExp357559 : ¬ 357559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357563 : Nat.Prime 357563 := by norm_num
theorem hc1357563 : (K28Cubic.c1 : ZMod 357563) ≠ 0 := by decide
theorem hpExp357563 : ¬ 357563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357571 : Nat.Prime 357571 := by norm_num
theorem hc1357571 : (K28Cubic.c1 : ZMod 357571) ≠ 0 := by decide
theorem hpExp357571 : ¬ 357571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357583 : Nat.Prime 357583 := by norm_num
theorem hc1357583 : (K28Cubic.c1 : ZMod 357583) ≠ 0 := by decide
theorem hpExp357583 : ¬ 357583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357587 : Nat.Prime 357587 := by norm_num
theorem hc1357587 : (K28Cubic.c1 : ZMod 357587) ≠ 0 := by decide
theorem hpExp357587 : ¬ 357587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357593 : Nat.Prime 357593 := by norm_num
theorem hc1357593 : (K28Cubic.c1 : ZMod 357593) ≠ 0 := by decide
theorem hpExp357593 : ¬ 357593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357611 : Nat.Prime 357611 := by norm_num
theorem hc1357611 : (K28Cubic.c1 : ZMod 357611) ≠ 0 := by decide
theorem hpExp357611 : ¬ 357611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357619 : Nat.Prime 357619 := by norm_num
theorem hc1357619 : (K28Cubic.c1 : ZMod 357619) ≠ 0 := by decide
theorem hpExp357619 : ¬ 357619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357659 : Nat.Prime 357659 := by norm_num
theorem hc1357659 : (K28Cubic.c1 : ZMod 357659) ≠ 0 := by decide
theorem hpExp357659 : ¬ 357659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357661 : Nat.Prime 357661 := by norm_num
theorem hc1357661 : (K28Cubic.c1 : ZMod 357661) ≠ 0 := by decide
theorem hpExp357661 : ¬ 357661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357667 : Nat.Prime 357667 := by norm_num
theorem hc1357667 : (K28Cubic.c1 : ZMod 357667) ≠ 0 := by decide
theorem hpExp357667 : ¬ 357667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357671 : Nat.Prime 357671 := by norm_num
theorem hc1357671 : (K28Cubic.c1 : ZMod 357671) ≠ 0 := by decide
theorem hpExp357671 : ¬ 357671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357683 : Nat.Prime 357683 := by norm_num
theorem hc1357683 : (K28Cubic.c1 : ZMod 357683) ≠ 0 := by decide
theorem hpExp357683 : ¬ 357683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357689 : Nat.Prime 357689 := by norm_num
theorem hc1357689 : (K28Cubic.c1 : ZMod 357689) ≠ 0 := by decide
theorem hpExp357689 : ¬ 357689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357727 : Nat.Prime 357727 := by norm_num
theorem hc1357727 : (K28Cubic.c1 : ZMod 357727) ≠ 0 := by decide
theorem hpExp357727 : ¬ 357727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357733 : Nat.Prime 357733 := by norm_num
theorem hc1357733 : (K28Cubic.c1 : ZMod 357733) ≠ 0 := by decide
theorem hpExp357733 : ¬ 357733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357737 : Nat.Prime 357737 := by norm_num
theorem hc1357737 : (K28Cubic.c1 : ZMod 357737) ≠ 0 := by decide
theorem hpExp357737 : ¬ 357737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357767 : Nat.Prime 357767 := by norm_num
theorem hc1357767 : (K28Cubic.c1 : ZMod 357767) ≠ 0 := by decide
theorem hpExp357767 : ¬ 357767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357781 : Nat.Prime 357781 := by norm_num
theorem hc1357781 : (K28Cubic.c1 : ZMod 357781) ≠ 0 := by decide
theorem hpExp357781 : ¬ 357781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357787 : Nat.Prime 357787 := by norm_num
theorem hc1357787 : (K28Cubic.c1 : ZMod 357787) ≠ 0 := by decide
theorem hpExp357787 : ¬ 357787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357793 : Nat.Prime 357793 := by norm_num
theorem hc1357793 : (K28Cubic.c1 : ZMod 357793) ≠ 0 := by decide
theorem hpExp357793 : ¬ 357793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357809 : Nat.Prime 357809 := by norm_num
theorem hc1357809 : (K28Cubic.c1 : ZMod 357809) ≠ 0 := by decide
theorem hpExp357809 : ¬ 357809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357823 : Nat.Prime 357823 := by norm_num
theorem hc1357823 : (K28Cubic.c1 : ZMod 357823) ≠ 0 := by decide
theorem hpExp357823 : ¬ 357823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357829 : Nat.Prime 357829 := by norm_num
theorem hc1357829 : (K28Cubic.c1 : ZMod 357829) ≠ 0 := by decide
theorem hpExp357829 : ¬ 357829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357839 : Nat.Prime 357839 := by norm_num
theorem hc1357839 : (K28Cubic.c1 : ZMod 357839) ≠ 0 := by decide
theorem hpExp357839 : ¬ 357839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357859 : Nat.Prime 357859 := by norm_num
theorem hc1357859 : (K28Cubic.c1 : ZMod 357859) ≠ 0 := by decide
theorem hpExp357859 : ¬ 357859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357983 : Nat.Prime 357983 := by norm_num
theorem hc1357983 : (K28Cubic.c1 : ZMod 357983) ≠ 0 := by decide
theorem hpExp357983 : ¬ 357983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358069 : Nat.Prime 358069 := by norm_num
theorem hc1358069 : (K28Cubic.c1 : ZMod 358069) ≠ 0 := by decide
theorem hpExp358069 : ¬ 358069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358073 : Nat.Prime 358073 := by norm_num
theorem hc1358073 : (K28Cubic.c1 : ZMod 358073) ≠ 0 := by decide
theorem hpExp358073 : ¬ 358073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358079 : Nat.Prime 358079 := by norm_num
theorem hc1358079 : (K28Cubic.c1 : ZMod 358079) ≠ 0 := by decide
theorem hpExp358079 : ¬ 358079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358103 : Nat.Prime 358103 := by norm_num
theorem hc1358103 : (K28Cubic.c1 : ZMod 358103) ≠ 0 := by decide
theorem hpExp358103 : ¬ 358103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358109 : Nat.Prime 358109 := by norm_num
theorem hc1358109 : (K28Cubic.c1 : ZMod 358109) ≠ 0 := by decide
theorem hpExp358109 : ¬ 358109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358153 : Nat.Prime 358153 := by norm_num
theorem hc1358153 : (K28Cubic.c1 : ZMod 358153) ≠ 0 := by decide
theorem hpExp358153 : ¬ 358153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358157 : Nat.Prime 358157 := by norm_num
theorem hc1358157 : (K28Cubic.c1 : ZMod 358157) ≠ 0 := by decide
theorem hpExp358157 : ¬ 358157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358159 : Nat.Prime 358159 := by norm_num
theorem hc1358159 : (K28Cubic.c1 : ZMod 358159) ≠ 0 := by decide
theorem hpExp358159 : ¬ 358159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358181 : Nat.Prime 358181 := by norm_num
theorem hc1358181 : (K28Cubic.c1 : ZMod 358181) ≠ 0 := by decide
theorem hpExp358181 : ¬ 358181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358201 : Nat.Prime 358201 := by norm_num
theorem hc1358201 : (K28Cubic.c1 : ZMod 358201) ≠ 0 := by decide
theorem hpExp358201 : ¬ 358201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358213 : Nat.Prime 358213 := by norm_num
theorem hc1358213 : (K28Cubic.c1 : ZMod 358213) ≠ 0 := by decide
theorem hpExp358213 : ¬ 358213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358219 : Nat.Prime 358219 := by norm_num
theorem hc1358219 : (K28Cubic.c1 : ZMod 358219) ≠ 0 := by decide
theorem hpExp358219 : ¬ 358219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358223 : Nat.Prime 358223 := by norm_num
theorem hc1358223 : (K28Cubic.c1 : ZMod 358223) ≠ 0 := by decide
theorem hpExp358223 : ¬ 358223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358229 : Nat.Prime 358229 := by norm_num
theorem hc1358229 : (K28Cubic.c1 : ZMod 358229) ≠ 0 := by decide
theorem hpExp358229 : ¬ 358229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358243 : Nat.Prime 358243 := by norm_num
theorem hc1358243 : (K28Cubic.c1 : ZMod 358243) ≠ 0 := by decide
theorem hpExp358243 : ¬ 358243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358277 : Nat.Prime 358277 := by norm_num
theorem hc1358277 : (K28Cubic.c1 : ZMod 358277) ≠ 0 := by decide
theorem hpExp358277 : ¬ 358277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358289 : Nat.Prime 358289 := by norm_num
theorem hc1358289 : (K28Cubic.c1 : ZMod 358289) ≠ 0 := by decide
theorem hpExp358289 : ¬ 358289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358291 : Nat.Prime 358291 := by norm_num
theorem hc1358291 : (K28Cubic.c1 : ZMod 358291) ≠ 0 := by decide
theorem hpExp358291 : ¬ 358291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358297 : Nat.Prime 358297 := by norm_num
theorem hc1358297 : (K28Cubic.c1 : ZMod 358297) ≠ 0 := by decide
theorem hpExp358297 : ¬ 358297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358301 : Nat.Prime 358301 := by norm_num
theorem hc1358301 : (K28Cubic.c1 : ZMod 358301) ≠ 0 := by decide
theorem hpExp358301 : ¬ 358301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358327 : Nat.Prime 358327 := by norm_num
theorem hc1358327 : (K28Cubic.c1 : ZMod 358327) ≠ 0 := by decide
theorem hpExp358327 : ¬ 358327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358331 : Nat.Prime 358331 := by norm_num
theorem hc1358331 : (K28Cubic.c1 : ZMod 358331) ≠ 0 := by decide
theorem hpExp358331 : ¬ 358331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358373 : Nat.Prime 358373 := by norm_num
theorem hc1358373 : (K28Cubic.c1 : ZMod 358373) ≠ 0 := by decide
theorem hpExp358373 : ¬ 358373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358429 : Nat.Prime 358429 := by norm_num
theorem hc1358429 : (K28Cubic.c1 : ZMod 358429) ≠ 0 := by decide
theorem hpExp358429 : ¬ 358429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358441 : Nat.Prime 358441 := by norm_num
theorem hc1358441 : (K28Cubic.c1 : ZMod 358441) ≠ 0 := by decide
theorem hpExp358441 : ¬ 358441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358471 : Nat.Prime 358471 := by norm_num
theorem hc1358471 : (K28Cubic.c1 : ZMod 358471) ≠ 0 := by decide
theorem hpExp358471 : ¬ 358471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358483 : Nat.Prime 358483 := by norm_num
theorem hc1358483 : (K28Cubic.c1 : ZMod 358483) ≠ 0 := by decide
theorem hpExp358483 : ¬ 358483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358487 : Nat.Prime 358487 := by norm_num
theorem hc1358487 : (K28Cubic.c1 : ZMod 358487) ≠ 0 := by decide
theorem hpExp358487 : ¬ 358487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358499 : Nat.Prime 358499 := by norm_num
theorem hc1358499 : (K28Cubic.c1 : ZMod 358499) ≠ 0 := by decide
theorem hpExp358499 : ¬ 358499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358531 : Nat.Prime 358531 := by norm_num
theorem hc1358531 : (K28Cubic.c1 : ZMod 358531) ≠ 0 := by decide
theorem hpExp358531 : ¬ 358531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358571 : Nat.Prime 358571 := by norm_num
theorem hc1358571 : (K28Cubic.c1 : ZMod 358571) ≠ 0 := by decide
theorem hpExp358571 : ¬ 358571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358573 : Nat.Prime 358573 := by norm_num
theorem hc1358573 : (K28Cubic.c1 : ZMod 358573) ≠ 0 := by decide
theorem hpExp358573 : ¬ 358573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358591 : Nat.Prime 358591 := by norm_num
theorem hc1358591 : (K28Cubic.c1 : ZMod 358591) ≠ 0 := by decide
theorem hpExp358591 : ¬ 358591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358597 : Nat.Prime 358597 := by norm_num
theorem hc1358597 : (K28Cubic.c1 : ZMod 358597) ≠ 0 := by decide
theorem hpExp358597 : ¬ 358597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358607 : Nat.Prime 358607 := by norm_num
theorem hc1358607 : (K28Cubic.c1 : ZMod 358607) ≠ 0 := by decide
theorem hpExp358607 : ¬ 358607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358613 : Nat.Prime 358613 := by norm_num
theorem hc1358613 : (K28Cubic.c1 : ZMod 358613) ≠ 0 := by decide
theorem hpExp358613 : ¬ 358613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358637 : Nat.Prime 358637 := by norm_num
theorem hc1358637 : (K28Cubic.c1 : ZMod 358637) ≠ 0 := by decide
theorem hpExp358637 : ¬ 358637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358667 : Nat.Prime 358667 := by norm_num
theorem hc1358667 : (K28Cubic.c1 : ZMod 358667) ≠ 0 := by decide
theorem hpExp358667 : ¬ 358667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358669 : Nat.Prime 358669 := by norm_num
theorem hc1358669 : (K28Cubic.c1 : ZMod 358669) ≠ 0 := by decide
theorem hpExp358669 : ¬ 358669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358681 : Nat.Prime 358681 := by norm_num
theorem hc1358681 : (K28Cubic.c1 : ZMod 358681) ≠ 0 := by decide
theorem hpExp358681 : ¬ 358681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358691 : Nat.Prime 358691 := by norm_num
theorem hc1358691 : (K28Cubic.c1 : ZMod 358691) ≠ 0 := by decide
theorem hpExp358691 : ¬ 358691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358703 : Nat.Prime 358703 := by norm_num
theorem hc1358703 : (K28Cubic.c1 : ZMod 358703) ≠ 0 := by decide
theorem hpExp358703 : ¬ 358703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358711 : Nat.Prime 358711 := by norm_num
theorem hc1358711 : (K28Cubic.c1 : ZMod 358711) ≠ 0 := by decide
theorem hpExp358711 : ¬ 358711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358723 : Nat.Prime 358723 := by norm_num
theorem hc1358723 : (K28Cubic.c1 : ZMod 358723) ≠ 0 := by decide
theorem hpExp358723 : ¬ 358723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358733 : Nat.Prime 358733 := by norm_num
theorem hc1358733 : (K28Cubic.c1 : ZMod 358733) ≠ 0 := by decide
theorem hpExp358733 : ¬ 358733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358747 : Nat.Prime 358747 := by norm_num
theorem hc1358747 : (K28Cubic.c1 : ZMod 358747) ≠ 0 := by decide
theorem hpExp358747 : ¬ 358747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358769 : Nat.Prime 358769 := by norm_num
theorem hc1358769 : (K28Cubic.c1 : ZMod 358769) ≠ 0 := by decide
theorem hpExp358769 : ¬ 358769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358783 : Nat.Prime 358783 := by norm_num
theorem hc1358783 : (K28Cubic.c1 : ZMod 358783) ≠ 0 := by decide
theorem hpExp358783 : ¬ 358783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358793 : Nat.Prime 358793 := by norm_num
theorem hc1358793 : (K28Cubic.c1 : ZMod 358793) ≠ 0 := by decide
theorem hpExp358793 : ¬ 358793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358811 : Nat.Prime 358811 := by norm_num
theorem hc1358811 : (K28Cubic.c1 : ZMod 358811) ≠ 0 := by decide
theorem hpExp358811 : ¬ 358811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358829 : Nat.Prime 358829 := by norm_num
theorem hc1358829 : (K28Cubic.c1 : ZMod 358829) ≠ 0 := by decide
theorem hpExp358829 : ¬ 358829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358847 : Nat.Prime 358847 := by norm_num
theorem hc1358847 : (K28Cubic.c1 : ZMod 358847) ≠ 0 := by decide
theorem hpExp358847 : ¬ 358847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358867 : Nat.Prime 358867 := by norm_num
theorem hc1358867 : (K28Cubic.c1 : ZMod 358867) ≠ 0 := by decide
theorem hpExp358867 : ¬ 358867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358877 : Nat.Prime 358877 := by norm_num
theorem hc1358877 : (K28Cubic.c1 : ZMod 358877) ≠ 0 := by decide
theorem hpExp358877 : ¬ 358877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358879 : Nat.Prime 358879 := by norm_num
theorem hc1358879 : (K28Cubic.c1 : ZMod 358879) ≠ 0 := by decide
theorem hpExp358879 : ¬ 358879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358903 : Nat.Prime 358903 := by norm_num
theorem hc1358903 : (K28Cubic.c1 : ZMod 358903) ≠ 0 := by decide
theorem hpExp358903 : ¬ 358903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358907 : Nat.Prime 358907 := by norm_num
theorem hc1358907 : (K28Cubic.c1 : ZMod 358907) ≠ 0 := by decide
theorem hpExp358907 : ¬ 358907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358909 : Nat.Prime 358909 := by norm_num
theorem hc1358909 : (K28Cubic.c1 : ZMod 358909) ≠ 0 := by decide
theorem hpExp358909 : ¬ 358909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358931 : Nat.Prime 358931 := by norm_num
theorem hc1358931 : (K28Cubic.c1 : ZMod 358931) ≠ 0 := by decide
theorem hpExp358931 : ¬ 358931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358951 : Nat.Prime 358951 := by norm_num
theorem hc1358951 : (K28Cubic.c1 : ZMod 358951) ≠ 0 := by decide
theorem hpExp358951 : ¬ 358951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358973 : Nat.Prime 358973 := by norm_num
theorem hc1358973 : (K28Cubic.c1 : ZMod 358973) ≠ 0 := by decide
theorem hpExp358973 : ¬ 358973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358993 : Nat.Prime 358993 := by norm_num
theorem hc1358993 : (K28Cubic.c1 : ZMod 358993) ≠ 0 := by decide
theorem hpExp358993 : ¬ 358993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp358999 : Nat.Prime 358999 := by norm_num
theorem hc1358999 : (K28Cubic.c1 : ZMod 358999) ≠ 0 := by decide
theorem hpExp358999 : ¬ 358999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 358999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359017 : Nat.Prime 359017 := by norm_num
theorem hc1359017 : (K28Cubic.c1 : ZMod 359017) ≠ 0 := by decide
theorem hpExp359017 : ¬ 359017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359027 : Nat.Prime 359027 := by norm_num
theorem hc1359027 : (K28Cubic.c1 : ZMod 359027) ≠ 0 := by decide
theorem hpExp359027 : ¬ 359027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359063 : Nat.Prime 359063 := by norm_num
theorem hc1359063 : (K28Cubic.c1 : ZMod 359063) ≠ 0 := by decide
theorem hpExp359063 : ¬ 359063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359069 : Nat.Prime 359069 := by norm_num
theorem hc1359069 : (K28Cubic.c1 : ZMod 359069) ≠ 0 := by decide
theorem hpExp359069 : ¬ 359069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359129 : Nat.Prime 359129 := by norm_num
theorem hc1359129 : (K28Cubic.c1 : ZMod 359129) ≠ 0 := by decide
theorem hpExp359129 : ¬ 359129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359167 : Nat.Prime 359167 := by norm_num
theorem hc1359167 : (K28Cubic.c1 : ZMod 359167) ≠ 0 := by decide
theorem hpExp359167 : ¬ 359167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359171 : Nat.Prime 359171 := by norm_num
theorem hc1359171 : (K28Cubic.c1 : ZMod 359171) ≠ 0 := by decide
theorem hpExp359171 : ¬ 359171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359207 : Nat.Prime 359207 := by norm_num
theorem hc1359207 : (K28Cubic.c1 : ZMod 359207) ≠ 0 := by decide
theorem hpExp359207 : ¬ 359207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359209 : Nat.Prime 359209 := by norm_num
theorem hc1359209 : (K28Cubic.c1 : ZMod 359209) ≠ 0 := by decide
theorem hpExp359209 : ¬ 359209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359231 : Nat.Prime 359231 := by norm_num
theorem hc1359231 : (K28Cubic.c1 : ZMod 359231) ≠ 0 := by decide
theorem hpExp359231 : ¬ 359231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359243 : Nat.Prime 359243 := by norm_num
theorem hc1359243 : (K28Cubic.c1 : ZMod 359243) ≠ 0 := by decide
theorem hpExp359243 : ¬ 359243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359263 : Nat.Prime 359263 := by norm_num
theorem hc1359263 : (K28Cubic.c1 : ZMod 359263) ≠ 0 := by decide
theorem hpExp359263 : ¬ 359263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359279 : Nat.Prime 359279 := by norm_num
theorem hc1359279 : (K28Cubic.c1 : ZMod 359279) ≠ 0 := by decide
theorem hpExp359279 : ¬ 359279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359291 : Nat.Prime 359291 := by norm_num
theorem hc1359291 : (K28Cubic.c1 : ZMod 359291) ≠ 0 := by decide
theorem hpExp359291 : ¬ 359291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359297 : Nat.Prime 359297 := by norm_num
theorem hc1359297 : (K28Cubic.c1 : ZMod 359297) ≠ 0 := by decide
theorem hpExp359297 : ¬ 359297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359311 : Nat.Prime 359311 := by norm_num
theorem hc1359311 : (K28Cubic.c1 : ZMod 359311) ≠ 0 := by decide
theorem hpExp359311 : ¬ 359311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359323 : Nat.Prime 359323 := by norm_num
theorem hc1359323 : (K28Cubic.c1 : ZMod 359323) ≠ 0 := by decide
theorem hpExp359323 : ¬ 359323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359353 : Nat.Prime 359353 := by norm_num
theorem hc1359353 : (K28Cubic.c1 : ZMod 359353) ≠ 0 := by decide
theorem hpExp359353 : ¬ 359353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359377 : Nat.Prime 359377 := by norm_num
theorem hc1359377 : (K28Cubic.c1 : ZMod 359377) ≠ 0 := by decide
theorem hpExp359377 : ¬ 359377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359389 : Nat.Prime 359389 := by norm_num
theorem hc1359389 : (K28Cubic.c1 : ZMod 359389) ≠ 0 := by decide
theorem hpExp359389 : ¬ 359389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359407 : Nat.Prime 359407 := by norm_num
theorem hc1359407 : (K28Cubic.c1 : ZMod 359407) ≠ 0 := by decide
theorem hpExp359407 : ¬ 359407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359417 : Nat.Prime 359417 := by norm_num
theorem hc1359417 : (K28Cubic.c1 : ZMod 359417) ≠ 0 := by decide
theorem hpExp359417 : ¬ 359417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359449 : Nat.Prime 359449 := by norm_num
theorem hc1359449 : (K28Cubic.c1 : ZMod 359449) ≠ 0 := by decide
theorem hpExp359449 : ¬ 359449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359477 : Nat.Prime 359477 := by norm_num
theorem hc1359477 : (K28Cubic.c1 : ZMod 359477) ≠ 0 := by decide
theorem hpExp359477 : ¬ 359477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359479 : Nat.Prime 359479 := by norm_num
theorem hc1359479 : (K28Cubic.c1 : ZMod 359479) ≠ 0 := by decide
theorem hpExp359479 : ¬ 359479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359509 : Nat.Prime 359509 := by norm_num
theorem hc1359509 : (K28Cubic.c1 : ZMod 359509) ≠ 0 := by decide
theorem hpExp359509 : ¬ 359509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359539 : Nat.Prime 359539 := by norm_num
theorem hc1359539 : (K28Cubic.c1 : ZMod 359539) ≠ 0 := by decide
theorem hpExp359539 : ¬ 359539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359549 : Nat.Prime 359549 := by norm_num
theorem hc1359549 : (K28Cubic.c1 : ZMod 359549) ≠ 0 := by decide
theorem hpExp359549 : ¬ 359549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359561 : Nat.Prime 359561 := by norm_num
theorem hc1359561 : (K28Cubic.c1 : ZMod 359561) ≠ 0 := by decide
theorem hpExp359561 : ¬ 359561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359563 : Nat.Prime 359563 := by norm_num
theorem hc1359563 : (K28Cubic.c1 : ZMod 359563) ≠ 0 := by decide
theorem hpExp359563 : ¬ 359563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359581 : Nat.Prime 359581 := by norm_num
theorem hc1359581 : (K28Cubic.c1 : ZMod 359581) ≠ 0 := by decide
theorem hpExp359581 : ¬ 359581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359641 : Nat.Prime 359641 := by norm_num
theorem hc1359641 : (K28Cubic.c1 : ZMod 359641) ≠ 0 := by decide
theorem hpExp359641 : ¬ 359641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359657 : Nat.Prime 359657 := by norm_num
theorem hc1359657 : (K28Cubic.c1 : ZMod 359657) ≠ 0 := by decide
theorem hpExp359657 : ¬ 359657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359663 : Nat.Prime 359663 := by norm_num
theorem hc1359663 : (K28Cubic.c1 : ZMod 359663) ≠ 0 := by decide
theorem hpExp359663 : ¬ 359663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359713 : Nat.Prime 359713 := by norm_num
theorem hc1359713 : (K28Cubic.c1 : ZMod 359713) ≠ 0 := by decide
theorem hpExp359713 : ¬ 359713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359731 : Nat.Prime 359731 := by norm_num
theorem hc1359731 : (K28Cubic.c1 : ZMod 359731) ≠ 0 := by decide
theorem hpExp359731 : ¬ 359731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359747 : Nat.Prime 359747 := by norm_num
theorem hc1359747 : (K28Cubic.c1 : ZMod 359747) ≠ 0 := by decide
theorem hpExp359747 : ¬ 359747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359753 : Nat.Prime 359753 := by norm_num
theorem hc1359753 : (K28Cubic.c1 : ZMod 359753) ≠ 0 := by decide
theorem hpExp359753 : ¬ 359753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359761 : Nat.Prime 359761 := by norm_num
theorem hc1359761 : (K28Cubic.c1 : ZMod 359761) ≠ 0 := by decide
theorem hpExp359761 : ¬ 359761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359783 : Nat.Prime 359783 := by norm_num
theorem hc1359783 : (K28Cubic.c1 : ZMod 359783) ≠ 0 := by decide
theorem hpExp359783 : ¬ 359783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359837 : Nat.Prime 359837 := by norm_num
theorem hc1359837 : (K28Cubic.c1 : ZMod 359837) ≠ 0 := by decide
theorem hpExp359837 : ¬ 359837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359851 : Nat.Prime 359851 := by norm_num
theorem hc1359851 : (K28Cubic.c1 : ZMod 359851) ≠ 0 := by decide
theorem hpExp359851 : ¬ 359851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359869 : Nat.Prime 359869 := by norm_num
theorem hc1359869 : (K28Cubic.c1 : ZMod 359869) ≠ 0 := by decide
theorem hpExp359869 : ¬ 359869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359897 : Nat.Prime 359897 := by norm_num
theorem hc1359897 : (K28Cubic.c1 : ZMod 359897) ≠ 0 := by decide
theorem hpExp359897 : ¬ 359897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359911 : Nat.Prime 359911 := by norm_num
theorem hc1359911 : (K28Cubic.c1 : ZMod 359911) ≠ 0 := by decide
theorem hpExp359911 : ¬ 359911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359929 : Nat.Prime 359929 := by norm_num
theorem hc1359929 : (K28Cubic.c1 : ZMod 359929) ≠ 0 := by decide
theorem hpExp359929 : ¬ 359929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp359981 : Nat.Prime 359981 := by norm_num
theorem hc1359981 : (K28Cubic.c1 : ZMod 359981) ≠ 0 := by decide
theorem hpExp359981 : ¬ 359981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360007 : Nat.Prime 360007 := by norm_num
theorem hc1360007 : (K28Cubic.c1 : ZMod 360007) ≠ 0 := by decide
theorem hpExp360007 : ¬ 360007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360023 : Nat.Prime 360023 := by norm_num
theorem hc1360023 : (K28Cubic.c1 : ZMod 360023) ≠ 0 := by decide
theorem hpExp360023 : ¬ 360023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360037 : Nat.Prime 360037 := by norm_num
theorem hc1360037 : (K28Cubic.c1 : ZMod 360037) ≠ 0 := by decide
theorem hpExp360037 : ¬ 360037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360049 : Nat.Prime 360049 := by norm_num
theorem hc1360049 : (K28Cubic.c1 : ZMod 360049) ≠ 0 := by decide
theorem hpExp360049 : ¬ 360049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360071 : Nat.Prime 360071 := by norm_num
theorem hc1360071 : (K28Cubic.c1 : ZMod 360071) ≠ 0 := by decide
theorem hpExp360071 : ¬ 360071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360089 : Nat.Prime 360089 := by norm_num
theorem hc1360089 : (K28Cubic.c1 : ZMod 360089) ≠ 0 := by decide
theorem hpExp360089 : ¬ 360089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360091 : Nat.Prime 360091 := by norm_num
theorem hc1360091 : (K28Cubic.c1 : ZMod 360091) ≠ 0 := by decide
theorem hpExp360091 : ¬ 360091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360163 : Nat.Prime 360163 := by norm_num
theorem hc1360163 : (K28Cubic.c1 : ZMod 360163) ≠ 0 := by decide
theorem hpExp360163 : ¬ 360163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360167 : Nat.Prime 360167 := by norm_num
theorem hc1360167 : (K28Cubic.c1 : ZMod 360167) ≠ 0 := by decide
theorem hpExp360167 : ¬ 360167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block30464

/-- Raw-root certificates 30464 through 30719; original columns are stored explicitly. -/
def cert30464 : Fin 256 → RootCert := ![
  { original := ⟨30481, by norm_num⟩, p := 357083, hp := Block30464.hp357083, r := 186834, t := 208670, hrt := by decide, hc1 := Block30464.hc1357083, hpExp := Block30464.hpExp357083, ht := by decide },
  { original := ⟨30482, by norm_num⟩, p := 357103, hp := Block30464.hp357103, r := 154306, t := 123787, hrt := by decide, hc1 := Block30464.hc1357103, hpExp := Block30464.hpExp357103, ht := by decide },
  { original := ⟨30483, by norm_num⟩, p := 357107, hp := Block30464.hp357107, r := 327183, t := 104002, hrt := by decide, hc1 := Block30464.hc1357107, hpExp := Block30464.hpExp357107, ht := by decide },
  { original := ⟨30484, by norm_num⟩, p := 357109, hp := Block30464.hp357109, r := 85957, t := 125453, hrt := by decide, hc1 := Block30464.hc1357109, hpExp := Block30464.hpExp357109, ht := by decide },
  { original := ⟨30485, by norm_num⟩, p := 357109, hp := Block30464.hp357109, r := 216835, t := 26971, hrt := by decide, hc1 := Block30464.hc1357109, hpExp := Block30464.hpExp357109, ht := by decide },
  { original := ⟨30486, by norm_num⟩, p := 357109, hp := Block30464.hp357109, r := 218398, t := 204685, hrt := by decide, hc1 := Block30464.hc1357109, hpExp := Block30464.hpExp357109, ht := by decide },
  { original := ⟨30487, by norm_num⟩, p := 357131, hp := Block30464.hp357131, r := 196186, t := 76340, hrt := by decide, hc1 := Block30464.hc1357131, hpExp := Block30464.hpExp357131, ht := by decide },
  { original := ⟨30488, by norm_num⟩, p := 357169, hp := Block30464.hp357169, r := 76830, t := 32442, hrt := by decide, hc1 := Block30464.hc1357169, hpExp := Block30464.hpExp357169, ht := by decide },
  { original := ⟨30489, by norm_num⟩, p := 357197, hp := Block30464.hp357197, r := 131008, t := 281244, hrt := by decide, hc1 := Block30464.hc1357197, hpExp := Block30464.hpExp357197, ht := by decide },
  { original := ⟨30490, by norm_num⟩, p := 357197, hp := Block30464.hp357197, r := 215411, t := 146124, hrt := by decide, hc1 := Block30464.hc1357197, hpExp := Block30464.hpExp357197, ht := by decide },
  { original := ⟨30491, by norm_num⟩, p := 357197, hp := Block30464.hp357197, r := 310695, t := 287026, hrt := by decide, hc1 := Block30464.hc1357197, hpExp := Block30464.hpExp357197, ht := by decide },
  { original := ⟨30492, by norm_num⟩, p := 357199, hp := Block30464.hp357199, r := 219036, t := 78651, hrt := by decide, hc1 := Block30464.hc1357199, hpExp := Block30464.hpExp357199, ht := by decide },
  { original := ⟨30493, by norm_num⟩, p := 357211, hp := Block30464.hp357211, r := 50839, t := 69688, hrt := by decide, hc1 := Block30464.hc1357211, hpExp := Block30464.hpExp357211, ht := by decide },
  { original := ⟨30494, by norm_num⟩, p := 357239, hp := Block30464.hp357239, r := 14468, t := 42184, hrt := by decide, hc1 := Block30464.hc1357239, hpExp := Block30464.hpExp357239, ht := by decide },
  { original := ⟨30495, by norm_num⟩, p := 357239, hp := Block30464.hp357239, r := 116009, t := 348750, hrt := by decide, hc1 := Block30464.hc1357239, hpExp := Block30464.hpExp357239, ht := by decide },
  { original := ⟨30496, by norm_num⟩, p := 357239, hp := Block30464.hp357239, r := 302320, t := 323544, hrt := by decide, hc1 := Block30464.hc1357239, hpExp := Block30464.hpExp357239, ht := by decide },
  { original := ⟨30497, by norm_num⟩, p := 357241, hp := Block30464.hp357241, r := 354440, t := 36387, hrt := by decide, hc1 := Block30464.hc1357241, hpExp := Block30464.hpExp357241, ht := by decide },
  { original := ⟨30498, by norm_num⟩, p := 357263, hp := Block30464.hp357263, r := 274786, t := 249353, hrt := by decide, hc1 := Block30464.hc1357263, hpExp := Block30464.hpExp357263, ht := by decide },
  { original := ⟨30499, by norm_num⟩, p := 357281, hp := Block30464.hp357281, r := 327332, t := 336043, hrt := by decide, hc1 := Block30464.hc1357281, hpExp := Block30464.hpExp357281, ht := by decide },
  { original := ⟨30500, by norm_num⟩, p := 357293, hp := Block30464.hp357293, r := 143248, t := 297530, hrt := by decide, hc1 := Block30464.hc1357293, hpExp := Block30464.hpExp357293, ht := by decide },
  { original := ⟨30501, by norm_num⟩, p := 357293, hp := Block30464.hp357293, r := 179418, t := 185755, hrt := by decide, hc1 := Block30464.hc1357293, hpExp := Block30464.hpExp357293, ht := by decide },
  { original := ⟨30502, by norm_num⟩, p := 357293, hp := Block30464.hp357293, r := 237129, t := 231301, hrt := by decide, hc1 := Block30464.hc1357293, hpExp := Block30464.hpExp357293, ht := by decide },
  { original := ⟨30503, by norm_num⟩, p := 357349, hp := Block30464.hp357349, r := 211703, t := 186104, hrt := by decide, hc1 := Block30464.hc1357349, hpExp := Block30464.hpExp357349, ht := by decide },
  { original := ⟨30504, by norm_num⟩, p := 357353, hp := Block30464.hp357353, r := 190882, t := 265640, hrt := by decide, hc1 := Block30464.hc1357353, hpExp := Block30464.hpExp357353, ht := by decide },
  { original := ⟨30505, by norm_num⟩, p := 357359, hp := Block30464.hp357359, r := 142514, t := 197808, hrt := by decide, hc1 := Block30464.hc1357359, hpExp := Block30464.hpExp357359, ht := by decide },
  { original := ⟨30506, by norm_num⟩, p := 357389, hp := Block30464.hp357389, r := 188674, t := 138059, hrt := by decide, hc1 := Block30464.hc1357389, hpExp := Block30464.hpExp357389, ht := by decide },
  { original := ⟨30507, by norm_num⟩, p := 357389, hp := Block30464.hp357389, r := 193474, t := 232957, hrt := by decide, hc1 := Block30464.hc1357389, hpExp := Block30464.hpExp357389, ht := by decide },
  { original := ⟨30508, by norm_num⟩, p := 357389, hp := Block30464.hp357389, r := 223957, t := 343762, hrt := by decide, hc1 := Block30464.hc1357389, hpExp := Block30464.hpExp357389, ht := by decide },
  { original := ⟨30509, by norm_num⟩, p := 357421, hp := Block30464.hp357421, r := 341354, t := 157803, hrt := by decide, hc1 := Block30464.hc1357421, hpExp := Block30464.hpExp357421, ht := by decide },
  { original := ⟨30510, by norm_num⟩, p := 357437, hp := Block30464.hp357437, r := 347898, t := 98836, hrt := by decide, hc1 := Block30464.hc1357437, hpExp := Block30464.hpExp357437, ht := by decide },
  { original := ⟨30511, by norm_num⟩, p := 357503, hp := Block30464.hp357503, r := 318562, t := 212478, hrt := by decide, hc1 := Block30464.hc1357503, hpExp := Block30464.hpExp357503, ht := by decide },
  { original := ⟨30512, by norm_num⟩, p := 357509, hp := Block30464.hp357509, r := 188521, t := 87565, hrt := by decide, hc1 := Block30464.hc1357509, hpExp := Block30464.hpExp357509, ht := by decide },
  { original := ⟨30513, by norm_num⟩, p := 357517, hp := Block30464.hp357517, r := 277092, t := 39564, hrt := by decide, hc1 := Block30464.hc1357517, hpExp := Block30464.hpExp357517, ht := by decide },
  { original := ⟨30514, by norm_num⟩, p := 357551, hp := Block30464.hp357551, r := 201879, t := 176089, hrt := by decide, hc1 := Block30464.hc1357551, hpExp := Block30464.hpExp357551, ht := by decide },
  { original := ⟨30515, by norm_num⟩, p := 357559, hp := Block30464.hp357559, r := 246769, t := 297114, hrt := by decide, hc1 := Block30464.hc1357559, hpExp := Block30464.hpExp357559, ht := by decide },
  { original := ⟨30516, by norm_num⟩, p := 357563, hp := Block30464.hp357563, r := 154476, t := 268411, hrt := by decide, hc1 := Block30464.hc1357563, hpExp := Block30464.hpExp357563, ht := by decide },
  { original := ⟨30517, by norm_num⟩, p := 357563, hp := Block30464.hp357563, r := 242578, t := 97143, hrt := by decide, hc1 := Block30464.hc1357563, hpExp := Block30464.hpExp357563, ht := by decide },
  { original := ⟨30518, by norm_num⟩, p := 357563, hp := Block30464.hp357563, r := 262705, t := 349572, hrt := by decide, hc1 := Block30464.hc1357563, hpExp := Block30464.hpExp357563, ht := by decide },
  { original := ⟨30519, by norm_num⟩, p := 357571, hp := Block30464.hp357571, r := 233064, t := 73862, hrt := by decide, hc1 := Block30464.hc1357571, hpExp := Block30464.hpExp357571, ht := by decide },
  { original := ⟨30520, by norm_num⟩, p := 357583, hp := Block30464.hp357583, r := 145508, t := 147819, hrt := by decide, hc1 := Block30464.hc1357583, hpExp := Block30464.hpExp357583, ht := by decide },
  { original := ⟨30521, by norm_num⟩, p := 357583, hp := Block30464.hp357583, r := 191022, t := 209705, hrt := by decide, hc1 := Block30464.hc1357583, hpExp := Block30464.hpExp357583, ht := by decide },
  { original := ⟨30522, by norm_num⟩, p := 357583, hp := Block30464.hp357583, r := 230069, t := 59, hrt := by decide, hc1 := Block30464.hc1357583, hpExp := Block30464.hpExp357583, ht := by decide },
  { original := ⟨30523, by norm_num⟩, p := 357587, hp := Block30464.hp357587, r := 98390, t := 150935, hrt := by decide, hc1 := Block30464.hc1357587, hpExp := Block30464.hpExp357587, ht := by decide },
  { original := ⟨30524, by norm_num⟩, p := 357593, hp := Block30464.hp357593, r := 218260, t := 222088, hrt := by decide, hc1 := Block30464.hc1357593, hpExp := Block30464.hpExp357593, ht := by decide },
  { original := ⟨30525, by norm_num⟩, p := 357611, hp := Block30464.hp357611, r := 176331, t := 229554, hrt := by decide, hc1 := Block30464.hc1357611, hpExp := Block30464.hpExp357611, ht := by decide },
  { original := ⟨30526, by norm_num⟩, p := 357611, hp := Block30464.hp357611, r := 195512, t := 341620, hrt := by decide, hc1 := Block30464.hc1357611, hpExp := Block30464.hpExp357611, ht := by decide },
  { original := ⟨30527, by norm_num⟩, p := 357611, hp := Block30464.hp357611, r := 206588, t := 144048, hrt := by decide, hc1 := Block30464.hc1357611, hpExp := Block30464.hpExp357611, ht := by decide },
  { original := ⟨30528, by norm_num⟩, p := 357619, hp := Block30464.hp357619, r := 53974, t := 303155, hrt := by decide, hc1 := Block30464.hc1357619, hpExp := Block30464.hpExp357619, ht := by decide },
  { original := ⟨30529, by norm_num⟩, p := 357659, hp := Block30464.hp357659, r := 323591, t := 259888, hrt := by decide, hc1 := Block30464.hc1357659, hpExp := Block30464.hpExp357659, ht := by decide },
  { original := ⟨30530, by norm_num⟩, p := 357661, hp := Block30464.hp357661, r := 56923, t := 216273, hrt := by decide, hc1 := Block30464.hc1357661, hpExp := Block30464.hpExp357661, ht := by decide },
  { original := ⟨30531, by norm_num⟩, p := 357667, hp := Block30464.hp357667, r := 303546, t := 133845, hrt := by decide, hc1 := Block30464.hc1357667, hpExp := Block30464.hpExp357667, ht := by decide },
  { original := ⟨30532, by norm_num⟩, p := 357671, hp := Block30464.hp357671, r := 98276, t := 91419, hrt := by decide, hc1 := Block30464.hc1357671, hpExp := Block30464.hpExp357671, ht := by decide },
  { original := ⟨30533, by norm_num⟩, p := 357683, hp := Block30464.hp357683, r := 343711, t := 169214, hrt := by decide, hc1 := Block30464.hc1357683, hpExp := Block30464.hpExp357683, ht := by decide },
  { original := ⟨30534, by norm_num⟩, p := 357689, hp := Block30464.hp357689, r := 299324, t := 164830, hrt := by decide, hc1 := Block30464.hc1357689, hpExp := Block30464.hpExp357689, ht := by decide },
  { original := ⟨30535, by norm_num⟩, p := 357727, hp := Block30464.hp357727, r := 209159, t := 357114, hrt := by decide, hc1 := Block30464.hc1357727, hpExp := Block30464.hpExp357727, ht := by decide },
  { original := ⟨30536, by norm_num⟩, p := 357733, hp := Block30464.hp357733, r := 169029, t := 94343, hrt := by decide, hc1 := Block30464.hc1357733, hpExp := Block30464.hpExp357733, ht := by decide },
  { original := ⟨30537, by norm_num⟩, p := 357737, hp := Block30464.hp357737, r := 150623, t := 40551, hrt := by decide, hc1 := Block30464.hc1357737, hpExp := Block30464.hpExp357737, ht := by decide },
  { original := ⟨30538, by norm_num⟩, p := 357767, hp := Block30464.hp357767, r := 85240, t := 332310, hrt := by decide, hc1 := Block30464.hc1357767, hpExp := Block30464.hpExp357767, ht := by decide },
  { original := ⟨30539, by norm_num⟩, p := 357767, hp := Block30464.hp357767, r := 120916, t := 251188, hrt := by decide, hc1 := Block30464.hc1357767, hpExp := Block30464.hpExp357767, ht := by decide },
  { original := ⟨30540, by norm_num⟩, p := 357767, hp := Block30464.hp357767, r := 231532, t := 132036, hrt := by decide, hc1 := Block30464.hc1357767, hpExp := Block30464.hpExp357767, ht := by decide },
  { original := ⟨30541, by norm_num⟩, p := 357781, hp := Block30464.hp357781, r := 147969, t := 72639, hrt := by decide, hc1 := Block30464.hc1357781, hpExp := Block30464.hpExp357781, ht := by decide },
  { original := ⟨30542, by norm_num⟩, p := 357781, hp := Block30464.hp357781, r := 186300, t := 117829, hrt := by decide, hc1 := Block30464.hc1357781, hpExp := Block30464.hpExp357781, ht := by decide },
  { original := ⟨30543, by norm_num⟩, p := 357781, hp := Block30464.hp357781, r := 187151, t := 167313, hrt := by decide, hc1 := Block30464.hc1357781, hpExp := Block30464.hpExp357781, ht := by decide },
  { original := ⟨30544, by norm_num⟩, p := 357787, hp := Block30464.hp357787, r := 24669, t := 100830, hrt := by decide, hc1 := Block30464.hc1357787, hpExp := Block30464.hpExp357787, ht := by decide },
  { original := ⟨30545, by norm_num⟩, p := 357793, hp := Block30464.hp357793, r := 31534, t := 187682, hrt := by decide, hc1 := Block30464.hc1357793, hpExp := Block30464.hpExp357793, ht := by decide },
  { original := ⟨30546, by norm_num⟩, p := 357809, hp := Block30464.hp357809, r := 133700, t := 316028, hrt := by decide, hc1 := Block30464.hc1357809, hpExp := Block30464.hpExp357809, ht := by decide },
  { original := ⟨30547, by norm_num⟩, p := 357809, hp := Block30464.hp357809, r := 216606, t := 182994, hrt := by decide, hc1 := Block30464.hc1357809, hpExp := Block30464.hpExp357809, ht := by decide },
  { original := ⟨30548, by norm_num⟩, p := 357809, hp := Block30464.hp357809, r := 245407, t := 216596, hrt := by decide, hc1 := Block30464.hc1357809, hpExp := Block30464.hpExp357809, ht := by decide },
  { original := ⟨30549, by norm_num⟩, p := 357823, hp := Block30464.hp357823, r := 55748, t := 246070, hrt := by decide, hc1 := Block30464.hc1357823, hpExp := Block30464.hpExp357823, ht := by decide },
  { original := ⟨30550, by norm_num⟩, p := 357829, hp := Block30464.hp357829, r := 147564, t := 253123, hrt := by decide, hc1 := Block30464.hc1357829, hpExp := Block30464.hpExp357829, ht := by decide },
  { original := ⟨30551, by norm_num⟩, p := 357839, hp := Block30464.hp357839, r := 351382, t := 268179, hrt := by decide, hc1 := Block30464.hc1357839, hpExp := Block30464.hpExp357839, ht := by decide },
  { original := ⟨30552, by norm_num⟩, p := 357859, hp := Block30464.hp357859, r := 264279, t := 236845, hrt := by decide, hc1 := Block30464.hc1357859, hpExp := Block30464.hpExp357859, ht := by decide },
  { original := ⟨30553, by norm_num⟩, p := 357983, hp := Block30464.hp357983, r := 84141, t := 187568, hrt := by decide, hc1 := Block30464.hc1357983, hpExp := Block30464.hpExp357983, ht := by decide },
  { original := ⟨30554, by norm_num⟩, p := 358069, hp := Block30464.hp358069, r := 82088, t := 262180, hrt := by decide, hc1 := Block30464.hc1358069, hpExp := Block30464.hpExp358069, ht := by decide },
  { original := ⟨30555, by norm_num⟩, p := 358073, hp := Block30464.hp358073, r := 82087, t := 4846, hrt := by decide, hc1 := Block30464.hc1358073, hpExp := Block30464.hpExp358073, ht := by decide },
  { original := ⟨30556, by norm_num⟩, p := 358079, hp := Block30464.hp358079, r := 35286, t := 72457, hrt := by decide, hc1 := Block30464.hc1358079, hpExp := Block30464.hpExp358079, ht := by decide },
  { original := ⟨30557, by norm_num⟩, p := 358103, hp := Block30464.hp358103, r := 9555, t := 85698, hrt := by decide, hc1 := Block30464.hc1358103, hpExp := Block30464.hpExp358103, ht := by decide },
  { original := ⟨30558, by norm_num⟩, p := 358109, hp := Block30464.hp358109, r := 269146, t := 217510, hrt := by decide, hc1 := Block30464.hc1358109, hpExp := Block30464.hpExp358109, ht := by decide },
  { original := ⟨30559, by norm_num⟩, p := 358153, hp := Block30464.hp358153, r := 188456, t := 311779, hrt := by decide, hc1 := Block30464.hc1358153, hpExp := Block30464.hpExp358153, ht := by decide },
  { original := ⟨30560, by norm_num⟩, p := 358157, hp := Block30464.hp358157, r := 11089, t := 295488, hrt := by decide, hc1 := Block30464.hc1358157, hpExp := Block30464.hpExp358157, ht := by decide },
  { original := ⟨30561, by norm_num⟩, p := 358159, hp := Block30464.hp358159, r := 159324, t := 120494, hrt := by decide, hc1 := Block30464.hc1358159, hpExp := Block30464.hpExp358159, ht := by decide },
  { original := ⟨30562, by norm_num⟩, p := 358159, hp := Block30464.hp358159, r := 245339, t := 44094, hrt := by decide, hc1 := Block30464.hc1358159, hpExp := Block30464.hpExp358159, ht := by decide },
  { original := ⟨30563, by norm_num⟩, p := 358159, hp := Block30464.hp358159, r := 312596, t := 193571, hrt := by decide, hc1 := Block30464.hc1358159, hpExp := Block30464.hpExp358159, ht := by decide },
  { original := ⟨30564, by norm_num⟩, p := 358181, hp := Block30464.hp358181, r := 173612, t := 159584, hrt := by decide, hc1 := Block30464.hc1358181, hpExp := Block30464.hpExp358181, ht := by decide },
  { original := ⟨30565, by norm_num⟩, p := 358201, hp := Block30464.hp358201, r := 12801, t := 58694, hrt := by decide, hc1 := Block30464.hc1358201, hpExp := Block30464.hpExp358201, ht := by decide },
  { original := ⟨30566, by norm_num⟩, p := 358213, hp := Block30464.hp358213, r := 138756, t := 165395, hrt := by decide, hc1 := Block30464.hc1358213, hpExp := Block30464.hpExp358213, ht := by decide },
  { original := ⟨30567, by norm_num⟩, p := 358213, hp := Block30464.hp358213, r := 235226, t := 331724, hrt := by decide, hc1 := Block30464.hc1358213, hpExp := Block30464.hpExp358213, ht := by decide },
  { original := ⟨30568, by norm_num⟩, p := 358213, hp := Block30464.hp358213, r := 288910, t := 219307, hrt := by decide, hc1 := Block30464.hc1358213, hpExp := Block30464.hpExp358213, ht := by decide },
  { original := ⟨30569, by norm_num⟩, p := 358219, hp := Block30464.hp358219, r := 242430, t := 272336, hrt := by decide, hc1 := Block30464.hc1358219, hpExp := Block30464.hpExp358219, ht := by decide },
  { original := ⟨30570, by norm_num⟩, p := 358223, hp := Block30464.hp358223, r := 176648, t := 75883, hrt := by decide, hc1 := Block30464.hc1358223, hpExp := Block30464.hpExp358223, ht := by decide },
  { original := ⟨30571, by norm_num⟩, p := 358229, hp := Block30464.hp358229, r := 26585, t := 103139, hrt := by decide, hc1 := Block30464.hc1358229, hpExp := Block30464.hpExp358229, ht := by decide },
  { original := ⟨30572, by norm_num⟩, p := 358229, hp := Block30464.hp358229, r := 272020, t := 26128, hrt := by decide, hc1 := Block30464.hc1358229, hpExp := Block30464.hpExp358229, ht := by decide },
  { original := ⟨30573, by norm_num⟩, p := 358229, hp := Block30464.hp358229, r := 337257, t := 228962, hrt := by decide, hc1 := Block30464.hc1358229, hpExp := Block30464.hpExp358229, ht := by decide },
  { original := ⟨30574, by norm_num⟩, p := 358243, hp := Block30464.hp358243, r := 21613, t := 238379, hrt := by decide, hc1 := Block30464.hc1358243, hpExp := Block30464.hpExp358243, ht := by decide },
  { original := ⟨30575, by norm_num⟩, p := 358243, hp := Block30464.hp358243, r := 59072, t := 217226, hrt := by decide, hc1 := Block30464.hc1358243, hpExp := Block30464.hpExp358243, ht := by decide },
  { original := ⟨30576, by norm_num⟩, p := 358243, hp := Block30464.hp358243, r := 296246, t := 260881, hrt := by decide, hc1 := Block30464.hc1358243, hpExp := Block30464.hpExp358243, ht := by decide },
  { original := ⟨30577, by norm_num⟩, p := 358277, hp := Block30464.hp358277, r := 315488, t := 95800, hrt := by decide, hc1 := Block30464.hc1358277, hpExp := Block30464.hpExp358277, ht := by decide },
  { original := ⟨30578, by norm_num⟩, p := 358289, hp := Block30464.hp358289, r := 311704, t := 257167, hrt := by decide, hc1 := Block30464.hc1358289, hpExp := Block30464.hpExp358289, ht := by decide },
  { original := ⟨30579, by norm_num⟩, p := 358291, hp := Block30464.hp358291, r := 23024, t := 355959, hrt := by decide, hc1 := Block30464.hc1358291, hpExp := Block30464.hpExp358291, ht := by decide },
  { original := ⟨30580, by norm_num⟩, p := 358291, hp := Block30464.hp358291, r := 28400, t := 153683, hrt := by decide, hc1 := Block30464.hc1358291, hpExp := Block30464.hpExp358291, ht := by decide },
  { original := ⟨30581, by norm_num⟩, p := 358291, hp := Block30464.hp358291, r := 65861, t := 206940, hrt := by decide, hc1 := Block30464.hc1358291, hpExp := Block30464.hpExp358291, ht := by decide },
  { original := ⟨30582, by norm_num⟩, p := 358297, hp := Block30464.hp358297, r := 141646, t := 49011, hrt := by decide, hc1 := Block30464.hc1358297, hpExp := Block30464.hpExp358297, ht := by decide },
  { original := ⟨30583, by norm_num⟩, p := 358301, hp := Block30464.hp358301, r := 285764, t := 58780, hrt := by decide, hc1 := Block30464.hc1358301, hpExp := Block30464.hpExp358301, ht := by decide },
  { original := ⟨30584, by norm_num⟩, p := 358327, hp := Block30464.hp358327, r := 253661, t := 216667, hrt := by decide, hc1 := Block30464.hc1358327, hpExp := Block30464.hpExp358327, ht := by decide },
  { original := ⟨30585, by norm_num⟩, p := 358331, hp := Block30464.hp358331, r := 58657, t := 174863, hrt := by decide, hc1 := Block30464.hc1358331, hpExp := Block30464.hpExp358331, ht := by decide },
  { original := ⟨30586, by norm_num⟩, p := 358331, hp := Block30464.hp358331, r := 194970, t := 44174, hrt := by decide, hc1 := Block30464.hc1358331, hpExp := Block30464.hpExp358331, ht := by decide },
  { original := ⟨30587, by norm_num⟩, p := 358331, hp := Block30464.hp358331, r := 306008, t := 139294, hrt := by decide, hc1 := Block30464.hc1358331, hpExp := Block30464.hpExp358331, ht := by decide },
  { original := ⟨30588, by norm_num⟩, p := 358373, hp := Block30464.hp358373, r := 103634, t := 68447, hrt := by decide, hc1 := Block30464.hc1358373, hpExp := Block30464.hpExp358373, ht := by decide },
  { original := ⟨30589, by norm_num⟩, p := 358373, hp := Block30464.hp358373, r := 112318, t := 146229, hrt := by decide, hc1 := Block30464.hc1358373, hpExp := Block30464.hpExp358373, ht := by decide },
  { original := ⟨30590, by norm_num⟩, p := 358373, hp := Block30464.hp358373, r := 231837, t := 143697, hrt := by decide, hc1 := Block30464.hc1358373, hpExp := Block30464.hpExp358373, ht := by decide },
  { original := ⟨30591, by norm_num⟩, p := 358429, hp := Block30464.hp358429, r := 302829, t := 237368, hrt := by decide, hc1 := Block30464.hc1358429, hpExp := Block30464.hpExp358429, ht := by decide },
  { original := ⟨30592, by norm_num⟩, p := 358441, hp := Block30464.hp358441, r := 263513, t := 91636, hrt := by decide, hc1 := Block30464.hc1358441, hpExp := Block30464.hpExp358441, ht := by decide },
  { original := ⟨30593, by norm_num⟩, p := 358471, hp := Block30464.hp358471, r := 24010, t := 283428, hrt := by decide, hc1 := Block30464.hc1358471, hpExp := Block30464.hpExp358471, ht := by decide },
  { original := ⟨30594, by norm_num⟩, p := 358483, hp := Block30464.hp358483, r := 9467, t := 354384, hrt := by decide, hc1 := Block30464.hc1358483, hpExp := Block30464.hpExp358483, ht := by decide },
  { original := ⟨30595, by norm_num⟩, p := 358487, hp := Block30464.hp358487, r := 18984, t := 155928, hrt := by decide, hc1 := Block30464.hc1358487, hpExp := Block30464.hpExp358487, ht := by decide },
  { original := ⟨30596, by norm_num⟩, p := 358499, hp := Block30464.hp358499, r := 232722, t := 262037, hrt := by decide, hc1 := Block30464.hc1358499, hpExp := Block30464.hpExp358499, ht := by decide },
  { original := ⟨30597, by norm_num⟩, p := 358531, hp := Block30464.hp358531, r := 101076, t := 105618, hrt := by decide, hc1 := Block30464.hc1358531, hpExp := Block30464.hpExp358531, ht := by decide },
  { original := ⟨30598, by norm_num⟩, p := 358571, hp := Block30464.hp358571, r := 76244, t := 265843, hrt := by decide, hc1 := Block30464.hc1358571, hpExp := Block30464.hpExp358571, ht := by decide },
  { original := ⟨30599, by norm_num⟩, p := 358571, hp := Block30464.hp358571, r := 227452, t := 62046, hrt := by decide, hc1 := Block30464.hc1358571, hpExp := Block30464.hpExp358571, ht := by decide },
  { original := ⟨30600, by norm_num⟩, p := 358571, hp := Block30464.hp358571, r := 281038, t := 30682, hrt := by decide, hc1 := Block30464.hc1358571, hpExp := Block30464.hpExp358571, ht := by decide },
  { original := ⟨30601, by norm_num⟩, p := 358573, hp := Block30464.hp358573, r := 59312, t := 143240, hrt := by decide, hc1 := Block30464.hc1358573, hpExp := Block30464.hpExp358573, ht := by decide },
  { original := ⟨30602, by norm_num⟩, p := 358573, hp := Block30464.hp358573, r := 182843, t := 68478, hrt := by decide, hc1 := Block30464.hc1358573, hpExp := Block30464.hpExp358573, ht := by decide },
  { original := ⟨30603, by norm_num⟩, p := 358573, hp := Block30464.hp358573, r := 195522, t := 146855, hrt := by decide, hc1 := Block30464.hc1358573, hpExp := Block30464.hpExp358573, ht := by decide },
  { original := ⟨30604, by norm_num⟩, p := 358591, hp := Block30464.hp358591, r := 341828, t := 147265, hrt := by decide, hc1 := Block30464.hc1358591, hpExp := Block30464.hpExp358591, ht := by decide },
  { original := ⟨30605, by norm_num⟩, p := 358597, hp := Block30464.hp358597, r := 68173, t := 215326, hrt := by decide, hc1 := Block30464.hc1358597, hpExp := Block30464.hpExp358597, ht := by decide },
  { original := ⟨30606, by norm_num⟩, p := 358597, hp := Block30464.hp358597, r := 105114, t := 31040, hrt := by decide, hc1 := Block30464.hc1358597, hpExp := Block30464.hpExp358597, ht := by decide },
  { original := ⟨30607, by norm_num⟩, p := 358597, hp := Block30464.hp358597, r := 301692, t := 112231, hrt := by decide, hc1 := Block30464.hc1358597, hpExp := Block30464.hpExp358597, ht := by decide },
  { original := ⟨30608, by norm_num⟩, p := 358607, hp := Block30464.hp358607, r := 30339, t := 339983, hrt := by decide, hc1 := Block30464.hc1358607, hpExp := Block30464.hpExp358607, ht := by decide },
  { original := ⟨30609, by norm_num⟩, p := 358613, hp := Block30464.hp358613, r := 54714, t := 315321, hrt := by decide, hc1 := Block30464.hc1358613, hpExp := Block30464.hpExp358613, ht := by decide },
  { original := ⟨30610, by norm_num⟩, p := 358613, hp := Block30464.hp358613, r := 212468, t := 21044, hrt := by decide, hc1 := Block30464.hc1358613, hpExp := Block30464.hpExp358613, ht := by decide },
  { original := ⟨30611, by norm_num⟩, p := 358613, hp := Block30464.hp358613, r := 230002, t := 22248, hrt := by decide, hc1 := Block30464.hc1358613, hpExp := Block30464.hpExp358613, ht := by decide },
  { original := ⟨30612, by norm_num⟩, p := 358637, hp := Block30464.hp358637, r := 312061, t := 315582, hrt := by decide, hc1 := Block30464.hc1358637, hpExp := Block30464.hpExp358637, ht := by decide },
  { original := ⟨30613, by norm_num⟩, p := 358667, hp := Block30464.hp358667, r := 307757, t := 78666, hrt := by decide, hc1 := Block30464.hc1358667, hpExp := Block30464.hpExp358667, ht := by decide },
  { original := ⟨30614, by norm_num⟩, p := 358669, hp := Block30464.hp358669, r := 146443, t := 224466, hrt := by decide, hc1 := Block30464.hc1358669, hpExp := Block30464.hpExp358669, ht := by decide },
  { original := ⟨30615, by norm_num⟩, p := 358681, hp := Block30464.hp358681, r := 283714, t := 187423, hrt := by decide, hc1 := Block30464.hc1358681, hpExp := Block30464.hpExp358681, ht := by decide },
  { original := ⟨30616, by norm_num⟩, p := 358691, hp := Block30464.hp358691, r := 284478, t := 228504, hrt := by decide, hc1 := Block30464.hc1358691, hpExp := Block30464.hpExp358691, ht := by decide },
  { original := ⟨30617, by norm_num⟩, p := 358703, hp := Block30464.hp358703, r := 123894, t := 206908, hrt := by decide, hc1 := Block30464.hc1358703, hpExp := Block30464.hpExp358703, ht := by decide },
  { original := ⟨30618, by norm_num⟩, p := 358711, hp := Block30464.hp358711, r := 19988, t := 76853, hrt := by decide, hc1 := Block30464.hc1358711, hpExp := Block30464.hpExp358711, ht := by decide },
  { original := ⟨30619, by norm_num⟩, p := 358711, hp := Block30464.hp358711, r := 84937, t := 227625, hrt := by decide, hc1 := Block30464.hc1358711, hpExp := Block30464.hpExp358711, ht := by decide },
  { original := ⟨30620, by norm_num⟩, p := 358711, hp := Block30464.hp358711, r := 164109, t := 54233, hrt := by decide, hc1 := Block30464.hc1358711, hpExp := Block30464.hpExp358711, ht := by decide },
  { original := ⟨30621, by norm_num⟩, p := 358723, hp := Block30464.hp358723, r := 203175, t := 63217, hrt := by decide, hc1 := Block30464.hc1358723, hpExp := Block30464.hpExp358723, ht := by decide },
  { original := ⟨30622, by norm_num⟩, p := 358733, hp := Block30464.hp358733, r := 205719, t := 189319, hrt := by decide, hc1 := Block30464.hc1358733, hpExp := Block30464.hpExp358733, ht := by decide },
  { original := ⟨30623, by norm_num⟩, p := 358747, hp := Block30464.hp358747, r := 88670, t := 326664, hrt := by decide, hc1 := Block30464.hc1358747, hpExp := Block30464.hpExp358747, ht := by decide },
  { original := ⟨30624, by norm_num⟩, p := 358769, hp := Block30464.hp358769, r := 42921, t := 275390, hrt := by decide, hc1 := Block30464.hc1358769, hpExp := Block30464.hpExp358769, ht := by decide },
  { original := ⟨30625, by norm_num⟩, p := 358769, hp := Block30464.hp358769, r := 124565, t := 180101, hrt := by decide, hc1 := Block30464.hc1358769, hpExp := Block30464.hpExp358769, ht := by decide },
  { original := ⟨30626, by norm_num⟩, p := 358769, hp := Block30464.hp358769, r := 205001, t := 262047, hrt := by decide, hc1 := Block30464.hc1358769, hpExp := Block30464.hpExp358769, ht := by decide },
  { original := ⟨30627, by norm_num⟩, p := 358783, hp := Block30464.hp358783, r := 250851, t := 347403, hrt := by decide, hc1 := Block30464.hc1358783, hpExp := Block30464.hpExp358783, ht := by decide },
  { original := ⟨30628, by norm_num⟩, p := 358793, hp := Block30464.hp358793, r := 214703, t := 77560, hrt := by decide, hc1 := Block30464.hc1358793, hpExp := Block30464.hpExp358793, ht := by decide },
  { original := ⟨30629, by norm_num⟩, p := 358811, hp := Block30464.hp358811, r := 163824, t := 43599, hrt := by decide, hc1 := Block30464.hc1358811, hpExp := Block30464.hpExp358811, ht := by decide },
  { original := ⟨30630, by norm_num⟩, p := 358829, hp := Block30464.hp358829, r := 204423, t := 348071, hrt := by decide, hc1 := Block30464.hc1358829, hpExp := Block30464.hpExp358829, ht := by decide },
  { original := ⟨30631, by norm_num⟩, p := 358847, hp := Block30464.hp358847, r := 198953, t := 274400, hrt := by decide, hc1 := Block30464.hc1358847, hpExp := Block30464.hpExp358847, ht := by decide },
  { original := ⟨30632, by norm_num⟩, p := 358867, hp := Block30464.hp358867, r := 39896, t := 305454, hrt := by decide, hc1 := Block30464.hc1358867, hpExp := Block30464.hpExp358867, ht := by decide },
  { original := ⟨30633, by norm_num⟩, p := 358867, hp := Block30464.hp358867, r := 213735, t := 76997, hrt := by decide, hc1 := Block30464.hc1358867, hpExp := Block30464.hpExp358867, ht := by decide },
  { original := ⟨30634, by norm_num⟩, p := 358867, hp := Block30464.hp358867, r := 324839, t := 335283, hrt := by decide, hc1 := Block30464.hc1358867, hpExp := Block30464.hpExp358867, ht := by decide },
  { original := ⟨30635, by norm_num⟩, p := 358877, hp := Block30464.hp358877, r := 54108, t := 180407, hrt := by decide, hc1 := Block30464.hc1358877, hpExp := Block30464.hpExp358877, ht := by decide },
  { original := ⟨30636, by norm_num⟩, p := 358879, hp := Block30464.hp358879, r := 100005, t := 10885, hrt := by decide, hc1 := Block30464.hc1358879, hpExp := Block30464.hpExp358879, ht := by decide },
  { original := ⟨30637, by norm_num⟩, p := 358903, hp := Block30464.hp358903, r := 103027, t := 319845, hrt := by decide, hc1 := Block30464.hc1358903, hpExp := Block30464.hpExp358903, ht := by decide },
  { original := ⟨30638, by norm_num⟩, p := 358903, hp := Block30464.hp358903, r := 231189, t := 161447, hrt := by decide, hc1 := Block30464.hc1358903, hpExp := Block30464.hpExp358903, ht := by decide },
  { original := ⟨30639, by norm_num⟩, p := 358903, hp := Block30464.hp358903, r := 263450, t := 236514, hrt := by decide, hc1 := Block30464.hc1358903, hpExp := Block30464.hpExp358903, ht := by decide },
  { original := ⟨30640, by norm_num⟩, p := 358907, hp := Block30464.hp358907, r := 179590, t := 54918, hrt := by decide, hc1 := Block30464.hc1358907, hpExp := Block30464.hpExp358907, ht := by decide },
  { original := ⟨30641, by norm_num⟩, p := 358909, hp := Block30464.hp358909, r := 236718, t := 41619, hrt := by decide, hc1 := Block30464.hc1358909, hpExp := Block30464.hpExp358909, ht := by decide },
  { original := ⟨30642, by norm_num⟩, p := 358931, hp := Block30464.hp358931, r := 138940, t := 19368, hrt := by decide, hc1 := Block30464.hc1358931, hpExp := Block30464.hpExp358931, ht := by decide },
  { original := ⟨30643, by norm_num⟩, p := 358931, hp := Block30464.hp358931, r := 323589, t := 114101, hrt := by decide, hc1 := Block30464.hc1358931, hpExp := Block30464.hpExp358931, ht := by decide },
  { original := ⟨30644, by norm_num⟩, p := 358931, hp := Block30464.hp358931, r := 350595, t := 225462, hrt := by decide, hc1 := Block30464.hc1358931, hpExp := Block30464.hpExp358931, ht := by decide },
  { original := ⟨30645, by norm_num⟩, p := 358951, hp := Block30464.hp358951, r := 296248, t := 262325, hrt := by decide, hc1 := Block30464.hc1358951, hpExp := Block30464.hpExp358951, ht := by decide },
  { original := ⟨30646, by norm_num⟩, p := 358973, hp := Block30464.hp358973, r := 134169, t := 90486, hrt := by decide, hc1 := Block30464.hc1358973, hpExp := Block30464.hpExp358973, ht := by decide },
  { original := ⟨30647, by norm_num⟩, p := 358973, hp := Block30464.hp358973, r := 156992, t := 39952, hrt := by decide, hc1 := Block30464.hc1358973, hpExp := Block30464.hpExp358973, ht := by decide },
  { original := ⟨30648, by norm_num⟩, p := 358973, hp := Block30464.hp358973, r := 205191, t := 228535, hrt := by decide, hc1 := Block30464.hc1358973, hpExp := Block30464.hpExp358973, ht := by decide },
  { original := ⟨30649, by norm_num⟩, p := 358993, hp := Block30464.hp358993, r := 331992, t := 276273, hrt := by decide, hc1 := Block30464.hc1358993, hpExp := Block30464.hpExp358993, ht := by decide },
  { original := ⟨30650, by norm_num⟩, p := 358999, hp := Block30464.hp358999, r := 303788, t := 225081, hrt := by decide, hc1 := Block30464.hc1358999, hpExp := Block30464.hpExp358999, ht := by decide },
  { original := ⟨30651, by norm_num⟩, p := 359017, hp := Block30464.hp359017, r := 258416, t := 165105, hrt := by decide, hc1 := Block30464.hc1359017, hpExp := Block30464.hpExp359017, ht := by decide },
  { original := ⟨30652, by norm_num⟩, p := 359027, hp := Block30464.hp359027, r := 304753, t := 74470, hrt := by decide, hc1 := Block30464.hc1359027, hpExp := Block30464.hpExp359027, ht := by decide },
  { original := ⟨30653, by norm_num⟩, p := 359063, hp := Block30464.hp359063, r := 330330, t := 91868, hrt := by decide, hc1 := Block30464.hc1359063, hpExp := Block30464.hpExp359063, ht := by decide },
  { original := ⟨30654, by norm_num⟩, p := 359069, hp := Block30464.hp359069, r := 254996, t := 114283, hrt := by decide, hc1 := Block30464.hc1359069, hpExp := Block30464.hpExp359069, ht := by decide },
  { original := ⟨30655, by norm_num⟩, p := 359129, hp := Block30464.hp359129, r := 129807, t := 2991, hrt := by decide, hc1 := Block30464.hc1359129, hpExp := Block30464.hpExp359129, ht := by decide },
  { original := ⟨30656, by norm_num⟩, p := 359167, hp := Block30464.hp359167, r := 273679, t := 135693, hrt := by decide, hc1 := Block30464.hc1359167, hpExp := Block30464.hpExp359167, ht := by decide },
  { original := ⟨30657, by norm_num⟩, p := 359171, hp := Block30464.hp359171, r := 337463, t := 95664, hrt := by decide, hc1 := Block30464.hc1359171, hpExp := Block30464.hpExp359171, ht := by decide },
  { original := ⟨30658, by norm_num⟩, p := 359207, hp := Block30464.hp359207, r := 204527, t := 353758, hrt := by decide, hc1 := Block30464.hc1359207, hpExp := Block30464.hpExp359207, ht := by decide },
  { original := ⟨30659, by norm_num⟩, p := 359209, hp := Block30464.hp359209, r := 40359, t := 245952, hrt := by decide, hc1 := Block30464.hc1359209, hpExp := Block30464.hpExp359209, ht := by decide },
  { original := ⟨30660, by norm_num⟩, p := 359209, hp := Block30464.hp359209, r := 108210, t := 300017, hrt := by decide, hc1 := Block30464.hc1359209, hpExp := Block30464.hpExp359209, ht := by decide },
  { original := ⟨30661, by norm_num⟩, p := 359209, hp := Block30464.hp359209, r := 173492, t := 172449, hrt := by decide, hc1 := Block30464.hc1359209, hpExp := Block30464.hpExp359209, ht := by decide },
  { original := ⟨30662, by norm_num⟩, p := 359231, hp := Block30464.hp359231, r := 3344, t := 343142, hrt := by decide, hc1 := Block30464.hc1359231, hpExp := Block30464.hpExp359231, ht := by decide },
  { original := ⟨30663, by norm_num⟩, p := 359243, hp := Block30464.hp359243, r := 23701, t := 49048, hrt := by decide, hc1 := Block30464.hc1359243, hpExp := Block30464.hpExp359243, ht := by decide },
  { original := ⟨30664, by norm_num⟩, p := 359263, hp := Block30464.hp359263, r := 92369, t := 351442, hrt := by decide, hc1 := Block30464.hc1359263, hpExp := Block30464.hpExp359263, ht := by decide },
  { original := ⟨30665, by norm_num⟩, p := 359279, hp := Block30464.hp359279, r := 113677, t := 72828, hrt := by decide, hc1 := Block30464.hc1359279, hpExp := Block30464.hpExp359279, ht := by decide },
  { original := ⟨30666, by norm_num⟩, p := 359279, hp := Block30464.hp359279, r := 262693, t := 114044, hrt := by decide, hc1 := Block30464.hc1359279, hpExp := Block30464.hpExp359279, ht := by decide },
  { original := ⟨30667, by norm_num⟩, p := 359279, hp := Block30464.hp359279, r := 328723, t := 172407, hrt := by decide, hc1 := Block30464.hc1359279, hpExp := Block30464.hpExp359279, ht := by decide },
  { original := ⟨30668, by norm_num⟩, p := 359291, hp := Block30464.hp359291, r := 287564, t := 98471, hrt := by decide, hc1 := Block30464.hc1359291, hpExp := Block30464.hpExp359291, ht := by decide },
  { original := ⟨30669, by norm_num⟩, p := 359297, hp := Block30464.hp359297, r := 36644, t := 130967, hrt := by decide, hc1 := Block30464.hc1359297, hpExp := Block30464.hpExp359297, ht := by decide },
  { original := ⟨30670, by norm_num⟩, p := 359311, hp := Block30464.hp359311, r := 47715, t := 290023, hrt := by decide, hc1 := Block30464.hc1359311, hpExp := Block30464.hpExp359311, ht := by decide },
  { original := ⟨30671, by norm_num⟩, p := 359323, hp := Block30464.hp359323, r := 129193, t := 153817, hrt := by decide, hc1 := Block30464.hc1359323, hpExp := Block30464.hpExp359323, ht := by decide },
  { original := ⟨30672, by norm_num⟩, p := 359323, hp := Block30464.hp359323, r := 191891, t := 257723, hrt := by decide, hc1 := Block30464.hc1359323, hpExp := Block30464.hpExp359323, ht := by decide },
  { original := ⟨30673, by norm_num⟩, p := 359323, hp := Block30464.hp359323, r := 289061, t := 307106, hrt := by decide, hc1 := Block30464.hc1359323, hpExp := Block30464.hpExp359323, ht := by decide },
  { original := ⟨30674, by norm_num⟩, p := 359353, hp := Block30464.hp359353, r := 108923, t := 322180, hrt := by decide, hc1 := Block30464.hc1359353, hpExp := Block30464.hpExp359353, ht := by decide },
  { original := ⟨30675, by norm_num⟩, p := 359377, hp := Block30464.hp359377, r := 24817, t := 180479, hrt := by decide, hc1 := Block30464.hc1359377, hpExp := Block30464.hpExp359377, ht := by decide },
  { original := ⟨30676, by norm_num⟩, p := 359389, hp := Block30464.hp359389, r := 14854, t := 323624, hrt := by decide, hc1 := Block30464.hc1359389, hpExp := Block30464.hpExp359389, ht := by decide },
  { original := ⟨30677, by norm_num⟩, p := 359389, hp := Block30464.hp359389, r := 19989, t := 219790, hrt := by decide, hc1 := Block30464.hc1359389, hpExp := Block30464.hpExp359389, ht := by decide },
  { original := ⟨30678, by norm_num⟩, p := 359389, hp := Block30464.hp359389, r := 270284, t := 175364, hrt := by decide, hc1 := Block30464.hc1359389, hpExp := Block30464.hpExp359389, ht := by decide },
  { original := ⟨30679, by norm_num⟩, p := 359407, hp := Block30464.hp359407, r := 346176, t := 20911, hrt := by decide, hc1 := Block30464.hc1359407, hpExp := Block30464.hpExp359407, ht := by decide },
  { original := ⟨30680, by norm_num⟩, p := 359417, hp := Block30464.hp359417, r := 10353, t := 3711, hrt := by decide, hc1 := Block30464.hc1359417, hpExp := Block30464.hpExp359417, ht := by decide },
  { original := ⟨30681, by norm_num⟩, p := 359417, hp := Block30464.hp359417, r := 56539, t := 95729, hrt := by decide, hc1 := Block30464.hc1359417, hpExp := Block30464.hpExp359417, ht := by decide },
  { original := ⟨30682, by norm_num⟩, p := 359417, hp := Block30464.hp359417, r := 281788, t := 259977, hrt := by decide, hc1 := Block30464.hc1359417, hpExp := Block30464.hpExp359417, ht := by decide },
  { original := ⟨30683, by norm_num⟩, p := 359449, hp := Block30464.hp359449, r := 142164, t := 62116, hrt := by decide, hc1 := Block30464.hc1359449, hpExp := Block30464.hpExp359449, ht := by decide },
  { original := ⟨30684, by norm_num⟩, p := 359477, hp := Block30464.hp359477, r := 73633, t := 163576, hrt := by decide, hc1 := Block30464.hc1359477, hpExp := Block30464.hpExp359477, ht := by decide },
  { original := ⟨30685, by norm_num⟩, p := 359479, hp := Block30464.hp359479, r := 177722, t := 39889, hrt := by decide, hc1 := Block30464.hc1359479, hpExp := Block30464.hpExp359479, ht := by decide },
  { original := ⟨30686, by norm_num⟩, p := 359509, hp := Block30464.hp359509, r := 325321, t := 26860, hrt := by decide, hc1 := Block30464.hc1359509, hpExp := Block30464.hpExp359509, ht := by decide },
  { original := ⟨30687, by norm_num⟩, p := 359539, hp := Block30464.hp359539, r := 71565, t := 239953, hrt := by decide, hc1 := Block30464.hc1359539, hpExp := Block30464.hpExp359539, ht := by decide },
  { original := ⟨30688, by norm_num⟩, p := 359549, hp := Block30464.hp359549, r := 286927, t := 169321, hrt := by decide, hc1 := Block30464.hc1359549, hpExp := Block30464.hpExp359549, ht := by decide },
  { original := ⟨30689, by norm_num⟩, p := 359561, hp := Block30464.hp359561, r := 297368, t := 9306, hrt := by decide, hc1 := Block30464.hc1359561, hpExp := Block30464.hpExp359561, ht := by decide },
  { original := ⟨30690, by norm_num⟩, p := 359563, hp := Block30464.hp359563, r := 45546, t := 228638, hrt := by decide, hc1 := Block30464.hc1359563, hpExp := Block30464.hpExp359563, ht := by decide },
  { original := ⟨30691, by norm_num⟩, p := 359563, hp := Block30464.hp359563, r := 81902, t := 317736, hrt := by decide, hc1 := Block30464.hc1359563, hpExp := Block30464.hpExp359563, ht := by decide },
  { original := ⟨30692, by norm_num⟩, p := 359563, hp := Block30464.hp359563, r := 270729, t := 172752, hrt := by decide, hc1 := Block30464.hc1359563, hpExp := Block30464.hpExp359563, ht := by decide },
  { original := ⟨30693, by norm_num⟩, p := 359581, hp := Block30464.hp359581, r := 349959, t := 352260, hrt := by decide, hc1 := Block30464.hc1359581, hpExp := Block30464.hpExp359581, ht := by decide },
  { original := ⟨30694, by norm_num⟩, p := 359641, hp := Block30464.hp359641, r := 316076, t := 272719, hrt := by decide, hc1 := Block30464.hc1359641, hpExp := Block30464.hpExp359641, ht := by decide },
  { original := ⟨30695, by norm_num⟩, p := 359657, hp := Block30464.hp359657, r := 142355, t := 353970, hrt := by decide, hc1 := Block30464.hc1359657, hpExp := Block30464.hpExp359657, ht := by decide },
  { original := ⟨30696, by norm_num⟩, p := 359663, hp := Block30464.hp359663, r := 248440, t := 118376, hrt := by decide, hc1 := Block30464.hc1359663, hpExp := Block30464.hpExp359663, ht := by decide },
  { original := ⟨30697, by norm_num⟩, p := 359713, hp := Block30464.hp359713, r := 13248, t := 106996, hrt := by decide, hc1 := Block30464.hc1359713, hpExp := Block30464.hpExp359713, ht := by decide },
  { original := ⟨30698, by norm_num⟩, p := 359731, hp := Block30464.hp359731, r := 354099, t := 184880, hrt := by decide, hc1 := Block30464.hc1359731, hpExp := Block30464.hpExp359731, ht := by decide },
  { original := ⟨30699, by norm_num⟩, p := 359747, hp := Block30464.hp359747, r := 118730, t := 217029, hrt := by decide, hc1 := Block30464.hc1359747, hpExp := Block30464.hpExp359747, ht := by decide },
  { original := ⟨30700, by norm_num⟩, p := 359747, hp := Block30464.hp359747, r := 307533, t := 57669, hrt := by decide, hc1 := Block30464.hc1359747, hpExp := Block30464.hpExp359747, ht := by decide },
  { original := ⟨30701, by norm_num⟩, p := 359747, hp := Block30464.hp359747, r := 313787, t := 85049, hrt := by decide, hc1 := Block30464.hc1359747, hpExp := Block30464.hpExp359747, ht := by decide },
  { original := ⟨30702, by norm_num⟩, p := 359753, hp := Block30464.hp359753, r := 174751, t := 187586, hrt := by decide, hc1 := Block30464.hc1359753, hpExp := Block30464.hpExp359753, ht := by decide },
  { original := ⟨30703, by norm_num⟩, p := 359753, hp := Block30464.hp359753, r := 187265, t := 309006, hrt := by decide, hc1 := Block30464.hc1359753, hpExp := Block30464.hpExp359753, ht := by decide },
  { original := ⟨30704, by norm_num⟩, p := 359753, hp := Block30464.hp359753, r := 322791, t := 222914, hrt := by decide, hc1 := Block30464.hc1359753, hpExp := Block30464.hpExp359753, ht := by decide },
  { original := ⟨30705, by norm_num⟩, p := 359761, hp := Block30464.hp359761, r := 96670, t := 25089, hrt := by decide, hc1 := Block30464.hc1359761, hpExp := Block30464.hpExp359761, ht := by decide },
  { original := ⟨30706, by norm_num⟩, p := 359761, hp := Block30464.hp359761, r := 99765, t := 144933, hrt := by decide, hc1 := Block30464.hc1359761, hpExp := Block30464.hpExp359761, ht := by decide },
  { original := ⟨30707, by norm_num⟩, p := 359761, hp := Block30464.hp359761, r := 337947, t := 189739, hrt := by decide, hc1 := Block30464.hc1359761, hpExp := Block30464.hpExp359761, ht := by decide },
  { original := ⟨30708, by norm_num⟩, p := 359783, hp := Block30464.hp359783, r := 39131, t := 43719, hrt := by decide, hc1 := Block30464.hc1359783, hpExp := Block30464.hpExp359783, ht := by decide },
  { original := ⟨30709, by norm_num⟩, p := 359783, hp := Block30464.hp359783, r := 111480, t := 326633, hrt := by decide, hc1 := Block30464.hc1359783, hpExp := Block30464.hpExp359783, ht := by decide },
  { original := ⟨30710, by norm_num⟩, p := 359783, hp := Block30464.hp359783, r := 207964, t := 349214, hrt := by decide, hc1 := Block30464.hc1359783, hpExp := Block30464.hpExp359783, ht := by decide },
  { original := ⟨30711, by norm_num⟩, p := 359837, hp := Block30464.hp359837, r := 143085, t := 122344, hrt := by decide, hc1 := Block30464.hc1359837, hpExp := Block30464.hpExp359837, ht := by decide },
  { original := ⟨30712, by norm_num⟩, p := 359851, hp := Block30464.hp359851, r := 308114, t := 43125, hrt := by decide, hc1 := Block30464.hc1359851, hpExp := Block30464.hpExp359851, ht := by decide },
  { original := ⟨30713, by norm_num⟩, p := 359869, hp := Block30464.hp359869, r := 199045, t := 248307, hrt := by decide, hc1 := Block30464.hc1359869, hpExp := Block30464.hpExp359869, ht := by decide },
  { original := ⟨30714, by norm_num⟩, p := 359897, hp := Block30464.hp359897, r := 158865, t := 78287, hrt := by decide, hc1 := Block30464.hc1359897, hpExp := Block30464.hpExp359897, ht := by decide },
  { original := ⟨30715, by norm_num⟩, p := 359911, hp := Block30464.hp359911, r := 172801, t := 119085, hrt := by decide, hc1 := Block30464.hc1359911, hpExp := Block30464.hpExp359911, ht := by decide },
  { original := ⟨30716, by norm_num⟩, p := 359929, hp := Block30464.hp359929, r := 22879, t := 340401, hrt := by decide, hc1 := Block30464.hc1359929, hpExp := Block30464.hpExp359929, ht := by decide },
  { original := ⟨30717, by norm_num⟩, p := 359929, hp := Block30464.hp359929, r := 26074, t := 192297, hrt := by decide, hc1 := Block30464.hc1359929, hpExp := Block30464.hpExp359929, ht := by decide },
  { original := ⟨30718, by norm_num⟩, p := 359929, hp := Block30464.hp359929, r := 278087, t := 187160, hrt := by decide, hc1 := Block30464.hc1359929, hpExp := Block30464.hpExp359929, ht := by decide },
  { original := ⟨30719, by norm_num⟩, p := 359981, hp := Block30464.hp359981, r := 13069, t := 276434, hrt := by decide, hc1 := Block30464.hc1359981, hpExp := Block30464.hpExp359981, ht := by decide },
  { original := ⟨30720, by norm_num⟩, p := 359981, hp := Block30464.hp359981, r := 98216, t := 3366, hrt := by decide, hc1 := Block30464.hc1359981, hpExp := Block30464.hpExp359981, ht := by decide },
  { original := ⟨30721, by norm_num⟩, p := 359981, hp := Block30464.hp359981, r := 294023, t := 80181, hrt := by decide, hc1 := Block30464.hc1359981, hpExp := Block30464.hpExp359981, ht := by decide },
  { original := ⟨30722, by norm_num⟩, p := 360007, hp := Block30464.hp360007, r := 5040, t := 153851, hrt := by decide, hc1 := Block30464.hc1360007, hpExp := Block30464.hpExp360007, ht := by decide },
  { original := ⟨30723, by norm_num⟩, p := 360023, hp := Block30464.hp360023, r := 148039, t := 291552, hrt := by decide, hc1 := Block30464.hc1360023, hpExp := Block30464.hpExp360023, ht := by decide },
  { original := ⟨30724, by norm_num⟩, p := 360037, hp := Block30464.hp360037, r := 23923, t := 48435, hrt := by decide, hc1 := Block30464.hc1360037, hpExp := Block30464.hpExp360037, ht := by decide },
  { original := ⟨30725, by norm_num⟩, p := 360037, hp := Block30464.hp360037, r := 188429, t := 182817, hrt := by decide, hc1 := Block30464.hc1360037, hpExp := Block30464.hpExp360037, ht := by decide },
  { original := ⟨30726, by norm_num⟩, p := 360037, hp := Block30464.hp360037, r := 248320, t := 128785, hrt := by decide, hc1 := Block30464.hc1360037, hpExp := Block30464.hpExp360037, ht := by decide },
  { original := ⟨30727, by norm_num⟩, p := 360049, hp := Block30464.hp360049, r := 194933, t := 213457, hrt := by decide, hc1 := Block30464.hc1360049, hpExp := Block30464.hpExp360049, ht := by decide },
  { original := ⟨30728, by norm_num⟩, p := 360071, hp := Block30464.hp360071, r := 156181, t := 313513, hrt := by decide, hc1 := Block30464.hc1360071, hpExp := Block30464.hpExp360071, ht := by decide },
  { original := ⟨30729, by norm_num⟩, p := 360089, hp := Block30464.hp360089, r := 17793, t := 302978, hrt := by decide, hc1 := Block30464.hc1360089, hpExp := Block30464.hpExp360089, ht := by decide },
  { original := ⟨30730, by norm_num⟩, p := 360089, hp := Block30464.hp360089, r := 256602, t := 285411, hrt := by decide, hc1 := Block30464.hc1360089, hpExp := Block30464.hpExp360089, ht := by decide },
  { original := ⟨30731, by norm_num⟩, p := 360089, hp := Block30464.hp360089, r := 304142, t := 131789, hrt := by decide, hc1 := Block30464.hc1360089, hpExp := Block30464.hpExp360089, ht := by decide },
  { original := ⟨30732, by norm_num⟩, p := 360091, hp := Block30464.hp360091, r := 81132, t := 352734, hrt := by decide, hc1 := Block30464.hc1360091, hpExp := Block30464.hpExp360091, ht := by decide },
  { original := ⟨30733, by norm_num⟩, p := 360091, hp := Block30464.hp360091, r := 289386, t := 7990, hrt := by decide, hc1 := Block30464.hc1360091, hpExp := Block30464.hpExp360091, ht := by decide },
  { original := ⟨30734, by norm_num⟩, p := 360091, hp := Block30464.hp360091, r := 332183, t := 359458, hrt := by decide, hc1 := Block30464.hc1360091, hpExp := Block30464.hpExp360091, ht := by decide },
  { original := ⟨30735, by norm_num⟩, p := 360163, hp := Block30464.hp360163, r := 350127, t := 353870, hrt := by decide, hc1 := Block30464.hc1360163, hpExp := Block30464.hpExp360163, ht := by decide },
  { original := ⟨30736, by norm_num⟩, p := 360167, hp := Block30464.hp360167, r := 94153, t := 329667, hrt := by decide, hc1 := Block30464.hc1360167, hpExp := Block30464.hpExp360167, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime30464 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert30464 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert30464_original : CertSeq 30464 cert30464 := by intro i; fin_cases i <;> rfl

theorem cert30464_rawRoot (i : Fin 256) : rawEval (cert30464 i).p (cert30464 i).r = 0 := by
  exact cert_rawRoot (cert30464 i)

@[simp] theorem prime30464_absNorm (i : Fin 256) :
    (prime30464 i).asIdeal.absNorm = (cert30464 i).p := by
  simp [prime30464]

@[simp] theorem prime30464_inertiaDeg (i : Fin 256) :
    (prime30464 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime30464]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert30464_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert30464_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30464_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30464_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
