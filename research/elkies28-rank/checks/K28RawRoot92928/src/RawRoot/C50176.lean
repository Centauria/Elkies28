import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block50176
theorem hp616003 : Nat.Prime 616003 := by norm_num
theorem hc1616003 : (K28Cubic.c1 : ZMod 616003) ≠ 0 := by decide
theorem hpExp616003 : ¬ 616003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616027 : Nat.Prime 616027 := by norm_num
theorem hc1616027 : (K28Cubic.c1 : ZMod 616027) ≠ 0 := by decide
theorem hpExp616027 : ¬ 616027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616079 : Nat.Prime 616079 := by norm_num
theorem hc1616079 : (K28Cubic.c1 : ZMod 616079) ≠ 0 := by decide
theorem hpExp616079 : ¬ 616079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616103 : Nat.Prime 616103 := by norm_num
theorem hc1616103 : (K28Cubic.c1 : ZMod 616103) ≠ 0 := by decide
theorem hpExp616103 : ¬ 616103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616117 : Nat.Prime 616117 := by norm_num
theorem hc1616117 : (K28Cubic.c1 : ZMod 616117) ≠ 0 := by decide
theorem hpExp616117 : ¬ 616117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616157 : Nat.Prime 616157 := by norm_num
theorem hc1616157 : (K28Cubic.c1 : ZMod 616157) ≠ 0 := by decide
theorem hpExp616157 : ¬ 616157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616169 : Nat.Prime 616169 := by norm_num
theorem hc1616169 : (K28Cubic.c1 : ZMod 616169) ≠ 0 := by decide
theorem hpExp616169 : ¬ 616169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616181 : Nat.Prime 616181 := by norm_num
theorem hc1616181 : (K28Cubic.c1 : ZMod 616181) ≠ 0 := by decide
theorem hpExp616181 : ¬ 616181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616207 : Nat.Prime 616207 := by norm_num
theorem hc1616207 : (K28Cubic.c1 : ZMod 616207) ≠ 0 := by decide
theorem hpExp616207 : ¬ 616207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616219 : Nat.Prime 616219 := by norm_num
theorem hc1616219 : (K28Cubic.c1 : ZMod 616219) ≠ 0 := by decide
theorem hpExp616219 : ¬ 616219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616223 : Nat.Prime 616223 := by norm_num
theorem hc1616223 : (K28Cubic.c1 : ZMod 616223) ≠ 0 := by decide
theorem hpExp616223 : ¬ 616223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616229 : Nat.Prime 616229 := by norm_num
theorem hc1616229 : (K28Cubic.c1 : ZMod 616229) ≠ 0 := by decide
theorem hpExp616229 : ¬ 616229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616243 : Nat.Prime 616243 := by norm_num
theorem hc1616243 : (K28Cubic.c1 : ZMod 616243) ≠ 0 := by decide
theorem hpExp616243 : ¬ 616243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616261 : Nat.Prime 616261 := by norm_num
theorem hc1616261 : (K28Cubic.c1 : ZMod 616261) ≠ 0 := by decide
theorem hpExp616261 : ¬ 616261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616277 : Nat.Prime 616277 := by norm_num
theorem hc1616277 : (K28Cubic.c1 : ZMod 616277) ≠ 0 := by decide
theorem hpExp616277 : ¬ 616277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616289 : Nat.Prime 616289 := by norm_num
theorem hc1616289 : (K28Cubic.c1 : ZMod 616289) ≠ 0 := by decide
theorem hpExp616289 : ¬ 616289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616313 : Nat.Prime 616313 := by norm_num
theorem hc1616313 : (K28Cubic.c1 : ZMod 616313) ≠ 0 := by decide
theorem hpExp616313 : ¬ 616313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616321 : Nat.Prime 616321 := by norm_num
theorem hc1616321 : (K28Cubic.c1 : ZMod 616321) ≠ 0 := by decide
theorem hpExp616321 : ¬ 616321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616327 : Nat.Prime 616327 := by norm_num
theorem hc1616327 : (K28Cubic.c1 : ZMod 616327) ≠ 0 := by decide
theorem hpExp616327 : ¬ 616327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616361 : Nat.Prime 616361 := by norm_num
theorem hc1616361 : (K28Cubic.c1 : ZMod 616361) ≠ 0 := by decide
theorem hpExp616361 : ¬ 616361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616391 : Nat.Prime 616391 := by norm_num
theorem hc1616391 : (K28Cubic.c1 : ZMod 616391) ≠ 0 := by decide
theorem hpExp616391 : ¬ 616391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616409 : Nat.Prime 616409 := by norm_num
theorem hc1616409 : (K28Cubic.c1 : ZMod 616409) ≠ 0 := by decide
theorem hpExp616409 : ¬ 616409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616433 : Nat.Prime 616433 := by norm_num
theorem hc1616433 : (K28Cubic.c1 : ZMod 616433) ≠ 0 := by decide
theorem hpExp616433 : ¬ 616433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616459 : Nat.Prime 616459 := by norm_num
theorem hc1616459 : (K28Cubic.c1 : ZMod 616459) ≠ 0 := by decide
theorem hpExp616459 : ¬ 616459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616481 : Nat.Prime 616481 := by norm_num
theorem hc1616481 : (K28Cubic.c1 : ZMod 616481) ≠ 0 := by decide
theorem hpExp616481 : ¬ 616481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616489 : Nat.Prime 616489 := by norm_num
theorem hc1616489 : (K28Cubic.c1 : ZMod 616489) ≠ 0 := by decide
theorem hpExp616489 : ¬ 616489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616507 : Nat.Prime 616507 := by norm_num
theorem hc1616507 : (K28Cubic.c1 : ZMod 616507) ≠ 0 := by decide
theorem hpExp616507 : ¬ 616507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616513 : Nat.Prime 616513 := by norm_num
theorem hc1616513 : (K28Cubic.c1 : ZMod 616513) ≠ 0 := by decide
theorem hpExp616513 : ¬ 616513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616519 : Nat.Prime 616519 := by norm_num
theorem hc1616519 : (K28Cubic.c1 : ZMod 616519) ≠ 0 := by decide
theorem hpExp616519 : ¬ 616519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616523 : Nat.Prime 616523 := by norm_num
theorem hc1616523 : (K28Cubic.c1 : ZMod 616523) ≠ 0 := by decide
theorem hpExp616523 : ¬ 616523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616529 : Nat.Prime 616529 := by norm_num
theorem hc1616529 : (K28Cubic.c1 : ZMod 616529) ≠ 0 := by decide
theorem hpExp616529 : ¬ 616529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616537 : Nat.Prime 616537 := by norm_num
theorem hc1616537 : (K28Cubic.c1 : ZMod 616537) ≠ 0 := by decide
theorem hpExp616537 : ¬ 616537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616547 : Nat.Prime 616547 := by norm_num
theorem hc1616547 : (K28Cubic.c1 : ZMod 616547) ≠ 0 := by decide
theorem hpExp616547 : ¬ 616547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616589 : Nat.Prime 616589 := by norm_num
theorem hc1616589 : (K28Cubic.c1 : ZMod 616589) ≠ 0 := by decide
theorem hpExp616589 : ¬ 616589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616597 : Nat.Prime 616597 := by norm_num
theorem hc1616597 : (K28Cubic.c1 : ZMod 616597) ≠ 0 := by decide
theorem hpExp616597 : ¬ 616597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616639 : Nat.Prime 616639 := by norm_num
theorem hc1616639 : (K28Cubic.c1 : ZMod 616639) ≠ 0 := by decide
theorem hpExp616639 : ¬ 616639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616643 : Nat.Prime 616643 := by norm_num
theorem hc1616643 : (K28Cubic.c1 : ZMod 616643) ≠ 0 := by decide
theorem hpExp616643 : ¬ 616643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616669 : Nat.Prime 616669 := by norm_num
theorem hc1616669 : (K28Cubic.c1 : ZMod 616669) ≠ 0 := by decide
theorem hpExp616669 : ¬ 616669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616673 : Nat.Prime 616673 := by norm_num
theorem hc1616673 : (K28Cubic.c1 : ZMod 616673) ≠ 0 := by decide
theorem hpExp616673 : ¬ 616673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616703 : Nat.Prime 616703 := by norm_num
theorem hc1616703 : (K28Cubic.c1 : ZMod 616703) ≠ 0 := by decide
theorem hpExp616703 : ¬ 616703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616717 : Nat.Prime 616717 := by norm_num
theorem hc1616717 : (K28Cubic.c1 : ZMod 616717) ≠ 0 := by decide
theorem hpExp616717 : ¬ 616717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616741 : Nat.Prime 616741 := by norm_num
theorem hc1616741 : (K28Cubic.c1 : ZMod 616741) ≠ 0 := by decide
theorem hpExp616741 : ¬ 616741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616757 : Nat.Prime 616757 := by norm_num
theorem hc1616757 : (K28Cubic.c1 : ZMod 616757) ≠ 0 := by decide
theorem hpExp616757 : ¬ 616757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616783 : Nat.Prime 616783 := by norm_num
theorem hc1616783 : (K28Cubic.c1 : ZMod 616783) ≠ 0 := by decide
theorem hpExp616783 : ¬ 616783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616787 : Nat.Prime 616787 := by norm_num
theorem hc1616787 : (K28Cubic.c1 : ZMod 616787) ≠ 0 := by decide
theorem hpExp616787 : ¬ 616787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616789 : Nat.Prime 616789 := by norm_num
theorem hc1616789 : (K28Cubic.c1 : ZMod 616789) ≠ 0 := by decide
theorem hpExp616789 : ¬ 616789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616793 : Nat.Prime 616793 := by norm_num
theorem hc1616793 : (K28Cubic.c1 : ZMod 616793) ≠ 0 := by decide
theorem hpExp616793 : ¬ 616793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616799 : Nat.Prime 616799 := by norm_num
theorem hc1616799 : (K28Cubic.c1 : ZMod 616799) ≠ 0 := by decide
theorem hpExp616799 : ¬ 616799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616841 : Nat.Prime 616841 := by norm_num
theorem hc1616841 : (K28Cubic.c1 : ZMod 616841) ≠ 0 := by decide
theorem hpExp616841 : ¬ 616841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616843 : Nat.Prime 616843 := by norm_num
theorem hc1616843 : (K28Cubic.c1 : ZMod 616843) ≠ 0 := by decide
theorem hpExp616843 : ¬ 616843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616849 : Nat.Prime 616849 := by norm_num
theorem hc1616849 : (K28Cubic.c1 : ZMod 616849) ≠ 0 := by decide
theorem hpExp616849 : ¬ 616849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616871 : Nat.Prime 616871 := by norm_num
theorem hc1616871 : (K28Cubic.c1 : ZMod 616871) ≠ 0 := by decide
theorem hpExp616871 : ¬ 616871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616897 : Nat.Prime 616897 := by norm_num
theorem hc1616897 : (K28Cubic.c1 : ZMod 616897) ≠ 0 := by decide
theorem hpExp616897 : ¬ 616897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616909 : Nat.Prime 616909 := by norm_num
theorem hc1616909 : (K28Cubic.c1 : ZMod 616909) ≠ 0 := by decide
theorem hpExp616909 : ¬ 616909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616943 : Nat.Prime 616943 := by norm_num
theorem hc1616943 : (K28Cubic.c1 : ZMod 616943) ≠ 0 := by decide
theorem hpExp616943 : ¬ 616943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616951 : Nat.Prime 616951 := by norm_num
theorem hc1616951 : (K28Cubic.c1 : ZMod 616951) ≠ 0 := by decide
theorem hpExp616951 : ¬ 616951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp616999 : Nat.Prime 616999 := by norm_num
theorem hc1616999 : (K28Cubic.c1 : ZMod 616999) ≠ 0 := by decide
theorem hpExp616999 : ¬ 616999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 616999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617011 : Nat.Prime 617011 := by norm_num
theorem hc1617011 : (K28Cubic.c1 : ZMod 617011) ≠ 0 := by decide
theorem hpExp617011 : ¬ 617011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617027 : Nat.Prime 617027 := by norm_num
theorem hc1617027 : (K28Cubic.c1 : ZMod 617027) ≠ 0 := by decide
theorem hpExp617027 : ¬ 617027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617039 : Nat.Prime 617039 := by norm_num
theorem hc1617039 : (K28Cubic.c1 : ZMod 617039) ≠ 0 := by decide
theorem hpExp617039 : ¬ 617039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617077 : Nat.Prime 617077 := by norm_num
theorem hc1617077 : (K28Cubic.c1 : ZMod 617077) ≠ 0 := by decide
theorem hpExp617077 : ¬ 617077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617119 : Nat.Prime 617119 := by norm_num
theorem hc1617119 : (K28Cubic.c1 : ZMod 617119) ≠ 0 := by decide
theorem hpExp617119 : ¬ 617119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617129 : Nat.Prime 617129 := by norm_num
theorem hc1617129 : (K28Cubic.c1 : ZMod 617129) ≠ 0 := by decide
theorem hpExp617129 : ¬ 617129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617131 : Nat.Prime 617131 := by norm_num
theorem hc1617131 : (K28Cubic.c1 : ZMod 617131) ≠ 0 := by decide
theorem hpExp617131 : ¬ 617131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617153 : Nat.Prime 617153 := by norm_num
theorem hc1617153 : (K28Cubic.c1 : ZMod 617153) ≠ 0 := by decide
theorem hpExp617153 : ¬ 617153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617161 : Nat.Prime 617161 := by norm_num
theorem hc1617161 : (K28Cubic.c1 : ZMod 617161) ≠ 0 := by decide
theorem hpExp617161 : ¬ 617161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617189 : Nat.Prime 617189 := by norm_num
theorem hc1617189 : (K28Cubic.c1 : ZMod 617189) ≠ 0 := by decide
theorem hpExp617189 : ¬ 617189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617231 : Nat.Prime 617231 := by norm_num
theorem hc1617231 : (K28Cubic.c1 : ZMod 617231) ≠ 0 := by decide
theorem hpExp617231 : ¬ 617231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617237 : Nat.Prime 617237 := by norm_num
theorem hc1617237 : (K28Cubic.c1 : ZMod 617237) ≠ 0 := by decide
theorem hpExp617237 : ¬ 617237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617257 : Nat.Prime 617257 := by norm_num
theorem hc1617257 : (K28Cubic.c1 : ZMod 617257) ≠ 0 := by decide
theorem hpExp617257 : ¬ 617257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617269 : Nat.Prime 617269 := by norm_num
theorem hc1617269 : (K28Cubic.c1 : ZMod 617269) ≠ 0 := by decide
theorem hpExp617269 : ¬ 617269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617273 : Nat.Prime 617273 := by norm_num
theorem hc1617273 : (K28Cubic.c1 : ZMod 617273) ≠ 0 := by decide
theorem hpExp617273 : ¬ 617273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617339 : Nat.Prime 617339 := by norm_num
theorem hc1617339 : (K28Cubic.c1 : ZMod 617339) ≠ 0 := by decide
theorem hpExp617339 : ¬ 617339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617341 : Nat.Prime 617341 := by norm_num
theorem hc1617341 : (K28Cubic.c1 : ZMod 617341) ≠ 0 := by decide
theorem hpExp617341 : ¬ 617341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617359 : Nat.Prime 617359 := by norm_num
theorem hc1617359 : (K28Cubic.c1 : ZMod 617359) ≠ 0 := by decide
theorem hpExp617359 : ¬ 617359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617363 : Nat.Prime 617363 := by norm_num
theorem hc1617363 : (K28Cubic.c1 : ZMod 617363) ≠ 0 := by decide
theorem hpExp617363 : ¬ 617363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617369 : Nat.Prime 617369 := by norm_num
theorem hc1617369 : (K28Cubic.c1 : ZMod 617369) ≠ 0 := by decide
theorem hpExp617369 : ¬ 617369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617387 : Nat.Prime 617387 := by norm_num
theorem hc1617387 : (K28Cubic.c1 : ZMod 617387) ≠ 0 := by decide
theorem hpExp617387 : ¬ 617387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617401 : Nat.Prime 617401 := by norm_num
theorem hc1617401 : (K28Cubic.c1 : ZMod 617401) ≠ 0 := by decide
theorem hpExp617401 : ¬ 617401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617411 : Nat.Prime 617411 := by norm_num
theorem hc1617411 : (K28Cubic.c1 : ZMod 617411) ≠ 0 := by decide
theorem hpExp617411 : ¬ 617411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617429 : Nat.Prime 617429 := by norm_num
theorem hc1617429 : (K28Cubic.c1 : ZMod 617429) ≠ 0 := by decide
theorem hpExp617429 : ¬ 617429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617453 : Nat.Prime 617453 := by norm_num
theorem hc1617453 : (K28Cubic.c1 : ZMod 617453) ≠ 0 := by decide
theorem hpExp617453 : ¬ 617453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617467 : Nat.Prime 617467 := by norm_num
theorem hc1617467 : (K28Cubic.c1 : ZMod 617467) ≠ 0 := by decide
theorem hpExp617467 : ¬ 617467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617471 : Nat.Prime 617471 := by norm_num
theorem hc1617471 : (K28Cubic.c1 : ZMod 617471) ≠ 0 := by decide
theorem hpExp617471 : ¬ 617471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617521 : Nat.Prime 617521 := by norm_num
theorem hc1617521 : (K28Cubic.c1 : ZMod 617521) ≠ 0 := by decide
theorem hpExp617521 : ¬ 617521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617531 : Nat.Prime 617531 := by norm_num
theorem hc1617531 : (K28Cubic.c1 : ZMod 617531) ≠ 0 := by decide
theorem hpExp617531 : ¬ 617531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617537 : Nat.Prime 617537 := by norm_num
theorem hc1617537 : (K28Cubic.c1 : ZMod 617537) ≠ 0 := by decide
theorem hpExp617537 : ¬ 617537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617579 : Nat.Prime 617579 := by norm_num
theorem hc1617579 : (K28Cubic.c1 : ZMod 617579) ≠ 0 := by decide
theorem hpExp617579 : ¬ 617579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617587 : Nat.Prime 617587 := by norm_num
theorem hc1617587 : (K28Cubic.c1 : ZMod 617587) ≠ 0 := by decide
theorem hpExp617587 : ¬ 617587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617651 : Nat.Prime 617651 := by norm_num
theorem hc1617651 : (K28Cubic.c1 : ZMod 617651) ≠ 0 := by decide
theorem hpExp617651 : ¬ 617651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617677 : Nat.Prime 617677 := by norm_num
theorem hc1617677 : (K28Cubic.c1 : ZMod 617677) ≠ 0 := by decide
theorem hpExp617677 : ¬ 617677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617681 : Nat.Prime 617681 := by norm_num
theorem hc1617681 : (K28Cubic.c1 : ZMod 617681) ≠ 0 := by decide
theorem hpExp617681 : ¬ 617681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617689 : Nat.Prime 617689 := by norm_num
theorem hc1617689 : (K28Cubic.c1 : ZMod 617689) ≠ 0 := by decide
theorem hpExp617689 : ¬ 617689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617693 : Nat.Prime 617693 := by norm_num
theorem hc1617693 : (K28Cubic.c1 : ZMod 617693) ≠ 0 := by decide
theorem hpExp617693 : ¬ 617693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617699 : Nat.Prime 617699 := by norm_num
theorem hc1617699 : (K28Cubic.c1 : ZMod 617699) ≠ 0 := by decide
theorem hpExp617699 : ¬ 617699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617707 : Nat.Prime 617707 := by norm_num
theorem hc1617707 : (K28Cubic.c1 : ZMod 617707) ≠ 0 := by decide
theorem hpExp617707 : ¬ 617707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617717 : Nat.Prime 617717 := by norm_num
theorem hc1617717 : (K28Cubic.c1 : ZMod 617717) ≠ 0 := by decide
theorem hpExp617717 : ¬ 617717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617719 : Nat.Prime 617719 := by norm_num
theorem hc1617719 : (K28Cubic.c1 : ZMod 617719) ≠ 0 := by decide
theorem hpExp617719 : ¬ 617719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617731 : Nat.Prime 617731 := by norm_num
theorem hc1617731 : (K28Cubic.c1 : ZMod 617731) ≠ 0 := by decide
theorem hpExp617731 : ¬ 617731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617761 : Nat.Prime 617761 := by norm_num
theorem hc1617761 : (K28Cubic.c1 : ZMod 617761) ≠ 0 := by decide
theorem hpExp617761 : ¬ 617761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617767 : Nat.Prime 617767 := by norm_num
theorem hc1617767 : (K28Cubic.c1 : ZMod 617767) ≠ 0 := by decide
theorem hpExp617767 : ¬ 617767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617777 : Nat.Prime 617777 := by norm_num
theorem hc1617777 : (K28Cubic.c1 : ZMod 617777) ≠ 0 := by decide
theorem hpExp617777 : ¬ 617777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617801 : Nat.Prime 617801 := by norm_num
theorem hc1617801 : (K28Cubic.c1 : ZMod 617801) ≠ 0 := by decide
theorem hpExp617801 : ¬ 617801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617819 : Nat.Prime 617819 := by norm_num
theorem hc1617819 : (K28Cubic.c1 : ZMod 617819) ≠ 0 := by decide
theorem hpExp617819 : ¬ 617819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617843 : Nat.Prime 617843 := by norm_num
theorem hc1617843 : (K28Cubic.c1 : ZMod 617843) ≠ 0 := by decide
theorem hpExp617843 : ¬ 617843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617857 : Nat.Prime 617857 := by norm_num
theorem hc1617857 : (K28Cubic.c1 : ZMod 617857) ≠ 0 := by decide
theorem hpExp617857 : ¬ 617857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617873 : Nat.Prime 617873 := by norm_num
theorem hc1617873 : (K28Cubic.c1 : ZMod 617873) ≠ 0 := by decide
theorem hpExp617873 : ¬ 617873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617879 : Nat.Prime 617879 := by norm_num
theorem hc1617879 : (K28Cubic.c1 : ZMod 617879) ≠ 0 := by decide
theorem hpExp617879 : ¬ 617879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617887 : Nat.Prime 617887 := by norm_num
theorem hc1617887 : (K28Cubic.c1 : ZMod 617887) ≠ 0 := by decide
theorem hpExp617887 : ¬ 617887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617917 : Nat.Prime 617917 := by norm_num
theorem hc1617917 : (K28Cubic.c1 : ZMod 617917) ≠ 0 := by decide
theorem hpExp617917 : ¬ 617917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617951 : Nat.Prime 617951 := by norm_num
theorem hc1617951 : (K28Cubic.c1 : ZMod 617951) ≠ 0 := by decide
theorem hpExp617951 : ¬ 617951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617959 : Nat.Prime 617959 := by norm_num
theorem hc1617959 : (K28Cubic.c1 : ZMod 617959) ≠ 0 := by decide
theorem hpExp617959 : ¬ 617959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617963 : Nat.Prime 617963 := by norm_num
theorem hc1617963 : (K28Cubic.c1 : ZMod 617963) ≠ 0 := by decide
theorem hpExp617963 : ¬ 617963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617971 : Nat.Prime 617971 := by norm_num
theorem hc1617971 : (K28Cubic.c1 : ZMod 617971) ≠ 0 := by decide
theorem hpExp617971 : ¬ 617971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp617983 : Nat.Prime 617983 := by norm_num
theorem hc1617983 : (K28Cubic.c1 : ZMod 617983) ≠ 0 := by decide
theorem hpExp617983 : ¬ 617983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 617983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618029 : Nat.Prime 618029 := by norm_num
theorem hc1618029 : (K28Cubic.c1 : ZMod 618029) ≠ 0 := by decide
theorem hpExp618029 : ¬ 618029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618031 : Nat.Prime 618031 := by norm_num
theorem hc1618031 : (K28Cubic.c1 : ZMod 618031) ≠ 0 := by decide
theorem hpExp618031 : ¬ 618031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618041 : Nat.Prime 618041 := by norm_num
theorem hc1618041 : (K28Cubic.c1 : ZMod 618041) ≠ 0 := by decide
theorem hpExp618041 : ¬ 618041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618119 : Nat.Prime 618119 := by norm_num
theorem hc1618119 : (K28Cubic.c1 : ZMod 618119) ≠ 0 := by decide
theorem hpExp618119 : ¬ 618119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618173 : Nat.Prime 618173 := by norm_num
theorem hc1618173 : (K28Cubic.c1 : ZMod 618173) ≠ 0 := by decide
theorem hpExp618173 : ¬ 618173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618199 : Nat.Prime 618199 := by norm_num
theorem hc1618199 : (K28Cubic.c1 : ZMod 618199) ≠ 0 := by decide
theorem hpExp618199 : ¬ 618199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618227 : Nat.Prime 618227 := by norm_num
theorem hc1618227 : (K28Cubic.c1 : ZMod 618227) ≠ 0 := by decide
theorem hpExp618227 : ¬ 618227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618229 : Nat.Prime 618229 := by norm_num
theorem hc1618229 : (K28Cubic.c1 : ZMod 618229) ≠ 0 := by decide
theorem hpExp618229 : ¬ 618229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618253 : Nat.Prime 618253 := by norm_num
theorem hc1618253 : (K28Cubic.c1 : ZMod 618253) ≠ 0 := by decide
theorem hpExp618253 : ¬ 618253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618257 : Nat.Prime 618257 := by norm_num
theorem hc1618257 : (K28Cubic.c1 : ZMod 618257) ≠ 0 := by decide
theorem hpExp618257 : ¬ 618257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618271 : Nat.Prime 618271 := by norm_num
theorem hc1618271 : (K28Cubic.c1 : ZMod 618271) ≠ 0 := by decide
theorem hpExp618271 : ¬ 618271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618287 : Nat.Prime 618287 := by norm_num
theorem hc1618287 : (K28Cubic.c1 : ZMod 618287) ≠ 0 := by decide
theorem hpExp618287 : ¬ 618287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618347 : Nat.Prime 618347 := by norm_num
theorem hc1618347 : (K28Cubic.c1 : ZMod 618347) ≠ 0 := by decide
theorem hpExp618347 : ¬ 618347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618349 : Nat.Prime 618349 := by norm_num
theorem hc1618349 : (K28Cubic.c1 : ZMod 618349) ≠ 0 := by decide
theorem hpExp618349 : ¬ 618349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618377 : Nat.Prime 618377 := by norm_num
theorem hc1618377 : (K28Cubic.c1 : ZMod 618377) ≠ 0 := by decide
theorem hpExp618377 : ¬ 618377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618407 : Nat.Prime 618407 := by norm_num
theorem hc1618407 : (K28Cubic.c1 : ZMod 618407) ≠ 0 := by decide
theorem hpExp618407 : ¬ 618407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618413 : Nat.Prime 618413 := by norm_num
theorem hc1618413 : (K28Cubic.c1 : ZMod 618413) ≠ 0 := by decide
theorem hpExp618413 : ¬ 618413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618421 : Nat.Prime 618421 := by norm_num
theorem hc1618421 : (K28Cubic.c1 : ZMod 618421) ≠ 0 := by decide
theorem hpExp618421 : ¬ 618421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618437 : Nat.Prime 618437 := by norm_num
theorem hc1618437 : (K28Cubic.c1 : ZMod 618437) ≠ 0 := by decide
theorem hpExp618437 : ¬ 618437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618509 : Nat.Prime 618509 := by norm_num
theorem hc1618509 : (K28Cubic.c1 : ZMod 618509) ≠ 0 := by decide
theorem hpExp618509 : ¬ 618509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618547 : Nat.Prime 618547 := by norm_num
theorem hc1618547 : (K28Cubic.c1 : ZMod 618547) ≠ 0 := by decide
theorem hpExp618547 : ¬ 618547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618571 : Nat.Prime 618571 := by norm_num
theorem hc1618571 : (K28Cubic.c1 : ZMod 618571) ≠ 0 := by decide
theorem hpExp618571 : ¬ 618571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618577 : Nat.Prime 618577 := by norm_num
theorem hc1618577 : (K28Cubic.c1 : ZMod 618577) ≠ 0 := by decide
theorem hpExp618577 : ¬ 618577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618581 : Nat.Prime 618581 := by norm_num
theorem hc1618581 : (K28Cubic.c1 : ZMod 618581) ≠ 0 := by decide
theorem hpExp618581 : ¬ 618581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618593 : Nat.Prime 618593 := by norm_num
theorem hc1618593 : (K28Cubic.c1 : ZMod 618593) ≠ 0 := by decide
theorem hpExp618593 : ¬ 618593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618643 : Nat.Prime 618643 := by norm_num
theorem hc1618643 : (K28Cubic.c1 : ZMod 618643) ≠ 0 := by decide
theorem hpExp618643 : ¬ 618643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618679 : Nat.Prime 618679 := by norm_num
theorem hc1618679 : (K28Cubic.c1 : ZMod 618679) ≠ 0 := by decide
theorem hpExp618679 : ¬ 618679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618707 : Nat.Prime 618707 := by norm_num
theorem hc1618707 : (K28Cubic.c1 : ZMod 618707) ≠ 0 := by decide
theorem hpExp618707 : ¬ 618707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618833 : Nat.Prime 618833 := by norm_num
theorem hc1618833 : (K28Cubic.c1 : ZMod 618833) ≠ 0 := by decide
theorem hpExp618833 : ¬ 618833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618847 : Nat.Prime 618847 := by norm_num
theorem hc1618847 : (K28Cubic.c1 : ZMod 618847) ≠ 0 := by decide
theorem hpExp618847 : ¬ 618847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618857 : Nat.Prime 618857 := by norm_num
theorem hc1618857 : (K28Cubic.c1 : ZMod 618857) ≠ 0 := by decide
theorem hpExp618857 : ¬ 618857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618859 : Nat.Prime 618859 := by norm_num
theorem hc1618859 : (K28Cubic.c1 : ZMod 618859) ≠ 0 := by decide
theorem hpExp618859 : ¬ 618859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618883 : Nat.Prime 618883 := by norm_num
theorem hc1618883 : (K28Cubic.c1 : ZMod 618883) ≠ 0 := by decide
theorem hpExp618883 : ¬ 618883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618913 : Nat.Prime 618913 := by norm_num
theorem hc1618913 : (K28Cubic.c1 : ZMod 618913) ≠ 0 := by decide
theorem hpExp618913 : ¬ 618913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618929 : Nat.Prime 618929 := by norm_num
theorem hc1618929 : (K28Cubic.c1 : ZMod 618929) ≠ 0 := by decide
theorem hpExp618929 : ¬ 618929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618941 : Nat.Prime 618941 := by norm_num
theorem hc1618941 : (K28Cubic.c1 : ZMod 618941) ≠ 0 := by decide
theorem hpExp618941 : ¬ 618941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618971 : Nat.Prime 618971 := by norm_num
theorem hc1618971 : (K28Cubic.c1 : ZMod 618971) ≠ 0 := by decide
theorem hpExp618971 : ¬ 618971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618991 : Nat.Prime 618991 := by norm_num
theorem hc1618991 : (K28Cubic.c1 : ZMod 618991) ≠ 0 := by decide
theorem hpExp618991 : ¬ 618991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp618997 : Nat.Prime 618997 := by norm_num
theorem hc1618997 : (K28Cubic.c1 : ZMod 618997) ≠ 0 := by decide
theorem hpExp618997 : ¬ 618997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 618997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619007 : Nat.Prime 619007 := by norm_num
theorem hc1619007 : (K28Cubic.c1 : ZMod 619007) ≠ 0 := by decide
theorem hpExp619007 : ¬ 619007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619019 : Nat.Prime 619019 := by norm_num
theorem hc1619019 : (K28Cubic.c1 : ZMod 619019) ≠ 0 := by decide
theorem hpExp619019 : ¬ 619019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619027 : Nat.Prime 619027 := by norm_num
theorem hc1619027 : (K28Cubic.c1 : ZMod 619027) ≠ 0 := by decide
theorem hpExp619027 : ¬ 619027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619057 : Nat.Prime 619057 := by norm_num
theorem hc1619057 : (K28Cubic.c1 : ZMod 619057) ≠ 0 := by decide
theorem hpExp619057 : ¬ 619057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619061 : Nat.Prime 619061 := by norm_num
theorem hc1619061 : (K28Cubic.c1 : ZMod 619061) ≠ 0 := by decide
theorem hpExp619061 : ¬ 619061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619067 : Nat.Prime 619067 := by norm_num
theorem hc1619067 : (K28Cubic.c1 : ZMod 619067) ≠ 0 := by decide
theorem hpExp619067 : ¬ 619067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619079 : Nat.Prime 619079 := by norm_num
theorem hc1619079 : (K28Cubic.c1 : ZMod 619079) ≠ 0 := by decide
theorem hpExp619079 : ¬ 619079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619117 : Nat.Prime 619117 := by norm_num
theorem hc1619117 : (K28Cubic.c1 : ZMod 619117) ≠ 0 := by decide
theorem hpExp619117 : ¬ 619117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619139 : Nat.Prime 619139 := by norm_num
theorem hc1619139 : (K28Cubic.c1 : ZMod 619139) ≠ 0 := by decide
theorem hpExp619139 : ¬ 619139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619159 : Nat.Prime 619159 := by norm_num
theorem hc1619159 : (K28Cubic.c1 : ZMod 619159) ≠ 0 := by decide
theorem hpExp619159 : ¬ 619159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block50176

/-- Raw-root certificates 50176 through 50431; original columns are stored explicitly. -/
def cert50176 : Fin 256 → RootCert := ![
  { original := ⟨50193, by norm_num⟩, p := 616003, hp := Block50176.hp616003, r := 131341, t := 165872, hrt := by decide, hc1 := Block50176.hc1616003, hpExp := Block50176.hpExp616003, ht := by decide },
  { original := ⟨50194, by norm_num⟩, p := 616027, hp := Block50176.hp616027, r := 108738, t := 136855, hrt := by decide, hc1 := Block50176.hc1616027, hpExp := Block50176.hpExp616027, ht := by decide },
  { original := ⟨50195, by norm_num⟩, p := 616079, hp := Block50176.hp616079, r := 88563, t := 518359, hrt := by decide, hc1 := Block50176.hc1616079, hpExp := Block50176.hpExp616079, ht := by decide },
  { original := ⟨50196, by norm_num⟩, p := 616103, hp := Block50176.hp616103, r := 561036, t := 187145, hrt := by decide, hc1 := Block50176.hc1616103, hpExp := Block50176.hpExp616103, ht := by decide },
  { original := ⟨50197, by norm_num⟩, p := 616117, hp := Block50176.hp616117, r := 52916, t := 272170, hrt := by decide, hc1 := Block50176.hc1616117, hpExp := Block50176.hpExp616117, ht := by decide },
  { original := ⟨50198, by norm_num⟩, p := 616157, hp := Block50176.hp616157, r := 78628, t := 8914, hrt := by decide, hc1 := Block50176.hc1616157, hpExp := Block50176.hpExp616157, ht := by decide },
  { original := ⟨50199, by norm_num⟩, p := 616169, hp := Block50176.hp616169, r := 518143, t := 403199, hrt := by decide, hc1 := Block50176.hc1616169, hpExp := Block50176.hpExp616169, ht := by decide },
  { original := ⟨50200, by norm_num⟩, p := 616181, hp := Block50176.hp616181, r := 203558, t := 180118, hrt := by decide, hc1 := Block50176.hc1616181, hpExp := Block50176.hpExp616181, ht := by decide },
  { original := ⟨50201, by norm_num⟩, p := 616207, hp := Block50176.hp616207, r := 233194, t := 44573, hrt := by decide, hc1 := Block50176.hc1616207, hpExp := Block50176.hpExp616207, ht := by decide },
  { original := ⟨50202, by norm_num⟩, p := 616219, hp := Block50176.hp616219, r := 22035, t := 87902, hrt := by decide, hc1 := Block50176.hc1616219, hpExp := Block50176.hpExp616219, ht := by decide },
  { original := ⟨50203, by norm_num⟩, p := 616223, hp := Block50176.hp616223, r := 190795, t := 235701, hrt := by decide, hc1 := Block50176.hc1616223, hpExp := Block50176.hpExp616223, ht := by decide },
  { original := ⟨50204, by norm_num⟩, p := 616229, hp := Block50176.hp616229, r := 213216, t := 537206, hrt := by decide, hc1 := Block50176.hc1616229, hpExp := Block50176.hpExp616229, ht := by decide },
  { original := ⟨50205, by norm_num⟩, p := 616243, hp := Block50176.hp616243, r := 329453, t := 68054, hrt := by decide, hc1 := Block50176.hc1616243, hpExp := Block50176.hpExp616243, ht := by decide },
  { original := ⟨50206, by norm_num⟩, p := 616261, hp := Block50176.hp616261, r := 558591, t := 452557, hrt := by decide, hc1 := Block50176.hc1616261, hpExp := Block50176.hpExp616261, ht := by decide },
  { original := ⟨50207, by norm_num⟩, p := 616277, hp := Block50176.hp616277, r := 393554, t := 140420, hrt := by decide, hc1 := Block50176.hc1616277, hpExp := Block50176.hpExp616277, ht := by decide },
  { original := ⟨50208, by norm_num⟩, p := 616289, hp := Block50176.hp616289, r := 495976, t := 440010, hrt := by decide, hc1 := Block50176.hc1616289, hpExp := Block50176.hpExp616289, ht := by decide },
  { original := ⟨50209, by norm_num⟩, p := 616313, hp := Block50176.hp616313, r := 22048, t := 324679, hrt := by decide, hc1 := Block50176.hc1616313, hpExp := Block50176.hpExp616313, ht := by decide },
  { original := ⟨50210, by norm_num⟩, p := 616321, hp := Block50176.hp616321, r := 224840, t := 7239, hrt := by decide, hc1 := Block50176.hc1616321, hpExp := Block50176.hpExp616321, ht := by decide },
  { original := ⟨50211, by norm_num⟩, p := 616327, hp := Block50176.hp616327, r := 97373, t := 414291, hrt := by decide, hc1 := Block50176.hc1616327, hpExp := Block50176.hpExp616327, ht := by decide },
  { original := ⟨50212, by norm_num⟩, p := 616361, hp := Block50176.hp616361, r := 470385, t := 249973, hrt := by decide, hc1 := Block50176.hc1616361, hpExp := Block50176.hpExp616361, ht := by decide },
  { original := ⟨50213, by norm_num⟩, p := 616391, hp := Block50176.hp616391, r := 97032, t := 372171, hrt := by decide, hc1 := Block50176.hc1616391, hpExp := Block50176.hpExp616391, ht := by decide },
  { original := ⟨50214, by norm_num⟩, p := 616391, hp := Block50176.hp616391, r := 309892, t := 499422, hrt := by decide, hc1 := Block50176.hc1616391, hpExp := Block50176.hpExp616391, ht := by decide },
  { original := ⟨50215, by norm_num⟩, p := 616391, hp := Block50176.hp616391, r := 369039, t := 361189, hrt := by decide, hc1 := Block50176.hc1616391, hpExp := Block50176.hpExp616391, ht := by decide },
  { original := ⟨50216, by norm_num⟩, p := 616409, hp := Block50176.hp616409, r := 138863, t := 85969, hrt := by decide, hc1 := Block50176.hc1616409, hpExp := Block50176.hpExp616409, ht := by decide },
  { original := ⟨50217, by norm_num⟩, p := 616433, hp := Block50176.hp616433, r := 101463, t := 418563, hrt := by decide, hc1 := Block50176.hc1616433, hpExp := Block50176.hpExp616433, ht := by decide },
  { original := ⟨50218, by norm_num⟩, p := 616433, hp := Block50176.hp616433, r := 203046, t := 178713, hrt := by decide, hc1 := Block50176.hc1616433, hpExp := Block50176.hpExp616433, ht := by decide },
  { original := ⟨50219, by norm_num⟩, p := 616433, hp := Block50176.hp616433, r := 441003, t := 19157, hrt := by decide, hc1 := Block50176.hc1616433, hpExp := Block50176.hpExp616433, ht := by decide },
  { original := ⟨50220, by norm_num⟩, p := 616459, hp := Block50176.hp616459, r := 157955, t := 162347, hrt := by decide, hc1 := Block50176.hc1616459, hpExp := Block50176.hpExp616459, ht := by decide },
  { original := ⟨50221, by norm_num⟩, p := 616459, hp := Block50176.hp616459, r := 171667, t := 189445, hrt := by decide, hc1 := Block50176.hc1616459, hpExp := Block50176.hpExp616459, ht := by decide },
  { original := ⟨50222, by norm_num⟩, p := 616459, hp := Block50176.hp616459, r := 178928, t := 264667, hrt := by decide, hc1 := Block50176.hc1616459, hpExp := Block50176.hpExp616459, ht := by decide },
  { original := ⟨50223, by norm_num⟩, p := 616481, hp := Block50176.hp616481, r := 148550, t := 395990, hrt := by decide, hc1 := Block50176.hc1616481, hpExp := Block50176.hpExp616481, ht := by decide },
  { original := ⟨50224, by norm_num⟩, p := 616481, hp := Block50176.hp616481, r := 353252, t := 262053, hrt := by decide, hc1 := Block50176.hc1616481, hpExp := Block50176.hpExp616481, ht := by decide },
  { original := ⟨50225, by norm_num⟩, p := 616481, hp := Block50176.hp616481, r := 417277, t := 574919, hrt := by decide, hc1 := Block50176.hc1616481, hpExp := Block50176.hpExp616481, ht := by decide },
  { original := ⟨50226, by norm_num⟩, p := 616489, hp := Block50176.hp616489, r := 32375, t := 561419, hrt := by decide, hc1 := Block50176.hc1616489, hpExp := Block50176.hpExp616489, ht := by decide },
  { original := ⟨50227, by norm_num⟩, p := 616489, hp := Block50176.hp616489, r := 385219, t := 179494, hrt := by decide, hc1 := Block50176.hc1616489, hpExp := Block50176.hpExp616489, ht := by decide },
  { original := ⟨50228, by norm_num⟩, p := 616489, hp := Block50176.hp616489, r := 452760, t := 492065, hrt := by decide, hc1 := Block50176.hc1616489, hpExp := Block50176.hpExp616489, ht := by decide },
  { original := ⟨50229, by norm_num⟩, p := 616507, hp := Block50176.hp616507, r := 355163, t := 137385, hrt := by decide, hc1 := Block50176.hc1616507, hpExp := Block50176.hpExp616507, ht := by decide },
  { original := ⟨50230, by norm_num⟩, p := 616513, hp := Block50176.hp616513, r := 78064, t := 530240, hrt := by decide, hc1 := Block50176.hc1616513, hpExp := Block50176.hpExp616513, ht := by decide },
  { original := ⟨50231, by norm_num⟩, p := 616519, hp := Block50176.hp616519, r := 296002, t := 144544, hrt := by decide, hc1 := Block50176.hc1616519, hpExp := Block50176.hpExp616519, ht := by decide },
  { original := ⟨50232, by norm_num⟩, p := 616523, hp := Block50176.hp616523, r := 472891, t := 124976, hrt := by decide, hc1 := Block50176.hc1616523, hpExp := Block50176.hpExp616523, ht := by decide },
  { original := ⟨50233, by norm_num⟩, p := 616523, hp := Block50176.hp616523, r := 542480, t := 600468, hrt := by decide, hc1 := Block50176.hc1616523, hpExp := Block50176.hpExp616523, ht := by decide },
  { original := ⟨50234, by norm_num⟩, p := 616523, hp := Block50176.hp616523, r := 579350, t := 507602, hrt := by decide, hc1 := Block50176.hc1616523, hpExp := Block50176.hpExp616523, ht := by decide },
  { original := ⟨50235, by norm_num⟩, p := 616529, hp := Block50176.hp616529, r := 466493, t := 329215, hrt := by decide, hc1 := Block50176.hc1616529, hpExp := Block50176.hpExp616529, ht := by decide },
  { original := ⟨50236, by norm_num⟩, p := 616537, hp := Block50176.hp616537, r := 286052, t := 217347, hrt := by decide, hc1 := Block50176.hc1616537, hpExp := Block50176.hpExp616537, ht := by decide },
  { original := ⟨50237, by norm_num⟩, p := 616537, hp := Block50176.hp616537, r := 522599, t := 156614, hrt := by decide, hc1 := Block50176.hc1616537, hpExp := Block50176.hpExp616537, ht := by decide },
  { original := ⟨50238, by norm_num⟩, p := 616537, hp := Block50176.hp616537, r := 575417, t := 242576, hrt := by decide, hc1 := Block50176.hc1616537, hpExp := Block50176.hpExp616537, ht := by decide },
  { original := ⟨50239, by norm_num⟩, p := 616547, hp := Block50176.hp616547, r := 34548, t := 179871, hrt := by decide, hc1 := Block50176.hc1616547, hpExp := Block50176.hpExp616547, ht := by decide },
  { original := ⟨50240, by norm_num⟩, p := 616547, hp := Block50176.hp616547, r := 38686, t := 207708, hrt := by decide, hc1 := Block50176.hc1616547, hpExp := Block50176.hpExp616547, ht := by decide },
  { original := ⟨50241, by norm_num⟩, p := 616547, hp := Block50176.hp616547, r := 479035, t := 228968, hrt := by decide, hc1 := Block50176.hc1616547, hpExp := Block50176.hpExp616547, ht := by decide },
  { original := ⟨50242, by norm_num⟩, p := 616589, hp := Block50176.hp616589, r := 119671, t := 461471, hrt := by decide, hc1 := Block50176.hc1616589, hpExp := Block50176.hpExp616589, ht := by decide },
  { original := ⟨50243, by norm_num⟩, p := 616589, hp := Block50176.hp616589, r := 159021, t := 197942, hrt := by decide, hc1 := Block50176.hc1616589, hpExp := Block50176.hpExp616589, ht := by decide },
  { original := ⟨50244, by norm_num⟩, p := 616589, hp := Block50176.hp616589, r := 365298, t := 573765, hrt := by decide, hc1 := Block50176.hc1616589, hpExp := Block50176.hpExp616589, ht := by decide },
  { original := ⟨50245, by norm_num⟩, p := 616597, hp := Block50176.hp616597, r := 261226, t := 437687, hrt := by decide, hc1 := Block50176.hc1616597, hpExp := Block50176.hpExp616597, ht := by decide },
  { original := ⟨50246, by norm_num⟩, p := 616597, hp := Block50176.hp616597, r := 362093, t := 152602, hrt := by decide, hc1 := Block50176.hc1616597, hpExp := Block50176.hpExp616597, ht := by decide },
  { original := ⟨50247, by norm_num⟩, p := 616597, hp := Block50176.hp616597, r := 503416, t := 26308, hrt := by decide, hc1 := Block50176.hc1616597, hpExp := Block50176.hpExp616597, ht := by decide },
  { original := ⟨50248, by norm_num⟩, p := 616639, hp := Block50176.hp616639, r := 379876, t := 165575, hrt := by decide, hc1 := Block50176.hc1616639, hpExp := Block50176.hpExp616639, ht := by decide },
  { original := ⟨50249, by norm_num⟩, p := 616643, hp := Block50176.hp616643, r := 191615, t := 11622, hrt := by decide, hc1 := Block50176.hc1616643, hpExp := Block50176.hpExp616643, ht := by decide },
  { original := ⟨50250, by norm_num⟩, p := 616669, hp := Block50176.hp616669, r := 32143, t := 202016, hrt := by decide, hc1 := Block50176.hc1616669, hpExp := Block50176.hpExp616669, ht := by decide },
  { original := ⟨50251, by norm_num⟩, p := 616673, hp := Block50176.hp616673, r := 164825, t := 373996, hrt := by decide, hc1 := Block50176.hc1616673, hpExp := Block50176.hpExp616673, ht := by decide },
  { original := ⟨50252, by norm_num⟩, p := 616703, hp := Block50176.hp616703, r := 175510, t := 452941, hrt := by decide, hc1 := Block50176.hc1616703, hpExp := Block50176.hpExp616703, ht := by decide },
  { original := ⟨50253, by norm_num⟩, p := 616703, hp := Block50176.hp616703, r := 205612, t := 83715, hrt := by decide, hc1 := Block50176.hc1616703, hpExp := Block50176.hpExp616703, ht := by decide },
  { original := ⟨50254, by norm_num⟩, p := 616703, hp := Block50176.hp616703, r := 388624, t := 80047, hrt := by decide, hc1 := Block50176.hc1616703, hpExp := Block50176.hpExp616703, ht := by decide },
  { original := ⟨50255, by norm_num⟩, p := 616717, hp := Block50176.hp616717, r := 277873, t := 282863, hrt := by decide, hc1 := Block50176.hc1616717, hpExp := Block50176.hpExp616717, ht := by decide },
  { original := ⟨50256, by norm_num⟩, p := 616741, hp := Block50176.hp616741, r := 102854, t := 82496, hrt := by decide, hc1 := Block50176.hc1616741, hpExp := Block50176.hpExp616741, ht := by decide },
  { original := ⟨50257, by norm_num⟩, p := 616741, hp := Block50176.hp616741, r := 205315, t := 502111, hrt := by decide, hc1 := Block50176.hc1616741, hpExp := Block50176.hpExp616741, ht := by decide },
  { original := ⟨50258, by norm_num⟩, p := 616741, hp := Block50176.hp616741, r := 417769, t := 32134, hrt := by decide, hc1 := Block50176.hc1616741, hpExp := Block50176.hpExp616741, ht := by decide },
  { original := ⟨50259, by norm_num⟩, p := 616757, hp := Block50176.hp616757, r := 121789, t := 161148, hrt := by decide, hc1 := Block50176.hc1616757, hpExp := Block50176.hpExp616757, ht := by decide },
  { original := ⟨50260, by norm_num⟩, p := 616757, hp := Block50176.hp616757, r := 174345, t := 336121, hrt := by decide, hc1 := Block50176.hc1616757, hpExp := Block50176.hpExp616757, ht := by decide },
  { original := ⟨50261, by norm_num⟩, p := 616757, hp := Block50176.hp616757, r := 485901, t := 119488, hrt := by decide, hc1 := Block50176.hc1616757, hpExp := Block50176.hpExp616757, ht := by decide },
  { original := ⟨50262, by norm_num⟩, p := 616783, hp := Block50176.hp616783, r := 176557, t := 318867, hrt := by decide, hc1 := Block50176.hc1616783, hpExp := Block50176.hpExp616783, ht := by decide },
  { original := ⟨50263, by norm_num⟩, p := 616787, hp := Block50176.hp616787, r := 355497, t := 242874, hrt := by decide, hc1 := Block50176.hc1616787, hpExp := Block50176.hpExp616787, ht := by decide },
  { original := ⟨50264, by norm_num⟩, p := 616789, hp := Block50176.hp616789, r := 580297, t := 118483, hrt := by decide, hc1 := Block50176.hc1616789, hpExp := Block50176.hpExp616789, ht := by decide },
  { original := ⟨50265, by norm_num⟩, p := 616793, hp := Block50176.hp616793, r := 309906, t := 551717, hrt := by decide, hc1 := Block50176.hc1616793, hpExp := Block50176.hpExp616793, ht := by decide },
  { original := ⟨50266, by norm_num⟩, p := 616793, hp := Block50176.hp616793, r := 331572, t := 195135, hrt := by decide, hc1 := Block50176.hc1616793, hpExp := Block50176.hpExp616793, ht := by decide },
  { original := ⟨50267, by norm_num⟩, p := 616793, hp := Block50176.hp616793, r := 419268, t := 486734, hrt := by decide, hc1 := Block50176.hc1616793, hpExp := Block50176.hpExp616793, ht := by decide },
  { original := ⟨50268, by norm_num⟩, p := 616799, hp := Block50176.hp616799, r := 99012, t := 510436, hrt := by decide, hc1 := Block50176.hc1616799, hpExp := Block50176.hpExp616799, ht := by decide },
  { original := ⟨50269, by norm_num⟩, p := 616841, hp := Block50176.hp616841, r := 73726, t := 533723, hrt := by decide, hc1 := Block50176.hc1616841, hpExp := Block50176.hpExp616841, ht := by decide },
  { original := ⟨50270, by norm_num⟩, p := 616841, hp := Block50176.hp616841, r := 231647, t := 145045, hrt := by decide, hc1 := Block50176.hc1616841, hpExp := Block50176.hpExp616841, ht := by decide },
  { original := ⟨50271, by norm_num⟩, p := 616841, hp := Block50176.hp616841, r := 369077, t := 554914, hrt := by decide, hc1 := Block50176.hc1616841, hpExp := Block50176.hpExp616841, ht := by decide },
  { original := ⟨50272, by norm_num⟩, p := 616843, hp := Block50176.hp616843, r := 535190, t := 498713, hrt := by decide, hc1 := Block50176.hc1616843, hpExp := Block50176.hpExp616843, ht := by decide },
  { original := ⟨50273, by norm_num⟩, p := 616849, hp := Block50176.hp616849, r := 453420, t := 86711, hrt := by decide, hc1 := Block50176.hc1616849, hpExp := Block50176.hpExp616849, ht := by decide },
  { original := ⟨50274, by norm_num⟩, p := 616871, hp := Block50176.hp616871, r := 169916, t := 383298, hrt := by decide, hc1 := Block50176.hc1616871, hpExp := Block50176.hpExp616871, ht := by decide },
  { original := ⟨50275, by norm_num⟩, p := 616871, hp := Block50176.hp616871, r := 197499, t := 532336, hrt := by decide, hc1 := Block50176.hc1616871, hpExp := Block50176.hpExp616871, ht := by decide },
  { original := ⟨50276, by norm_num⟩, p := 616871, hp := Block50176.hp616871, r := 330415, t := 318108, hrt := by decide, hc1 := Block50176.hc1616871, hpExp := Block50176.hpExp616871, ht := by decide },
  { original := ⟨50277, by norm_num⟩, p := 616897, hp := Block50176.hp616897, r := 547193, t := 607714, hrt := by decide, hc1 := Block50176.hc1616897, hpExp := Block50176.hpExp616897, ht := by decide },
  { original := ⟨50278, by norm_num⟩, p := 616909, hp := Block50176.hp616909, r := 20195, t := 475637, hrt := by decide, hc1 := Block50176.hc1616909, hpExp := Block50176.hpExp616909, ht := by decide },
  { original := ⟨50279, by norm_num⟩, p := 616943, hp := Block50176.hp616943, r := 290371, t := 335135, hrt := by decide, hc1 := Block50176.hc1616943, hpExp := Block50176.hpExp616943, ht := by decide },
  { original := ⟨50280, by norm_num⟩, p := 616951, hp := Block50176.hp616951, r := 181680, t := 348831, hrt := by decide, hc1 := Block50176.hc1616951, hpExp := Block50176.hpExp616951, ht := by decide },
  { original := ⟨50281, by norm_num⟩, p := 616999, hp := Block50176.hp616999, r := 288545, t := 13206, hrt := by decide, hc1 := Block50176.hc1616999, hpExp := Block50176.hpExp616999, ht := by decide },
  { original := ⟨50282, by norm_num⟩, p := 617011, hp := Block50176.hp617011, r := 521442, t := 437217, hrt := by decide, hc1 := Block50176.hc1617011, hpExp := Block50176.hpExp617011, ht := by decide },
  { original := ⟨50283, by norm_num⟩, p := 617027, hp := Block50176.hp617027, r := 349700, t := 292657, hrt := by decide, hc1 := Block50176.hc1617027, hpExp := Block50176.hpExp617027, ht := by decide },
  { original := ⟨50284, by norm_num⟩, p := 617039, hp := Block50176.hp617039, r := 317516, t := 429903, hrt := by decide, hc1 := Block50176.hc1617039, hpExp := Block50176.hpExp617039, ht := by decide },
  { original := ⟨50285, by norm_num⟩, p := 617077, hp := Block50176.hp617077, r := 59418, t := 94737, hrt := by decide, hc1 := Block50176.hc1617077, hpExp := Block50176.hpExp617077, ht := by decide },
  { original := ⟨50286, by norm_num⟩, p := 617077, hp := Block50176.hp617077, r := 239758, t := 283619, hrt := by decide, hc1 := Block50176.hc1617077, hpExp := Block50176.hpExp617077, ht := by decide },
  { original := ⟨50287, by norm_num⟩, p := 617077, hp := Block50176.hp617077, r := 348355, t := 238721, hrt := by decide, hc1 := Block50176.hc1617077, hpExp := Block50176.hpExp617077, ht := by decide },
  { original := ⟨50288, by norm_num⟩, p := 617119, hp := Block50176.hp617119, r := 325284, t := 411845, hrt := by decide, hc1 := Block50176.hc1617119, hpExp := Block50176.hpExp617119, ht := by decide },
  { original := ⟨50289, by norm_num⟩, p := 617129, hp := Block50176.hp617129, r := 43177, t := 422, hrt := by decide, hc1 := Block50176.hc1617129, hpExp := Block50176.hpExp617129, ht := by decide },
  { original := ⟨50290, by norm_num⟩, p := 617131, hp := Block50176.hp617131, r := 85812, t := 340194, hrt := by decide, hc1 := Block50176.hc1617131, hpExp := Block50176.hpExp617131, ht := by decide },
  { original := ⟨50291, by norm_num⟩, p := 617153, hp := Block50176.hp617153, r := 104992, t := 531826, hrt := by decide, hc1 := Block50176.hc1617153, hpExp := Block50176.hpExp617153, ht := by decide },
  { original := ⟨50292, by norm_num⟩, p := 617153, hp := Block50176.hp617153, r := 517466, t := 460391, hrt := by decide, hc1 := Block50176.hc1617153, hpExp := Block50176.hpExp617153, ht := by decide },
  { original := ⟨50293, by norm_num⟩, p := 617153, hp := Block50176.hp617153, r := 615748, t := 242089, hrt := by decide, hc1 := Block50176.hc1617153, hpExp := Block50176.hpExp617153, ht := by decide },
  { original := ⟨50294, by norm_num⟩, p := 617161, hp := Block50176.hp617161, r := 592335, t := 509609, hrt := by decide, hc1 := Block50176.hc1617161, hpExp := Block50176.hpExp617161, ht := by decide },
  { original := ⟨50295, by norm_num⟩, p := 617189, hp := Block50176.hp617189, r := 73917, t := 410514, hrt := by decide, hc1 := Block50176.hc1617189, hpExp := Block50176.hpExp617189, ht := by decide },
  { original := ⟨50296, by norm_num⟩, p := 617231, hp := Block50176.hp617231, r := 54142, t := 386024, hrt := by decide, hc1 := Block50176.hc1617231, hpExp := Block50176.hpExp617231, ht := by decide },
  { original := ⟨50297, by norm_num⟩, p := 617231, hp := Block50176.hp617231, r := 405822, t := 176444, hrt := by decide, hc1 := Block50176.hc1617231, hpExp := Block50176.hpExp617231, ht := by decide },
  { original := ⟨50298, by norm_num⟩, p := 617231, hp := Block50176.hp617231, r := 548571, t := 54763, hrt := by decide, hc1 := Block50176.hc1617231, hpExp := Block50176.hpExp617231, ht := by decide },
  { original := ⟨50299, by norm_num⟩, p := 617237, hp := Block50176.hp617237, r := 187336, t := 118131, hrt := by decide, hc1 := Block50176.hc1617237, hpExp := Block50176.hpExp617237, ht := by decide },
  { original := ⟨50300, by norm_num⟩, p := 617237, hp := Block50176.hp617237, r := 340628, t := 547277, hrt := by decide, hc1 := Block50176.hc1617237, hpExp := Block50176.hpExp617237, ht := by decide },
  { original := ⟨50301, by norm_num⟩, p := 617237, hp := Block50176.hp617237, r := 585430, t := 569066, hrt := by decide, hc1 := Block50176.hc1617237, hpExp := Block50176.hpExp617237, ht := by decide },
  { original := ⟨50302, by norm_num⟩, p := 617257, hp := Block50176.hp617257, r := 197017, t := 492846, hrt := by decide, hc1 := Block50176.hc1617257, hpExp := Block50176.hpExp617257, ht := by decide },
  { original := ⟨50303, by norm_num⟩, p := 617257, hp := Block50176.hp617257, r := 229375, t := 328832, hrt := by decide, hc1 := Block50176.hc1617257, hpExp := Block50176.hpExp617257, ht := by decide },
  { original := ⟨50304, by norm_num⟩, p := 617257, hp := Block50176.hp617257, r := 540816, t := 412836, hrt := by decide, hc1 := Block50176.hc1617257, hpExp := Block50176.hpExp617257, ht := by decide },
  { original := ⟨50305, by norm_num⟩, p := 617269, hp := Block50176.hp617269, r := 427579, t := 580346, hrt := by decide, hc1 := Block50176.hc1617269, hpExp := Block50176.hpExp617269, ht := by decide },
  { original := ⟨50306, by norm_num⟩, p := 617273, hp := Block50176.hp617273, r := 361477, t := 155075, hrt := by decide, hc1 := Block50176.hc1617273, hpExp := Block50176.hpExp617273, ht := by decide },
  { original := ⟨50307, by norm_num⟩, p := 617339, hp := Block50176.hp617339, r := 89974, t := 526676, hrt := by decide, hc1 := Block50176.hc1617339, hpExp := Block50176.hpExp617339, ht := by decide },
  { original := ⟨50308, by norm_num⟩, p := 617339, hp := Block50176.hp617339, r := 323034, t := 514609, hrt := by decide, hc1 := Block50176.hc1617339, hpExp := Block50176.hpExp617339, ht := by decide },
  { original := ⟨50309, by norm_num⟩, p := 617339, hp := Block50176.hp617339, r := 595232, t := 193393, hrt := by decide, hc1 := Block50176.hc1617339, hpExp := Block50176.hpExp617339, ht := by decide },
  { original := ⟨50310, by norm_num⟩, p := 617341, hp := Block50176.hp617341, r := 7139, t := 66511, hrt := by decide, hc1 := Block50176.hc1617341, hpExp := Block50176.hpExp617341, ht := by decide },
  { original := ⟨50311, by norm_num⟩, p := 617341, hp := Block50176.hp617341, r := 290600, t := 544249, hrt := by decide, hc1 := Block50176.hc1617341, hpExp := Block50176.hpExp617341, ht := by decide },
  { original := ⟨50312, by norm_num⟩, p := 617341, hp := Block50176.hp617341, r := 447028, t := 6581, hrt := by decide, hc1 := Block50176.hc1617341, hpExp := Block50176.hpExp617341, ht := by decide },
  { original := ⟨50313, by norm_num⟩, p := 617359, hp := Block50176.hp617359, r := 256350, t := 309721, hrt := by decide, hc1 := Block50176.hc1617359, hpExp := Block50176.hpExp617359, ht := by decide },
  { original := ⟨50314, by norm_num⟩, p := 617363, hp := Block50176.hp617363, r := 80297, t := 141743, hrt := by decide, hc1 := Block50176.hc1617363, hpExp := Block50176.hpExp617363, ht := by decide },
  { original := ⟨50315, by norm_num⟩, p := 617363, hp := Block50176.hp617363, r := 314757, t := 223716, hrt := by decide, hc1 := Block50176.hc1617363, hpExp := Block50176.hpExp617363, ht := by decide },
  { original := ⟨50316, by norm_num⟩, p := 617363, hp := Block50176.hp617363, r := 604954, t := 251904, hrt := by decide, hc1 := Block50176.hc1617363, hpExp := Block50176.hpExp617363, ht := by decide },
  { original := ⟨50317, by norm_num⟩, p := 617369, hp := Block50176.hp617369, r := 187523, t := 433597, hrt := by decide, hc1 := Block50176.hc1617369, hpExp := Block50176.hpExp617369, ht := by decide },
  { original := ⟨50318, by norm_num⟩, p := 617369, hp := Block50176.hp617369, r := 436337, t := 354253, hrt := by decide, hc1 := Block50176.hc1617369, hpExp := Block50176.hpExp617369, ht := by decide },
  { original := ⟨50319, by norm_num⟩, p := 617369, hp := Block50176.hp617369, r := 453548, t := 446888, hrt := by decide, hc1 := Block50176.hc1617369, hpExp := Block50176.hpExp617369, ht := by decide },
  { original := ⟨50320, by norm_num⟩, p := 617387, hp := Block50176.hp617387, r := 306775, t := 164401, hrt := by decide, hc1 := Block50176.hc1617387, hpExp := Block50176.hpExp617387, ht := by decide },
  { original := ⟨50321, by norm_num⟩, p := 617401, hp := Block50176.hp617401, r := 11424, t := 81723, hrt := by decide, hc1 := Block50176.hc1617401, hpExp := Block50176.hpExp617401, ht := by decide },
  { original := ⟨50322, by norm_num⟩, p := 617411, hp := Block50176.hp617411, r := 65697, t := 215264, hrt := by decide, hc1 := Block50176.hc1617411, hpExp := Block50176.hpExp617411, ht := by decide },
  { original := ⟨50323, by norm_num⟩, p := 617411, hp := Block50176.hp617411, r := 306099, t := 131407, hrt := by decide, hc1 := Block50176.hc1617411, hpExp := Block50176.hpExp617411, ht := by decide },
  { original := ⟨50324, by norm_num⟩, p := 617411, hp := Block50176.hp617411, r := 613621, t := 270740, hrt := by decide, hc1 := Block50176.hc1617411, hpExp := Block50176.hpExp617411, ht := by decide },
  { original := ⟨50325, by norm_num⟩, p := 617429, hp := Block50176.hp617429, r := 286188, t := 251972, hrt := by decide, hc1 := Block50176.hc1617429, hpExp := Block50176.hpExp617429, ht := by decide },
  { original := ⟨50326, by norm_num⟩, p := 617453, hp := Block50176.hp617453, r := 393197, t := 513150, hrt := by decide, hc1 := Block50176.hc1617453, hpExp := Block50176.hpExp617453, ht := by decide },
  { original := ⟨50327, by norm_num⟩, p := 617467, hp := Block50176.hp617467, r := 615912, t := 515284, hrt := by decide, hc1 := Block50176.hc1617467, hpExp := Block50176.hpExp617467, ht := by decide },
  { original := ⟨50328, by norm_num⟩, p := 617471, hp := Block50176.hp617471, r := 400326, t := 45506, hrt := by decide, hc1 := Block50176.hc1617471, hpExp := Block50176.hpExp617471, ht := by decide },
  { original := ⟨50329, by norm_num⟩, p := 617521, hp := Block50176.hp617521, r := 294798, t := 364379, hrt := by decide, hc1 := Block50176.hc1617521, hpExp := Block50176.hpExp617521, ht := by decide },
  { original := ⟨50330, by norm_num⟩, p := 617531, hp := Block50176.hp617531, r := 289082, t := 304979, hrt := by decide, hc1 := Block50176.hc1617531, hpExp := Block50176.hpExp617531, ht := by decide },
  { original := ⟨50331, by norm_num⟩, p := 617531, hp := Block50176.hp617531, r := 292679, t := 237082, hrt := by decide, hc1 := Block50176.hc1617531, hpExp := Block50176.hpExp617531, ht := by decide },
  { original := ⟨50332, by norm_num⟩, p := 617531, hp := Block50176.hp617531, r := 501688, t := 75470, hrt := by decide, hc1 := Block50176.hc1617531, hpExp := Block50176.hpExp617531, ht := by decide },
  { original := ⟨50333, by norm_num⟩, p := 617537, hp := Block50176.hp617537, r := 506666, t := 221095, hrt := by decide, hc1 := Block50176.hc1617537, hpExp := Block50176.hpExp617537, ht := by decide },
  { original := ⟨50334, by norm_num⟩, p := 617579, hp := Block50176.hp617579, r := 534991, t := 271807, hrt := by decide, hc1 := Block50176.hc1617579, hpExp := Block50176.hpExp617579, ht := by decide },
  { original := ⟨50335, by norm_num⟩, p := 617587, hp := Block50176.hp617587, r := 205486, t := 573485, hrt := by decide, hc1 := Block50176.hc1617587, hpExp := Block50176.hpExp617587, ht := by decide },
  { original := ⟨50336, by norm_num⟩, p := 617651, hp := Block50176.hp617651, r := 323028, t := 197800, hrt := by decide, hc1 := Block50176.hc1617651, hpExp := Block50176.hpExp617651, ht := by decide },
  { original := ⟨50337, by norm_num⟩, p := 617677, hp := Block50176.hp617677, r := 243341, t := 283452, hrt := by decide, hc1 := Block50176.hc1617677, hpExp := Block50176.hpExp617677, ht := by decide },
  { original := ⟨50338, by norm_num⟩, p := 617677, hp := Block50176.hp617677, r := 382553, t := 378853, hrt := by decide, hc1 := Block50176.hc1617677, hpExp := Block50176.hpExp617677, ht := by decide },
  { original := ⟨50339, by norm_num⟩, p := 617677, hp := Block50176.hp617677, r := 446171, t := 573049, hrt := by decide, hc1 := Block50176.hc1617677, hpExp := Block50176.hpExp617677, ht := by decide },
  { original := ⟨50340, by norm_num⟩, p := 617681, hp := Block50176.hp617681, r := 43901, t := 490966, hrt := by decide, hc1 := Block50176.hc1617681, hpExp := Block50176.hpExp617681, ht := by decide },
  { original := ⟨50341, by norm_num⟩, p := 617681, hp := Block50176.hp617681, r := 447221, t := 574895, hrt := by decide, hc1 := Block50176.hc1617681, hpExp := Block50176.hpExp617681, ht := by decide },
  { original := ⟨50342, by norm_num⟩, p := 617681, hp := Block50176.hp617681, r := 521027, t := 169501, hrt := by decide, hc1 := Block50176.hc1617681, hpExp := Block50176.hpExp617681, ht := by decide },
  { original := ⟨50343, by norm_num⟩, p := 617689, hp := Block50176.hp617689, r := 599214, t := 286489, hrt := by decide, hc1 := Block50176.hc1617689, hpExp := Block50176.hpExp617689, ht := by decide },
  { original := ⟨50344, by norm_num⟩, p := 617693, hp := Block50176.hp617693, r := 179597, t := 478483, hrt := by decide, hc1 := Block50176.hc1617693, hpExp := Block50176.hpExp617693, ht := by decide },
  { original := ⟨50345, by norm_num⟩, p := 617699, hp := Block50176.hp617699, r := 97692, t := 563403, hrt := by decide, hc1 := Block50176.hc1617699, hpExp := Block50176.hpExp617699, ht := by decide },
  { original := ⟨50346, by norm_num⟩, p := 617699, hp := Block50176.hp617699, r := 275005, t := 166913, hrt := by decide, hc1 := Block50176.hc1617699, hpExp := Block50176.hpExp617699, ht := by decide },
  { original := ⟨50347, by norm_num⟩, p := 617699, hp := Block50176.hp617699, r := 590920, t := 505082, hrt := by decide, hc1 := Block50176.hc1617699, hpExp := Block50176.hpExp617699, ht := by decide },
  { original := ⟨50348, by norm_num⟩, p := 617707, hp := Block50176.hp617707, r := 233630, t := 239102, hrt := by decide, hc1 := Block50176.hc1617707, hpExp := Block50176.hpExp617707, ht := by decide },
  { original := ⟨50349, by norm_num⟩, p := 617717, hp := Block50176.hp617717, r := 3497, t := 167628, hrt := by decide, hc1 := Block50176.hc1617717, hpExp := Block50176.hpExp617717, ht := by decide },
  { original := ⟨50350, by norm_num⟩, p := 617719, hp := Block50176.hp617719, r := 452942, t := 302830, hrt := by decide, hc1 := Block50176.hc1617719, hpExp := Block50176.hpExp617719, ht := by decide },
  { original := ⟨50351, by norm_num⟩, p := 617731, hp := Block50176.hp617731, r := 558413, t := 325909, hrt := by decide, hc1 := Block50176.hc1617731, hpExp := Block50176.hpExp617731, ht := by decide },
  { original := ⟨50352, by norm_num⟩, p := 617761, hp := Block50176.hp617761, r := 588506, t := 158474, hrt := by decide, hc1 := Block50176.hc1617761, hpExp := Block50176.hpExp617761, ht := by decide },
  { original := ⟨50353, by norm_num⟩, p := 617767, hp := Block50176.hp617767, r := 68979, t := 499574, hrt := by decide, hc1 := Block50176.hc1617767, hpExp := Block50176.hpExp617767, ht := by decide },
  { original := ⟨50354, by norm_num⟩, p := 617777, hp := Block50176.hp617777, r := 289573, t := 568840, hrt := by decide, hc1 := Block50176.hc1617777, hpExp := Block50176.hpExp617777, ht := by decide },
  { original := ⟨50355, by norm_num⟩, p := 617801, hp := Block50176.hp617801, r := 302077, t := 42555, hrt := by decide, hc1 := Block50176.hc1617801, hpExp := Block50176.hpExp617801, ht := by decide },
  { original := ⟨50356, by norm_num⟩, p := 617819, hp := Block50176.hp617819, r := 188132, t := 529816, hrt := by decide, hc1 := Block50176.hc1617819, hpExp := Block50176.hpExp617819, ht := by decide },
  { original := ⟨50357, by norm_num⟩, p := 617843, hp := Block50176.hp617843, r := 356289, t := 290208, hrt := by decide, hc1 := Block50176.hc1617843, hpExp := Block50176.hpExp617843, ht := by decide },
  { original := ⟨50358, by norm_num⟩, p := 617843, hp := Block50176.hp617843, r := 363444, t := 565701, hrt := by decide, hc1 := Block50176.hc1617843, hpExp := Block50176.hpExp617843, ht := by decide },
  { original := ⟨50359, by norm_num⟩, p := 617843, hp := Block50176.hp617843, r := 600697, t := 379777, hrt := by decide, hc1 := Block50176.hc1617843, hpExp := Block50176.hpExp617843, ht := by decide },
  { original := ⟨50360, by norm_num⟩, p := 617857, hp := Block50176.hp617857, r := 545465, t := 338775, hrt := by decide, hc1 := Block50176.hc1617857, hpExp := Block50176.hpExp617857, ht := by decide },
  { original := ⟨50361, by norm_num⟩, p := 617873, hp := Block50176.hp617873, r := 110533, t := 190384, hrt := by decide, hc1 := Block50176.hc1617873, hpExp := Block50176.hpExp617873, ht := by decide },
  { original := ⟨50362, by norm_num⟩, p := 617873, hp := Block50176.hp617873, r := 290085, t := 280477, hrt := by decide, hc1 := Block50176.hc1617873, hpExp := Block50176.hpExp617873, ht := by decide },
  { original := ⟨50363, by norm_num⟩, p := 617873, hp := Block50176.hp617873, r := 361667, t := 147012, hrt := by decide, hc1 := Block50176.hc1617873, hpExp := Block50176.hpExp617873, ht := by decide },
  { original := ⟨50364, by norm_num⟩, p := 617879, hp := Block50176.hp617879, r := 218743, t := 346255, hrt := by decide, hc1 := Block50176.hc1617879, hpExp := Block50176.hpExp617879, ht := by decide },
  { original := ⟨50365, by norm_num⟩, p := 617887, hp := Block50176.hp617887, r := 455720, t := 315294, hrt := by decide, hc1 := Block50176.hc1617887, hpExp := Block50176.hpExp617887, ht := by decide },
  { original := ⟨50366, by norm_num⟩, p := 617917, hp := Block50176.hp617917, r := 91440, t := 979, hrt := by decide, hc1 := Block50176.hc1617917, hpExp := Block50176.hpExp617917, ht := by decide },
  { original := ⟨50367, by norm_num⟩, p := 617951, hp := Block50176.hp617951, r := 591193, t := 30923, hrt := by decide, hc1 := Block50176.hc1617951, hpExp := Block50176.hpExp617951, ht := by decide },
  { original := ⟨50368, by norm_num⟩, p := 617959, hp := Block50176.hp617959, r := 229180, t := 560911, hrt := by decide, hc1 := Block50176.hc1617959, hpExp := Block50176.hpExp617959, ht := by decide },
  { original := ⟨50369, by norm_num⟩, p := 617959, hp := Block50176.hp617959, r := 270847, t := 111536, hrt := by decide, hc1 := Block50176.hc1617959, hpExp := Block50176.hpExp617959, ht := by decide },
  { original := ⟨50370, by norm_num⟩, p := 617959, hp := Block50176.hp617959, r := 441273, t := 563471, hrt := by decide, hc1 := Block50176.hc1617959, hpExp := Block50176.hpExp617959, ht := by decide },
  { original := ⟨50371, by norm_num⟩, p := 617963, hp := Block50176.hp617963, r := 452423, t := 216977, hrt := by decide, hc1 := Block50176.hc1617963, hpExp := Block50176.hpExp617963, ht := by decide },
  { original := ⟨50372, by norm_num⟩, p := 617971, hp := Block50176.hp617971, r := 53700, t := 15407, hrt := by decide, hc1 := Block50176.hc1617971, hpExp := Block50176.hpExp617971, ht := by decide },
  { original := ⟨50373, by norm_num⟩, p := 617983, hp := Block50176.hp617983, r := 284162, t := 526623, hrt := by decide, hc1 := Block50176.hc1617983, hpExp := Block50176.hpExp617983, ht := by decide },
  { original := ⟨50374, by norm_num⟩, p := 618029, hp := Block50176.hp618029, r := 153714, t := 141182, hrt := by decide, hc1 := Block50176.hc1618029, hpExp := Block50176.hpExp618029, ht := by decide },
  { original := ⟨50375, by norm_num⟩, p := 618029, hp := Block50176.hp618029, r := 361309, t := 495108, hrt := by decide, hc1 := Block50176.hc1618029, hpExp := Block50176.hpExp618029, ht := by decide },
  { original := ⟨50376, by norm_num⟩, p := 618029, hp := Block50176.hp618029, r := 568387, t := 599768, hrt := by decide, hc1 := Block50176.hc1618029, hpExp := Block50176.hpExp618029, ht := by decide },
  { original := ⟨50377, by norm_num⟩, p := 618031, hp := Block50176.hp618031, r := 108095, t := 4799, hrt := by decide, hc1 := Block50176.hc1618031, hpExp := Block50176.hpExp618031, ht := by decide },
  { original := ⟨50378, by norm_num⟩, p := 618031, hp := Block50176.hp618031, r := 389262, t := 128158, hrt := by decide, hc1 := Block50176.hc1618031, hpExp := Block50176.hpExp618031, ht := by decide },
  { original := ⟨50379, by norm_num⟩, p := 618031, hp := Block50176.hp618031, r := 452886, t := 485074, hrt := by decide, hc1 := Block50176.hc1618031, hpExp := Block50176.hpExp618031, ht := by decide },
  { original := ⟨50380, by norm_num⟩, p := 618041, hp := Block50176.hp618041, r := 301863, t := 483966, hrt := by decide, hc1 := Block50176.hc1618041, hpExp := Block50176.hpExp618041, ht := by decide },
  { original := ⟨50381, by norm_num⟩, p := 618119, hp := Block50176.hp618119, r := 1448, t := 52628, hrt := by decide, hc1 := Block50176.hc1618119, hpExp := Block50176.hpExp618119, ht := by decide },
  { original := ⟨50382, by norm_num⟩, p := 618119, hp := Block50176.hp618119, r := 161733, t := 344590, hrt := by decide, hc1 := Block50176.hc1618119, hpExp := Block50176.hpExp618119, ht := by decide },
  { original := ⟨50383, by norm_num⟩, p := 618119, hp := Block50176.hp618119, r := 175793, t := 220901, hrt := by decide, hc1 := Block50176.hc1618119, hpExp := Block50176.hpExp618119, ht := by decide },
  { original := ⟨50384, by norm_num⟩, p := 618173, hp := Block50176.hp618173, r := 332088, t := 278915, hrt := by decide, hc1 := Block50176.hc1618173, hpExp := Block50176.hpExp618173, ht := by decide },
  { original := ⟨50385, by norm_num⟩, p := 618199, hp := Block50176.hp618199, r := 466605, t := 337186, hrt := by decide, hc1 := Block50176.hc1618199, hpExp := Block50176.hpExp618199, ht := by decide },
  { original := ⟨50386, by norm_num⟩, p := 618227, hp := Block50176.hp618227, r := 182120, t := 370866, hrt := by decide, hc1 := Block50176.hc1618227, hpExp := Block50176.hpExp618227, ht := by decide },
  { original := ⟨50387, by norm_num⟩, p := 618229, hp := Block50176.hp618229, r := 106504, t := 610856, hrt := by decide, hc1 := Block50176.hc1618229, hpExp := Block50176.hpExp618229, ht := by decide },
  { original := ⟨50388, by norm_num⟩, p := 618253, hp := Block50176.hp618253, r := 252605, t := 520444, hrt := by decide, hc1 := Block50176.hc1618253, hpExp := Block50176.hpExp618253, ht := by decide },
  { original := ⟨50389, by norm_num⟩, p := 618253, hp := Block50176.hp618253, r := 482468, t := 332686, hrt := by decide, hc1 := Block50176.hc1618253, hpExp := Block50176.hpExp618253, ht := by decide },
  { original := ⟨50390, by norm_num⟩, p := 618253, hp := Block50176.hp618253, r := 598539, t := 383376, hrt := by decide, hc1 := Block50176.hc1618253, hpExp := Block50176.hpExp618253, ht := by decide },
  { original := ⟨50391, by norm_num⟩, p := 618257, hp := Block50176.hp618257, r := 25670, t := 11166, hrt := by decide, hc1 := Block50176.hc1618257, hpExp := Block50176.hpExp618257, ht := by decide },
  { original := ⟨50392, by norm_num⟩, p := 618271, hp := Block50176.hp618271, r := 190989, t := 618174, hrt := by decide, hc1 := Block50176.hc1618271, hpExp := Block50176.hpExp618271, ht := by decide },
  { original := ⟨50393, by norm_num⟩, p := 618271, hp := Block50176.hp618271, r := 209078, t := 192623, hrt := by decide, hc1 := Block50176.hc1618271, hpExp := Block50176.hpExp618271, ht := by decide },
  { original := ⟨50394, by norm_num⟩, p := 618271, hp := Block50176.hp618271, r := 520724, t := 425745, hrt := by decide, hc1 := Block50176.hc1618271, hpExp := Block50176.hpExp618271, ht := by decide },
  { original := ⟨50395, by norm_num⟩, p := 618287, hp := Block50176.hp618287, r := 87825, t := 57230, hrt := by decide, hc1 := Block50176.hc1618287, hpExp := Block50176.hpExp618287, ht := by decide },
  { original := ⟨50396, by norm_num⟩, p := 618347, hp := Block50176.hp618347, r := 175895, t := 271197, hrt := by decide, hc1 := Block50176.hc1618347, hpExp := Block50176.hpExp618347, ht := by decide },
  { original := ⟨50397, by norm_num⟩, p := 618349, hp := Block50176.hp618349, r := 260356, t := 555277, hrt := by decide, hc1 := Block50176.hc1618349, hpExp := Block50176.hpExp618349, ht := by decide },
  { original := ⟨50398, by norm_num⟩, p := 618377, hp := Block50176.hp618377, r := 566281, t := 239223, hrt := by decide, hc1 := Block50176.hc1618377, hpExp := Block50176.hpExp618377, ht := by decide },
  { original := ⟨50399, by norm_num⟩, p := 618407, hp := Block50176.hp618407, r := 300215, t := 587567, hrt := by decide, hc1 := Block50176.hc1618407, hpExp := Block50176.hpExp618407, ht := by decide },
  { original := ⟨50400, by norm_num⟩, p := 618407, hp := Block50176.hp618407, r := 332268, t := 320227, hrt := by decide, hc1 := Block50176.hc1618407, hpExp := Block50176.hpExp618407, ht := by decide },
  { original := ⟨50401, by norm_num⟩, p := 618407, hp := Block50176.hp618407, r := 596321, t := 329020, hrt := by decide, hc1 := Block50176.hc1618407, hpExp := Block50176.hpExp618407, ht := by decide },
  { original := ⟨50402, by norm_num⟩, p := 618413, hp := Block50176.hp618413, r := 308690, t := 318552, hrt := by decide, hc1 := Block50176.hc1618413, hpExp := Block50176.hpExp618413, ht := by decide },
  { original := ⟨50403, by norm_num⟩, p := 618421, hp := Block50176.hp618421, r := 99283, t := 507046, hrt := by decide, hc1 := Block50176.hc1618421, hpExp := Block50176.hpExp618421, ht := by decide },
  { original := ⟨50404, by norm_num⟩, p := 618421, hp := Block50176.hp618421, r := 330447, t := 483271, hrt := by decide, hc1 := Block50176.hc1618421, hpExp := Block50176.hpExp618421, ht := by decide },
  { original := ⟨50405, by norm_num⟩, p := 618421, hp := Block50176.hp618421, r := 372871, t := 246525, hrt := by decide, hc1 := Block50176.hc1618421, hpExp := Block50176.hpExp618421, ht := by decide },
  { original := ⟨50406, by norm_num⟩, p := 618437, hp := Block50176.hp618437, r := 69311, t := 172392, hrt := by decide, hc1 := Block50176.hc1618437, hpExp := Block50176.hpExp618437, ht := by decide },
  { original := ⟨50407, by norm_num⟩, p := 618437, hp := Block50176.hp618437, r := 401142, t := 295155, hrt := by decide, hc1 := Block50176.hc1618437, hpExp := Block50176.hpExp618437, ht := by decide },
  { original := ⟨50408, by norm_num⟩, p := 618437, hp := Block50176.hp618437, r := 544310, t := 150890, hrt := by decide, hc1 := Block50176.hc1618437, hpExp := Block50176.hpExp618437, ht := by decide },
  { original := ⟨50409, by norm_num⟩, p := 618509, hp := Block50176.hp618509, r := 85580, t := 99729, hrt := by decide, hc1 := Block50176.hc1618509, hpExp := Block50176.hpExp618509, ht := by decide },
  { original := ⟨50410, by norm_num⟩, p := 618547, hp := Block50176.hp618547, r := 109487, t := 469379, hrt := by decide, hc1 := Block50176.hc1618547, hpExp := Block50176.hpExp618547, ht := by decide },
  { original := ⟨50411, by norm_num⟩, p := 618547, hp := Block50176.hp618547, r := 302382, t := 409534, hrt := by decide, hc1 := Block50176.hc1618547, hpExp := Block50176.hpExp618547, ht := by decide },
  { original := ⟨50412, by norm_num⟩, p := 618547, hp := Block50176.hp618547, r := 539119, t := 358181, hrt := by decide, hc1 := Block50176.hc1618547, hpExp := Block50176.hpExp618547, ht := by decide },
  { original := ⟨50413, by norm_num⟩, p := 618571, hp := Block50176.hp618571, r := 68095, t := 467279, hrt := by decide, hc1 := Block50176.hc1618571, hpExp := Block50176.hpExp618571, ht := by decide },
  { original := ⟨50414, by norm_num⟩, p := 618577, hp := Block50176.hp618577, r := 355366, t := 474254, hrt := by decide, hc1 := Block50176.hc1618577, hpExp := Block50176.hpExp618577, ht := by decide },
  { original := ⟨50415, by norm_num⟩, p := 618581, hp := Block50176.hp618581, r := 491723, t := 447178, hrt := by decide, hc1 := Block50176.hc1618581, hpExp := Block50176.hpExp618581, ht := by decide },
  { original := ⟨50416, by norm_num⟩, p := 618581, hp := Block50176.hp618581, r := 549640, t := 196680, hrt := by decide, hc1 := Block50176.hc1618581, hpExp := Block50176.hpExp618581, ht := by decide },
  { original := ⟨50417, by norm_num⟩, p := 618581, hp := Block50176.hp618581, r := 611742, t := 593304, hrt := by decide, hc1 := Block50176.hc1618581, hpExp := Block50176.hpExp618581, ht := by decide },
  { original := ⟨50418, by norm_num⟩, p := 618593, hp := Block50176.hp618593, r := 174773, t := 396390, hrt := by decide, hc1 := Block50176.hc1618593, hpExp := Block50176.hpExp618593, ht := by decide },
  { original := ⟨50419, by norm_num⟩, p := 618643, hp := Block50176.hp618643, r := 598867, t := 467493, hrt := by decide, hc1 := Block50176.hc1618643, hpExp := Block50176.hpExp618643, ht := by decide },
  { original := ⟨50420, by norm_num⟩, p := 618679, hp := Block50176.hp618679, r := 543871, t := 481705, hrt := by decide, hc1 := Block50176.hc1618679, hpExp := Block50176.hpExp618679, ht := by decide },
  { original := ⟨50421, by norm_num⟩, p := 618707, hp := Block50176.hp618707, r := 174816, t := 204206, hrt := by decide, hc1 := Block50176.hc1618707, hpExp := Block50176.hpExp618707, ht := by decide },
  { original := ⟨50422, by norm_num⟩, p := 618833, hp := Block50176.hp618833, r := 371278, t := 518605, hrt := by decide, hc1 := Block50176.hc1618833, hpExp := Block50176.hpExp618833, ht := by decide },
  { original := ⟨50423, by norm_num⟩, p := 618833, hp := Block50176.hp618833, r := 407039, t := 240409, hrt := by decide, hc1 := Block50176.hc1618833, hpExp := Block50176.hpExp618833, ht := by decide },
  { original := ⟨50424, by norm_num⟩, p := 618833, hp := Block50176.hp618833, r := 488684, t := 478652, hrt := by decide, hc1 := Block50176.hc1618833, hpExp := Block50176.hpExp618833, ht := by decide },
  { original := ⟨50425, by norm_num⟩, p := 618847, hp := Block50176.hp618847, r := 68780, t := 417444, hrt := by decide, hc1 := Block50176.hc1618847, hpExp := Block50176.hpExp618847, ht := by decide },
  { original := ⟨50426, by norm_num⟩, p := 618857, hp := Block50176.hp618857, r := 441843, t := 435736, hrt := by decide, hc1 := Block50176.hc1618857, hpExp := Block50176.hpExp618857, ht := by decide },
  { original := ⟨50427, by norm_num⟩, p := 618859, hp := Block50176.hp618859, r := 75630, t := 557866, hrt := by decide, hc1 := Block50176.hc1618859, hpExp := Block50176.hpExp618859, ht := by decide },
  { original := ⟨50428, by norm_num⟩, p := 618883, hp := Block50176.hp618883, r := 206224, t := 284329, hrt := by decide, hc1 := Block50176.hc1618883, hpExp := Block50176.hpExp618883, ht := by decide },
  { original := ⟨50429, by norm_num⟩, p := 618913, hp := Block50176.hp618913, r := 585631, t := 582077, hrt := by decide, hc1 := Block50176.hc1618913, hpExp := Block50176.hpExp618913, ht := by decide },
  { original := ⟨50430, by norm_num⟩, p := 618929, hp := Block50176.hp618929, r := 514571, t := 544114, hrt := by decide, hc1 := Block50176.hc1618929, hpExp := Block50176.hpExp618929, ht := by decide },
  { original := ⟨50431, by norm_num⟩, p := 618941, hp := Block50176.hp618941, r := 281174, t := 500088, hrt := by decide, hc1 := Block50176.hc1618941, hpExp := Block50176.hpExp618941, ht := by decide },
  { original := ⟨50432, by norm_num⟩, p := 618941, hp := Block50176.hp618941, r := 523750, t := 16718, hrt := by decide, hc1 := Block50176.hc1618941, hpExp := Block50176.hpExp618941, ht := by decide },
  { original := ⟨50433, by norm_num⟩, p := 618941, hp := Block50176.hp618941, r := 538559, t := 102135, hrt := by decide, hc1 := Block50176.hc1618941, hpExp := Block50176.hpExp618941, ht := by decide },
  { original := ⟨50434, by norm_num⟩, p := 618971, hp := Block50176.hp618971, r := 462202, t := 228957, hrt := by decide, hc1 := Block50176.hc1618971, hpExp := Block50176.hpExp618971, ht := by decide },
  { original := ⟨50435, by norm_num⟩, p := 618991, hp := Block50176.hp618991, r := 250731, t := 377321, hrt := by decide, hc1 := Block50176.hc1618991, hpExp := Block50176.hpExp618991, ht := by decide },
  { original := ⟨50436, by norm_num⟩, p := 618997, hp := Block50176.hp618997, r := 137871, t := 607416, hrt := by decide, hc1 := Block50176.hc1618997, hpExp := Block50176.hpExp618997, ht := by decide },
  { original := ⟨50437, by norm_num⟩, p := 619007, hp := Block50176.hp619007, r := 248644, t := 60208, hrt := by decide, hc1 := Block50176.hc1619007, hpExp := Block50176.hpExp619007, ht := by decide },
  { original := ⟨50438, by norm_num⟩, p := 619019, hp := Block50176.hp619019, r := 229112, t := 14268, hrt := by decide, hc1 := Block50176.hc1619019, hpExp := Block50176.hpExp619019, ht := by decide },
  { original := ⟨50439, by norm_num⟩, p := 619027, hp := Block50176.hp619027, r := 253721, t := 438858, hrt := by decide, hc1 := Block50176.hc1619027, hpExp := Block50176.hpExp619027, ht := by decide },
  { original := ⟨50440, by norm_num⟩, p := 619057, hp := Block50176.hp619057, r := 1970, t := 109054, hrt := by decide, hc1 := Block50176.hc1619057, hpExp := Block50176.hpExp619057, ht := by decide },
  { original := ⟨50441, by norm_num⟩, p := 619061, hp := Block50176.hp619061, r := 442298, t := 65146, hrt := by decide, hc1 := Block50176.hc1619061, hpExp := Block50176.hpExp619061, ht := by decide },
  { original := ⟨50442, by norm_num⟩, p := 619067, hp := Block50176.hp619067, r := 69126, t := 535919, hrt := by decide, hc1 := Block50176.hc1619067, hpExp := Block50176.hpExp619067, ht := by decide },
  { original := ⟨50443, by norm_num⟩, p := 619079, hp := Block50176.hp619079, r := 319959, t := 184277, hrt := by decide, hc1 := Block50176.hc1619079, hpExp := Block50176.hpExp619079, ht := by decide },
  { original := ⟨50444, by norm_num⟩, p := 619117, hp := Block50176.hp619117, r := 170347, t := 582914, hrt := by decide, hc1 := Block50176.hc1619117, hpExp := Block50176.hpExp619117, ht := by decide },
  { original := ⟨50445, by norm_num⟩, p := 619139, hp := Block50176.hp619139, r := 166840, t := 285020, hrt := by decide, hc1 := Block50176.hc1619139, hpExp := Block50176.hpExp619139, ht := by decide },
  { original := ⟨50446, by norm_num⟩, p := 619139, hp := Block50176.hp619139, r := 386183, t := 210271, hrt := by decide, hc1 := Block50176.hc1619139, hpExp := Block50176.hpExp619139, ht := by decide },
  { original := ⟨50447, by norm_num⟩, p := 619139, hp := Block50176.hp619139, r := 517046, t := 123848, hrt := by decide, hc1 := Block50176.hc1619139, hpExp := Block50176.hpExp619139, ht := by decide },
  { original := ⟨50448, by norm_num⟩, p := 619159, hp := Block50176.hp619159, r := 208799, t := 348868, hrt := by decide, hc1 := Block50176.hc1619159, hpExp := Block50176.hpExp619159, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime50176 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert50176 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert50176_original : CertSeq 50176 cert50176 := by intro i; fin_cases i <;> rfl

theorem cert50176_rawRoot (i : Fin 256) : rawEval (cert50176 i).p (cert50176 i).r = 0 := by
  exact cert_rawRoot (cert50176 i)

@[simp] theorem prime50176_absNorm (i : Fin 256) :
    (prime50176 i).asIdeal.absNorm = (cert50176 i).p := by
  simp [prime50176]

@[simp] theorem prime50176_inertiaDeg (i : Fin 256) :
    (prime50176 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime50176]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert50176_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert50176_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50176_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50176_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
