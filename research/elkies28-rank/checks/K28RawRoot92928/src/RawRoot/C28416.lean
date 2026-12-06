import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block28416
theorem hp330053 : Nat.Prime 330053 := by norm_num
theorem hc1330053 : (K28Cubic.c1 : ZMod 330053) ≠ 0 := by decide
theorem hpExp330053 : ¬ 330053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330067 : Nat.Prime 330067 := by norm_num
theorem hc1330067 : (K28Cubic.c1 : ZMod 330067) ≠ 0 := by decide
theorem hpExp330067 : ¬ 330067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330097 : Nat.Prime 330097 := by norm_num
theorem hc1330097 : (K28Cubic.c1 : ZMod 330097) ≠ 0 := by decide
theorem hpExp330097 : ¬ 330097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330103 : Nat.Prime 330103 := by norm_num
theorem hc1330103 : (K28Cubic.c1 : ZMod 330103) ≠ 0 := by decide
theorem hpExp330103 : ¬ 330103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330131 : Nat.Prime 330131 := by norm_num
theorem hc1330131 : (K28Cubic.c1 : ZMod 330131) ≠ 0 := by decide
theorem hpExp330131 : ¬ 330131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330133 : Nat.Prime 330133 := by norm_num
theorem hc1330133 : (K28Cubic.c1 : ZMod 330133) ≠ 0 := by decide
theorem hpExp330133 : ¬ 330133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330149 : Nat.Prime 330149 := by norm_num
theorem hc1330149 : (K28Cubic.c1 : ZMod 330149) ≠ 0 := by decide
theorem hpExp330149 : ¬ 330149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330167 : Nat.Prime 330167 := by norm_num
theorem hc1330167 : (K28Cubic.c1 : ZMod 330167) ≠ 0 := by decide
theorem hpExp330167 : ¬ 330167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330199 : Nat.Prime 330199 := by norm_num
theorem hc1330199 : (K28Cubic.c1 : ZMod 330199) ≠ 0 := by decide
theorem hpExp330199 : ¬ 330199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330203 : Nat.Prime 330203 := by norm_num
theorem hc1330203 : (K28Cubic.c1 : ZMod 330203) ≠ 0 := by decide
theorem hpExp330203 : ¬ 330203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330217 : Nat.Prime 330217 := by norm_num
theorem hc1330217 : (K28Cubic.c1 : ZMod 330217) ≠ 0 := by decide
theorem hpExp330217 : ¬ 330217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330229 : Nat.Prime 330229 := by norm_num
theorem hc1330229 : (K28Cubic.c1 : ZMod 330229) ≠ 0 := by decide
theorem hpExp330229 : ¬ 330229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330233 : Nat.Prime 330233 := by norm_num
theorem hc1330233 : (K28Cubic.c1 : ZMod 330233) ≠ 0 := by decide
theorem hpExp330233 : ¬ 330233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330247 : Nat.Prime 330247 := by norm_num
theorem hc1330247 : (K28Cubic.c1 : ZMod 330247) ≠ 0 := by decide
theorem hpExp330247 : ¬ 330247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330271 : Nat.Prime 330271 := by norm_num
theorem hc1330271 : (K28Cubic.c1 : ZMod 330271) ≠ 0 := by decide
theorem hpExp330271 : ¬ 330271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330289 : Nat.Prime 330289 := by norm_num
theorem hc1330289 : (K28Cubic.c1 : ZMod 330289) ≠ 0 := by decide
theorem hpExp330289 : ¬ 330289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330311 : Nat.Prime 330311 := by norm_num
theorem hc1330311 : (K28Cubic.c1 : ZMod 330311) ≠ 0 := by decide
theorem hpExp330311 : ¬ 330311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330313 : Nat.Prime 330313 := by norm_num
theorem hc1330313 : (K28Cubic.c1 : ZMod 330313) ≠ 0 := by decide
theorem hpExp330313 : ¬ 330313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330347 : Nat.Prime 330347 := by norm_num
theorem hc1330347 : (K28Cubic.c1 : ZMod 330347) ≠ 0 := by decide
theorem hpExp330347 : ¬ 330347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330359 : Nat.Prime 330359 := by norm_num
theorem hc1330359 : (K28Cubic.c1 : ZMod 330359) ≠ 0 := by decide
theorem hpExp330359 : ¬ 330359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330383 : Nat.Prime 330383 := by norm_num
theorem hc1330383 : (K28Cubic.c1 : ZMod 330383) ≠ 0 := by decide
theorem hpExp330383 : ¬ 330383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330389 : Nat.Prime 330389 := by norm_num
theorem hc1330389 : (K28Cubic.c1 : ZMod 330389) ≠ 0 := by decide
theorem hpExp330389 : ¬ 330389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330413 : Nat.Prime 330413 := by norm_num
theorem hc1330413 : (K28Cubic.c1 : ZMod 330413) ≠ 0 := by decide
theorem hpExp330413 : ¬ 330413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330427 : Nat.Prime 330427 := by norm_num
theorem hc1330427 : (K28Cubic.c1 : ZMod 330427) ≠ 0 := by decide
theorem hpExp330427 : ¬ 330427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330431 : Nat.Prime 330431 := by norm_num
theorem hc1330431 : (K28Cubic.c1 : ZMod 330431) ≠ 0 := by decide
theorem hpExp330431 : ¬ 330431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330433 : Nat.Prime 330433 := by norm_num
theorem hc1330433 : (K28Cubic.c1 : ZMod 330433) ≠ 0 := by decide
theorem hpExp330433 : ¬ 330433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330439 : Nat.Prime 330439 := by norm_num
theorem hc1330439 : (K28Cubic.c1 : ZMod 330439) ≠ 0 := by decide
theorem hpExp330439 : ¬ 330439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330469 : Nat.Prime 330469 := by norm_num
theorem hc1330469 : (K28Cubic.c1 : ZMod 330469) ≠ 0 := by decide
theorem hpExp330469 : ¬ 330469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330509 : Nat.Prime 330509 := by norm_num
theorem hc1330509 : (K28Cubic.c1 : ZMod 330509) ≠ 0 := by decide
theorem hpExp330509 : ¬ 330509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330563 : Nat.Prime 330563 := by norm_num
theorem hc1330563 : (K28Cubic.c1 : ZMod 330563) ≠ 0 := by decide
theorem hpExp330563 : ¬ 330563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330569 : Nat.Prime 330569 := by norm_num
theorem hc1330569 : (K28Cubic.c1 : ZMod 330569) ≠ 0 := by decide
theorem hpExp330569 : ¬ 330569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330587 : Nat.Prime 330587 := by norm_num
theorem hc1330587 : (K28Cubic.c1 : ZMod 330587) ≠ 0 := by decide
theorem hpExp330587 : ¬ 330587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330607 : Nat.Prime 330607 := by norm_num
theorem hc1330607 : (K28Cubic.c1 : ZMod 330607) ≠ 0 := by decide
theorem hpExp330607 : ¬ 330607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330611 : Nat.Prime 330611 := by norm_num
theorem hc1330611 : (K28Cubic.c1 : ZMod 330611) ≠ 0 := by decide
theorem hpExp330611 : ¬ 330611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330623 : Nat.Prime 330623 := by norm_num
theorem hc1330623 : (K28Cubic.c1 : ZMod 330623) ≠ 0 := by decide
theorem hpExp330623 : ¬ 330623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330643 : Nat.Prime 330643 := by norm_num
theorem hc1330643 : (K28Cubic.c1 : ZMod 330643) ≠ 0 := by decide
theorem hpExp330643 : ¬ 330643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330653 : Nat.Prime 330653 := by norm_num
theorem hc1330653 : (K28Cubic.c1 : ZMod 330653) ≠ 0 := by decide
theorem hpExp330653 : ¬ 330653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330683 : Nat.Prime 330683 := by norm_num
theorem hc1330683 : (K28Cubic.c1 : ZMod 330683) ≠ 0 := by decide
theorem hpExp330683 : ¬ 330683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330689 : Nat.Prime 330689 := by norm_num
theorem hc1330689 : (K28Cubic.c1 : ZMod 330689) ≠ 0 := by decide
theorem hpExp330689 : ¬ 330689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330721 : Nat.Prime 330721 := by norm_num
theorem hc1330721 : (K28Cubic.c1 : ZMod 330721) ≠ 0 := by decide
theorem hpExp330721 : ¬ 330721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330731 : Nat.Prime 330731 := by norm_num
theorem hc1330731 : (K28Cubic.c1 : ZMod 330731) ≠ 0 := by decide
theorem hpExp330731 : ¬ 330731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330749 : Nat.Prime 330749 := by norm_num
theorem hc1330749 : (K28Cubic.c1 : ZMod 330749) ≠ 0 := by decide
theorem hpExp330749 : ¬ 330749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330767 : Nat.Prime 330767 := by norm_num
theorem hc1330767 : (K28Cubic.c1 : ZMod 330767) ≠ 0 := by decide
theorem hpExp330767 : ¬ 330767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330791 : Nat.Prime 330791 := by norm_num
theorem hc1330791 : (K28Cubic.c1 : ZMod 330791) ≠ 0 := by decide
theorem hpExp330791 : ¬ 330791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330793 : Nat.Prime 330793 := by norm_num
theorem hc1330793 : (K28Cubic.c1 : ZMod 330793) ≠ 0 := by decide
theorem hpExp330793 : ¬ 330793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330821 : Nat.Prime 330821 := by norm_num
theorem hc1330821 : (K28Cubic.c1 : ZMod 330821) ≠ 0 := by decide
theorem hpExp330821 : ¬ 330821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330823 : Nat.Prime 330823 := by norm_num
theorem hc1330823 : (K28Cubic.c1 : ZMod 330823) ≠ 0 := by decide
theorem hpExp330823 : ¬ 330823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330839 : Nat.Prime 330839 := by norm_num
theorem hc1330839 : (K28Cubic.c1 : ZMod 330839) ≠ 0 := by decide
theorem hpExp330839 : ¬ 330839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330877 : Nat.Prime 330877 := by norm_num
theorem hc1330877 : (K28Cubic.c1 : ZMod 330877) ≠ 0 := by decide
theorem hpExp330877 : ¬ 330877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330917 : Nat.Prime 330917 := by norm_num
theorem hc1330917 : (K28Cubic.c1 : ZMod 330917) ≠ 0 := by decide
theorem hpExp330917 : ¬ 330917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330943 : Nat.Prime 330943 := by norm_num
theorem hc1330943 : (K28Cubic.c1 : ZMod 330943) ≠ 0 := by decide
theorem hpExp330943 : ¬ 330943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330983 : Nat.Prime 330983 := by norm_num
theorem hc1330983 : (K28Cubic.c1 : ZMod 330983) ≠ 0 := by decide
theorem hpExp330983 : ¬ 330983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331027 : Nat.Prime 331027 := by norm_num
theorem hc1331027 : (K28Cubic.c1 : ZMod 331027) ≠ 0 := by decide
theorem hpExp331027 : ¬ 331027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331031 : Nat.Prime 331031 := by norm_num
theorem hc1331031 : (K28Cubic.c1 : ZMod 331031) ≠ 0 := by decide
theorem hpExp331031 : ¬ 331031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331099 : Nat.Prime 331099 := by norm_num
theorem hc1331099 : (K28Cubic.c1 : ZMod 331099) ≠ 0 := by decide
theorem hpExp331099 : ¬ 331099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331141 : Nat.Prime 331141 := by norm_num
theorem hc1331141 : (K28Cubic.c1 : ZMod 331141) ≠ 0 := by decide
theorem hpExp331141 : ¬ 331141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331159 : Nat.Prime 331159 := by norm_num
theorem hc1331159 : (K28Cubic.c1 : ZMod 331159) ≠ 0 := by decide
theorem hpExp331159 : ¬ 331159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331183 : Nat.Prime 331183 := by norm_num
theorem hc1331183 : (K28Cubic.c1 : ZMod 331183) ≠ 0 := by decide
theorem hpExp331183 : ¬ 331183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331213 : Nat.Prime 331213 := by norm_num
theorem hc1331213 : (K28Cubic.c1 : ZMod 331213) ≠ 0 := by decide
theorem hpExp331213 : ¬ 331213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331231 : Nat.Prime 331231 := by norm_num
theorem hc1331231 : (K28Cubic.c1 : ZMod 331231) ≠ 0 := by decide
theorem hpExp331231 : ¬ 331231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331249 : Nat.Prime 331249 := by norm_num
theorem hc1331249 : (K28Cubic.c1 : ZMod 331249) ≠ 0 := by decide
theorem hpExp331249 : ¬ 331249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331307 : Nat.Prime 331307 := by norm_num
theorem hc1331307 : (K28Cubic.c1 : ZMod 331307) ≠ 0 := by decide
theorem hpExp331307 : ¬ 331307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331319 : Nat.Prime 331319 := by norm_num
theorem hc1331319 : (K28Cubic.c1 : ZMod 331319) ≠ 0 := by decide
theorem hpExp331319 : ¬ 331319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331337 : Nat.Prime 331337 := by norm_num
theorem hc1331337 : (K28Cubic.c1 : ZMod 331337) ≠ 0 := by decide
theorem hpExp331337 : ¬ 331337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331339 : Nat.Prime 331339 := by norm_num
theorem hc1331339 : (K28Cubic.c1 : ZMod 331339) ≠ 0 := by decide
theorem hpExp331339 : ¬ 331339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331349 : Nat.Prime 331349 := by norm_num
theorem hc1331349 : (K28Cubic.c1 : ZMod 331349) ≠ 0 := by decide
theorem hpExp331349 : ¬ 331349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331391 : Nat.Prime 331391 := by norm_num
theorem hc1331391 : (K28Cubic.c1 : ZMod 331391) ≠ 0 := by decide
theorem hpExp331391 : ¬ 331391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331399 : Nat.Prime 331399 := by norm_num
theorem hc1331399 : (K28Cubic.c1 : ZMod 331399) ≠ 0 := by decide
theorem hpExp331399 : ¬ 331399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331447 : Nat.Prime 331447 := by norm_num
theorem hc1331447 : (K28Cubic.c1 : ZMod 331447) ≠ 0 := by decide
theorem hpExp331447 : ¬ 331447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331451 : Nat.Prime 331451 := by norm_num
theorem hc1331451 : (K28Cubic.c1 : ZMod 331451) ≠ 0 := by decide
theorem hpExp331451 : ¬ 331451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331489 : Nat.Prime 331489 := by norm_num
theorem hc1331489 : (K28Cubic.c1 : ZMod 331489) ≠ 0 := by decide
theorem hpExp331489 : ¬ 331489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331501 : Nat.Prime 331501 := by norm_num
theorem hc1331501 : (K28Cubic.c1 : ZMod 331501) ≠ 0 := by decide
theorem hpExp331501 : ¬ 331501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331511 : Nat.Prime 331511 := by norm_num
theorem hc1331511 : (K28Cubic.c1 : ZMod 331511) ≠ 0 := by decide
theorem hpExp331511 : ¬ 331511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331523 : Nat.Prime 331523 := by norm_num
theorem hc1331523 : (K28Cubic.c1 : ZMod 331523) ≠ 0 := by decide
theorem hpExp331523 : ¬ 331523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331537 : Nat.Prime 331537 := by norm_num
theorem hc1331537 : (K28Cubic.c1 : ZMod 331537) ≠ 0 := by decide
theorem hpExp331537 : ¬ 331537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331547 : Nat.Prime 331547 := by norm_num
theorem hc1331547 : (K28Cubic.c1 : ZMod 331547) ≠ 0 := by decide
theorem hpExp331547 : ¬ 331547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331549 : Nat.Prime 331549 := by norm_num
theorem hc1331549 : (K28Cubic.c1 : ZMod 331549) ≠ 0 := by decide
theorem hpExp331549 : ¬ 331549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331553 : Nat.Prime 331553 := by norm_num
theorem hc1331553 : (K28Cubic.c1 : ZMod 331553) ≠ 0 := by decide
theorem hpExp331553 : ¬ 331553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331577 : Nat.Prime 331577 := by norm_num
theorem hc1331577 : (K28Cubic.c1 : ZMod 331577) ≠ 0 := by decide
theorem hpExp331577 : ¬ 331577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331579 : Nat.Prime 331579 := by norm_num
theorem hc1331579 : (K28Cubic.c1 : ZMod 331579) ≠ 0 := by decide
theorem hpExp331579 : ¬ 331579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331609 : Nat.Prime 331609 := by norm_num
theorem hc1331609 : (K28Cubic.c1 : ZMod 331609) ≠ 0 := by decide
theorem hpExp331609 : ¬ 331609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331613 : Nat.Prime 331613 := by norm_num
theorem hc1331613 : (K28Cubic.c1 : ZMod 331613) ≠ 0 := by decide
theorem hpExp331613 : ¬ 331613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331691 : Nat.Prime 331691 := by norm_num
theorem hc1331691 : (K28Cubic.c1 : ZMod 331691) ≠ 0 := by decide
theorem hpExp331691 : ¬ 331691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331693 : Nat.Prime 331693 := by norm_num
theorem hc1331693 : (K28Cubic.c1 : ZMod 331693) ≠ 0 := by decide
theorem hpExp331693 : ¬ 331693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331697 : Nat.Prime 331697 := by norm_num
theorem hc1331697 : (K28Cubic.c1 : ZMod 331697) ≠ 0 := by decide
theorem hpExp331697 : ¬ 331697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331711 : Nat.Prime 331711 := by norm_num
theorem hc1331711 : (K28Cubic.c1 : ZMod 331711) ≠ 0 := by decide
theorem hpExp331711 : ¬ 331711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331739 : Nat.Prime 331739 := by norm_num
theorem hc1331739 : (K28Cubic.c1 : ZMod 331739) ≠ 0 := by decide
theorem hpExp331739 : ¬ 331739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331753 : Nat.Prime 331753 := by norm_num
theorem hc1331753 : (K28Cubic.c1 : ZMod 331753) ≠ 0 := by decide
theorem hpExp331753 : ¬ 331753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331777 : Nat.Prime 331777 := by norm_num
theorem hc1331777 : (K28Cubic.c1 : ZMod 331777) ≠ 0 := by decide
theorem hpExp331777 : ¬ 331777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331801 : Nat.Prime 331801 := by norm_num
theorem hc1331801 : (K28Cubic.c1 : ZMod 331801) ≠ 0 := by decide
theorem hpExp331801 : ¬ 331801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331841 : Nat.Prime 331841 := by norm_num
theorem hc1331841 : (K28Cubic.c1 : ZMod 331841) ≠ 0 := by decide
theorem hpExp331841 : ¬ 331841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331843 : Nat.Prime 331843 := by norm_num
theorem hc1331843 : (K28Cubic.c1 : ZMod 331843) ≠ 0 := by decide
theorem hpExp331843 : ¬ 331843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331883 : Nat.Prime 331883 := by norm_num
theorem hc1331883 : (K28Cubic.c1 : ZMod 331883) ≠ 0 := by decide
theorem hpExp331883 : ¬ 331883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331909 : Nat.Prime 331909 := by norm_num
theorem hc1331909 : (K28Cubic.c1 : ZMod 331909) ≠ 0 := by decide
theorem hpExp331909 : ¬ 331909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331937 : Nat.Prime 331937 := by norm_num
theorem hc1331937 : (K28Cubic.c1 : ZMod 331937) ≠ 0 := by decide
theorem hpExp331937 : ¬ 331937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331943 : Nat.Prime 331943 := by norm_num
theorem hc1331943 : (K28Cubic.c1 : ZMod 331943) ≠ 0 := by decide
theorem hpExp331943 : ¬ 331943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331967 : Nat.Prime 331967 := by norm_num
theorem hc1331967 : (K28Cubic.c1 : ZMod 331967) ≠ 0 := by decide
theorem hpExp331967 : ¬ 331967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331973 : Nat.Prime 331973 := by norm_num
theorem hc1331973 : (K28Cubic.c1 : ZMod 331973) ≠ 0 := by decide
theorem hpExp331973 : ¬ 331973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp331997 : Nat.Prime 331997 := by norm_num
theorem hc1331997 : (K28Cubic.c1 : ZMod 331997) ≠ 0 := by decide
theorem hpExp331997 : ¬ 331997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332011 : Nat.Prime 332011 := by norm_num
theorem hc1332011 : (K28Cubic.c1 : ZMod 332011) ≠ 0 := by decide
theorem hpExp332011 : ¬ 332011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332069 : Nat.Prime 332069 := by norm_num
theorem hc1332069 : (K28Cubic.c1 : ZMod 332069) ≠ 0 := by decide
theorem hpExp332069 : ¬ 332069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332099 : Nat.Prime 332099 := by norm_num
theorem hc1332099 : (K28Cubic.c1 : ZMod 332099) ≠ 0 := by decide
theorem hpExp332099 : ¬ 332099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332147 : Nat.Prime 332147 := by norm_num
theorem hc1332147 : (K28Cubic.c1 : ZMod 332147) ≠ 0 := by decide
theorem hpExp332147 : ¬ 332147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332159 : Nat.Prime 332159 := by norm_num
theorem hc1332159 : (K28Cubic.c1 : ZMod 332159) ≠ 0 := by decide
theorem hpExp332159 : ¬ 332159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332179 : Nat.Prime 332179 := by norm_num
theorem hc1332179 : (K28Cubic.c1 : ZMod 332179) ≠ 0 := by decide
theorem hpExp332179 : ¬ 332179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332183 : Nat.Prime 332183 := by norm_num
theorem hc1332183 : (K28Cubic.c1 : ZMod 332183) ≠ 0 := by decide
theorem hpExp332183 : ¬ 332183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332201 : Nat.Prime 332201 := by norm_num
theorem hc1332201 : (K28Cubic.c1 : ZMod 332201) ≠ 0 := by decide
theorem hpExp332201 : ¬ 332201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332203 : Nat.Prime 332203 := by norm_num
theorem hc1332203 : (K28Cubic.c1 : ZMod 332203) ≠ 0 := by decide
theorem hpExp332203 : ¬ 332203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332207 : Nat.Prime 332207 := by norm_num
theorem hc1332207 : (K28Cubic.c1 : ZMod 332207) ≠ 0 := by decide
theorem hpExp332207 : ¬ 332207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332219 : Nat.Prime 332219 := by norm_num
theorem hc1332219 : (K28Cubic.c1 : ZMod 332219) ≠ 0 := by decide
theorem hpExp332219 : ¬ 332219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332221 : Nat.Prime 332221 := by norm_num
theorem hc1332221 : (K28Cubic.c1 : ZMod 332221) ≠ 0 := by decide
theorem hpExp332221 : ¬ 332221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332251 : Nat.Prime 332251 := by norm_num
theorem hc1332251 : (K28Cubic.c1 : ZMod 332251) ≠ 0 := by decide
theorem hpExp332251 : ¬ 332251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332263 : Nat.Prime 332263 := by norm_num
theorem hc1332263 : (K28Cubic.c1 : ZMod 332263) ≠ 0 := by decide
theorem hpExp332263 : ¬ 332263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332273 : Nat.Prime 332273 := by norm_num
theorem hc1332273 : (K28Cubic.c1 : ZMod 332273) ≠ 0 := by decide
theorem hpExp332273 : ¬ 332273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332287 : Nat.Prime 332287 := by norm_num
theorem hc1332287 : (K28Cubic.c1 : ZMod 332287) ≠ 0 := by decide
theorem hpExp332287 : ¬ 332287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332309 : Nat.Prime 332309 := by norm_num
theorem hc1332309 : (K28Cubic.c1 : ZMod 332309) ≠ 0 := by decide
theorem hpExp332309 : ¬ 332309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332317 : Nat.Prime 332317 := by norm_num
theorem hc1332317 : (K28Cubic.c1 : ZMod 332317) ≠ 0 := by decide
theorem hpExp332317 : ¬ 332317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332399 : Nat.Prime 332399 := by norm_num
theorem hc1332399 : (K28Cubic.c1 : ZMod 332399) ≠ 0 := by decide
theorem hpExp332399 : ¬ 332399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332411 : Nat.Prime 332411 := by norm_num
theorem hc1332411 : (K28Cubic.c1 : ZMod 332411) ≠ 0 := by decide
theorem hpExp332411 : ¬ 332411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332417 : Nat.Prime 332417 := by norm_num
theorem hc1332417 : (K28Cubic.c1 : ZMod 332417) ≠ 0 := by decide
theorem hpExp332417 : ¬ 332417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332447 : Nat.Prime 332447 := by norm_num
theorem hc1332447 : (K28Cubic.c1 : ZMod 332447) ≠ 0 := by decide
theorem hpExp332447 : ¬ 332447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332461 : Nat.Prime 332461 := by norm_num
theorem hc1332461 : (K28Cubic.c1 : ZMod 332461) ≠ 0 := by decide
theorem hpExp332461 : ¬ 332461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332471 : Nat.Prime 332471 := by norm_num
theorem hc1332471 : (K28Cubic.c1 : ZMod 332471) ≠ 0 := by decide
theorem hpExp332471 : ¬ 332471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332473 : Nat.Prime 332473 := by norm_num
theorem hc1332473 : (K28Cubic.c1 : ZMod 332473) ≠ 0 := by decide
theorem hpExp332473 : ¬ 332473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332477 : Nat.Prime 332477 := by norm_num
theorem hc1332477 : (K28Cubic.c1 : ZMod 332477) ≠ 0 := by decide
theorem hpExp332477 : ¬ 332477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332489 : Nat.Prime 332489 := by norm_num
theorem hc1332489 : (K28Cubic.c1 : ZMod 332489) ≠ 0 := by decide
theorem hpExp332489 : ¬ 332489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332509 : Nat.Prime 332509 := by norm_num
theorem hc1332509 : (K28Cubic.c1 : ZMod 332509) ≠ 0 := by decide
theorem hpExp332509 : ¬ 332509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332561 : Nat.Prime 332561 := by norm_num
theorem hc1332561 : (K28Cubic.c1 : ZMod 332561) ≠ 0 := by decide
theorem hpExp332561 : ¬ 332561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332567 : Nat.Prime 332567 := by norm_num
theorem hc1332567 : (K28Cubic.c1 : ZMod 332567) ≠ 0 := by decide
theorem hpExp332567 : ¬ 332567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332569 : Nat.Prime 332569 := by norm_num
theorem hc1332569 : (K28Cubic.c1 : ZMod 332569) ≠ 0 := by decide
theorem hpExp332569 : ¬ 332569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332573 : Nat.Prime 332573 := by norm_num
theorem hc1332573 : (K28Cubic.c1 : ZMod 332573) ≠ 0 := by decide
theorem hpExp332573 : ¬ 332573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332611 : Nat.Prime 332611 := by norm_num
theorem hc1332611 : (K28Cubic.c1 : ZMod 332611) ≠ 0 := by decide
theorem hpExp332611 : ¬ 332611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332617 : Nat.Prime 332617 := by norm_num
theorem hc1332617 : (K28Cubic.c1 : ZMod 332617) ≠ 0 := by decide
theorem hpExp332617 : ¬ 332617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332623 : Nat.Prime 332623 := by norm_num
theorem hc1332623 : (K28Cubic.c1 : ZMod 332623) ≠ 0 := by decide
theorem hpExp332623 : ¬ 332623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332641 : Nat.Prime 332641 := by norm_num
theorem hc1332641 : (K28Cubic.c1 : ZMod 332641) ≠ 0 := by decide
theorem hpExp332641 : ¬ 332641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332711 : Nat.Prime 332711 := by norm_num
theorem hc1332711 : (K28Cubic.c1 : ZMod 332711) ≠ 0 := by decide
theorem hpExp332711 : ¬ 332711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332729 : Nat.Prime 332729 := by norm_num
theorem hc1332729 : (K28Cubic.c1 : ZMod 332729) ≠ 0 := by decide
theorem hpExp332729 : ¬ 332729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332749 : Nat.Prime 332749 := by norm_num
theorem hc1332749 : (K28Cubic.c1 : ZMod 332749) ≠ 0 := by decide
theorem hpExp332749 : ¬ 332749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332779 : Nat.Prime 332779 := by norm_num
theorem hc1332779 : (K28Cubic.c1 : ZMod 332779) ≠ 0 := by decide
theorem hpExp332779 : ¬ 332779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332837 : Nat.Prime 332837 := by norm_num
theorem hc1332837 : (K28Cubic.c1 : ZMod 332837) ≠ 0 := by decide
theorem hpExp332837 : ¬ 332837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332851 : Nat.Prime 332851 := by norm_num
theorem hc1332851 : (K28Cubic.c1 : ZMod 332851) ≠ 0 := by decide
theorem hpExp332851 : ¬ 332851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332881 : Nat.Prime 332881 := by norm_num
theorem hc1332881 : (K28Cubic.c1 : ZMod 332881) ≠ 0 := by decide
theorem hpExp332881 : ¬ 332881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332933 : Nat.Prime 332933 := by norm_num
theorem hc1332933 : (K28Cubic.c1 : ZMod 332933) ≠ 0 := by decide
theorem hpExp332933 : ¬ 332933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332947 : Nat.Prime 332947 := by norm_num
theorem hc1332947 : (K28Cubic.c1 : ZMod 332947) ≠ 0 := by decide
theorem hpExp332947 : ¬ 332947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332987 : Nat.Prime 332987 := by norm_num
theorem hc1332987 : (K28Cubic.c1 : ZMod 332987) ≠ 0 := by decide
theorem hpExp332987 : ¬ 332987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp332993 : Nat.Prime 332993 := by norm_num
theorem hc1332993 : (K28Cubic.c1 : ZMod 332993) ≠ 0 := by decide
theorem hpExp332993 : ¬ 332993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 332993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333019 : Nat.Prime 333019 := by norm_num
theorem hc1333019 : (K28Cubic.c1 : ZMod 333019) ≠ 0 := by decide
theorem hpExp333019 : ¬ 333019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333023 : Nat.Prime 333023 := by norm_num
theorem hc1333023 : (K28Cubic.c1 : ZMod 333023) ≠ 0 := by decide
theorem hpExp333023 : ¬ 333023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333031 : Nat.Prime 333031 := by norm_num
theorem hc1333031 : (K28Cubic.c1 : ZMod 333031) ≠ 0 := by decide
theorem hpExp333031 : ¬ 333031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333041 : Nat.Prime 333041 := by norm_num
theorem hc1333041 : (K28Cubic.c1 : ZMod 333041) ≠ 0 := by decide
theorem hpExp333041 : ¬ 333041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333049 : Nat.Prime 333049 := by norm_num
theorem hc1333049 : (K28Cubic.c1 : ZMod 333049) ≠ 0 := by decide
theorem hpExp333049 : ¬ 333049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333139 : Nat.Prime 333139 := by norm_num
theorem hc1333139 : (K28Cubic.c1 : ZMod 333139) ≠ 0 := by decide
theorem hpExp333139 : ¬ 333139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333161 : Nat.Prime 333161 := by norm_num
theorem hc1333161 : (K28Cubic.c1 : ZMod 333161) ≠ 0 := by decide
theorem hpExp333161 : ¬ 333161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333187 : Nat.Prime 333187 := by norm_num
theorem hc1333187 : (K28Cubic.c1 : ZMod 333187) ≠ 0 := by decide
theorem hpExp333187 : ¬ 333187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333209 : Nat.Prime 333209 := by norm_num
theorem hc1333209 : (K28Cubic.c1 : ZMod 333209) ≠ 0 := by decide
theorem hpExp333209 : ¬ 333209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333227 : Nat.Prime 333227 := by norm_num
theorem hc1333227 : (K28Cubic.c1 : ZMod 333227) ≠ 0 := by decide
theorem hpExp333227 : ¬ 333227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333253 : Nat.Prime 333253 := by norm_num
theorem hc1333253 : (K28Cubic.c1 : ZMod 333253) ≠ 0 := by decide
theorem hpExp333253 : ¬ 333253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333271 : Nat.Prime 333271 := by norm_num
theorem hc1333271 : (K28Cubic.c1 : ZMod 333271) ≠ 0 := by decide
theorem hpExp333271 : ¬ 333271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333287 : Nat.Prime 333287 := by norm_num
theorem hc1333287 : (K28Cubic.c1 : ZMod 333287) ≠ 0 := by decide
theorem hpExp333287 : ¬ 333287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333299 : Nat.Prime 333299 := by norm_num
theorem hc1333299 : (K28Cubic.c1 : ZMod 333299) ≠ 0 := by decide
theorem hpExp333299 : ¬ 333299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333323 : Nat.Prime 333323 := by norm_num
theorem hc1333323 : (K28Cubic.c1 : ZMod 333323) ≠ 0 := by decide
theorem hpExp333323 : ¬ 333323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333331 : Nat.Prime 333331 := by norm_num
theorem hc1333331 : (K28Cubic.c1 : ZMod 333331) ≠ 0 := by decide
theorem hpExp333331 : ¬ 333331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333337 : Nat.Prime 333337 := by norm_num
theorem hc1333337 : (K28Cubic.c1 : ZMod 333337) ≠ 0 := by decide
theorem hpExp333337 : ¬ 333337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333341 : Nat.Prime 333341 := by norm_num
theorem hc1333341 : (K28Cubic.c1 : ZMod 333341) ≠ 0 := by decide
theorem hpExp333341 : ¬ 333341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333349 : Nat.Prime 333349 := by norm_num
theorem hc1333349 : (K28Cubic.c1 : ZMod 333349) ≠ 0 := by decide
theorem hpExp333349 : ¬ 333349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333383 : Nat.Prime 333383 := by norm_num
theorem hc1333383 : (K28Cubic.c1 : ZMod 333383) ≠ 0 := by decide
theorem hpExp333383 : ¬ 333383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333419 : Nat.Prime 333419 := by norm_num
theorem hc1333419 : (K28Cubic.c1 : ZMod 333419) ≠ 0 := by decide
theorem hpExp333419 : ¬ 333419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333427 : Nat.Prime 333427 := by norm_num
theorem hc1333427 : (K28Cubic.c1 : ZMod 333427) ≠ 0 := by decide
theorem hpExp333427 : ¬ 333427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333433 : Nat.Prime 333433 := by norm_num
theorem hc1333433 : (K28Cubic.c1 : ZMod 333433) ≠ 0 := by decide
theorem hpExp333433 : ¬ 333433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333439 : Nat.Prime 333439 := by norm_num
theorem hc1333439 : (K28Cubic.c1 : ZMod 333439) ≠ 0 := by decide
theorem hpExp333439 : ¬ 333439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333479 : Nat.Prime 333479 := by norm_num
theorem hc1333479 : (K28Cubic.c1 : ZMod 333479) ≠ 0 := by decide
theorem hpExp333479 : ¬ 333479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333493 : Nat.Prime 333493 := by norm_num
theorem hc1333493 : (K28Cubic.c1 : ZMod 333493) ≠ 0 := by decide
theorem hpExp333493 : ¬ 333493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333497 : Nat.Prime 333497 := by norm_num
theorem hc1333497 : (K28Cubic.c1 : ZMod 333497) ≠ 0 := by decide
theorem hpExp333497 : ¬ 333497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333517 : Nat.Prime 333517 := by norm_num
theorem hc1333517 : (K28Cubic.c1 : ZMod 333517) ≠ 0 := by decide
theorem hpExp333517 : ¬ 333517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333539 : Nat.Prime 333539 := by norm_num
theorem hc1333539 : (K28Cubic.c1 : ZMod 333539) ≠ 0 := by decide
theorem hpExp333539 : ¬ 333539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333563 : Nat.Prime 333563 := by norm_num
theorem hc1333563 : (K28Cubic.c1 : ZMod 333563) ≠ 0 := by decide
theorem hpExp333563 : ¬ 333563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333589 : Nat.Prime 333589 := by norm_num
theorem hc1333589 : (K28Cubic.c1 : ZMod 333589) ≠ 0 := by decide
theorem hpExp333589 : ¬ 333589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333623 : Nat.Prime 333623 := by norm_num
theorem hc1333623 : (K28Cubic.c1 : ZMod 333623) ≠ 0 := by decide
theorem hpExp333623 : ¬ 333623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333631 : Nat.Prime 333631 := by norm_num
theorem hc1333631 : (K28Cubic.c1 : ZMod 333631) ≠ 0 := by decide
theorem hpExp333631 : ¬ 333631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333667 : Nat.Prime 333667 := by norm_num
theorem hc1333667 : (K28Cubic.c1 : ZMod 333667) ≠ 0 := by decide
theorem hpExp333667 : ¬ 333667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333679 : Nat.Prime 333679 := by norm_num
theorem hc1333679 : (K28Cubic.c1 : ZMod 333679) ≠ 0 := by decide
theorem hpExp333679 : ¬ 333679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333701 : Nat.Prime 333701 := by norm_num
theorem hc1333701 : (K28Cubic.c1 : ZMod 333701) ≠ 0 := by decide
theorem hpExp333701 : ¬ 333701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333713 : Nat.Prime 333713 := by norm_num
theorem hc1333713 : (K28Cubic.c1 : ZMod 333713) ≠ 0 := by decide
theorem hpExp333713 : ¬ 333713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333721 : Nat.Prime 333721 := by norm_num
theorem hc1333721 : (K28Cubic.c1 : ZMod 333721) ≠ 0 := by decide
theorem hpExp333721 : ¬ 333721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333737 : Nat.Prime 333737 := by norm_num
theorem hc1333737 : (K28Cubic.c1 : ZMod 333737) ≠ 0 := by decide
theorem hpExp333737 : ¬ 333737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333757 : Nat.Prime 333757 := by norm_num
theorem hc1333757 : (K28Cubic.c1 : ZMod 333757) ≠ 0 := by decide
theorem hpExp333757 : ¬ 333757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333769 : Nat.Prime 333769 := by norm_num
theorem hc1333769 : (K28Cubic.c1 : ZMod 333769) ≠ 0 := by decide
theorem hpExp333769 : ¬ 333769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333779 : Nat.Prime 333779 := by norm_num
theorem hc1333779 : (K28Cubic.c1 : ZMod 333779) ≠ 0 := by decide
theorem hpExp333779 : ¬ 333779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333787 : Nat.Prime 333787 := by norm_num
theorem hc1333787 : (K28Cubic.c1 : ZMod 333787) ≠ 0 := by decide
theorem hpExp333787 : ¬ 333787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333803 : Nat.Prime 333803 := by norm_num
theorem hc1333803 : (K28Cubic.c1 : ZMod 333803) ≠ 0 := by decide
theorem hpExp333803 : ¬ 333803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333821 : Nat.Prime 333821 := by norm_num
theorem hc1333821 : (K28Cubic.c1 : ZMod 333821) ≠ 0 := by decide
theorem hpExp333821 : ¬ 333821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp333857 : Nat.Prime 333857 := by norm_num
theorem hc1333857 : (K28Cubic.c1 : ZMod 333857) ≠ 0 := by decide
theorem hpExp333857 : ¬ 333857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 333857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block28416

/-- Raw-root certificates 28416 through 28671; original columns are stored explicitly. -/
def cert28416 : Fin 256 → RootCert := ![
  { original := ⟨28433, by norm_num⟩, p := 330053, hp := Block28416.hp330053, r := 1889, t := 161047, hrt := by decide, hc1 := Block28416.hc1330053, hpExp := Block28416.hpExp330053, ht := by decide },
  { original := ⟨28434, by norm_num⟩, p := 330067, hp := Block28416.hp330067, r := 156441, t := 47656, hrt := by decide, hc1 := Block28416.hc1330067, hpExp := Block28416.hpExp330067, ht := by decide },
  { original := ⟨28435, by norm_num⟩, p := 330097, hp := Block28416.hp330097, r := 82934, t := 45903, hrt := by decide, hc1 := Block28416.hc1330097, hpExp := Block28416.hpExp330097, ht := by decide },
  { original := ⟨28436, by norm_num⟩, p := 330103, hp := Block28416.hp330103, r := 155090, t := 260549, hrt := by decide, hc1 := Block28416.hc1330103, hpExp := Block28416.hpExp330103, ht := by decide },
  { original := ⟨28437, by norm_num⟩, p := 330131, hp := Block28416.hp330131, r := 123992, t := 223559, hrt := by decide, hc1 := Block28416.hc1330131, hpExp := Block28416.hpExp330131, ht := by decide },
  { original := ⟨28438, by norm_num⟩, p := 330133, hp := Block28416.hp330133, r := 272121, t := 176378, hrt := by decide, hc1 := Block28416.hc1330133, hpExp := Block28416.hpExp330133, ht := by decide },
  { original := ⟨28439, by norm_num⟩, p := 330149, hp := Block28416.hp330149, r := 130912, t := 287836, hrt := by decide, hc1 := Block28416.hc1330149, hpExp := Block28416.hpExp330149, ht := by decide },
  { original := ⟨28440, by norm_num⟩, p := 330167, hp := Block28416.hp330167, r := 20220, t := 186220, hrt := by decide, hc1 := Block28416.hc1330167, hpExp := Block28416.hpExp330167, ht := by decide },
  { original := ⟨28441, by norm_num⟩, p := 330167, hp := Block28416.hp330167, r := 164506, t := 62750, hrt := by decide, hc1 := Block28416.hc1330167, hpExp := Block28416.hpExp330167, ht := by decide },
  { original := ⟨28442, by norm_num⟩, p := 330167, hp := Block28416.hp330167, r := 314239, t := 81197, hrt := by decide, hc1 := Block28416.hc1330167, hpExp := Block28416.hpExp330167, ht := by decide },
  { original := ⟨28443, by norm_num⟩, p := 330199, hp := Block28416.hp330199, r := 201103, t := 294478, hrt := by decide, hc1 := Block28416.hc1330199, hpExp := Block28416.hpExp330199, ht := by decide },
  { original := ⟨28444, by norm_num⟩, p := 330203, hp := Block28416.hp330203, r := 213784, t := 122598, hrt := by decide, hc1 := Block28416.hc1330203, hpExp := Block28416.hpExp330203, ht := by decide },
  { original := ⟨28445, by norm_num⟩, p := 330203, hp := Block28416.hp330203, r := 260316, t := 157126, hrt := by decide, hc1 := Block28416.hc1330203, hpExp := Block28416.hpExp330203, ht := by decide },
  { original := ⟨28446, by norm_num⟩, p := 330203, hp := Block28416.hp330203, r := 294585, t := 50479, hrt := by decide, hc1 := Block28416.hc1330203, hpExp := Block28416.hpExp330203, ht := by decide },
  { original := ⟨28447, by norm_num⟩, p := 330217, hp := Block28416.hp330217, r := 244742, t := 236657, hrt := by decide, hc1 := Block28416.hc1330217, hpExp := Block28416.hpExp330217, ht := by decide },
  { original := ⟨28448, by norm_num⟩, p := 330229, hp := Block28416.hp330229, r := 300075, t := 255374, hrt := by decide, hc1 := Block28416.hc1330229, hpExp := Block28416.hpExp330229, ht := by decide },
  { original := ⟨28449, by norm_num⟩, p := 330233, hp := Block28416.hp330233, r := 84911, t := 34379, hrt := by decide, hc1 := Block28416.hc1330233, hpExp := Block28416.hpExp330233, ht := by decide },
  { original := ⟨28450, by norm_num⟩, p := 330233, hp := Block28416.hp330233, r := 193739, t := 289297, hrt := by decide, hc1 := Block28416.hc1330233, hpExp := Block28416.hpExp330233, ht := by decide },
  { original := ⟨28451, by norm_num⟩, p := 330233, hp := Block28416.hp330233, r := 206221, t := 6557, hrt := by decide, hc1 := Block28416.hc1330233, hpExp := Block28416.hpExp330233, ht := by decide },
  { original := ⟨28452, by norm_num⟩, p := 330247, hp := Block28416.hp330247, r := 255208, t := 190201, hrt := by decide, hc1 := Block28416.hc1330247, hpExp := Block28416.hpExp330247, ht := by decide },
  { original := ⟨28453, by norm_num⟩, p := 330271, hp := Block28416.hp330271, r := 279608, t := 323796, hrt := by decide, hc1 := Block28416.hc1330271, hpExp := Block28416.hpExp330271, ht := by decide },
  { original := ⟨28454, by norm_num⟩, p := 330289, hp := Block28416.hp330289, r := 297232, t := 67116, hrt := by decide, hc1 := Block28416.hc1330289, hpExp := Block28416.hpExp330289, ht := by decide },
  { original := ⟨28455, by norm_num⟩, p := 330311, hp := Block28416.hp330311, r := 273770, t := 282919, hrt := by decide, hc1 := Block28416.hc1330311, hpExp := Block28416.hpExp330311, ht := by decide },
  { original := ⟨28456, by norm_num⟩, p := 330313, hp := Block28416.hp330313, r := 78697, t := 1923, hrt := by decide, hc1 := Block28416.hc1330313, hpExp := Block28416.hpExp330313, ht := by decide },
  { original := ⟨28457, by norm_num⟩, p := 330347, hp := Block28416.hp330347, r := 124916, t := 168196, hrt := by decide, hc1 := Block28416.hc1330347, hpExp := Block28416.hpExp330347, ht := by decide },
  { original := ⟨28458, by norm_num⟩, p := 330359, hp := Block28416.hp330359, r := 195893, t := 87867, hrt := by decide, hc1 := Block28416.hc1330359, hpExp := Block28416.hpExp330359, ht := by decide },
  { original := ⟨28459, by norm_num⟩, p := 330383, hp := Block28416.hp330383, r := 255814, t := 212404, hrt := by decide, hc1 := Block28416.hc1330383, hpExp := Block28416.hpExp330383, ht := by decide },
  { original := ⟨28460, by norm_num⟩, p := 330389, hp := Block28416.hp330389, r := 41844, t := 31518, hrt := by decide, hc1 := Block28416.hc1330389, hpExp := Block28416.hpExp330389, ht := by decide },
  { original := ⟨28461, by norm_num⟩, p := 330413, hp := Block28416.hp330413, r := 304272, t := 49520, hrt := by decide, hc1 := Block28416.hc1330413, hpExp := Block28416.hpExp330413, ht := by decide },
  { original := ⟨28462, by norm_num⟩, p := 330427, hp := Block28416.hp330427, r := 50358, t := 272566, hrt := by decide, hc1 := Block28416.hc1330427, hpExp := Block28416.hpExp330427, ht := by decide },
  { original := ⟨28463, by norm_num⟩, p := 330427, hp := Block28416.hp330427, r := 104069, t := 23429, hrt := by decide, hc1 := Block28416.hc1330427, hpExp := Block28416.hpExp330427, ht := by decide },
  { original := ⟨28464, by norm_num⟩, p := 330427, hp := Block28416.hp330427, r := 298852, t := 34432, hrt := by decide, hc1 := Block28416.hc1330427, hpExp := Block28416.hpExp330427, ht := by decide },
  { original := ⟨28465, by norm_num⟩, p := 330431, hp := Block28416.hp330431, r := 2018, t := 252643, hrt := by decide, hc1 := Block28416.hc1330431, hpExp := Block28416.hpExp330431, ht := by decide },
  { original := ⟨28466, by norm_num⟩, p := 330433, hp := Block28416.hp330433, r := 30281, t := 232816, hrt := by decide, hc1 := Block28416.hc1330433, hpExp := Block28416.hpExp330433, ht := by decide },
  { original := ⟨28467, by norm_num⟩, p := 330433, hp := Block28416.hp330433, r := 150289, t := 300051, hrt := by decide, hc1 := Block28416.hc1330433, hpExp := Block28416.hpExp330433, ht := by decide },
  { original := ⟨28468, by norm_num⟩, p := 330433, hp := Block28416.hp330433, r := 265686, t := 127999, hrt := by decide, hc1 := Block28416.hc1330433, hpExp := Block28416.hpExp330433, ht := by decide },
  { original := ⟨28469, by norm_num⟩, p := 330439, hp := Block28416.hp330439, r := 39035, t := 243170, hrt := by decide, hc1 := Block28416.hc1330439, hpExp := Block28416.hpExp330439, ht := by decide },
  { original := ⟨28470, by norm_num⟩, p := 330439, hp := Block28416.hp330439, r := 51409, t := 223676, hrt := by decide, hc1 := Block28416.hc1330439, hpExp := Block28416.hpExp330439, ht := by decide },
  { original := ⟨28471, by norm_num⟩, p := 330439, hp := Block28416.hp330439, r := 95313, t := 194032, hrt := by decide, hc1 := Block28416.hc1330439, hpExp := Block28416.hpExp330439, ht := by decide },
  { original := ⟨28472, by norm_num⟩, p := 330469, hp := Block28416.hp330469, r := 106618, t := 287074, hrt := by decide, hc1 := Block28416.hc1330469, hpExp := Block28416.hpExp330469, ht := by decide },
  { original := ⟨28473, by norm_num⟩, p := 330509, hp := Block28416.hp330509, r := 324795, t := 145143, hrt := by decide, hc1 := Block28416.hc1330509, hpExp := Block28416.hpExp330509, ht := by decide },
  { original := ⟨28474, by norm_num⟩, p := 330563, hp := Block28416.hp330563, r := 200357, t := 301609, hrt := by decide, hc1 := Block28416.hc1330563, hpExp := Block28416.hpExp330563, ht := by decide },
  { original := ⟨28475, by norm_num⟩, p := 330569, hp := Block28416.hp330569, r := 20228, t := 141746, hrt := by decide, hc1 := Block28416.hc1330569, hpExp := Block28416.hpExp330569, ht := by decide },
  { original := ⟨28476, by norm_num⟩, p := 330587, hp := Block28416.hp330587, r := 302554, t := 227188, hrt := by decide, hc1 := Block28416.hc1330587, hpExp := Block28416.hpExp330587, ht := by decide },
  { original := ⟨28477, by norm_num⟩, p := 330607, hp := Block28416.hp330607, r := 45875, t := 244458, hrt := by decide, hc1 := Block28416.hc1330607, hpExp := Block28416.hpExp330607, ht := by decide },
  { original := ⟨28478, by norm_num⟩, p := 330611, hp := Block28416.hp330611, r := 17879, t := 302961, hrt := by decide, hc1 := Block28416.hc1330611, hpExp := Block28416.hpExp330611, ht := by decide },
  { original := ⟨28479, by norm_num⟩, p := 330611, hp := Block28416.hp330611, r := 84907, t := 147321, hrt := by decide, hc1 := Block28416.hc1330611, hpExp := Block28416.hpExp330611, ht := by decide },
  { original := ⟨28480, by norm_num⟩, p := 330611, hp := Block28416.hp330611, r := 111659, t := 210940, hrt := by decide, hc1 := Block28416.hc1330611, hpExp := Block28416.hpExp330611, ht := by decide },
  { original := ⟨28481, by norm_num⟩, p := 330623, hp := Block28416.hp330623, r := 74434, t := 57155, hrt := by decide, hc1 := Block28416.hc1330623, hpExp := Block28416.hpExp330623, ht := by decide },
  { original := ⟨28482, by norm_num⟩, p := 330643, hp := Block28416.hp330643, r := 170170, t := 266428, hrt := by decide, hc1 := Block28416.hc1330643, hpExp := Block28416.hpExp330643, ht := by decide },
  { original := ⟨28483, by norm_num⟩, p := 330653, hp := Block28416.hp330653, r := 208428, t := 56331, hrt := by decide, hc1 := Block28416.hc1330653, hpExp := Block28416.hpExp330653, ht := by decide },
  { original := ⟨28484, by norm_num⟩, p := 330683, hp := Block28416.hp330683, r := 195378, t := 218881, hrt := by decide, hc1 := Block28416.hc1330683, hpExp := Block28416.hpExp330683, ht := by decide },
  { original := ⟨28485, by norm_num⟩, p := 330689, hp := Block28416.hp330689, r := 111145, t := 163409, hrt := by decide, hc1 := Block28416.hc1330689, hpExp := Block28416.hpExp330689, ht := by decide },
  { original := ⟨28486, by norm_num⟩, p := 330721, hp := Block28416.hp330721, r := 303583, t := 49598, hrt := by decide, hc1 := Block28416.hc1330721, hpExp := Block28416.hpExp330721, ht := by decide },
  { original := ⟨28487, by norm_num⟩, p := 330731, hp := Block28416.hp330731, r := 324348, t := 323626, hrt := by decide, hc1 := Block28416.hc1330731, hpExp := Block28416.hpExp330731, ht := by decide },
  { original := ⟨28488, by norm_num⟩, p := 330749, hp := Block28416.hp330749, r := 292646, t := 73452, hrt := by decide, hc1 := Block28416.hc1330749, hpExp := Block28416.hpExp330749, ht := by decide },
  { original := ⟨28489, by norm_num⟩, p := 330767, hp := Block28416.hp330767, r := 24435, t := 318934, hrt := by decide, hc1 := Block28416.hc1330767, hpExp := Block28416.hpExp330767, ht := by decide },
  { original := ⟨28490, by norm_num⟩, p := 330791, hp := Block28416.hp330791, r := 5774, t := 23492, hrt := by decide, hc1 := Block28416.hc1330791, hpExp := Block28416.hpExp330791, ht := by decide },
  { original := ⟨28491, by norm_num⟩, p := 330793, hp := Block28416.hp330793, r := 91109, t := 17802, hrt := by decide, hc1 := Block28416.hc1330793, hpExp := Block28416.hpExp330793, ht := by decide },
  { original := ⟨28492, by norm_num⟩, p := 330821, hp := Block28416.hp330821, r := 322474, t := 161755, hrt := by decide, hc1 := Block28416.hc1330821, hpExp := Block28416.hpExp330821, ht := by decide },
  { original := ⟨28493, by norm_num⟩, p := 330823, hp := Block28416.hp330823, r := 294568, t := 305229, hrt := by decide, hc1 := Block28416.hc1330823, hpExp := Block28416.hpExp330823, ht := by decide },
  { original := ⟨28494, by norm_num⟩, p := 330839, hp := Block28416.hp330839, r := 236502, t := 94019, hrt := by decide, hc1 := Block28416.hc1330839, hpExp := Block28416.hpExp330839, ht := by decide },
  { original := ⟨28495, by norm_num⟩, p := 330877, hp := Block28416.hp330877, r := 140968, t := 187051, hrt := by decide, hc1 := Block28416.hc1330877, hpExp := Block28416.hpExp330877, ht := by decide },
  { original := ⟨28496, by norm_num⟩, p := 330917, hp := Block28416.hp330917, r := 295525, t := 149987, hrt := by decide, hc1 := Block28416.hc1330917, hpExp := Block28416.hpExp330917, ht := by decide },
  { original := ⟨28497, by norm_num⟩, p := 330943, hp := Block28416.hp330943, r := 259053, t := 198177, hrt := by decide, hc1 := Block28416.hc1330943, hpExp := Block28416.hpExp330943, ht := by decide },
  { original := ⟨28498, by norm_num⟩, p := 330983, hp := Block28416.hp330983, r := 116757, t := 83166, hrt := by decide, hc1 := Block28416.hc1330983, hpExp := Block28416.hpExp330983, ht := by decide },
  { original := ⟨28499, by norm_num⟩, p := 331027, hp := Block28416.hp331027, r := 326586, t := 225786, hrt := by decide, hc1 := Block28416.hc1331027, hpExp := Block28416.hpExp331027, ht := by decide },
  { original := ⟨28500, by norm_num⟩, p := 331031, hp := Block28416.hp331031, r := 64730, t := 59921, hrt := by decide, hc1 := Block28416.hc1331031, hpExp := Block28416.hpExp331031, ht := by decide },
  { original := ⟨28501, by norm_num⟩, p := 331099, hp := Block28416.hp331099, r := 59582, t := 168931, hrt := by decide, hc1 := Block28416.hc1331099, hpExp := Block28416.hpExp331099, ht := by decide },
  { original := ⟨28502, by norm_num⟩, p := 331141, hp := Block28416.hp331141, r := 216520, t := 100542, hrt := by decide, hc1 := Block28416.hc1331141, hpExp := Block28416.hpExp331141, ht := by decide },
  { original := ⟨28503, by norm_num⟩, p := 331159, hp := Block28416.hp331159, r := 86915, t := 198786, hrt := by decide, hc1 := Block28416.hc1331159, hpExp := Block28416.hpExp331159, ht := by decide },
  { original := ⟨28504, by norm_num⟩, p := 331159, hp := Block28416.hp331159, r := 115613, t := 232991, hrt := by decide, hc1 := Block28416.hc1331159, hpExp := Block28416.hpExp331159, ht := by decide },
  { original := ⟨28505, by norm_num⟩, p := 331159, hp := Block28416.hp331159, r := 200595, t := 230541, hrt := by decide, hc1 := Block28416.hc1331159, hpExp := Block28416.hpExp331159, ht := by decide },
  { original := ⟨28506, by norm_num⟩, p := 331183, hp := Block28416.hp331183, r := 172961, t := 122999, hrt := by decide, hc1 := Block28416.hc1331183, hpExp := Block28416.hpExp331183, ht := by decide },
  { original := ⟨28507, by norm_num⟩, p := 331213, hp := Block28416.hp331213, r := 97100, t := 81930, hrt := by decide, hc1 := Block28416.hc1331213, hpExp := Block28416.hpExp331213, ht := by decide },
  { original := ⟨28508, by norm_num⟩, p := 331213, hp := Block28416.hp331213, r := 99582, t := 265530, hrt := by decide, hc1 := Block28416.hc1331213, hpExp := Block28416.hpExp331213, ht := by decide },
  { original := ⟨28509, by norm_num⟩, p := 331213, hp := Block28416.hp331213, r := 262422, t := 314966, hrt := by decide, hc1 := Block28416.hc1331213, hpExp := Block28416.hpExp331213, ht := by decide },
  { original := ⟨28510, by norm_num⟩, p := 331231, hp := Block28416.hp331231, r := 109820, t := 68087, hrt := by decide, hc1 := Block28416.hc1331231, hpExp := Block28416.hpExp331231, ht := by decide },
  { original := ⟨28511, by norm_num⟩, p := 331249, hp := Block28416.hp331249, r := 37161, t := 35745, hrt := by decide, hc1 := Block28416.hc1331249, hpExp := Block28416.hpExp331249, ht := by decide },
  { original := ⟨28512, by norm_num⟩, p := 331307, hp := Block28416.hp331307, r := 47963, t := 312756, hrt := by decide, hc1 := Block28416.hc1331307, hpExp := Block28416.hpExp331307, ht := by decide },
  { original := ⟨28513, by norm_num⟩, p := 331319, hp := Block28416.hp331319, r := 245977, t := 190214, hrt := by decide, hc1 := Block28416.hc1331319, hpExp := Block28416.hpExp331319, ht := by decide },
  { original := ⟨28514, by norm_num⟩, p := 331337, hp := Block28416.hp331337, r := 182288, t := 212816, hrt := by decide, hc1 := Block28416.hc1331337, hpExp := Block28416.hpExp331337, ht := by decide },
  { original := ⟨28515, by norm_num⟩, p := 331339, hp := Block28416.hp331339, r := 182487, t := 8972, hrt := by decide, hc1 := Block28416.hc1331339, hpExp := Block28416.hpExp331339, ht := by decide },
  { original := ⟨28516, by norm_num⟩, p := 331349, hp := Block28416.hp331349, r := 196547, t := 45617, hrt := by decide, hc1 := Block28416.hc1331349, hpExp := Block28416.hpExp331349, ht := by decide },
  { original := ⟨28517, by norm_num⟩, p := 331391, hp := Block28416.hp331391, r := 56313, t := 39847, hrt := by decide, hc1 := Block28416.hc1331391, hpExp := Block28416.hpExp331391, ht := by decide },
  { original := ⟨28518, by norm_num⟩, p := 331399, hp := Block28416.hp331399, r := 218117, t := 155980, hrt := by decide, hc1 := Block28416.hc1331399, hpExp := Block28416.hpExp331399, ht := by decide },
  { original := ⟨28519, by norm_num⟩, p := 331447, hp := Block28416.hp331447, r := 65242, t := 131467, hrt := by decide, hc1 := Block28416.hc1331447, hpExp := Block28416.hpExp331447, ht := by decide },
  { original := ⟨28520, by norm_num⟩, p := 331451, hp := Block28416.hp331451, r := 27943, t := 29848, hrt := by decide, hc1 := Block28416.hc1331451, hpExp := Block28416.hpExp331451, ht := by decide },
  { original := ⟨28521, by norm_num⟩, p := 331489, hp := Block28416.hp331489, r := 236329, t := 204339, hrt := by decide, hc1 := Block28416.hc1331489, hpExp := Block28416.hpExp331489, ht := by decide },
  { original := ⟨28522, by norm_num⟩, p := 331489, hp := Block28416.hp331489, r := 277884, t := 57609, hrt := by decide, hc1 := Block28416.hc1331489, hpExp := Block28416.hpExp331489, ht := by decide },
  { original := ⟨28523, by norm_num⟩, p := 331489, hp := Block28416.hp331489, r := 312843, t := 69541, hrt := by decide, hc1 := Block28416.hc1331489, hpExp := Block28416.hpExp331489, ht := by decide },
  { original := ⟨28524, by norm_num⟩, p := 331501, hp := Block28416.hp331501, r := 162432, t := 16426, hrt := by decide, hc1 := Block28416.hc1331501, hpExp := Block28416.hpExp331501, ht := by decide },
  { original := ⟨28525, by norm_num⟩, p := 331511, hp := Block28416.hp331511, r := 253639, t := 262658, hrt := by decide, hc1 := Block28416.hc1331511, hpExp := Block28416.hpExp331511, ht := by decide },
  { original := ⟨28526, by norm_num⟩, p := 331523, hp := Block28416.hp331523, r := 146998, t := 49283, hrt := by decide, hc1 := Block28416.hc1331523, hpExp := Block28416.hpExp331523, ht := by decide },
  { original := ⟨28527, by norm_num⟩, p := 331523, hp := Block28416.hp331523, r := 188954, t := 46297, hrt := by decide, hc1 := Block28416.hc1331523, hpExp := Block28416.hpExp331523, ht := by decide },
  { original := ⟨28528, by norm_num⟩, p := 331523, hp := Block28416.hp331523, r := 244388, t := 235943, hrt := by decide, hc1 := Block28416.hc1331523, hpExp := Block28416.hpExp331523, ht := by decide },
  { original := ⟨28529, by norm_num⟩, p := 331537, hp := Block28416.hp331537, r := 100792, t := 25197, hrt := by decide, hc1 := Block28416.hc1331537, hpExp := Block28416.hpExp331537, ht := by decide },
  { original := ⟨28530, by norm_num⟩, p := 331537, hp := Block28416.hp331537, r := 116989, t := 222204, hrt := by decide, hc1 := Block28416.hc1331537, hpExp := Block28416.hpExp331537, ht := by decide },
  { original := ⟨28531, by norm_num⟩, p := 331537, hp := Block28416.hp331537, r := 327837, t := 84136, hrt := by decide, hc1 := Block28416.hc1331537, hpExp := Block28416.hpExp331537, ht := by decide },
  { original := ⟨28532, by norm_num⟩, p := 331547, hp := Block28416.hp331547, r := 65668, t := 270731, hrt := by decide, hc1 := Block28416.hc1331547, hpExp := Block28416.hpExp331547, ht := by decide },
  { original := ⟨28533, by norm_num⟩, p := 331547, hp := Block28416.hp331547, r := 68700, t := 201223, hrt := by decide, hc1 := Block28416.hc1331547, hpExp := Block28416.hpExp331547, ht := by decide },
  { original := ⟨28534, by norm_num⟩, p := 331547, hp := Block28416.hp331547, r := 305384, t := 191140, hrt := by decide, hc1 := Block28416.hc1331547, hpExp := Block28416.hpExp331547, ht := by decide },
  { original := ⟨28535, by norm_num⟩, p := 331549, hp := Block28416.hp331549, r := 114841, t := 256290, hrt := by decide, hc1 := Block28416.hc1331549, hpExp := Block28416.hpExp331549, ht := by decide },
  { original := ⟨28536, by norm_num⟩, p := 331553, hp := Block28416.hp331553, r := 331312, t := 126938, hrt := by decide, hc1 := Block28416.hc1331553, hpExp := Block28416.hpExp331553, ht := by decide },
  { original := ⟨28537, by norm_num⟩, p := 331577, hp := Block28416.hp331577, r := 80721, t := 239206, hrt := by decide, hc1 := Block28416.hc1331577, hpExp := Block28416.hpExp331577, ht := by decide },
  { original := ⟨28538, by norm_num⟩, p := 331577, hp := Block28416.hp331577, r := 111864, t := 14187, hrt := by decide, hc1 := Block28416.hc1331577, hpExp := Block28416.hpExp331577, ht := by decide },
  { original := ⟨28539, by norm_num⟩, p := 331577, hp := Block28416.hp331577, r := 195363, t := 78184, hrt := by decide, hc1 := Block28416.hc1331577, hpExp := Block28416.hpExp331577, ht := by decide },
  { original := ⟨28540, by norm_num⟩, p := 331579, hp := Block28416.hp331579, r := 156879, t := 160970, hrt := by decide, hc1 := Block28416.hc1331579, hpExp := Block28416.hpExp331579, ht := by decide },
  { original := ⟨28541, by norm_num⟩, p := 331579, hp := Block28416.hp331579, r := 203957, t := 43899, hrt := by decide, hc1 := Block28416.hc1331579, hpExp := Block28416.hpExp331579, ht := by decide },
  { original := ⟨28542, by norm_num⟩, p := 331579, hp := Block28416.hp331579, r := 284769, t := 126710, hrt := by decide, hc1 := Block28416.hc1331579, hpExp := Block28416.hpExp331579, ht := by decide },
  { original := ⟨28543, by norm_num⟩, p := 331609, hp := Block28416.hp331609, r := 91525, t := 292430, hrt := by decide, hc1 := Block28416.hc1331609, hpExp := Block28416.hpExp331609, ht := by decide },
  { original := ⟨28544, by norm_num⟩, p := 331613, hp := Block28416.hp331613, r := 79300, t := 326564, hrt := by decide, hc1 := Block28416.hc1331613, hpExp := Block28416.hpExp331613, ht := by decide },
  { original := ⟨28545, by norm_num⟩, p := 331613, hp := Block28416.hp331613, r := 204171, t := 20270, hrt := by decide, hc1 := Block28416.hc1331613, hpExp := Block28416.hpExp331613, ht := by decide },
  { original := ⟨28546, by norm_num⟩, p := 331613, hp := Block28416.hp331613, r := 313058, t := 316392, hrt := by decide, hc1 := Block28416.hc1331613, hpExp := Block28416.hpExp331613, ht := by decide },
  { original := ⟨28547, by norm_num⟩, p := 331691, hp := Block28416.hp331691, r := 187406, t := 207698, hrt := by decide, hc1 := Block28416.hc1331691, hpExp := Block28416.hpExp331691, ht := by decide },
  { original := ⟨28548, by norm_num⟩, p := 331693, hp := Block28416.hp331693, r := 22849, t := 10056, hrt := by decide, hc1 := Block28416.hc1331693, hpExp := Block28416.hpExp331693, ht := by decide },
  { original := ⟨28549, by norm_num⟩, p := 331697, hp := Block28416.hp331697, r := 289385, t := 133259, hrt := by decide, hc1 := Block28416.hc1331697, hpExp := Block28416.hpExp331697, ht := by decide },
  { original := ⟨28550, by norm_num⟩, p := 331711, hp := Block28416.hp331711, r := 166919, t := 143880, hrt := by decide, hc1 := Block28416.hc1331711, hpExp := Block28416.hpExp331711, ht := by decide },
  { original := ⟨28551, by norm_num⟩, p := 331739, hp := Block28416.hp331739, r := 178056, t := 324179, hrt := by decide, hc1 := Block28416.hc1331739, hpExp := Block28416.hpExp331739, ht := by decide },
  { original := ⟨28552, by norm_num⟩, p := 331753, hp := Block28416.hp331753, r := 269191, t := 135694, hrt := by decide, hc1 := Block28416.hc1331753, hpExp := Block28416.hpExp331753, ht := by decide },
  { original := ⟨28553, by norm_num⟩, p := 331777, hp := Block28416.hp331777, r := 33089, t := 99938, hrt := by decide, hc1 := Block28416.hc1331777, hpExp := Block28416.hpExp331777, ht := by decide },
  { original := ⟨28554, by norm_num⟩, p := 331777, hp := Block28416.hp331777, r := 103604, t := 123410, hrt := by decide, hc1 := Block28416.hc1331777, hpExp := Block28416.hpExp331777, ht := by decide },
  { original := ⟨28555, by norm_num⟩, p := 331777, hp := Block28416.hp331777, r := 297635, t := 108429, hrt := by decide, hc1 := Block28416.hc1331777, hpExp := Block28416.hpExp331777, ht := by decide },
  { original := ⟨28556, by norm_num⟩, p := 331801, hp := Block28416.hp331801, r := 36814, t := 263592, hrt := by decide, hc1 := Block28416.hc1331801, hpExp := Block28416.hpExp331801, ht := by decide },
  { original := ⟨28557, by norm_num⟩, p := 331841, hp := Block28416.hp331841, r := 46736, t := 175962, hrt := by decide, hc1 := Block28416.hc1331841, hpExp := Block28416.hpExp331841, ht := by decide },
  { original := ⟨28558, by norm_num⟩, p := 331843, hp := Block28416.hp331843, r := 59273, t := 181532, hrt := by decide, hc1 := Block28416.hc1331843, hpExp := Block28416.hpExp331843, ht := by decide },
  { original := ⟨28559, by norm_num⟩, p := 331883, hp := Block28416.hp331883, r := 304632, t := 306, hrt := by decide, hc1 := Block28416.hc1331883, hpExp := Block28416.hpExp331883, ht := by decide },
  { original := ⟨28560, by norm_num⟩, p := 331909, hp := Block28416.hp331909, r := 162686, t := 74127, hrt := by decide, hc1 := Block28416.hc1331909, hpExp := Block28416.hpExp331909, ht := by decide },
  { original := ⟨28561, by norm_num⟩, p := 331937, hp := Block28416.hp331937, r := 200505, t := 93581, hrt := by decide, hc1 := Block28416.hc1331937, hpExp := Block28416.hpExp331937, ht := by decide },
  { original := ⟨28562, by norm_num⟩, p := 331943, hp := Block28416.hp331943, r := 226906, t := 80741, hrt := by decide, hc1 := Block28416.hc1331943, hpExp := Block28416.hpExp331943, ht := by decide },
  { original := ⟨28563, by norm_num⟩, p := 331967, hp := Block28416.hp331967, r := 125156, t := 257013, hrt := by decide, hc1 := Block28416.hc1331967, hpExp := Block28416.hpExp331967, ht := by decide },
  { original := ⟨28564, by norm_num⟩, p := 331973, hp := Block28416.hp331973, r := 304161, t := 213214, hrt := by decide, hc1 := Block28416.hc1331973, hpExp := Block28416.hpExp331973, ht := by decide },
  { original := ⟨28565, by norm_num⟩, p := 331997, hp := Block28416.hp331997, r := 18886, t := 197856, hrt := by decide, hc1 := Block28416.hc1331997, hpExp := Block28416.hpExp331997, ht := by decide },
  { original := ⟨28566, by norm_num⟩, p := 331997, hp := Block28416.hp331997, r := 79988, t := 89507, hrt := by decide, hc1 := Block28416.hc1331997, hpExp := Block28416.hpExp331997, ht := by decide },
  { original := ⟨28567, by norm_num⟩, p := 331997, hp := Block28416.hp331997, r := 100443, t := 44634, hrt := by decide, hc1 := Block28416.hc1331997, hpExp := Block28416.hpExp331997, ht := by decide },
  { original := ⟨28568, by norm_num⟩, p := 332011, hp := Block28416.hp332011, r := 99094, t := 102138, hrt := by decide, hc1 := Block28416.hc1332011, hpExp := Block28416.hpExp332011, ht := by decide },
  { original := ⟨28569, by norm_num⟩, p := 332069, hp := Block28416.hp332069, r := 38986, t := 159847, hrt := by decide, hc1 := Block28416.hc1332069, hpExp := Block28416.hpExp332069, ht := by decide },
  { original := ⟨28570, by norm_num⟩, p := 332099, hp := Block28416.hp332099, r := 53962, t := 227057, hrt := by decide, hc1 := Block28416.hc1332099, hpExp := Block28416.hpExp332099, ht := by decide },
  { original := ⟨28571, by norm_num⟩, p := 332147, hp := Block28416.hp332147, r := 211382, t := 261504, hrt := by decide, hc1 := Block28416.hc1332147, hpExp := Block28416.hpExp332147, ht := by decide },
  { original := ⟨28572, by norm_num⟩, p := 332147, hp := Block28416.hp332147, r := 249518, t := 288133, hrt := by decide, hc1 := Block28416.hc1332147, hpExp := Block28416.hpExp332147, ht := by decide },
  { original := ⟨28573, by norm_num⟩, p := 332147, hp := Block28416.hp332147, r := 281026, t := 114657, hrt := by decide, hc1 := Block28416.hc1332147, hpExp := Block28416.hpExp332147, ht := by decide },
  { original := ⟨28574, by norm_num⟩, p := 332159, hp := Block28416.hp332159, r := 54617, t := 85851, hrt := by decide, hc1 := Block28416.hc1332159, hpExp := Block28416.hpExp332159, ht := by decide },
  { original := ⟨28575, by norm_num⟩, p := 332179, hp := Block28416.hp332179, r := 211141, t := 29068, hrt := by decide, hc1 := Block28416.hc1332179, hpExp := Block28416.hpExp332179, ht := by decide },
  { original := ⟨28576, by norm_num⟩, p := 332183, hp := Block28416.hp332183, r := 93523, t := 279789, hrt := by decide, hc1 := Block28416.hc1332183, hpExp := Block28416.hpExp332183, ht := by decide },
  { original := ⟨28577, by norm_num⟩, p := 332201, hp := Block28416.hp332201, r := 41512, t := 248150, hrt := by decide, hc1 := Block28416.hc1332201, hpExp := Block28416.hpExp332201, ht := by decide },
  { original := ⟨28578, by norm_num⟩, p := 332201, hp := Block28416.hp332201, r := 191193, t := 259365, hrt := by decide, hc1 := Block28416.hc1332201, hpExp := Block28416.hpExp332201, ht := by decide },
  { original := ⟨28579, by norm_num⟩, p := 332201, hp := Block28416.hp332201, r := 288028, t := 156887, hrt := by decide, hc1 := Block28416.hc1332201, hpExp := Block28416.hpExp332201, ht := by decide },
  { original := ⟨28580, by norm_num⟩, p := 332203, hp := Block28416.hp332203, r := 329236, t := 212864, hrt := by decide, hc1 := Block28416.hc1332203, hpExp := Block28416.hpExp332203, ht := by decide },
  { original := ⟨28581, by norm_num⟩, p := 332207, hp := Block28416.hp332207, r := 59402, t := 100543, hrt := by decide, hc1 := Block28416.hc1332207, hpExp := Block28416.hpExp332207, ht := by decide },
  { original := ⟨28582, by norm_num⟩, p := 332219, hp := Block28416.hp332219, r := 161003, t := 95241, hrt := by decide, hc1 := Block28416.hc1332219, hpExp := Block28416.hpExp332219, ht := by decide },
  { original := ⟨28583, by norm_num⟩, p := 332221, hp := Block28416.hp332221, r := 137898, t := 29419, hrt := by decide, hc1 := Block28416.hc1332221, hpExp := Block28416.hpExp332221, ht := by decide },
  { original := ⟨28584, by norm_num⟩, p := 332221, hp := Block28416.hp332221, r := 154885, t := 288142, hrt := by decide, hc1 := Block28416.hc1332221, hpExp := Block28416.hpExp332221, ht := by decide },
  { original := ⟨28585, by norm_num⟩, p := 332221, hp := Block28416.hp332221, r := 234998, t := 14660, hrt := by decide, hc1 := Block28416.hc1332221, hpExp := Block28416.hpExp332221, ht := by decide },
  { original := ⟨28586, by norm_num⟩, p := 332251, hp := Block28416.hp332251, r := 25947, t := 214409, hrt := by decide, hc1 := Block28416.hc1332251, hpExp := Block28416.hpExp332251, ht := by decide },
  { original := ⟨28587, by norm_num⟩, p := 332263, hp := Block28416.hp332263, r := 318230, t := 154243, hrt := by decide, hc1 := Block28416.hc1332263, hpExp := Block28416.hpExp332263, ht := by decide },
  { original := ⟨28588, by norm_num⟩, p := 332273, hp := Block28416.hp332273, r := 311141, t := 299290, hrt := by decide, hc1 := Block28416.hc1332273, hpExp := Block28416.hpExp332273, ht := by decide },
  { original := ⟨28589, by norm_num⟩, p := 332287, hp := Block28416.hp332287, r := 14893, t := 35478, hrt := by decide, hc1 := Block28416.hc1332287, hpExp := Block28416.hpExp332287, ht := by decide },
  { original := ⟨28590, by norm_num⟩, p := 332309, hp := Block28416.hp332309, r := 266102, t := 53871, hrt := by decide, hc1 := Block28416.hc1332309, hpExp := Block28416.hpExp332309, ht := by decide },
  { original := ⟨28591, by norm_num⟩, p := 332317, hp := Block28416.hp332317, r := 55700, t := 294991, hrt := by decide, hc1 := Block28416.hc1332317, hpExp := Block28416.hpExp332317, ht := by decide },
  { original := ⟨28592, by norm_num⟩, p := 332399, hp := Block28416.hp332399, r := 126253, t := 45819, hrt := by decide, hc1 := Block28416.hc1332399, hpExp := Block28416.hpExp332399, ht := by decide },
  { original := ⟨28593, by norm_num⟩, p := 332411, hp := Block28416.hp332411, r := 192785, t := 186125, hrt := by decide, hc1 := Block28416.hc1332411, hpExp := Block28416.hpExp332411, ht := by decide },
  { original := ⟨28594, by norm_num⟩, p := 332417, hp := Block28416.hp332417, r := 87004, t := 184256, hrt := by decide, hc1 := Block28416.hc1332417, hpExp := Block28416.hpExp332417, ht := by decide },
  { original := ⟨28595, by norm_num⟩, p := 332447, hp := Block28416.hp332447, r := 69702, t := 231374, hrt := by decide, hc1 := Block28416.hc1332447, hpExp := Block28416.hpExp332447, ht := by decide },
  { original := ⟨28596, by norm_num⟩, p := 332461, hp := Block28416.hp332461, r := 74060, t := 76461, hrt := by decide, hc1 := Block28416.hc1332461, hpExp := Block28416.hpExp332461, ht := by decide },
  { original := ⟨28597, by norm_num⟩, p := 332471, hp := Block28416.hp332471, r := 114428, t := 87391, hrt := by decide, hc1 := Block28416.hc1332471, hpExp := Block28416.hpExp332471, ht := by decide },
  { original := ⟨28598, by norm_num⟩, p := 332473, hp := Block28416.hp332473, r := 224954, t := 299321, hrt := by decide, hc1 := Block28416.hc1332473, hpExp := Block28416.hpExp332473, ht := by decide },
  { original := ⟨28599, by norm_num⟩, p := 332477, hp := Block28416.hp332477, r := 284529, t := 132935, hrt := by decide, hc1 := Block28416.hc1332477, hpExp := Block28416.hpExp332477, ht := by decide },
  { original := ⟨28600, by norm_num⟩, p := 332489, hp := Block28416.hp332489, r := 294521, t := 112801, hrt := by decide, hc1 := Block28416.hc1332489, hpExp := Block28416.hpExp332489, ht := by decide },
  { original := ⟨28601, by norm_num⟩, p := 332509, hp := Block28416.hp332509, r := 46008, t := 26602, hrt := by decide, hc1 := Block28416.hc1332509, hpExp := Block28416.hpExp332509, ht := by decide },
  { original := ⟨28602, by norm_num⟩, p := 332509, hp := Block28416.hp332509, r := 50415, t := 294525, hrt := by decide, hc1 := Block28416.hc1332509, hpExp := Block28416.hpExp332509, ht := by decide },
  { original := ⟨28603, by norm_num⟩, p := 332509, hp := Block28416.hp332509, r := 128359, t := 11382, hrt := by decide, hc1 := Block28416.hc1332509, hpExp := Block28416.hpExp332509, ht := by decide },
  { original := ⟨28604, by norm_num⟩, p := 332561, hp := Block28416.hp332561, r := 269739, t := 55506, hrt := by decide, hc1 := Block28416.hc1332561, hpExp := Block28416.hpExp332561, ht := by decide },
  { original := ⟨28605, by norm_num⟩, p := 332567, hp := Block28416.hp332567, r := 143297, t := 228191, hrt := by decide, hc1 := Block28416.hc1332567, hpExp := Block28416.hpExp332567, ht := by decide },
  { original := ⟨28606, by norm_num⟩, p := 332567, hp := Block28416.hp332567, r := 176818, t := 255041, hrt := by decide, hc1 := Block28416.hc1332567, hpExp := Block28416.hpExp332567, ht := by decide },
  { original := ⟨28607, by norm_num⟩, p := 332567, hp := Block28416.hp332567, r := 189018, t := 181902, hrt := by decide, hc1 := Block28416.hc1332567, hpExp := Block28416.hpExp332567, ht := by decide },
  { original := ⟨28608, by norm_num⟩, p := 332569, hp := Block28416.hp332569, r := 21309, t := 92010, hrt := by decide, hc1 := Block28416.hc1332569, hpExp := Block28416.hpExp332569, ht := by decide },
  { original := ⟨28609, by norm_num⟩, p := 332569, hp := Block28416.hp332569, r := 80344, t := 33418, hrt := by decide, hc1 := Block28416.hc1332569, hpExp := Block28416.hpExp332569, ht := by decide },
  { original := ⟨28610, by norm_num⟩, p := 332569, hp := Block28416.hp332569, r := 162868, t := 207141, hrt := by decide, hc1 := Block28416.hc1332569, hpExp := Block28416.hpExp332569, ht := by decide },
  { original := ⟨28611, by norm_num⟩, p := 332573, hp := Block28416.hp332573, r := 166747, t := 19754, hrt := by decide, hc1 := Block28416.hc1332573, hpExp := Block28416.hpExp332573, ht := by decide },
  { original := ⟨28612, by norm_num⟩, p := 332611, hp := Block28416.hp332611, r := 185519, t := 255162, hrt := by decide, hc1 := Block28416.hc1332611, hpExp := Block28416.hpExp332611, ht := by decide },
  { original := ⟨28613, by norm_num⟩, p := 332617, hp := Block28416.hp332617, r := 256956, t := 155029, hrt := by decide, hc1 := Block28416.hc1332617, hpExp := Block28416.hpExp332617, ht := by decide },
  { original := ⟨28614, by norm_num⟩, p := 332623, hp := Block28416.hp332623, r := 67191, t := 290970, hrt := by decide, hc1 := Block28416.hc1332623, hpExp := Block28416.hpExp332623, ht := by decide },
  { original := ⟨28615, by norm_num⟩, p := 332641, hp := Block28416.hp332641, r := 275503, t := 99574, hrt := by decide, hc1 := Block28416.hc1332641, hpExp := Block28416.hpExp332641, ht := by decide },
  { original := ⟨28616, by norm_num⟩, p := 332711, hp := Block28416.hp332711, r := 9764, t := 291142, hrt := by decide, hc1 := Block28416.hc1332711, hpExp := Block28416.hpExp332711, ht := by decide },
  { original := ⟨28617, by norm_num⟩, p := 332711, hp := Block28416.hp332711, r := 89545, t := 129739, hrt := by decide, hc1 := Block28416.hc1332711, hpExp := Block28416.hpExp332711, ht := by decide },
  { original := ⟨28618, by norm_num⟩, p := 332711, hp := Block28416.hp332711, r := 307307, t := 244541, hrt := by decide, hc1 := Block28416.hc1332711, hpExp := Block28416.hpExp332711, ht := by decide },
  { original := ⟨28619, by norm_num⟩, p := 332729, hp := Block28416.hp332729, r := 295593, t := 144501, hrt := by decide, hc1 := Block28416.hc1332729, hpExp := Block28416.hpExp332729, ht := by decide },
  { original := ⟨28620, by norm_num⟩, p := 332749, hp := Block28416.hp332749, r := 162631, t := 145231, hrt := by decide, hc1 := Block28416.hc1332749, hpExp := Block28416.hpExp332749, ht := by decide },
  { original := ⟨28621, by norm_num⟩, p := 332779, hp := Block28416.hp332779, r := 139469, t := 195902, hrt := by decide, hc1 := Block28416.hc1332779, hpExp := Block28416.hpExp332779, ht := by decide },
  { original := ⟨28622, by norm_num⟩, p := 332837, hp := Block28416.hp332837, r := 68395, t := 57992, hrt := by decide, hc1 := Block28416.hc1332837, hpExp := Block28416.hpExp332837, ht := by decide },
  { original := ⟨28623, by norm_num⟩, p := 332837, hp := Block28416.hp332837, r := 89811, t := 305941, hrt := by decide, hc1 := Block28416.hc1332837, hpExp := Block28416.hpExp332837, ht := by decide },
  { original := ⟨28624, by norm_num⟩, p := 332837, hp := Block28416.hp332837, r := 304481, t := 301741, hrt := by decide, hc1 := Block28416.hc1332837, hpExp := Block28416.hpExp332837, ht := by decide },
  { original := ⟨28625, by norm_num⟩, p := 332851, hp := Block28416.hp332851, r := 63521, t := 245556, hrt := by decide, hc1 := Block28416.hc1332851, hpExp := Block28416.hpExp332851, ht := by decide },
  { original := ⟨28626, by norm_num⟩, p := 332881, hp := Block28416.hp332881, r := 97075, t := 475, hrt := by decide, hc1 := Block28416.hc1332881, hpExp := Block28416.hpExp332881, ht := by decide },
  { original := ⟨28627, by norm_num⟩, p := 332933, hp := Block28416.hp332933, r := 37161, t := 276870, hrt := by decide, hc1 := Block28416.hc1332933, hpExp := Block28416.hpExp332933, ht := by decide },
  { original := ⟨28628, by norm_num⟩, p := 332947, hp := Block28416.hp332947, r := 197110, t := 115309, hrt := by decide, hc1 := Block28416.hc1332947, hpExp := Block28416.hpExp332947, ht := by decide },
  { original := ⟨28629, by norm_num⟩, p := 332987, hp := Block28416.hp332987, r := 111391, t := 214073, hrt := by decide, hc1 := Block28416.hc1332987, hpExp := Block28416.hpExp332987, ht := by decide },
  { original := ⟨28630, by norm_num⟩, p := 332993, hp := Block28416.hp332993, r := 240437, t := 307101, hrt := by decide, hc1 := Block28416.hc1332993, hpExp := Block28416.hpExp332993, ht := by decide },
  { original := ⟨28631, by norm_num⟩, p := 333019, hp := Block28416.hp333019, r := 247528, t := 9978, hrt := by decide, hc1 := Block28416.hc1333019, hpExp := Block28416.hpExp333019, ht := by decide },
  { original := ⟨28632, by norm_num⟩, p := 333023, hp := Block28416.hp333023, r := 11858, t := 10123, hrt := by decide, hc1 := Block28416.hc1333023, hpExp := Block28416.hpExp333023, ht := by decide },
  { original := ⟨28633, by norm_num⟩, p := 333031, hp := Block28416.hp333031, r := 3026, t := 83481, hrt := by decide, hc1 := Block28416.hc1333031, hpExp := Block28416.hpExp333031, ht := by decide },
  { original := ⟨28634, by norm_num⟩, p := 333041, hp := Block28416.hp333041, r := 319773, t := 189168, hrt := by decide, hc1 := Block28416.hc1333041, hpExp := Block28416.hpExp333041, ht := by decide },
  { original := ⟨28635, by norm_num⟩, p := 333049, hp := Block28416.hp333049, r := 50561, t := 285989, hrt := by decide, hc1 := Block28416.hc1333049, hpExp := Block28416.hpExp333049, ht := by decide },
  { original := ⟨28636, by norm_num⟩, p := 333139, hp := Block28416.hp333139, r := 5008, t := 4850, hrt := by decide, hc1 := Block28416.hc1333139, hpExp := Block28416.hpExp333139, ht := by decide },
  { original := ⟨28637, by norm_num⟩, p := 333161, hp := Block28416.hp333161, r := 103263, t := 156823, hrt := by decide, hc1 := Block28416.hc1333161, hpExp := Block28416.hpExp333161, ht := by decide },
  { original := ⟨28638, by norm_num⟩, p := 333187, hp := Block28416.hp333187, r := 21264, t := 72997, hrt := by decide, hc1 := Block28416.hc1333187, hpExp := Block28416.hpExp333187, ht := by decide },
  { original := ⟨28639, by norm_num⟩, p := 333209, hp := Block28416.hp333209, r := 90484, t := 39849, hrt := by decide, hc1 := Block28416.hc1333209, hpExp := Block28416.hpExp333209, ht := by decide },
  { original := ⟨28640, by norm_num⟩, p := 333227, hp := Block28416.hp333227, r := 35055, t := 228964, hrt := by decide, hc1 := Block28416.hc1333227, hpExp := Block28416.hpExp333227, ht := by decide },
  { original := ⟨28641, by norm_num⟩, p := 333227, hp := Block28416.hp333227, r := 160245, t := 106817, hrt := by decide, hc1 := Block28416.hc1333227, hpExp := Block28416.hpExp333227, ht := by decide },
  { original := ⟨28642, by norm_num⟩, p := 333227, hp := Block28416.hp333227, r := 281267, t := 330673, hrt := by decide, hc1 := Block28416.hc1333227, hpExp := Block28416.hpExp333227, ht := by decide },
  { original := ⟨28643, by norm_num⟩, p := 333253, hp := Block28416.hp333253, r := 106323, t := 17651, hrt := by decide, hc1 := Block28416.hc1333253, hpExp := Block28416.hpExp333253, ht := by decide },
  { original := ⟨28644, by norm_num⟩, p := 333271, hp := Block28416.hp333271, r := 296521, t := 83026, hrt := by decide, hc1 := Block28416.hc1333271, hpExp := Block28416.hpExp333271, ht := by decide },
  { original := ⟨28645, by norm_num⟩, p := 333287, hp := Block28416.hp333287, r := 125443, t := 153482, hrt := by decide, hc1 := Block28416.hc1333287, hpExp := Block28416.hpExp333287, ht := by decide },
  { original := ⟨28646, by norm_num⟩, p := 333299, hp := Block28416.hp333299, r := 263726, t := 248913, hrt := by decide, hc1 := Block28416.hc1333299, hpExp := Block28416.hpExp333299, ht := by decide },
  { original := ⟨28647, by norm_num⟩, p := 333323, hp := Block28416.hp333323, r := 13823, t := 118231, hrt := by decide, hc1 := Block28416.hc1333323, hpExp := Block28416.hpExp333323, ht := by decide },
  { original := ⟨28648, by norm_num⟩, p := 333323, hp := Block28416.hp333323, r := 55887, t := 123158, hrt := by decide, hc1 := Block28416.hc1333323, hpExp := Block28416.hpExp333323, ht := by decide },
  { original := ⟨28649, by norm_num⟩, p := 333323, hp := Block28416.hp333323, r := 248876, t := 91934, hrt := by decide, hc1 := Block28416.hc1333323, hpExp := Block28416.hpExp333323, ht := by decide },
  { original := ⟨28650, by norm_num⟩, p := 333331, hp := Block28416.hp333331, r := 272515, t := 259441, hrt := by decide, hc1 := Block28416.hc1333331, hpExp := Block28416.hpExp333331, ht := by decide },
  { original := ⟨28651, by norm_num⟩, p := 333337, hp := Block28416.hp333337, r := 198621, t := 6847, hrt := by decide, hc1 := Block28416.hc1333337, hpExp := Block28416.hpExp333337, ht := by decide },
  { original := ⟨28652, by norm_num⟩, p := 333341, hp := Block28416.hp333341, r := 235101, t := 231240, hrt := by decide, hc1 := Block28416.hc1333341, hpExp := Block28416.hpExp333341, ht := by decide },
  { original := ⟨28653, by norm_num⟩, p := 333349, hp := Block28416.hp333349, r := 56101, t := 1386, hrt := by decide, hc1 := Block28416.hc1333349, hpExp := Block28416.hpExp333349, ht := by decide },
  { original := ⟨28654, by norm_num⟩, p := 333383, hp := Block28416.hp333383, r := 180656, t := 259812, hrt := by decide, hc1 := Block28416.hc1333383, hpExp := Block28416.hpExp333383, ht := by decide },
  { original := ⟨28655, by norm_num⟩, p := 333419, hp := Block28416.hp333419, r := 264138, t := 39624, hrt := by decide, hc1 := Block28416.hc1333419, hpExp := Block28416.hpExp333419, ht := by decide },
  { original := ⟨28656, by norm_num⟩, p := 333427, hp := Block28416.hp333427, r := 22233, t := 316863, hrt := by decide, hc1 := Block28416.hc1333427, hpExp := Block28416.hpExp333427, ht := by decide },
  { original := ⟨28657, by norm_num⟩, p := 333427, hp := Block28416.hp333427, r := 171091, t := 148758, hrt := by decide, hc1 := Block28416.hc1333427, hpExp := Block28416.hpExp333427, ht := by decide },
  { original := ⟨28658, by norm_num⟩, p := 333427, hp := Block28416.hp333427, r := 284936, t := 201233, hrt := by decide, hc1 := Block28416.hc1333427, hpExp := Block28416.hpExp333427, ht := by decide },
  { original := ⟨28659, by norm_num⟩, p := 333433, hp := Block28416.hp333433, r := 71364, t := 47757, hrt := by decide, hc1 := Block28416.hc1333433, hpExp := Block28416.hpExp333433, ht := by decide },
  { original := ⟨28660, by norm_num⟩, p := 333439, hp := Block28416.hp333439, r := 197578, t := 125877, hrt := by decide, hc1 := Block28416.hc1333439, hpExp := Block28416.hpExp333439, ht := by decide },
  { original := ⟨28661, by norm_num⟩, p := 333479, hp := Block28416.hp333479, r := 239469, t := 237658, hrt := by decide, hc1 := Block28416.hc1333479, hpExp := Block28416.hpExp333479, ht := by decide },
  { original := ⟨28662, by norm_num⟩, p := 333493, hp := Block28416.hp333493, r := 251667, t := 311723, hrt := by decide, hc1 := Block28416.hc1333493, hpExp := Block28416.hpExp333493, ht := by decide },
  { original := ⟨28663, by norm_num⟩, p := 333497, hp := Block28416.hp333497, r := 57730, t := 308305, hrt := by decide, hc1 := Block28416.hc1333497, hpExp := Block28416.hpExp333497, ht := by decide },
  { original := ⟨28664, by norm_num⟩, p := 333517, hp := Block28416.hp333517, r := 270940, t := 204602, hrt := by decide, hc1 := Block28416.hc1333517, hpExp := Block28416.hpExp333517, ht := by decide },
  { original := ⟨28665, by norm_num⟩, p := 333539, hp := Block28416.hp333539, r := 226462, t := 66183, hrt := by decide, hc1 := Block28416.hc1333539, hpExp := Block28416.hpExp333539, ht := by decide },
  { original := ⟨28666, by norm_num⟩, p := 333563, hp := Block28416.hp333563, r := 138718, t := 324845, hrt := by decide, hc1 := Block28416.hc1333563, hpExp := Block28416.hpExp333563, ht := by decide },
  { original := ⟨28667, by norm_num⟩, p := 333589, hp := Block28416.hp333589, r := 152245, t := 190992, hrt := by decide, hc1 := Block28416.hc1333589, hpExp := Block28416.hpExp333589, ht := by decide },
  { original := ⟨28668, by norm_num⟩, p := 333623, hp := Block28416.hp333623, r := 190485, t := 268, hrt := by decide, hc1 := Block28416.hc1333623, hpExp := Block28416.hpExp333623, ht := by decide },
  { original := ⟨28669, by norm_num⟩, p := 333631, hp := Block28416.hp333631, r := 225963, t := 221539, hrt := by decide, hc1 := Block28416.hc1333631, hpExp := Block28416.hpExp333631, ht := by decide },
  { original := ⟨28670, by norm_num⟩, p := 333667, hp := Block28416.hp333667, r := 225176, t := 93898, hrt := by decide, hc1 := Block28416.hc1333667, hpExp := Block28416.hpExp333667, ht := by decide },
  { original := ⟨28671, by norm_num⟩, p := 333679, hp := Block28416.hp333679, r := 26157, t := 104036, hrt := by decide, hc1 := Block28416.hc1333679, hpExp := Block28416.hpExp333679, ht := by decide },
  { original := ⟨28672, by norm_num⟩, p := 333679, hp := Block28416.hp333679, r := 54063, t := 75121, hrt := by decide, hc1 := Block28416.hc1333679, hpExp := Block28416.hpExp333679, ht := by decide },
  { original := ⟨28673, by norm_num⟩, p := 333679, hp := Block28416.hp333679, r := 272095, t := 154522, hrt := by decide, hc1 := Block28416.hc1333679, hpExp := Block28416.hpExp333679, ht := by decide },
  { original := ⟨28674, by norm_num⟩, p := 333701, hp := Block28416.hp333701, r := 64543, t := 84796, hrt := by decide, hc1 := Block28416.hc1333701, hpExp := Block28416.hpExp333701, ht := by decide },
  { original := ⟨28675, by norm_num⟩, p := 333701, hp := Block28416.hp333701, r := 197732, t := 102335, hrt := by decide, hc1 := Block28416.hc1333701, hpExp := Block28416.hpExp333701, ht := by decide },
  { original := ⟨28676, by norm_num⟩, p := 333701, hp := Block28416.hp333701, r := 221617, t := 146570, hrt := by decide, hc1 := Block28416.hc1333701, hpExp := Block28416.hpExp333701, ht := by decide },
  { original := ⟨28677, by norm_num⟩, p := 333713, hp := Block28416.hp333713, r := 64306, t := 209583, hrt := by decide, hc1 := Block28416.hc1333713, hpExp := Block28416.hpExp333713, ht := by decide },
  { original := ⟨28678, by norm_num⟩, p := 333721, hp := Block28416.hp333721, r := 254713, t := 140911, hrt := by decide, hc1 := Block28416.hc1333721, hpExp := Block28416.hpExp333721, ht := by decide },
  { original := ⟨28679, by norm_num⟩, p := 333721, hp := Block28416.hp333721, r := 275504, t := 266704, hrt := by decide, hc1 := Block28416.hc1333721, hpExp := Block28416.hpExp333721, ht := by decide },
  { original := ⟨28680, by norm_num⟩, p := 333721, hp := Block28416.hp333721, r := 317467, t := 259827, hrt := by decide, hc1 := Block28416.hc1333721, hpExp := Block28416.hpExp333721, ht := by decide },
  { original := ⟨28681, by norm_num⟩, p := 333737, hp := Block28416.hp333737, r := 82219, t := 296026, hrt := by decide, hc1 := Block28416.hc1333737, hpExp := Block28416.hpExp333737, ht := by decide },
  { original := ⟨28682, by norm_num⟩, p := 333757, hp := Block28416.hp333757, r := 147608, t := 78297, hrt := by decide, hc1 := Block28416.hc1333757, hpExp := Block28416.hpExp333757, ht := by decide },
  { original := ⟨28683, by norm_num⟩, p := 333769, hp := Block28416.hp333769, r := 93043, t := 206989, hrt := by decide, hc1 := Block28416.hc1333769, hpExp := Block28416.hpExp333769, ht := by decide },
  { original := ⟨28684, by norm_num⟩, p := 333779, hp := Block28416.hp333779, r := 215709, t := 295591, hrt := by decide, hc1 := Block28416.hc1333779, hpExp := Block28416.hpExp333779, ht := by decide },
  { original := ⟨28685, by norm_num⟩, p := 333787, hp := Block28416.hp333787, r := 232932, t := 136837, hrt := by decide, hc1 := Block28416.hc1333787, hpExp := Block28416.hpExp333787, ht := by decide },
  { original := ⟨28686, by norm_num⟩, p := 333803, hp := Block28416.hp333803, r := 81039, t := 163400, hrt := by decide, hc1 := Block28416.hc1333803, hpExp := Block28416.hpExp333803, ht := by decide },
  { original := ⟨28687, by norm_num⟩, p := 333821, hp := Block28416.hp333821, r := 216729, t := 119278, hrt := by decide, hc1 := Block28416.hc1333821, hpExp := Block28416.hpExp333821, ht := by decide },
  { original := ⟨28688, by norm_num⟩, p := 333857, hp := Block28416.hp333857, r := 244991, t := 180104, hrt := by decide, hc1 := Block28416.hc1333857, hpExp := Block28416.hpExp333857, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime28416 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert28416 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert28416_original : CertSeq 28416 cert28416 := by intro i; fin_cases i <;> rfl

theorem cert28416_rawRoot (i : Fin 256) : rawEval (cert28416 i).p (cert28416 i).r = 0 := by
  exact cert_rawRoot (cert28416 i)

@[simp] theorem prime28416_absNorm (i : Fin 256) :
    (prime28416 i).asIdeal.absNorm = (cert28416 i).p := by
  simp [prime28416]

@[simp] theorem prime28416_inertiaDeg (i : Fin 256) :
    (prime28416 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime28416]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert28416_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert28416_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28416_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28416_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
