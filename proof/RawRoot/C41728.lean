import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block41728
theorem hp504311 : Nat.Prime 504311 := by norm_num
theorem hc1504311 : (K28Cubic.c1 : ZMod 504311) ≠ 0 := by decide
theorem hpExp504311 : ¬ 504311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504337 : Nat.Prime 504337 := by norm_num
theorem hc1504337 : (K28Cubic.c1 : ZMod 504337) ≠ 0 := by decide
theorem hpExp504337 : ¬ 504337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504359 : Nat.Prime 504359 := by norm_num
theorem hc1504359 : (K28Cubic.c1 : ZMod 504359) ≠ 0 := by decide
theorem hpExp504359 : ¬ 504359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504377 : Nat.Prime 504377 := by norm_num
theorem hc1504377 : (K28Cubic.c1 : ZMod 504377) ≠ 0 := by decide
theorem hpExp504377 : ¬ 504377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504389 : Nat.Prime 504389 := by norm_num
theorem hc1504389 : (K28Cubic.c1 : ZMod 504389) ≠ 0 := by decide
theorem hpExp504389 : ¬ 504389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504457 : Nat.Prime 504457 := by norm_num
theorem hc1504457 : (K28Cubic.c1 : ZMod 504457) ≠ 0 := by decide
theorem hpExp504457 : ¬ 504457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504461 : Nat.Prime 504461 := by norm_num
theorem hc1504461 : (K28Cubic.c1 : ZMod 504461) ≠ 0 := by decide
theorem hpExp504461 : ¬ 504461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504473 : Nat.Prime 504473 := by norm_num
theorem hc1504473 : (K28Cubic.c1 : ZMod 504473) ≠ 0 := by decide
theorem hpExp504473 : ¬ 504473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504479 : Nat.Prime 504479 := by norm_num
theorem hc1504479 : (K28Cubic.c1 : ZMod 504479) ≠ 0 := by decide
theorem hpExp504479 : ¬ 504479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504521 : Nat.Prime 504521 := by norm_num
theorem hc1504521 : (K28Cubic.c1 : ZMod 504521) ≠ 0 := by decide
theorem hpExp504521 : ¬ 504521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504523 : Nat.Prime 504523 := by norm_num
theorem hc1504523 : (K28Cubic.c1 : ZMod 504523) ≠ 0 := by decide
theorem hpExp504523 : ¬ 504523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504547 : Nat.Prime 504547 := by norm_num
theorem hc1504547 : (K28Cubic.c1 : ZMod 504547) ≠ 0 := by decide
theorem hpExp504547 : ¬ 504547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504563 : Nat.Prime 504563 := by norm_num
theorem hc1504563 : (K28Cubic.c1 : ZMod 504563) ≠ 0 := by decide
theorem hpExp504563 : ¬ 504563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504593 : Nat.Prime 504593 := by norm_num
theorem hc1504593 : (K28Cubic.c1 : ZMod 504593) ≠ 0 := by decide
theorem hpExp504593 : ¬ 504593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504617 : Nat.Prime 504617 := by norm_num
theorem hc1504617 : (K28Cubic.c1 : ZMod 504617) ≠ 0 := by decide
theorem hpExp504617 : ¬ 504617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504619 : Nat.Prime 504619 := by norm_num
theorem hc1504619 : (K28Cubic.c1 : ZMod 504619) ≠ 0 := by decide
theorem hpExp504619 : ¬ 504619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504631 : Nat.Prime 504631 := by norm_num
theorem hc1504631 : (K28Cubic.c1 : ZMod 504631) ≠ 0 := by decide
theorem hpExp504631 : ¬ 504631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504661 : Nat.Prime 504661 := by norm_num
theorem hc1504661 : (K28Cubic.c1 : ZMod 504661) ≠ 0 := by decide
theorem hpExp504661 : ¬ 504661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504667 : Nat.Prime 504667 := by norm_num
theorem hc1504667 : (K28Cubic.c1 : ZMod 504667) ≠ 0 := by decide
theorem hpExp504667 : ¬ 504667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504677 : Nat.Prime 504677 := by norm_num
theorem hc1504677 : (K28Cubic.c1 : ZMod 504677) ≠ 0 := by decide
theorem hpExp504677 : ¬ 504677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504683 : Nat.Prime 504683 := by norm_num
theorem hc1504683 : (K28Cubic.c1 : ZMod 504683) ≠ 0 := by decide
theorem hpExp504683 : ¬ 504683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504727 : Nat.Prime 504727 := by norm_num
theorem hc1504727 : (K28Cubic.c1 : ZMod 504727) ≠ 0 := by decide
theorem hpExp504727 : ¬ 504727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504767 : Nat.Prime 504767 := by norm_num
theorem hc1504767 : (K28Cubic.c1 : ZMod 504767) ≠ 0 := by decide
theorem hpExp504767 : ¬ 504767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504787 : Nat.Prime 504787 := by norm_num
theorem hc1504787 : (K28Cubic.c1 : ZMod 504787) ≠ 0 := by decide
theorem hpExp504787 : ¬ 504787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504799 : Nat.Prime 504799 := by norm_num
theorem hc1504799 : (K28Cubic.c1 : ZMod 504799) ≠ 0 := by decide
theorem hpExp504799 : ¬ 504799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504817 : Nat.Prime 504817 := by norm_num
theorem hc1504817 : (K28Cubic.c1 : ZMod 504817) ≠ 0 := by decide
theorem hpExp504817 : ¬ 504817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504821 : Nat.Prime 504821 := by norm_num
theorem hc1504821 : (K28Cubic.c1 : ZMod 504821) ≠ 0 := by decide
theorem hpExp504821 : ¬ 504821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504851 : Nat.Prime 504851 := by norm_num
theorem hc1504851 : (K28Cubic.c1 : ZMod 504851) ≠ 0 := by decide
theorem hpExp504851 : ¬ 504851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504857 : Nat.Prime 504857 := by norm_num
theorem hc1504857 : (K28Cubic.c1 : ZMod 504857) ≠ 0 := by decide
theorem hpExp504857 : ¬ 504857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504871 : Nat.Prime 504871 := by norm_num
theorem hc1504871 : (K28Cubic.c1 : ZMod 504871) ≠ 0 := by decide
theorem hpExp504871 : ¬ 504871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504901 : Nat.Prime 504901 := by norm_num
theorem hc1504901 : (K28Cubic.c1 : ZMod 504901) ≠ 0 := by decide
theorem hpExp504901 : ¬ 504901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504929 : Nat.Prime 504929 := by norm_num
theorem hc1504929 : (K28Cubic.c1 : ZMod 504929) ≠ 0 := by decide
theorem hpExp504929 : ¬ 504929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504943 : Nat.Prime 504943 := by norm_num
theorem hc1504943 : (K28Cubic.c1 : ZMod 504943) ≠ 0 := by decide
theorem hpExp504943 : ¬ 504943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504947 : Nat.Prime 504947 := by norm_num
theorem hc1504947 : (K28Cubic.c1 : ZMod 504947) ≠ 0 := by decide
theorem hpExp504947 : ¬ 504947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504953 : Nat.Prime 504953 := by norm_num
theorem hc1504953 : (K28Cubic.c1 : ZMod 504953) ≠ 0 := by decide
theorem hpExp504953 : ¬ 504953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504983 : Nat.Prime 504983 := by norm_num
theorem hc1504983 : (K28Cubic.c1 : ZMod 504983) ≠ 0 := by decide
theorem hpExp504983 : ¬ 504983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504989 : Nat.Prime 504989 := by norm_num
theorem hc1504989 : (K28Cubic.c1 : ZMod 504989) ≠ 0 := by decide
theorem hpExp504989 : ¬ 504989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp504991 : Nat.Prime 504991 := by norm_num
theorem hc1504991 : (K28Cubic.c1 : ZMod 504991) ≠ 0 := by decide
theorem hpExp504991 : ¬ 504991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 504991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505027 : Nat.Prime 505027 := by norm_num
theorem hc1505027 : (K28Cubic.c1 : ZMod 505027) ≠ 0 := by decide
theorem hpExp505027 : ¬ 505027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505033 : Nat.Prime 505033 := by norm_num
theorem hc1505033 : (K28Cubic.c1 : ZMod 505033) ≠ 0 := by decide
theorem hpExp505033 : ¬ 505033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505051 : Nat.Prime 505051 := by norm_num
theorem hc1505051 : (K28Cubic.c1 : ZMod 505051) ≠ 0 := by decide
theorem hpExp505051 : ¬ 505051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505061 : Nat.Prime 505061 := by norm_num
theorem hc1505061 : (K28Cubic.c1 : ZMod 505061) ≠ 0 := by decide
theorem hpExp505061 : ¬ 505061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505073 : Nat.Prime 505073 := by norm_num
theorem hc1505073 : (K28Cubic.c1 : ZMod 505073) ≠ 0 := by decide
theorem hpExp505073 : ¬ 505073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505097 : Nat.Prime 505097 := by norm_num
theorem hc1505097 : (K28Cubic.c1 : ZMod 505097) ≠ 0 := by decide
theorem hpExp505097 : ¬ 505097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505111 : Nat.Prime 505111 := by norm_num
theorem hc1505111 : (K28Cubic.c1 : ZMod 505111) ≠ 0 := by decide
theorem hpExp505111 : ¬ 505111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505117 : Nat.Prime 505117 := by norm_num
theorem hc1505117 : (K28Cubic.c1 : ZMod 505117) ≠ 0 := by decide
theorem hpExp505117 : ¬ 505117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505123 : Nat.Prime 505123 := by norm_num
theorem hc1505123 : (K28Cubic.c1 : ZMod 505123) ≠ 0 := by decide
theorem hpExp505123 : ¬ 505123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505139 : Nat.Prime 505139 := by norm_num
theorem hc1505139 : (K28Cubic.c1 : ZMod 505139) ≠ 0 := by decide
theorem hpExp505139 : ¬ 505139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505159 : Nat.Prime 505159 := by norm_num
theorem hc1505159 : (K28Cubic.c1 : ZMod 505159) ≠ 0 := by decide
theorem hpExp505159 : ¬ 505159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505201 : Nat.Prime 505201 := by norm_num
theorem hc1505201 : (K28Cubic.c1 : ZMod 505201) ≠ 0 := by decide
theorem hpExp505201 : ¬ 505201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505213 : Nat.Prime 505213 := by norm_num
theorem hc1505213 : (K28Cubic.c1 : ZMod 505213) ≠ 0 := by decide
theorem hpExp505213 : ¬ 505213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505237 : Nat.Prime 505237 := by norm_num
theorem hc1505237 : (K28Cubic.c1 : ZMod 505237) ≠ 0 := by decide
theorem hpExp505237 : ¬ 505237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505277 : Nat.Prime 505277 := by norm_num
theorem hc1505277 : (K28Cubic.c1 : ZMod 505277) ≠ 0 := by decide
theorem hpExp505277 : ¬ 505277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505279 : Nat.Prime 505279 := by norm_num
theorem hc1505279 : (K28Cubic.c1 : ZMod 505279) ≠ 0 := by decide
theorem hpExp505279 : ¬ 505279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505313 : Nat.Prime 505313 := by norm_num
theorem hc1505313 : (K28Cubic.c1 : ZMod 505313) ≠ 0 := by decide
theorem hpExp505313 : ¬ 505313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505319 : Nat.Prime 505319 := by norm_num
theorem hc1505319 : (K28Cubic.c1 : ZMod 505319) ≠ 0 := by decide
theorem hpExp505319 : ¬ 505319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505321 : Nat.Prime 505321 := by norm_num
theorem hc1505321 : (K28Cubic.c1 : ZMod 505321) ≠ 0 := by decide
theorem hpExp505321 : ¬ 505321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505339 : Nat.Prime 505339 := by norm_num
theorem hc1505339 : (K28Cubic.c1 : ZMod 505339) ≠ 0 := by decide
theorem hpExp505339 : ¬ 505339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505357 : Nat.Prime 505357 := by norm_num
theorem hc1505357 : (K28Cubic.c1 : ZMod 505357) ≠ 0 := by decide
theorem hpExp505357 : ¬ 505357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505367 : Nat.Prime 505367 := by norm_num
theorem hc1505367 : (K28Cubic.c1 : ZMod 505367) ≠ 0 := by decide
theorem hpExp505367 : ¬ 505367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505399 : Nat.Prime 505399 := by norm_num
theorem hc1505399 : (K28Cubic.c1 : ZMod 505399) ≠ 0 := by decide
theorem hpExp505399 : ¬ 505399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505429 : Nat.Prime 505429 := by norm_num
theorem hc1505429 : (K28Cubic.c1 : ZMod 505429) ≠ 0 := by decide
theorem hpExp505429 : ¬ 505429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505447 : Nat.Prime 505447 := by norm_num
theorem hc1505447 : (K28Cubic.c1 : ZMod 505447) ≠ 0 := by decide
theorem hpExp505447 : ¬ 505447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505469 : Nat.Prime 505469 := by norm_num
theorem hc1505469 : (K28Cubic.c1 : ZMod 505469) ≠ 0 := by decide
theorem hpExp505469 : ¬ 505469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505481 : Nat.Prime 505481 := by norm_num
theorem hc1505481 : (K28Cubic.c1 : ZMod 505481) ≠ 0 := by decide
theorem hpExp505481 : ¬ 505481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505511 : Nat.Prime 505511 := by norm_num
theorem hc1505511 : (K28Cubic.c1 : ZMod 505511) ≠ 0 := by decide
theorem hpExp505511 : ¬ 505511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505513 : Nat.Prime 505513 := by norm_num
theorem hc1505513 : (K28Cubic.c1 : ZMod 505513) ≠ 0 := by decide
theorem hpExp505513 : ¬ 505513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505523 : Nat.Prime 505523 := by norm_num
theorem hc1505523 : (K28Cubic.c1 : ZMod 505523) ≠ 0 := by decide
theorem hpExp505523 : ¬ 505523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505537 : Nat.Prime 505537 := by norm_num
theorem hc1505537 : (K28Cubic.c1 : ZMod 505537) ≠ 0 := by decide
theorem hpExp505537 : ¬ 505537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505559 : Nat.Prime 505559 := by norm_num
theorem hc1505559 : (K28Cubic.c1 : ZMod 505559) ≠ 0 := by decide
theorem hpExp505559 : ¬ 505559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505573 : Nat.Prime 505573 := by norm_num
theorem hc1505573 : (K28Cubic.c1 : ZMod 505573) ≠ 0 := by decide
theorem hpExp505573 : ¬ 505573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505607 : Nat.Prime 505607 := by norm_num
theorem hc1505607 : (K28Cubic.c1 : ZMod 505607) ≠ 0 := by decide
theorem hpExp505607 : ¬ 505607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505619 : Nat.Prime 505619 := by norm_num
theorem hc1505619 : (K28Cubic.c1 : ZMod 505619) ≠ 0 := by decide
theorem hpExp505619 : ¬ 505619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505633 : Nat.Prime 505633 := by norm_num
theorem hc1505633 : (K28Cubic.c1 : ZMod 505633) ≠ 0 := by decide
theorem hpExp505633 : ¬ 505633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505657 : Nat.Prime 505657 := by norm_num
theorem hc1505657 : (K28Cubic.c1 : ZMod 505657) ≠ 0 := by decide
theorem hpExp505657 : ¬ 505657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505663 : Nat.Prime 505663 := by norm_num
theorem hc1505663 : (K28Cubic.c1 : ZMod 505663) ≠ 0 := by decide
theorem hpExp505663 : ¬ 505663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505693 : Nat.Prime 505693 := by norm_num
theorem hc1505693 : (K28Cubic.c1 : ZMod 505693) ≠ 0 := by decide
theorem hpExp505693 : ¬ 505693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505709 : Nat.Prime 505709 := by norm_num
theorem hc1505709 : (K28Cubic.c1 : ZMod 505709) ≠ 0 := by decide
theorem hpExp505709 : ¬ 505709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505711 : Nat.Prime 505711 := by norm_num
theorem hc1505711 : (K28Cubic.c1 : ZMod 505711) ≠ 0 := by decide
theorem hpExp505711 : ¬ 505711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505727 : Nat.Prime 505727 := by norm_num
theorem hc1505727 : (K28Cubic.c1 : ZMod 505727) ≠ 0 := by decide
theorem hpExp505727 : ¬ 505727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505759 : Nat.Prime 505759 := by norm_num
theorem hc1505759 : (K28Cubic.c1 : ZMod 505759) ≠ 0 := by decide
theorem hpExp505759 : ¬ 505759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505777 : Nat.Prime 505777 := by norm_num
theorem hc1505777 : (K28Cubic.c1 : ZMod 505777) ≠ 0 := by decide
theorem hpExp505777 : ¬ 505777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505811 : Nat.Prime 505811 := by norm_num
theorem hc1505811 : (K28Cubic.c1 : ZMod 505811) ≠ 0 := by decide
theorem hpExp505811 : ¬ 505811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505819 : Nat.Prime 505819 := by norm_num
theorem hc1505819 : (K28Cubic.c1 : ZMod 505819) ≠ 0 := by decide
theorem hpExp505819 : ¬ 505819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505867 : Nat.Prime 505867 := by norm_num
theorem hc1505867 : (K28Cubic.c1 : ZMod 505867) ≠ 0 := by decide
theorem hpExp505867 : ¬ 505867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505877 : Nat.Prime 505877 := by norm_num
theorem hc1505877 : (K28Cubic.c1 : ZMod 505877) ≠ 0 := by decide
theorem hpExp505877 : ¬ 505877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505919 : Nat.Prime 505919 := by norm_num
theorem hc1505919 : (K28Cubic.c1 : ZMod 505919) ≠ 0 := by decide
theorem hpExp505919 : ¬ 505919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505961 : Nat.Prime 505961 := by norm_num
theorem hc1505961 : (K28Cubic.c1 : ZMod 505961) ≠ 0 := by decide
theorem hpExp505961 : ¬ 505961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp505969 : Nat.Prime 505969 := by norm_num
theorem hc1505969 : (K28Cubic.c1 : ZMod 505969) ≠ 0 := by decide
theorem hpExp505969 : ¬ 505969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 505969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506047 : Nat.Prime 506047 := by norm_num
theorem hc1506047 : (K28Cubic.c1 : ZMod 506047) ≠ 0 := by decide
theorem hpExp506047 : ¬ 506047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506083 : Nat.Prime 506083 := by norm_num
theorem hc1506083 : (K28Cubic.c1 : ZMod 506083) ≠ 0 := by decide
theorem hpExp506083 : ¬ 506083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506101 : Nat.Prime 506101 := by norm_num
theorem hc1506101 : (K28Cubic.c1 : ZMod 506101) ≠ 0 := by decide
theorem hpExp506101 : ¬ 506101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506119 : Nat.Prime 506119 := by norm_num
theorem hc1506119 : (K28Cubic.c1 : ZMod 506119) ≠ 0 := by decide
theorem hpExp506119 : ¬ 506119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506173 : Nat.Prime 506173 := by norm_num
theorem hc1506173 : (K28Cubic.c1 : ZMod 506173) ≠ 0 := by decide
theorem hpExp506173 : ¬ 506173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506201 : Nat.Prime 506201 := by norm_num
theorem hc1506201 : (K28Cubic.c1 : ZMod 506201) ≠ 0 := by decide
theorem hpExp506201 : ¬ 506201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506251 : Nat.Prime 506251 := by norm_num
theorem hc1506251 : (K28Cubic.c1 : ZMod 506251) ≠ 0 := by decide
theorem hpExp506251 : ¬ 506251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506263 : Nat.Prime 506263 := by norm_num
theorem hc1506263 : (K28Cubic.c1 : ZMod 506263) ≠ 0 := by decide
theorem hpExp506263 : ¬ 506263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506269 : Nat.Prime 506269 := by norm_num
theorem hc1506269 : (K28Cubic.c1 : ZMod 506269) ≠ 0 := by decide
theorem hpExp506269 : ¬ 506269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506327 : Nat.Prime 506327 := by norm_num
theorem hc1506327 : (K28Cubic.c1 : ZMod 506327) ≠ 0 := by decide
theorem hpExp506327 : ¬ 506327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506333 : Nat.Prime 506333 := by norm_num
theorem hc1506333 : (K28Cubic.c1 : ZMod 506333) ≠ 0 := by decide
theorem hpExp506333 : ¬ 506333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506339 : Nat.Prime 506339 := by norm_num
theorem hc1506339 : (K28Cubic.c1 : ZMod 506339) ≠ 0 := by decide
theorem hpExp506339 : ¬ 506339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506347 : Nat.Prime 506347 := by norm_num
theorem hc1506347 : (K28Cubic.c1 : ZMod 506347) ≠ 0 := by decide
theorem hpExp506347 : ¬ 506347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506351 : Nat.Prime 506351 := by norm_num
theorem hc1506351 : (K28Cubic.c1 : ZMod 506351) ≠ 0 := by decide
theorem hpExp506351 : ¬ 506351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506381 : Nat.Prime 506381 := by norm_num
theorem hc1506381 : (K28Cubic.c1 : ZMod 506381) ≠ 0 := by decide
theorem hpExp506381 : ¬ 506381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506393 : Nat.Prime 506393 := by norm_num
theorem hc1506393 : (K28Cubic.c1 : ZMod 506393) ≠ 0 := by decide
theorem hpExp506393 : ¬ 506393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506417 : Nat.Prime 506417 := by norm_num
theorem hc1506417 : (K28Cubic.c1 : ZMod 506417) ≠ 0 := by decide
theorem hpExp506417 : ¬ 506417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506423 : Nat.Prime 506423 := by norm_num
theorem hc1506423 : (K28Cubic.c1 : ZMod 506423) ≠ 0 := by decide
theorem hpExp506423 : ¬ 506423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506449 : Nat.Prime 506449 := by norm_num
theorem hc1506449 : (K28Cubic.c1 : ZMod 506449) ≠ 0 := by decide
theorem hpExp506449 : ¬ 506449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506461 : Nat.Prime 506461 := by norm_num
theorem hc1506461 : (K28Cubic.c1 : ZMod 506461) ≠ 0 := by decide
theorem hpExp506461 : ¬ 506461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506531 : Nat.Prime 506531 := by norm_num
theorem hc1506531 : (K28Cubic.c1 : ZMod 506531) ≠ 0 := by decide
theorem hpExp506531 : ¬ 506531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506537 : Nat.Prime 506537 := by norm_num
theorem hc1506537 : (K28Cubic.c1 : ZMod 506537) ≠ 0 := by decide
theorem hpExp506537 : ¬ 506537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506563 : Nat.Prime 506563 := by norm_num
theorem hc1506563 : (K28Cubic.c1 : ZMod 506563) ≠ 0 := by decide
theorem hpExp506563 : ¬ 506563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506591 : Nat.Prime 506591 := by norm_num
theorem hc1506591 : (K28Cubic.c1 : ZMod 506591) ≠ 0 := by decide
theorem hpExp506591 : ¬ 506591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506593 : Nat.Prime 506593 := by norm_num
theorem hc1506593 : (K28Cubic.c1 : ZMod 506593) ≠ 0 := by decide
theorem hpExp506593 : ¬ 506593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506609 : Nat.Prime 506609 := by norm_num
theorem hc1506609 : (K28Cubic.c1 : ZMod 506609) ≠ 0 := by decide
theorem hpExp506609 : ¬ 506609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506629 : Nat.Prime 506629 := by norm_num
theorem hc1506629 : (K28Cubic.c1 : ZMod 506629) ≠ 0 := by decide
theorem hpExp506629 : ¬ 506629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506647 : Nat.Prime 506647 := by norm_num
theorem hc1506647 : (K28Cubic.c1 : ZMod 506647) ≠ 0 := by decide
theorem hpExp506647 : ¬ 506647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506663 : Nat.Prime 506663 := by norm_num
theorem hc1506663 : (K28Cubic.c1 : ZMod 506663) ≠ 0 := by decide
theorem hpExp506663 : ¬ 506663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506683 : Nat.Prime 506683 := by norm_num
theorem hc1506683 : (K28Cubic.c1 : ZMod 506683) ≠ 0 := by decide
theorem hpExp506683 : ¬ 506683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506687 : Nat.Prime 506687 := by norm_num
theorem hc1506687 : (K28Cubic.c1 : ZMod 506687) ≠ 0 := by decide
theorem hpExp506687 : ¬ 506687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506689 : Nat.Prime 506689 := by norm_num
theorem hc1506689 : (K28Cubic.c1 : ZMod 506689) ≠ 0 := by decide
theorem hpExp506689 : ¬ 506689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506699 : Nat.Prime 506699 := by norm_num
theorem hc1506699 : (K28Cubic.c1 : ZMod 506699) ≠ 0 := by decide
theorem hpExp506699 : ¬ 506699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506731 : Nat.Prime 506731 := by norm_num
theorem hc1506731 : (K28Cubic.c1 : ZMod 506731) ≠ 0 := by decide
theorem hpExp506731 : ¬ 506731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506743 : Nat.Prime 506743 := by norm_num
theorem hc1506743 : (K28Cubic.c1 : ZMod 506743) ≠ 0 := by decide
theorem hpExp506743 : ¬ 506743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506791 : Nat.Prime 506791 := by norm_num
theorem hc1506791 : (K28Cubic.c1 : ZMod 506791) ≠ 0 := by decide
theorem hpExp506791 : ¬ 506791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506843 : Nat.Prime 506843 := by norm_num
theorem hc1506843 : (K28Cubic.c1 : ZMod 506843) ≠ 0 := by decide
theorem hpExp506843 : ¬ 506843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506861 : Nat.Prime 506861 := by norm_num
theorem hc1506861 : (K28Cubic.c1 : ZMod 506861) ≠ 0 := by decide
theorem hpExp506861 : ¬ 506861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506887 : Nat.Prime 506887 := by norm_num
theorem hc1506887 : (K28Cubic.c1 : ZMod 506887) ≠ 0 := by decide
theorem hpExp506887 : ¬ 506887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506893 : Nat.Prime 506893 := by norm_num
theorem hc1506893 : (K28Cubic.c1 : ZMod 506893) ≠ 0 := by decide
theorem hpExp506893 : ¬ 506893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506899 : Nat.Prime 506899 := by norm_num
theorem hc1506899 : (K28Cubic.c1 : ZMod 506899) ≠ 0 := by decide
theorem hpExp506899 : ¬ 506899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506911 : Nat.Prime 506911 := by norm_num
theorem hc1506911 : (K28Cubic.c1 : ZMod 506911) ≠ 0 := by decide
theorem hpExp506911 : ¬ 506911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506929 : Nat.Prime 506929 := by norm_num
theorem hc1506929 : (K28Cubic.c1 : ZMod 506929) ≠ 0 := by decide
theorem hpExp506929 : ¬ 506929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506963 : Nat.Prime 506963 := by norm_num
theorem hc1506963 : (K28Cubic.c1 : ZMod 506963) ≠ 0 := by decide
theorem hpExp506963 : ¬ 506963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506983 : Nat.Prime 506983 := by norm_num
theorem hc1506983 : (K28Cubic.c1 : ZMod 506983) ≠ 0 := by decide
theorem hpExp506983 : ¬ 506983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506993 : Nat.Prime 506993 := by norm_num
theorem hc1506993 : (K28Cubic.c1 : ZMod 506993) ≠ 0 := by decide
theorem hpExp506993 : ¬ 506993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp506999 : Nat.Prime 506999 := by norm_num
theorem hc1506999 : (K28Cubic.c1 : ZMod 506999) ≠ 0 := by decide
theorem hpExp506999 : ¬ 506999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 506999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507029 : Nat.Prime 507029 := by norm_num
theorem hc1507029 : (K28Cubic.c1 : ZMod 507029) ≠ 0 := by decide
theorem hpExp507029 : ¬ 507029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507071 : Nat.Prime 507071 := by norm_num
theorem hc1507071 : (K28Cubic.c1 : ZMod 507071) ≠ 0 := by decide
theorem hpExp507071 : ¬ 507071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507077 : Nat.Prime 507077 := by norm_num
theorem hc1507077 : (K28Cubic.c1 : ZMod 507077) ≠ 0 := by decide
theorem hpExp507077 : ¬ 507077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507109 : Nat.Prime 507109 := by norm_num
theorem hc1507109 : (K28Cubic.c1 : ZMod 507109) ≠ 0 := by decide
theorem hpExp507109 : ¬ 507109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507113 : Nat.Prime 507113 := by norm_num
theorem hc1507113 : (K28Cubic.c1 : ZMod 507113) ≠ 0 := by decide
theorem hpExp507113 : ¬ 507113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507119 : Nat.Prime 507119 := by norm_num
theorem hc1507119 : (K28Cubic.c1 : ZMod 507119) ≠ 0 := by decide
theorem hpExp507119 : ¬ 507119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507137 : Nat.Prime 507137 := by norm_num
theorem hc1507137 : (K28Cubic.c1 : ZMod 507137) ≠ 0 := by decide
theorem hpExp507137 : ¬ 507137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507139 : Nat.Prime 507139 := by norm_num
theorem hc1507139 : (K28Cubic.c1 : ZMod 507139) ≠ 0 := by decide
theorem hpExp507139 : ¬ 507139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507149 : Nat.Prime 507149 := by norm_num
theorem hc1507149 : (K28Cubic.c1 : ZMod 507149) ≠ 0 := by decide
theorem hpExp507149 : ¬ 507149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507151 : Nat.Prime 507151 := by norm_num
theorem hc1507151 : (K28Cubic.c1 : ZMod 507151) ≠ 0 := by decide
theorem hpExp507151 : ¬ 507151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507193 : Nat.Prime 507193 := by norm_num
theorem hc1507193 : (K28Cubic.c1 : ZMod 507193) ≠ 0 := by decide
theorem hpExp507193 : ¬ 507193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507289 : Nat.Prime 507289 := by norm_num
theorem hc1507289 : (K28Cubic.c1 : ZMod 507289) ≠ 0 := by decide
theorem hpExp507289 : ¬ 507289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507301 : Nat.Prime 507301 := by norm_num
theorem hc1507301 : (K28Cubic.c1 : ZMod 507301) ≠ 0 := by decide
theorem hpExp507301 : ¬ 507301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507313 : Nat.Prime 507313 := by norm_num
theorem hc1507313 : (K28Cubic.c1 : ZMod 507313) ≠ 0 := by decide
theorem hpExp507313 : ¬ 507313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507347 : Nat.Prime 507347 := by norm_num
theorem hc1507347 : (K28Cubic.c1 : ZMod 507347) ≠ 0 := by decide
theorem hpExp507347 : ¬ 507347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507359 : Nat.Prime 507359 := by norm_num
theorem hc1507359 : (K28Cubic.c1 : ZMod 507359) ≠ 0 := by decide
theorem hpExp507359 : ¬ 507359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507383 : Nat.Prime 507383 := by norm_num
theorem hc1507383 : (K28Cubic.c1 : ZMod 507383) ≠ 0 := by decide
theorem hpExp507383 : ¬ 507383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507401 : Nat.Prime 507401 := by norm_num
theorem hc1507401 : (K28Cubic.c1 : ZMod 507401) ≠ 0 := by decide
theorem hpExp507401 : ¬ 507401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507421 : Nat.Prime 507421 := by norm_num
theorem hc1507421 : (K28Cubic.c1 : ZMod 507421) ≠ 0 := by decide
theorem hpExp507421 : ¬ 507421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507497 : Nat.Prime 507497 := by norm_num
theorem hc1507497 : (K28Cubic.c1 : ZMod 507497) ≠ 0 := by decide
theorem hpExp507497 : ¬ 507497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507503 : Nat.Prime 507503 := by norm_num
theorem hc1507503 : (K28Cubic.c1 : ZMod 507503) ≠ 0 := by decide
theorem hpExp507503 : ¬ 507503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507523 : Nat.Prime 507523 := by norm_num
theorem hc1507523 : (K28Cubic.c1 : ZMod 507523) ≠ 0 := by decide
theorem hpExp507523 : ¬ 507523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507557 : Nat.Prime 507557 := by norm_num
theorem hc1507557 : (K28Cubic.c1 : ZMod 507557) ≠ 0 := by decide
theorem hpExp507557 : ¬ 507557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507571 : Nat.Prime 507571 := by norm_num
theorem hc1507571 : (K28Cubic.c1 : ZMod 507571) ≠ 0 := by decide
theorem hpExp507571 : ¬ 507571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507589 : Nat.Prime 507589 := by norm_num
theorem hc1507589 : (K28Cubic.c1 : ZMod 507589) ≠ 0 := by decide
theorem hpExp507589 : ¬ 507589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507593 : Nat.Prime 507593 := by norm_num
theorem hc1507593 : (K28Cubic.c1 : ZMod 507593) ≠ 0 := by decide
theorem hpExp507593 : ¬ 507593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507599 : Nat.Prime 507599 := by norm_num
theorem hc1507599 : (K28Cubic.c1 : ZMod 507599) ≠ 0 := by decide
theorem hpExp507599 : ¬ 507599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507631 : Nat.Prime 507631 := by norm_num
theorem hc1507631 : (K28Cubic.c1 : ZMod 507631) ≠ 0 := by decide
theorem hpExp507631 : ¬ 507631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507641 : Nat.Prime 507641 := by norm_num
theorem hc1507641 : (K28Cubic.c1 : ZMod 507641) ≠ 0 := by decide
theorem hpExp507641 : ¬ 507641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507667 : Nat.Prime 507667 := by norm_num
theorem hc1507667 : (K28Cubic.c1 : ZMod 507667) ≠ 0 := by decide
theorem hpExp507667 : ¬ 507667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507673 : Nat.Prime 507673 := by norm_num
theorem hc1507673 : (K28Cubic.c1 : ZMod 507673) ≠ 0 := by decide
theorem hpExp507673 : ¬ 507673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507691 : Nat.Prime 507691 := by norm_num
theorem hc1507691 : (K28Cubic.c1 : ZMod 507691) ≠ 0 := by decide
theorem hpExp507691 : ¬ 507691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507697 : Nat.Prime 507697 := by norm_num
theorem hc1507697 : (K28Cubic.c1 : ZMod 507697) ≠ 0 := by decide
theorem hpExp507697 : ¬ 507697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507713 : Nat.Prime 507713 := by norm_num
theorem hc1507713 : (K28Cubic.c1 : ZMod 507713) ≠ 0 := by decide
theorem hpExp507713 : ¬ 507713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507719 : Nat.Prime 507719 := by norm_num
theorem hc1507719 : (K28Cubic.c1 : ZMod 507719) ≠ 0 := by decide
theorem hpExp507719 : ¬ 507719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507743 : Nat.Prime 507743 := by norm_num
theorem hc1507743 : (K28Cubic.c1 : ZMod 507743) ≠ 0 := by decide
theorem hpExp507743 : ¬ 507743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507757 : Nat.Prime 507757 := by norm_num
theorem hc1507757 : (K28Cubic.c1 : ZMod 507757) ≠ 0 := by decide
theorem hpExp507757 : ¬ 507757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507803 : Nat.Prime 507803 := by norm_num
theorem hc1507803 : (K28Cubic.c1 : ZMod 507803) ≠ 0 := by decide
theorem hpExp507803 : ¬ 507803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507809 : Nat.Prime 507809 := by norm_num
theorem hc1507809 : (K28Cubic.c1 : ZMod 507809) ≠ 0 := by decide
theorem hpExp507809 : ¬ 507809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp507821 : Nat.Prime 507821 := by norm_num
theorem hc1507821 : (K28Cubic.c1 : ZMod 507821) ≠ 0 := by decide
theorem hpExp507821 : ¬ 507821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 507821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block41728

/-- Raw-root certificates 41728 through 41983; original columns are stored explicitly. -/
def cert41728 : Fin 256 → RootCert := ![
  { original := ⟨41745, by norm_num⟩, p := 504311, hp := Block41728.hp504311, r := 174739, t := 208436, hrt := by decide, hc1 := Block41728.hc1504311, hpExp := Block41728.hpExp504311, ht := by decide },
  { original := ⟨41746, by norm_num⟩, p := 504337, hp := Block41728.hp504337, r := 258419, t := 166598, hrt := by decide, hc1 := Block41728.hc1504337, hpExp := Block41728.hpExp504337, ht := by decide },
  { original := ⟨41747, by norm_num⟩, p := 504359, hp := Block41728.hp504359, r := 364828, t := 66926, hrt := by decide, hc1 := Block41728.hc1504359, hpExp := Block41728.hpExp504359, ht := by decide },
  { original := ⟨41748, by norm_num⟩, p := 504359, hp := Block41728.hp504359, r := 366453, t := 429536, hrt := by decide, hc1 := Block41728.hc1504359, hpExp := Block41728.hpExp504359, ht := by decide },
  { original := ⟨41749, by norm_num⟩, p := 504359, hp := Block41728.hp504359, r := 438873, t := 7897, hrt := by decide, hc1 := Block41728.hc1504359, hpExp := Block41728.hpExp504359, ht := by decide },
  { original := ⟨41750, by norm_num⟩, p := 504377, hp := Block41728.hp504377, r := 52181, t := 74715, hrt := by decide, hc1 := Block41728.hc1504377, hpExp := Block41728.hpExp504377, ht := by decide },
  { original := ⟨41751, by norm_num⟩, p := 504389, hp := Block41728.hp504389, r := 383734, t := 5697, hrt := by decide, hc1 := Block41728.hc1504389, hpExp := Block41728.hpExp504389, ht := by decide },
  { original := ⟨41752, by norm_num⟩, p := 504457, hp := Block41728.hp504457, r := 385345, t := 461939, hrt := by decide, hc1 := Block41728.hc1504457, hpExp := Block41728.hpExp504457, ht := by decide },
  { original := ⟨41753, by norm_num⟩, p := 504461, hp := Block41728.hp504461, r := 480989, t := 16608, hrt := by decide, hc1 := Block41728.hc1504461, hpExp := Block41728.hpExp504461, ht := by decide },
  { original := ⟨41754, by norm_num⟩, p := 504473, hp := Block41728.hp504473, r := 70621, t := 455689, hrt := by decide, hc1 := Block41728.hc1504473, hpExp := Block41728.hpExp504473, ht := by decide },
  { original := ⟨41755, by norm_num⟩, p := 504479, hp := Block41728.hp504479, r := 116213, t := 494781, hrt := by decide, hc1 := Block41728.hc1504479, hpExp := Block41728.hpExp504479, ht := by decide },
  { original := ⟨41756, by norm_num⟩, p := 504479, hp := Block41728.hp504479, r := 342505, t := 179422, hrt := by decide, hc1 := Block41728.hc1504479, hpExp := Block41728.hpExp504479, ht := by decide },
  { original := ⟨41757, by norm_num⟩, p := 504479, hp := Block41728.hp504479, r := 487919, t := 334755, hrt := by decide, hc1 := Block41728.hc1504479, hpExp := Block41728.hpExp504479, ht := by decide },
  { original := ⟨41758, by norm_num⟩, p := 504521, hp := Block41728.hp504521, r := 435085, t := 276341, hrt := by decide, hc1 := Block41728.hc1504521, hpExp := Block41728.hpExp504521, ht := by decide },
  { original := ⟨41759, by norm_num⟩, p := 504521, hp := Block41728.hp504521, r := 472620, t := 124187, hrt := by decide, hc1 := Block41728.hc1504521, hpExp := Block41728.hpExp504521, ht := by decide },
  { original := ⟨41760, by norm_num⟩, p := 504521, hp := Block41728.hp504521, r := 478046, t := 103993, hrt := by decide, hc1 := Block41728.hc1504521, hpExp := Block41728.hpExp504521, ht := by decide },
  { original := ⟨41761, by norm_num⟩, p := 504523, hp := Block41728.hp504523, r := 257693, t := 228220, hrt := by decide, hc1 := Block41728.hc1504523, hpExp := Block41728.hpExp504523, ht := by decide },
  { original := ⟨41762, by norm_num⟩, p := 504547, hp := Block41728.hp504547, r := 497276, t := 82976, hrt := by decide, hc1 := Block41728.hc1504547, hpExp := Block41728.hpExp504547, ht := by decide },
  { original := ⟨41763, by norm_num⟩, p := 504563, hp := Block41728.hp504563, r := 226867, t := 36620, hrt := by decide, hc1 := Block41728.hc1504563, hpExp := Block41728.hpExp504563, ht := by decide },
  { original := ⟨41764, by norm_num⟩, p := 504593, hp := Block41728.hp504593, r := 338288, t := 477274, hrt := by decide, hc1 := Block41728.hc1504593, hpExp := Block41728.hpExp504593, ht := by decide },
  { original := ⟨41765, by norm_num⟩, p := 504617, hp := Block41728.hp504617, r := 214739, t := 283934, hrt := by decide, hc1 := Block41728.hc1504617, hpExp := Block41728.hpExp504617, ht := by decide },
  { original := ⟨41766, by norm_num⟩, p := 504619, hp := Block41728.hp504619, r := 190685, t := 170875, hrt := by decide, hc1 := Block41728.hc1504619, hpExp := Block41728.hpExp504619, ht := by decide },
  { original := ⟨41767, by norm_num⟩, p := 504619, hp := Block41728.hp504619, r := 280291, t := 380035, hrt := by decide, hc1 := Block41728.hc1504619, hpExp := Block41728.hpExp504619, ht := by decide },
  { original := ⟨41768, by norm_num⟩, p := 504619, hp := Block41728.hp504619, r := 360825, t := 458328, hrt := by decide, hc1 := Block41728.hc1504619, hpExp := Block41728.hpExp504619, ht := by decide },
  { original := ⟨41769, by norm_num⟩, p := 504631, hp := Block41728.hp504631, r := 486256, t := 10290, hrt := by decide, hc1 := Block41728.hc1504631, hpExp := Block41728.hpExp504631, ht := by decide },
  { original := ⟨41770, by norm_num⟩, p := 504661, hp := Block41728.hp504661, r := 22660, t := 503674, hrt := by decide, hc1 := Block41728.hc1504661, hpExp := Block41728.hpExp504661, ht := by decide },
  { original := ⟨41771, by norm_num⟩, p := 504667, hp := Block41728.hp504667, r := 124232, t := 255772, hrt := by decide, hc1 := Block41728.hc1504667, hpExp := Block41728.hpExp504667, ht := by decide },
  { original := ⟨41772, by norm_num⟩, p := 504667, hp := Block41728.hp504667, r := 138324, t := 192180, hrt := by decide, hc1 := Block41728.hc1504667, hpExp := Block41728.hpExp504667, ht := by decide },
  { original := ⟨41773, by norm_num⟩, p := 504667, hp := Block41728.hp504667, r := 146027, t := 56715, hrt := by decide, hc1 := Block41728.hc1504667, hpExp := Block41728.hpExp504667, ht := by decide },
  { original := ⟨41774, by norm_num⟩, p := 504677, hp := Block41728.hp504677, r := 2020, t := 392779, hrt := by decide, hc1 := Block41728.hc1504677, hpExp := Block41728.hpExp504677, ht := by decide },
  { original := ⟨41775, by norm_num⟩, p := 504683, hp := Block41728.hp504683, r := 305884, t := 296896, hrt := by decide, hc1 := Block41728.hc1504683, hpExp := Block41728.hpExp504683, ht := by decide },
  { original := ⟨41776, by norm_num⟩, p := 504727, hp := Block41728.hp504727, r := 483099, t := 279185, hrt := by decide, hc1 := Block41728.hc1504727, hpExp := Block41728.hpExp504727, ht := by decide },
  { original := ⟨41777, by norm_num⟩, p := 504767, hp := Block41728.hp504767, r := 124386, t := 416101, hrt := by decide, hc1 := Block41728.hc1504767, hpExp := Block41728.hpExp504767, ht := by decide },
  { original := ⟨41778, by norm_num⟩, p := 504787, hp := Block41728.hp504787, r := 141383, t := 159768, hrt := by decide, hc1 := Block41728.hc1504787, hpExp := Block41728.hpExp504787, ht := by decide },
  { original := ⟨41779, by norm_num⟩, p := 504787, hp := Block41728.hp504787, r := 417417, t := 418407, hrt := by decide, hc1 := Block41728.hc1504787, hpExp := Block41728.hpExp504787, ht := by decide },
  { original := ⟨41780, by norm_num⟩, p := 504787, hp := Block41728.hp504787, r := 421050, t := 431399, hrt := by decide, hc1 := Block41728.hc1504787, hpExp := Block41728.hpExp504787, ht := by decide },
  { original := ⟨41781, by norm_num⟩, p := 504799, hp := Block41728.hp504799, r := 85210, t := 419768, hrt := by decide, hc1 := Block41728.hc1504799, hpExp := Block41728.hpExp504799, ht := by decide },
  { original := ⟨41782, by norm_num⟩, p := 504817, hp := Block41728.hp504817, r := 244165, t := 473782, hrt := by decide, hc1 := Block41728.hc1504817, hpExp := Block41728.hpExp504817, ht := by decide },
  { original := ⟨41783, by norm_num⟩, p := 504821, hp := Block41728.hp504821, r := 267785, t := 254253, hrt := by decide, hc1 := Block41728.hc1504821, hpExp := Block41728.hpExp504821, ht := by decide },
  { original := ⟨41784, by norm_num⟩, p := 504851, hp := Block41728.hp504851, r := 46489, t := 47053, hrt := by decide, hc1 := Block41728.hc1504851, hpExp := Block41728.hpExp504851, ht := by decide },
  { original := ⟨41785, by norm_num⟩, p := 504851, hp := Block41728.hp504851, r := 216220, t := 166465, hrt := by decide, hc1 := Block41728.hc1504851, hpExp := Block41728.hpExp504851, ht := by decide },
  { original := ⟨41786, by norm_num⟩, p := 504851, hp := Block41728.hp504851, r := 351242, t := 291333, hrt := by decide, hc1 := Block41728.hc1504851, hpExp := Block41728.hpExp504851, ht := by decide },
  { original := ⟨41787, by norm_num⟩, p := 504857, hp := Block41728.hp504857, r := 208891, t := 153742, hrt := by decide, hc1 := Block41728.hc1504857, hpExp := Block41728.hpExp504857, ht := by decide },
  { original := ⟨41788, by norm_num⟩, p := 504871, hp := Block41728.hp504871, r := 17544, t := 195507, hrt := by decide, hc1 := Block41728.hc1504871, hpExp := Block41728.hpExp504871, ht := by decide },
  { original := ⟨41789, by norm_num⟩, p := 504871, hp := Block41728.hp504871, r := 368177, t := 148396, hrt := by decide, hc1 := Block41728.hc1504871, hpExp := Block41728.hpExp504871, ht := by decide },
  { original := ⟨41790, by norm_num⟩, p := 504871, hp := Block41728.hp504871, r := 404943, t := 160968, hrt := by decide, hc1 := Block41728.hc1504871, hpExp := Block41728.hpExp504871, ht := by decide },
  { original := ⟨41791, by norm_num⟩, p := 504901, hp := Block41728.hp504901, r := 232956, t := 1035, hrt := by decide, hc1 := Block41728.hc1504901, hpExp := Block41728.hpExp504901, ht := by decide },
  { original := ⟨41792, by norm_num⟩, p := 504929, hp := Block41728.hp504929, r := 86741, t := 16669, hrt := by decide, hc1 := Block41728.hc1504929, hpExp := Block41728.hpExp504929, ht := by decide },
  { original := ⟨41793, by norm_num⟩, p := 504943, hp := Block41728.hp504943, r := 255703, t := 237088, hrt := by decide, hc1 := Block41728.hc1504943, hpExp := Block41728.hpExp504943, ht := by decide },
  { original := ⟨41794, by norm_num⟩, p := 504947, hp := Block41728.hp504947, r := 442401, t := 288360, hrt := by decide, hc1 := Block41728.hc1504947, hpExp := Block41728.hpExp504947, ht := by decide },
  { original := ⟨41795, by norm_num⟩, p := 504953, hp := Block41728.hp504953, r := 128664, t := 356130, hrt := by decide, hc1 := Block41728.hc1504953, hpExp := Block41728.hpExp504953, ht := by decide },
  { original := ⟨41796, by norm_num⟩, p := 504983, hp := Block41728.hp504983, r := 125293, t := 324663, hrt := by decide, hc1 := Block41728.hc1504983, hpExp := Block41728.hpExp504983, ht := by decide },
  { original := ⟨41797, by norm_num⟩, p := 504983, hp := Block41728.hp504983, r := 352604, t := 117585, hrt := by decide, hc1 := Block41728.hc1504983, hpExp := Block41728.hpExp504983, ht := by decide },
  { original := ⟨41798, by norm_num⟩, p := 504983, hp := Block41728.hp504983, r := 390100, t := 62735, hrt := by decide, hc1 := Block41728.hc1504983, hpExp := Block41728.hpExp504983, ht := by decide },
  { original := ⟨41799, by norm_num⟩, p := 504989, hp := Block41728.hp504989, r := 241700, t := 365027, hrt := by decide, hc1 := Block41728.hc1504989, hpExp := Block41728.hpExp504989, ht := by decide },
  { original := ⟨41800, by norm_num⟩, p := 504991, hp := Block41728.hp504991, r := 143926, t := 62048, hrt := by decide, hc1 := Block41728.hc1504991, hpExp := Block41728.hpExp504991, ht := by decide },
  { original := ⟨41801, by norm_num⟩, p := 504991, hp := Block41728.hp504991, r := 145931, t := 175470, hrt := by decide, hc1 := Block41728.hc1504991, hpExp := Block41728.hpExp504991, ht := by decide },
  { original := ⟨41802, by norm_num⟩, p := 504991, hp := Block41728.hp504991, r := 376696, t := 267473, hrt := by decide, hc1 := Block41728.hc1504991, hpExp := Block41728.hpExp504991, ht := by decide },
  { original := ⟨41803, by norm_num⟩, p := 505027, hp := Block41728.hp505027, r := 490940, t := 62234, hrt := by decide, hc1 := Block41728.hc1505027, hpExp := Block41728.hpExp505027, ht := by decide },
  { original := ⟨41804, by norm_num⟩, p := 505033, hp := Block41728.hp505033, r := 218918, t := 92003, hrt := by decide, hc1 := Block41728.hc1505033, hpExp := Block41728.hpExp505033, ht := by decide },
  { original := ⟨41805, by norm_num⟩, p := 505051, hp := Block41728.hp505051, r := 302027, t := 398127, hrt := by decide, hc1 := Block41728.hc1505051, hpExp := Block41728.hpExp505051, ht := by decide },
  { original := ⟨41806, by norm_num⟩, p := 505061, hp := Block41728.hp505061, r := 57287, t := 358850, hrt := by decide, hc1 := Block41728.hc1505061, hpExp := Block41728.hpExp505061, ht := by decide },
  { original := ⟨41807, by norm_num⟩, p := 505061, hp := Block41728.hp505061, r := 87470, t := 135947, hrt := by decide, hc1 := Block41728.hc1505061, hpExp := Block41728.hpExp505061, ht := by decide },
  { original := ⟨41808, by norm_num⟩, p := 505061, hp := Block41728.hp505061, r := 115820, t := 10264, hrt := by decide, hc1 := Block41728.hc1505061, hpExp := Block41728.hpExp505061, ht := by decide },
  { original := ⟨41809, by norm_num⟩, p := 505073, hp := Block41728.hp505073, r := 44362, t := 57925, hrt := by decide, hc1 := Block41728.hc1505073, hpExp := Block41728.hpExp505073, ht := by decide },
  { original := ⟨41810, by norm_num⟩, p := 505097, hp := Block41728.hp505097, r := 46875, t := 181379, hrt := by decide, hc1 := Block41728.hc1505097, hpExp := Block41728.hpExp505097, ht := by decide },
  { original := ⟨41811, by norm_num⟩, p := 505111, hp := Block41728.hp505111, r := 174395, t := 167053, hrt := by decide, hc1 := Block41728.hc1505111, hpExp := Block41728.hpExp505111, ht := by decide },
  { original := ⟨41812, by norm_num⟩, p := 505111, hp := Block41728.hp505111, r := 192958, t := 374154, hrt := by decide, hc1 := Block41728.hc1505111, hpExp := Block41728.hpExp505111, ht := by decide },
  { original := ⟨41813, by norm_num⟩, p := 505111, hp := Block41728.hp505111, r := 320277, t := 469015, hrt := by decide, hc1 := Block41728.hc1505111, hpExp := Block41728.hpExp505111, ht := by decide },
  { original := ⟨41814, by norm_num⟩, p := 505117, hp := Block41728.hp505117, r := 1216, t := 292379, hrt := by decide, hc1 := Block41728.hc1505117, hpExp := Block41728.hpExp505117, ht := by decide },
  { original := ⟨41815, by norm_num⟩, p := 505117, hp := Block41728.hp505117, r := 301218, t := 293509, hrt := by decide, hc1 := Block41728.hc1505117, hpExp := Block41728.hpExp505117, ht := by decide },
  { original := ⟨41816, by norm_num⟩, p := 505117, hp := Block41728.hp505117, r := 451173, t := 424346, hrt := by decide, hc1 := Block41728.hc1505117, hpExp := Block41728.hpExp505117, ht := by decide },
  { original := ⟨41817, by norm_num⟩, p := 505123, hp := Block41728.hp505123, r := 113894, t := 157348, hrt := by decide, hc1 := Block41728.hc1505123, hpExp := Block41728.hpExp505123, ht := by decide },
  { original := ⟨41818, by norm_num⟩, p := 505139, hp := Block41728.hp505139, r := 40426, t := 176908, hrt := by decide, hc1 := Block41728.hc1505139, hpExp := Block41728.hpExp505139, ht := by decide },
  { original := ⟨41819, by norm_num⟩, p := 505159, hp := Block41728.hp505159, r := 360869, t := 1803, hrt := by decide, hc1 := Block41728.hc1505159, hpExp := Block41728.hpExp505159, ht := by decide },
  { original := ⟨41820, by norm_num⟩, p := 505159, hp := Block41728.hp505159, r := 398161, t := 432909, hrt := by decide, hc1 := Block41728.hc1505159, hpExp := Block41728.hpExp505159, ht := by decide },
  { original := ⟨41821, by norm_num⟩, p := 505159, hp := Block41728.hp505159, r := 401543, t := 70447, hrt := by decide, hc1 := Block41728.hc1505159, hpExp := Block41728.hpExp505159, ht := by decide },
  { original := ⟨41822, by norm_num⟩, p := 505201, hp := Block41728.hp505201, r := 400990, t := 110157, hrt := by decide, hc1 := Block41728.hc1505201, hpExp := Block41728.hpExp505201, ht := by decide },
  { original := ⟨41823, by norm_num⟩, p := 505213, hp := Block41728.hp505213, r := 57939, t := 419581, hrt := by decide, hc1 := Block41728.hc1505213, hpExp := Block41728.hpExp505213, ht := by decide },
  { original := ⟨41824, by norm_num⟩, p := 505237, hp := Block41728.hp505237, r := 26820, t := 132976, hrt := by decide, hc1 := Block41728.hc1505237, hpExp := Block41728.hpExp505237, ht := by decide },
  { original := ⟨41825, by norm_num⟩, p := 505277, hp := Block41728.hp505277, r := 149655, t := 308558, hrt := by decide, hc1 := Block41728.hc1505277, hpExp := Block41728.hpExp505277, ht := by decide },
  { original := ⟨41826, by norm_num⟩, p := 505279, hp := Block41728.hp505279, r := 107471, t := 253376, hrt := by decide, hc1 := Block41728.hc1505279, hpExp := Block41728.hpExp505279, ht := by decide },
  { original := ⟨41827, by norm_num⟩, p := 505313, hp := Block41728.hp505313, r := 23765, t := 436085, hrt := by decide, hc1 := Block41728.hc1505313, hpExp := Block41728.hpExp505313, ht := by decide },
  { original := ⟨41828, by norm_num⟩, p := 505319, hp := Block41728.hp505319, r := 365787, t := 260632, hrt := by decide, hc1 := Block41728.hc1505319, hpExp := Block41728.hpExp505319, ht := by decide },
  { original := ⟨41829, by norm_num⟩, p := 505321, hp := Block41728.hp505321, r := 175177, t := 385960, hrt := by decide, hc1 := Block41728.hc1505321, hpExp := Block41728.hpExp505321, ht := by decide },
  { original := ⟨41830, by norm_num⟩, p := 505321, hp := Block41728.hp505321, r := 287787, t := 90954, hrt := by decide, hc1 := Block41728.hc1505321, hpExp := Block41728.hpExp505321, ht := by decide },
  { original := ⟨41831, by norm_num⟩, p := 505321, hp := Block41728.hp505321, r := 430354, t := 28407, hrt := by decide, hc1 := Block41728.hc1505321, hpExp := Block41728.hpExp505321, ht := by decide },
  { original := ⟨41832, by norm_num⟩, p := 505339, hp := Block41728.hp505339, r := 458652, t := 141828, hrt := by decide, hc1 := Block41728.hc1505339, hpExp := Block41728.hpExp505339, ht := by decide },
  { original := ⟨41833, by norm_num⟩, p := 505357, hp := Block41728.hp505357, r := 96405, t := 295622, hrt := by decide, hc1 := Block41728.hc1505357, hpExp := Block41728.hpExp505357, ht := by decide },
  { original := ⟨41834, by norm_num⟩, p := 505357, hp := Block41728.hp505357, r := 257302, t := 431840, hrt := by decide, hc1 := Block41728.hc1505357, hpExp := Block41728.hpExp505357, ht := by decide },
  { original := ⟨41835, by norm_num⟩, p := 505357, hp := Block41728.hp505357, r := 268499, t := 283252, hrt := by decide, hc1 := Block41728.hc1505357, hpExp := Block41728.hpExp505357, ht := by decide },
  { original := ⟨41836, by norm_num⟩, p := 505367, hp := Block41728.hp505367, r := 459063, t := 420171, hrt := by decide, hc1 := Block41728.hc1505367, hpExp := Block41728.hpExp505367, ht := by decide },
  { original := ⟨41837, by norm_num⟩, p := 505399, hp := Block41728.hp505399, r := 162310, t := 327643, hrt := by decide, hc1 := Block41728.hc1505399, hpExp := Block41728.hpExp505399, ht := by decide },
  { original := ⟨41838, by norm_num⟩, p := 505429, hp := Block41728.hp505429, r := 396705, t := 245887, hrt := by decide, hc1 := Block41728.hc1505429, hpExp := Block41728.hpExp505429, ht := by decide },
  { original := ⟨41839, by norm_num⟩, p := 505447, hp := Block41728.hp505447, r := 484980, t := 53982, hrt := by decide, hc1 := Block41728.hc1505447, hpExp := Block41728.hpExp505447, ht := by decide },
  { original := ⟨41840, by norm_num⟩, p := 505469, hp := Block41728.hp505469, r := 97441, t := 504799, hrt := by decide, hc1 := Block41728.hc1505469, hpExp := Block41728.hpExp505469, ht := by decide },
  { original := ⟨41841, by norm_num⟩, p := 505469, hp := Block41728.hp505469, r := 213939, t := 349409, hrt := by decide, hc1 := Block41728.hc1505469, hpExp := Block41728.hpExp505469, ht := by decide },
  { original := ⟨41842, by norm_num⟩, p := 505469, hp := Block41728.hp505469, r := 239083, t := 156730, hrt := by decide, hc1 := Block41728.hc1505469, hpExp := Block41728.hpExp505469, ht := by decide },
  { original := ⟨41843, by norm_num⟩, p := 505481, hp := Block41728.hp505481, r := 10424, t := 66048, hrt := by decide, hc1 := Block41728.hc1505481, hpExp := Block41728.hpExp505481, ht := by decide },
  { original := ⟨41844, by norm_num⟩, p := 505481, hp := Block41728.hp505481, r := 160388, t := 258179, hrt := by decide, hc1 := Block41728.hc1505481, hpExp := Block41728.hpExp505481, ht := by decide },
  { original := ⟨41845, by norm_num⟩, p := 505481, hp := Block41728.hp505481, r := 223820, t := 181254, hrt := by decide, hc1 := Block41728.hc1505481, hpExp := Block41728.hpExp505481, ht := by decide },
  { original := ⟨41846, by norm_num⟩, p := 505511, hp := Block41728.hp505511, r := 321800, t := 219332, hrt := by decide, hc1 := Block41728.hc1505511, hpExp := Block41728.hpExp505511, ht := by decide },
  { original := ⟨41847, by norm_num⟩, p := 505513, hp := Block41728.hp505513, r := 338118, t := 109398, hrt := by decide, hc1 := Block41728.hc1505513, hpExp := Block41728.hpExp505513, ht := by decide },
  { original := ⟨41848, by norm_num⟩, p := 505523, hp := Block41728.hp505523, r := 15198, t := 430828, hrt := by decide, hc1 := Block41728.hc1505523, hpExp := Block41728.hpExp505523, ht := by decide },
  { original := ⟨41849, by norm_num⟩, p := 505523, hp := Block41728.hp505523, r := 358520, t := 339403, hrt := by decide, hc1 := Block41728.hc1505523, hpExp := Block41728.hpExp505523, ht := by decide },
  { original := ⟨41850, by norm_num⟩, p := 505523, hp := Block41728.hp505523, r := 362381, t := 240815, hrt := by decide, hc1 := Block41728.hc1505523, hpExp := Block41728.hpExp505523, ht := by decide },
  { original := ⟨41851, by norm_num⟩, p := 505537, hp := Block41728.hp505537, r := 380557, t := 316655, hrt := by decide, hc1 := Block41728.hc1505537, hpExp := Block41728.hpExp505537, ht := by decide },
  { original := ⟨41852, by norm_num⟩, p := 505559, hp := Block41728.hp505559, r := 321087, t := 405095, hrt := by decide, hc1 := Block41728.hc1505559, hpExp := Block41728.hpExp505559, ht := by decide },
  { original := ⟨41853, by norm_num⟩, p := 505573, hp := Block41728.hp505573, r := 208609, t := 378255, hrt := by decide, hc1 := Block41728.hc1505573, hpExp := Block41728.hpExp505573, ht := by decide },
  { original := ⟨41854, by norm_num⟩, p := 505607, hp := Block41728.hp505607, r := 347947, t := 404082, hrt := by decide, hc1 := Block41728.hc1505607, hpExp := Block41728.hpExp505607, ht := by decide },
  { original := ⟨41855, by norm_num⟩, p := 505619, hp := Block41728.hp505619, r := 421065, t := 416188, hrt := by decide, hc1 := Block41728.hc1505619, hpExp := Block41728.hpExp505619, ht := by decide },
  { original := ⟨41856, by norm_num⟩, p := 505633, hp := Block41728.hp505633, r := 433968, t := 338033, hrt := by decide, hc1 := Block41728.hc1505633, hpExp := Block41728.hpExp505633, ht := by decide },
  { original := ⟨41857, by norm_num⟩, p := 505657, hp := Block41728.hp505657, r := 53824, t := 154758, hrt := by decide, hc1 := Block41728.hc1505657, hpExp := Block41728.hpExp505657, ht := by decide },
  { original := ⟨41858, by norm_num⟩, p := 505663, hp := Block41728.hp505663, r := 157529, t := 341723, hrt := by decide, hc1 := Block41728.hc1505663, hpExp := Block41728.hpExp505663, ht := by decide },
  { original := ⟨41859, by norm_num⟩, p := 505663, hp := Block41728.hp505663, r := 404411, t := 167181, hrt := by decide, hc1 := Block41728.hc1505663, hpExp := Block41728.hpExp505663, ht := by decide },
  { original := ⟨41860, by norm_num⟩, p := 505663, hp := Block41728.hp505663, r := 439981, t := 502422, hrt := by decide, hc1 := Block41728.hc1505663, hpExp := Block41728.hpExp505663, ht := by decide },
  { original := ⟨41861, by norm_num⟩, p := 505693, hp := Block41728.hp505693, r := 137403, t := 172118, hrt := by decide, hc1 := Block41728.hc1505693, hpExp := Block41728.hpExp505693, ht := by decide },
  { original := ⟨41862, by norm_num⟩, p := 505709, hp := Block41728.hp505709, r := 292813, t := 183599, hrt := by decide, hc1 := Block41728.hc1505709, hpExp := Block41728.hpExp505709, ht := by decide },
  { original := ⟨41863, by norm_num⟩, p := 505711, hp := Block41728.hp505711, r := 391626, t := 432433, hrt := by decide, hc1 := Block41728.hc1505711, hpExp := Block41728.hpExp505711, ht := by decide },
  { original := ⟨41864, by norm_num⟩, p := 505727, hp := Block41728.hp505727, r := 318573, t := 166129, hrt := by decide, hc1 := Block41728.hc1505727, hpExp := Block41728.hpExp505727, ht := by decide },
  { original := ⟨41865, by norm_num⟩, p := 505759, hp := Block41728.hp505759, r := 361866, t := 293563, hrt := by decide, hc1 := Block41728.hc1505759, hpExp := Block41728.hpExp505759, ht := by decide },
  { original := ⟨41866, by norm_num⟩, p := 505777, hp := Block41728.hp505777, r := 382463, t := 405717, hrt := by decide, hc1 := Block41728.hc1505777, hpExp := Block41728.hpExp505777, ht := by decide },
  { original := ⟨41867, by norm_num⟩, p := 505811, hp := Block41728.hp505811, r := 386546, t := 498638, hrt := by decide, hc1 := Block41728.hc1505811, hpExp := Block41728.hpExp505811, ht := by decide },
  { original := ⟨41868, by norm_num⟩, p := 505819, hp := Block41728.hp505819, r := 435713, t := 91374, hrt := by decide, hc1 := Block41728.hc1505819, hpExp := Block41728.hpExp505819, ht := by decide },
  { original := ⟨41869, by norm_num⟩, p := 505867, hp := Block41728.hp505867, r := 57548, t := 323713, hrt := by decide, hc1 := Block41728.hc1505867, hpExp := Block41728.hpExp505867, ht := by decide },
  { original := ⟨41870, by norm_num⟩, p := 505877, hp := Block41728.hp505877, r := 324993, t := 383750, hrt := by decide, hc1 := Block41728.hc1505877, hpExp := Block41728.hpExp505877, ht := by decide },
  { original := ⟨41871, by norm_num⟩, p := 505919, hp := Block41728.hp505919, r := 181577, t := 135955, hrt := by decide, hc1 := Block41728.hc1505919, hpExp := Block41728.hpExp505919, ht := by decide },
  { original := ⟨41872, by norm_num⟩, p := 505961, hp := Block41728.hp505961, r := 501478, t := 305350, hrt := by decide, hc1 := Block41728.hc1505961, hpExp := Block41728.hpExp505961, ht := by decide },
  { original := ⟨41873, by norm_num⟩, p := 505969, hp := Block41728.hp505969, r := 23875, t := 34697, hrt := by decide, hc1 := Block41728.hc1505969, hpExp := Block41728.hpExp505969, ht := by decide },
  { original := ⟨41874, by norm_num⟩, p := 505969, hp := Block41728.hp505969, r := 58770, t := 29012, hrt := by decide, hc1 := Block41728.hc1505969, hpExp := Block41728.hpExp505969, ht := by decide },
  { original := ⟨41875, by norm_num⟩, p := 505969, hp := Block41728.hp505969, r := 354222, t := 442260, hrt := by decide, hc1 := Block41728.hc1505969, hpExp := Block41728.hpExp505969, ht := by decide },
  { original := ⟨41876, by norm_num⟩, p := 506047, hp := Block41728.hp506047, r := 72030, t := 96099, hrt := by decide, hc1 := Block41728.hc1506047, hpExp := Block41728.hpExp506047, ht := by decide },
  { original := ⟨41877, by norm_num⟩, p := 506083, hp := Block41728.hp506083, r := 272688, t := 273764, hrt := by decide, hc1 := Block41728.hc1506083, hpExp := Block41728.hpExp506083, ht := by decide },
  { original := ⟨41878, by norm_num⟩, p := 506101, hp := Block41728.hp506101, r := 355644, t := 497407, hrt := by decide, hc1 := Block41728.hc1506101, hpExp := Block41728.hpExp506101, ht := by decide },
  { original := ⟨41879, by norm_num⟩, p := 506119, hp := Block41728.hp506119, r := 178774, t := 250430, hrt := by decide, hc1 := Block41728.hc1506119, hpExp := Block41728.hpExp506119, ht := by decide },
  { original := ⟨41880, by norm_num⟩, p := 506173, hp := Block41728.hp506173, r := 450841, t := 130172, hrt := by decide, hc1 := Block41728.hc1506173, hpExp := Block41728.hpExp506173, ht := by decide },
  { original := ⟨41881, by norm_num⟩, p := 506201, hp := Block41728.hp506201, r := 249951, t := 195158, hrt := by decide, hc1 := Block41728.hc1506201, hpExp := Block41728.hpExp506201, ht := by decide },
  { original := ⟨41882, by norm_num⟩, p := 506251, hp := Block41728.hp506251, r := 239747, t := 75820, hrt := by decide, hc1 := Block41728.hc1506251, hpExp := Block41728.hpExp506251, ht := by decide },
  { original := ⟨41883, by norm_num⟩, p := 506263, hp := Block41728.hp506263, r := 51951, t := 454933, hrt := by decide, hc1 := Block41728.hc1506263, hpExp := Block41728.hpExp506263, ht := by decide },
  { original := ⟨41884, by norm_num⟩, p := 506269, hp := Block41728.hp506269, r := 75601, t := 218024, hrt := by decide, hc1 := Block41728.hc1506269, hpExp := Block41728.hpExp506269, ht := by decide },
  { original := ⟨41885, by norm_num⟩, p := 506269, hp := Block41728.hp506269, r := 193792, t := 495710, hrt := by decide, hc1 := Block41728.hc1506269, hpExp := Block41728.hpExp506269, ht := by decide },
  { original := ⟨41886, by norm_num⟩, p := 506269, hp := Block41728.hp506269, r := 436896, t := 298804, hrt := by decide, hc1 := Block41728.hc1506269, hpExp := Block41728.hpExp506269, ht := by decide },
  { original := ⟨41887, by norm_num⟩, p := 506327, hp := Block41728.hp506327, r := 368340, t := 486356, hrt := by decide, hc1 := Block41728.hc1506327, hpExp := Block41728.hpExp506327, ht := by decide },
  { original := ⟨41888, by norm_num⟩, p := 506333, hp := Block41728.hp506333, r := 350731, t := 416655, hrt := by decide, hc1 := Block41728.hc1506333, hpExp := Block41728.hpExp506333, ht := by decide },
  { original := ⟨41889, by norm_num⟩, p := 506339, hp := Block41728.hp506339, r := 181562, t := 408434, hrt := by decide, hc1 := Block41728.hc1506339, hpExp := Block41728.hpExp506339, ht := by decide },
  { original := ⟨41890, by norm_num⟩, p := 506347, hp := Block41728.hp506347, r := 287850, t := 53144, hrt := by decide, hc1 := Block41728.hc1506347, hpExp := Block41728.hpExp506347, ht := by decide },
  { original := ⟨41891, by norm_num⟩, p := 506351, hp := Block41728.hp506351, r := 204682, t := 179785, hrt := by decide, hc1 := Block41728.hc1506351, hpExp := Block41728.hpExp506351, ht := by decide },
  { original := ⟨41892, by norm_num⟩, p := 506381, hp := Block41728.hp506381, r := 118276, t := 322667, hrt := by decide, hc1 := Block41728.hc1506381, hpExp := Block41728.hpExp506381, ht := by decide },
  { original := ⟨41893, by norm_num⟩, p := 506393, hp := Block41728.hp506393, r := 252253, t := 464608, hrt := by decide, hc1 := Block41728.hc1506393, hpExp := Block41728.hpExp506393, ht := by decide },
  { original := ⟨41894, by norm_num⟩, p := 506393, hp := Block41728.hp506393, r := 289620, t := 118174, hrt := by decide, hc1 := Block41728.hc1506393, hpExp := Block41728.hpExp506393, ht := by decide },
  { original := ⟨41895, by norm_num⟩, p := 506393, hp := Block41728.hp506393, r := 473181, t := 430004, hrt := by decide, hc1 := Block41728.hc1506393, hpExp := Block41728.hpExp506393, ht := by decide },
  { original := ⟨41896, by norm_num⟩, p := 506417, hp := Block41728.hp506417, r := 504559, t := 215951, hrt := by decide, hc1 := Block41728.hc1506417, hpExp := Block41728.hpExp506417, ht := by decide },
  { original := ⟨41897, by norm_num⟩, p := 506423, hp := Block41728.hp506423, r := 421422, t := 461748, hrt := by decide, hc1 := Block41728.hc1506423, hpExp := Block41728.hpExp506423, ht := by decide },
  { original := ⟨41898, by norm_num⟩, p := 506449, hp := Block41728.hp506449, r := 33454, t := 397043, hrt := by decide, hc1 := Block41728.hc1506449, hpExp := Block41728.hpExp506449, ht := by decide },
  { original := ⟨41899, by norm_num⟩, p := 506461, hp := Block41728.hp506461, r := 191017, t := 63922, hrt := by decide, hc1 := Block41728.hc1506461, hpExp := Block41728.hpExp506461, ht := by decide },
  { original := ⟨41900, by norm_num⟩, p := 506461, hp := Block41728.hp506461, r := 242035, t := 441880, hrt := by decide, hc1 := Block41728.hc1506461, hpExp := Block41728.hpExp506461, ht := by decide },
  { original := ⟨41901, by norm_num⟩, p := 506461, hp := Block41728.hp506461, r := 442136, t := 659, hrt := by decide, hc1 := Block41728.hc1506461, hpExp := Block41728.hpExp506461, ht := by decide },
  { original := ⟨41902, by norm_num⟩, p := 506531, hp := Block41728.hp506531, r := 288034, t := 390801, hrt := by decide, hc1 := Block41728.hc1506531, hpExp := Block41728.hpExp506531, ht := by decide },
  { original := ⟨41903, by norm_num⟩, p := 506537, hp := Block41728.hp506537, r := 367349, t := 199157, hrt := by decide, hc1 := Block41728.hc1506537, hpExp := Block41728.hpExp506537, ht := by decide },
  { original := ⟨41904, by norm_num⟩, p := 506563, hp := Block41728.hp506563, r := 288793, t := 417130, hrt := by decide, hc1 := Block41728.hc1506563, hpExp := Block41728.hpExp506563, ht := by decide },
  { original := ⟨41905, by norm_num⟩, p := 506563, hp := Block41728.hp506563, r := 455950, t := 145127, hrt := by decide, hc1 := Block41728.hc1506563, hpExp := Block41728.hpExp506563, ht := by decide },
  { original := ⟨41906, by norm_num⟩, p := 506563, hp := Block41728.hp506563, r := 500161, t := 450869, hrt := by decide, hc1 := Block41728.hc1506563, hpExp := Block41728.hpExp506563, ht := by decide },
  { original := ⟨41907, by norm_num⟩, p := 506591, hp := Block41728.hp506591, r := 33490, t := 409379, hrt := by decide, hc1 := Block41728.hc1506591, hpExp := Block41728.hpExp506591, ht := by decide },
  { original := ⟨41908, by norm_num⟩, p := 506593, hp := Block41728.hp506593, r := 255221, t := 170778, hrt := by decide, hc1 := Block41728.hc1506593, hpExp := Block41728.hpExp506593, ht := by decide },
  { original := ⟨41909, by norm_num⟩, p := 506609, hp := Block41728.hp506609, r := 122931, t := 480487, hrt := by decide, hc1 := Block41728.hc1506609, hpExp := Block41728.hpExp506609, ht := by decide },
  { original := ⟨41910, by norm_num⟩, p := 506609, hp := Block41728.hp506609, r := 132174, t := 76566, hrt := by decide, hc1 := Block41728.hc1506609, hpExp := Block41728.hpExp506609, ht := by decide },
  { original := ⟨41911, by norm_num⟩, p := 506609, hp := Block41728.hp506609, r := 453643, t := 456165, hrt := by decide, hc1 := Block41728.hc1506609, hpExp := Block41728.hpExp506609, ht := by decide },
  { original := ⟨41912, by norm_num⟩, p := 506629, hp := Block41728.hp506629, r := 28003, t := 326322, hrt := by decide, hc1 := Block41728.hc1506629, hpExp := Block41728.hpExp506629, ht := by decide },
  { original := ⟨41913, by norm_num⟩, p := 506647, hp := Block41728.hp506647, r := 134235, t := 265479, hrt := by decide, hc1 := Block41728.hc1506647, hpExp := Block41728.hpExp506647, ht := by decide },
  { original := ⟨41914, by norm_num⟩, p := 506663, hp := Block41728.hp506663, r := 35797, t := 38117, hrt := by decide, hc1 := Block41728.hc1506663, hpExp := Block41728.hpExp506663, ht := by decide },
  { original := ⟨41915, by norm_num⟩, p := 506663, hp := Block41728.hp506663, r := 324203, t := 20006, hrt := by decide, hc1 := Block41728.hc1506663, hpExp := Block41728.hpExp506663, ht := by decide },
  { original := ⟨41916, by norm_num⟩, p := 506663, hp := Block41728.hp506663, r := 435436, t := 448540, hrt := by decide, hc1 := Block41728.hc1506663, hpExp := Block41728.hpExp506663, ht := by decide },
  { original := ⟨41917, by norm_num⟩, p := 506683, hp := Block41728.hp506683, r := 315432, t := 348998, hrt := by decide, hc1 := Block41728.hc1506683, hpExp := Block41728.hpExp506683, ht := by decide },
  { original := ⟨41918, by norm_num⟩, p := 506687, hp := Block41728.hp506687, r := 76655, t := 9767, hrt := by decide, hc1 := Block41728.hc1506687, hpExp := Block41728.hpExp506687, ht := by decide },
  { original := ⟨41919, by norm_num⟩, p := 506687, hp := Block41728.hp506687, r := 97644, t := 75415, hrt := by decide, hc1 := Block41728.hc1506687, hpExp := Block41728.hpExp506687, ht := by decide },
  { original := ⟨41920, by norm_num⟩, p := 506687, hp := Block41728.hp506687, r := 328469, t := 421505, hrt := by decide, hc1 := Block41728.hc1506687, hpExp := Block41728.hpExp506687, ht := by decide },
  { original := ⟨41921, by norm_num⟩, p := 506689, hp := Block41728.hp506689, r := 353457, t := 479521, hrt := by decide, hc1 := Block41728.hc1506689, hpExp := Block41728.hpExp506689, ht := by decide },
  { original := ⟨41922, by norm_num⟩, p := 506699, hp := Block41728.hp506699, r := 320713, t := 300996, hrt := by decide, hc1 := Block41728.hc1506699, hpExp := Block41728.hpExp506699, ht := by decide },
  { original := ⟨41923, by norm_num⟩, p := 506731, hp := Block41728.hp506731, r := 93515, t := 50840, hrt := by decide, hc1 := Block41728.hc1506731, hpExp := Block41728.hpExp506731, ht := by decide },
  { original := ⟨41924, by norm_num⟩, p := 506731, hp := Block41728.hp506731, r := 140971, t := 314934, hrt := by decide, hc1 := Block41728.hc1506731, hpExp := Block41728.hpExp506731, ht := by decide },
  { original := ⟨41925, by norm_num⟩, p := 506731, hp := Block41728.hp506731, r := 369945, t := 140957, hrt := by decide, hc1 := Block41728.hc1506731, hpExp := Block41728.hpExp506731, ht := by decide },
  { original := ⟨41926, by norm_num⟩, p := 506743, hp := Block41728.hp506743, r := 70310, t := 446809, hrt := by decide, hc1 := Block41728.hc1506743, hpExp := Block41728.hpExp506743, ht := by decide },
  { original := ⟨41927, by norm_num⟩, p := 506791, hp := Block41728.hp506791, r := 148438, t := 412103, hrt := by decide, hc1 := Block41728.hc1506791, hpExp := Block41728.hpExp506791, ht := by decide },
  { original := ⟨41928, by norm_num⟩, p := 506843, hp := Block41728.hp506843, r := 206928, t := 54112, hrt := by decide, hc1 := Block41728.hc1506843, hpExp := Block41728.hpExp506843, ht := by decide },
  { original := ⟨41929, by norm_num⟩, p := 506861, hp := Block41728.hp506861, r := 56217, t := 146644, hrt := by decide, hc1 := Block41728.hc1506861, hpExp := Block41728.hpExp506861, ht := by decide },
  { original := ⟨41930, by norm_num⟩, p := 506887, hp := Block41728.hp506887, r := 153421, t := 309978, hrt := by decide, hc1 := Block41728.hc1506887, hpExp := Block41728.hpExp506887, ht := by decide },
  { original := ⟨41931, by norm_num⟩, p := 506893, hp := Block41728.hp506893, r := 256225, t := 387226, hrt := by decide, hc1 := Block41728.hc1506893, hpExp := Block41728.hpExp506893, ht := by decide },
  { original := ⟨41932, by norm_num⟩, p := 506899, hp := Block41728.hp506899, r := 502230, t := 489942, hrt := by decide, hc1 := Block41728.hc1506899, hpExp := Block41728.hpExp506899, ht := by decide },
  { original := ⟨41933, by norm_num⟩, p := 506911, hp := Block41728.hp506911, r := 194827, t := 200036, hrt := by decide, hc1 := Block41728.hc1506911, hpExp := Block41728.hpExp506911, ht := by decide },
  { original := ⟨41934, by norm_num⟩, p := 506911, hp := Block41728.hp506911, r := 293728, t := 458541, hrt := by decide, hc1 := Block41728.hc1506911, hpExp := Block41728.hpExp506911, ht := by decide },
  { original := ⟨41935, by norm_num⟩, p := 506911, hp := Block41728.hp506911, r := 429243, t := 355245, hrt := by decide, hc1 := Block41728.hc1506911, hpExp := Block41728.hpExp506911, ht := by decide },
  { original := ⟨41936, by norm_num⟩, p := 506929, hp := Block41728.hp506929, r := 140980, t := 136536, hrt := by decide, hc1 := Block41728.hc1506929, hpExp := Block41728.hpExp506929, ht := by decide },
  { original := ⟨41937, by norm_num⟩, p := 506963, hp := Block41728.hp506963, r := 184162, t := 119203, hrt := by decide, hc1 := Block41728.hc1506963, hpExp := Block41728.hpExp506963, ht := by decide },
  { original := ⟨41938, by norm_num⟩, p := 506963, hp := Block41728.hp506963, r := 269098, t := 263726, hrt := by decide, hc1 := Block41728.hc1506963, hpExp := Block41728.hpExp506963, ht := by decide },
  { original := ⟨41939, by norm_num⟩, p := 506963, hp := Block41728.hp506963, r := 291226, t := 124034, hrt := by decide, hc1 := Block41728.hc1506963, hpExp := Block41728.hpExp506963, ht := by decide },
  { original := ⟨41940, by norm_num⟩, p := 506983, hp := Block41728.hp506983, r := 127012, t := 382237, hrt := by decide, hc1 := Block41728.hc1506983, hpExp := Block41728.hpExp506983, ht := by decide },
  { original := ⟨41941, by norm_num⟩, p := 506993, hp := Block41728.hp506993, r := 359726, t := 123159, hrt := by decide, hc1 := Block41728.hc1506993, hpExp := Block41728.hpExp506993, ht := by decide },
  { original := ⟨41942, by norm_num⟩, p := 506999, hp := Block41728.hp506999, r := 90387, t := 141705, hrt := by decide, hc1 := Block41728.hc1506999, hpExp := Block41728.hpExp506999, ht := by decide },
  { original := ⟨41943, by norm_num⟩, p := 507029, hp := Block41728.hp507029, r := 449168, t := 239199, hrt := by decide, hc1 := Block41728.hc1507029, hpExp := Block41728.hpExp507029, ht := by decide },
  { original := ⟨41944, by norm_num⟩, p := 507071, hp := Block41728.hp507071, r := 437755, t := 93556, hrt := by decide, hc1 := Block41728.hc1507071, hpExp := Block41728.hpExp507071, ht := by decide },
  { original := ⟨41945, by norm_num⟩, p := 507077, hp := Block41728.hp507077, r := 395155, t := 300562, hrt := by decide, hc1 := Block41728.hc1507077, hpExp := Block41728.hpExp507077, ht := by decide },
  { original := ⟨41946, by norm_num⟩, p := 507109, hp := Block41728.hp507109, r := 269896, t := 289403, hrt := by decide, hc1 := Block41728.hc1507109, hpExp := Block41728.hpExp507109, ht := by decide },
  { original := ⟨41947, by norm_num⟩, p := 507113, hp := Block41728.hp507113, r := 208345, t := 163266, hrt := by decide, hc1 := Block41728.hc1507113, hpExp := Block41728.hpExp507113, ht := by decide },
  { original := ⟨41948, by norm_num⟩, p := 507113, hp := Block41728.hp507113, r := 348094, t := 238026, hrt := by decide, hc1 := Block41728.hc1507113, hpExp := Block41728.hpExp507113, ht := by decide },
  { original := ⟨41949, by norm_num⟩, p := 507113, hp := Block41728.hp507113, r := 450875, t := 105821, hrt := by decide, hc1 := Block41728.hc1507113, hpExp := Block41728.hpExp507113, ht := by decide },
  { original := ⟨41950, by norm_num⟩, p := 507119, hp := Block41728.hp507119, r := 432496, t := 480216, hrt := by decide, hc1 := Block41728.hc1507119, hpExp := Block41728.hpExp507119, ht := by decide },
  { original := ⟨41951, by norm_num⟩, p := 507137, hp := Block41728.hp507137, r := 52221, t := 227057, hrt := by decide, hc1 := Block41728.hc1507137, hpExp := Block41728.hpExp507137, ht := by decide },
  { original := ⟨41952, by norm_num⟩, p := 507137, hp := Block41728.hp507137, r := 374908, t := 36560, hrt := by decide, hc1 := Block41728.hc1507137, hpExp := Block41728.hpExp507137, ht := by decide },
  { original := ⟨41953, by norm_num⟩, p := 507137, hp := Block41728.hp507137, r := 390679, t := 243520, hrt := by decide, hc1 := Block41728.hc1507137, hpExp := Block41728.hpExp507137, ht := by decide },
  { original := ⟨41954, by norm_num⟩, p := 507139, hp := Block41728.hp507139, r := 103874, t := 328568, hrt := by decide, hc1 := Block41728.hc1507139, hpExp := Block41728.hpExp507139, ht := by decide },
  { original := ⟨41955, by norm_num⟩, p := 507149, hp := Block41728.hp507149, r := 152945, t := 115172, hrt := by decide, hc1 := Block41728.hc1507149, hpExp := Block41728.hpExp507149, ht := by decide },
  { original := ⟨41956, by norm_num⟩, p := 507151, hp := Block41728.hp507151, r := 184100, t := 27071, hrt := by decide, hc1 := Block41728.hc1507151, hpExp := Block41728.hpExp507151, ht := by decide },
  { original := ⟨41957, by norm_num⟩, p := 507193, hp := Block41728.hp507193, r := 29208, t := 83715, hrt := by decide, hc1 := Block41728.hc1507193, hpExp := Block41728.hpExp507193, ht := by decide },
  { original := ⟨41958, by norm_num⟩, p := 507289, hp := Block41728.hp507289, r := 318075, t := 46533, hrt := by decide, hc1 := Block41728.hc1507289, hpExp := Block41728.hpExp507289, ht := by decide },
  { original := ⟨41959, by norm_num⟩, p := 507289, hp := Block41728.hp507289, r := 348456, t := 185437, hrt := by decide, hc1 := Block41728.hc1507289, hpExp := Block41728.hpExp507289, ht := by decide },
  { original := ⟨41960, by norm_num⟩, p := 507289, hp := Block41728.hp507289, r := 370854, t := 275319, hrt := by decide, hc1 := Block41728.hc1507289, hpExp := Block41728.hpExp507289, ht := by decide },
  { original := ⟨41961, by norm_num⟩, p := 507301, hp := Block41728.hp507301, r := 406311, t := 496907, hrt := by decide, hc1 := Block41728.hc1507301, hpExp := Block41728.hpExp507301, ht := by decide },
  { original := ⟨41962, by norm_num⟩, p := 507313, hp := Block41728.hp507313, r := 464062, t := 480544, hrt := by decide, hc1 := Block41728.hc1507313, hpExp := Block41728.hpExp507313, ht := by decide },
  { original := ⟨41963, by norm_num⟩, p := 507347, hp := Block41728.hp507347, r := 160665, t := 140324, hrt := by decide, hc1 := Block41728.hc1507347, hpExp := Block41728.hpExp507347, ht := by decide },
  { original := ⟨41964, by norm_num⟩, p := 507347, hp := Block41728.hp507347, r := 304950, t := 215938, hrt := by decide, hc1 := Block41728.hc1507347, hpExp := Block41728.hpExp507347, ht := by decide },
  { original := ⟨41965, by norm_num⟩, p := 507347, hp := Block41728.hp507347, r := 393903, t := 151085, hrt := by decide, hc1 := Block41728.hc1507347, hpExp := Block41728.hpExp507347, ht := by decide },
  { original := ⟨41966, by norm_num⟩, p := 507359, hp := Block41728.hp507359, r := 97458, t := 274679, hrt := by decide, hc1 := Block41728.hc1507359, hpExp := Block41728.hpExp507359, ht := by decide },
  { original := ⟨41967, by norm_num⟩, p := 507383, hp := Block41728.hp507383, r := 174520, t := 37422, hrt := by decide, hc1 := Block41728.hc1507383, hpExp := Block41728.hpExp507383, ht := by decide },
  { original := ⟨41968, by norm_num⟩, p := 507383, hp := Block41728.hp507383, r := 393316, t := 326169, hrt := by decide, hc1 := Block41728.hc1507383, hpExp := Block41728.hpExp507383, ht := by decide },
  { original := ⟨41969, by norm_num⟩, p := 507383, hp := Block41728.hp507383, r := 475694, t := 143792, hrt := by decide, hc1 := Block41728.hc1507383, hpExp := Block41728.hpExp507383, ht := by decide },
  { original := ⟨41970, by norm_num⟩, p := 507401, hp := Block41728.hp507401, r := 141522, t := 354928, hrt := by decide, hc1 := Block41728.hc1507401, hpExp := Block41728.hpExp507401, ht := by decide },
  { original := ⟨41971, by norm_num⟩, p := 507421, hp := Block41728.hp507421, r := 504502, t := 227674, hrt := by decide, hc1 := Block41728.hc1507421, hpExp := Block41728.hpExp507421, ht := by decide },
  { original := ⟨41972, by norm_num⟩, p := 507497, hp := Block41728.hp507497, r := 480129, t := 385857, hrt := by decide, hc1 := Block41728.hc1507497, hpExp := Block41728.hpExp507497, ht := by decide },
  { original := ⟨41973, by norm_num⟩, p := 507503, hp := Block41728.hp507503, r := 174579, t := 437330, hrt := by decide, hc1 := Block41728.hc1507503, hpExp := Block41728.hpExp507503, ht := by decide },
  { original := ⟨41974, by norm_num⟩, p := 507523, hp := Block41728.hp507523, r := 260555, t := 463358, hrt := by decide, hc1 := Block41728.hc1507523, hpExp := Block41728.hpExp507523, ht := by decide },
  { original := ⟨41975, by norm_num⟩, p := 507557, hp := Block41728.hp507557, r := 121584, t := 212205, hrt := by decide, hc1 := Block41728.hc1507557, hpExp := Block41728.hpExp507557, ht := by decide },
  { original := ⟨41976, by norm_num⟩, p := 507557, hp := Block41728.hp507557, r := 197098, t := 166733, hrt := by decide, hc1 := Block41728.hc1507557, hpExp := Block41728.hpExp507557, ht := by decide },
  { original := ⟨41977, by norm_num⟩, p := 507557, hp := Block41728.hp507557, r := 414294, t := 128619, hrt := by decide, hc1 := Block41728.hc1507557, hpExp := Block41728.hpExp507557, ht := by decide },
  { original := ⟨41978, by norm_num⟩, p := 507571, hp := Block41728.hp507571, r := 33009, t := 339270, hrt := by decide, hc1 := Block41728.hc1507571, hpExp := Block41728.hpExp507571, ht := by decide },
  { original := ⟨41979, by norm_num⟩, p := 507589, hp := Block41728.hp507589, r := 289418, t := 62933, hrt := by decide, hc1 := Block41728.hc1507589, hpExp := Block41728.hpExp507589, ht := by decide },
  { original := ⟨41980, by norm_num⟩, p := 507593, hp := Block41728.hp507593, r := 429398, t := 6370, hrt := by decide, hc1 := Block41728.hc1507593, hpExp := Block41728.hpExp507593, ht := by decide },
  { original := ⟨41981, by norm_num⟩, p := 507599, hp := Block41728.hp507599, r := 10018, t := 64714, hrt := by decide, hc1 := Block41728.hc1507599, hpExp := Block41728.hpExp507599, ht := by decide },
  { original := ⟨41982, by norm_num⟩, p := 507599, hp := Block41728.hp507599, r := 326756, t := 151472, hrt := by decide, hc1 := Block41728.hc1507599, hpExp := Block41728.hpExp507599, ht := by decide },
  { original := ⟨41983, by norm_num⟩, p := 507599, hp := Block41728.hp507599, r := 504561, t := 291413, hrt := by decide, hc1 := Block41728.hc1507599, hpExp := Block41728.hpExp507599, ht := by decide },
  { original := ⟨41984, by norm_num⟩, p := 507631, hp := Block41728.hp507631, r := 72515, t := 223366, hrt := by decide, hc1 := Block41728.hc1507631, hpExp := Block41728.hpExp507631, ht := by decide },
  { original := ⟨41985, by norm_num⟩, p := 507641, hp := Block41728.hp507641, r := 444475, t := 147584, hrt := by decide, hc1 := Block41728.hc1507641, hpExp := Block41728.hpExp507641, ht := by decide },
  { original := ⟨41986, by norm_num⟩, p := 507667, hp := Block41728.hp507667, r := 186152, t := 28428, hrt := by decide, hc1 := Block41728.hc1507667, hpExp := Block41728.hpExp507667, ht := by decide },
  { original := ⟨41987, by norm_num⟩, p := 507673, hp := Block41728.hp507673, r := 158971, t := 490762, hrt := by decide, hc1 := Block41728.hc1507673, hpExp := Block41728.hpExp507673, ht := by decide },
  { original := ⟨41988, by norm_num⟩, p := 507691, hp := Block41728.hp507691, r := 400809, t := 205158, hrt := by decide, hc1 := Block41728.hc1507691, hpExp := Block41728.hpExp507691, ht := by decide },
  { original := ⟨41989, by norm_num⟩, p := 507697, hp := Block41728.hp507697, r := 161130, t := 506964, hrt := by decide, hc1 := Block41728.hc1507697, hpExp := Block41728.hpExp507697, ht := by decide },
  { original := ⟨41990, by norm_num⟩, p := 507697, hp := Block41728.hp507697, r := 181204, t := 82137, hrt := by decide, hc1 := Block41728.hc1507697, hpExp := Block41728.hpExp507697, ht := by decide },
  { original := ⟨41991, by norm_num⟩, p := 507697, hp := Block41728.hp507697, r := 403812, t := 426293, hrt := by decide, hc1 := Block41728.hc1507697, hpExp := Block41728.hpExp507697, ht := by decide },
  { original := ⟨41992, by norm_num⟩, p := 507713, hp := Block41728.hp507713, r := 50364, t := 222218, hrt := by decide, hc1 := Block41728.hc1507713, hpExp := Block41728.hpExp507713, ht := by decide },
  { original := ⟨41993, by norm_num⟩, p := 507713, hp := Block41728.hp507713, r := 71608, t := 240761, hrt := by decide, hc1 := Block41728.hc1507713, hpExp := Block41728.hpExp507713, ht := by decide },
  { original := ⟨41994, by norm_num⟩, p := 507713, hp := Block41728.hp507713, r := 72559, t := 44734, hrt := by decide, hc1 := Block41728.hc1507713, hpExp := Block41728.hpExp507713, ht := by decide },
  { original := ⟨41995, by norm_num⟩, p := 507719, hp := Block41728.hp507719, r := 251071, t := 425775, hrt := by decide, hc1 := Block41728.hc1507719, hpExp := Block41728.hpExp507719, ht := by decide },
  { original := ⟨41996, by norm_num⟩, p := 507743, hp := Block41728.hp507743, r := 372452, t := 491114, hrt := by decide, hc1 := Block41728.hc1507743, hpExp := Block41728.hpExp507743, ht := by decide },
  { original := ⟨41997, by norm_num⟩, p := 507757, hp := Block41728.hp507757, r := 280757, t := 252921, hrt := by decide, hc1 := Block41728.hc1507757, hpExp := Block41728.hpExp507757, ht := by decide },
  { original := ⟨41998, by norm_num⟩, p := 507803, hp := Block41728.hp507803, r := 466306, t := 224059, hrt := by decide, hc1 := Block41728.hc1507803, hpExp := Block41728.hpExp507803, ht := by decide },
  { original := ⟨41999, by norm_num⟩, p := 507809, hp := Block41728.hp507809, r := 432955, t := 198966, hrt := by decide, hc1 := Block41728.hc1507809, hpExp := Block41728.hpExp507809, ht := by decide },
  { original := ⟨42000, by norm_num⟩, p := 507821, hp := Block41728.hp507821, r := 112828, t := 468544, hrt := by decide, hc1 := Block41728.hc1507821, hpExp := Block41728.hpExp507821, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime41728 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert41728 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert41728_original : CertSeq 41728 cert41728 := by intro i; fin_cases i <;> rfl

theorem cert41728_rawRoot (i : Fin 256) : rawEval (cert41728 i).p (cert41728 i).r = 0 := by
  exact cert_rawRoot (cert41728 i)

@[simp] theorem prime41728_absNorm (i : Fin 256) :
    (prime41728 i).asIdeal.absNorm = (cert41728 i).p := by
  simp [prime41728]

@[simp] theorem prime41728_inertiaDeg (i : Fin 256) :
    (prime41728 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime41728]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert41728_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert41728_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41728_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime41728_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
