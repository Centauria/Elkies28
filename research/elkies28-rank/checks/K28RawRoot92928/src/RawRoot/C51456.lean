import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block51456
theorem hp633571 : Nat.Prime 633571 := by norm_num
theorem hc1633571 : (K28Cubic.c1 : ZMod 633571) ≠ 0 := by decide
theorem hpExp633571 : ¬ 633571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633613 : Nat.Prime 633613 := by norm_num
theorem hc1633613 : (K28Cubic.c1 : ZMod 633613) ≠ 0 := by decide
theorem hpExp633613 : ¬ 633613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633629 : Nat.Prime 633629 := by norm_num
theorem hc1633629 : (K28Cubic.c1 : ZMod 633629) ≠ 0 := by decide
theorem hpExp633629 : ¬ 633629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633667 : Nat.Prime 633667 := by norm_num
theorem hc1633667 : (K28Cubic.c1 : ZMod 633667) ≠ 0 := by decide
theorem hpExp633667 : ¬ 633667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633739 : Nat.Prime 633739 := by norm_num
theorem hc1633739 : (K28Cubic.c1 : ZMod 633739) ≠ 0 := by decide
theorem hpExp633739 : ¬ 633739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633751 : Nat.Prime 633751 := by norm_num
theorem hc1633751 : (K28Cubic.c1 : ZMod 633751) ≠ 0 := by decide
theorem hpExp633751 : ¬ 633751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633757 : Nat.Prime 633757 := by norm_num
theorem hc1633757 : (K28Cubic.c1 : ZMod 633757) ≠ 0 := by decide
theorem hpExp633757 : ¬ 633757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633767 : Nat.Prime 633767 := by norm_num
theorem hc1633767 : (K28Cubic.c1 : ZMod 633767) ≠ 0 := by decide
theorem hpExp633767 : ¬ 633767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633781 : Nat.Prime 633781 := by norm_num
theorem hc1633781 : (K28Cubic.c1 : ZMod 633781) ≠ 0 := by decide
theorem hpExp633781 : ¬ 633781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633791 : Nat.Prime 633791 := by norm_num
theorem hc1633791 : (K28Cubic.c1 : ZMod 633791) ≠ 0 := by decide
theorem hpExp633791 : ¬ 633791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633793 : Nat.Prime 633793 := by norm_num
theorem hc1633793 : (K28Cubic.c1 : ZMod 633793) ≠ 0 := by decide
theorem hpExp633793 : ¬ 633793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633797 : Nat.Prime 633797 := by norm_num
theorem hc1633797 : (K28Cubic.c1 : ZMod 633797) ≠ 0 := by decide
theorem hpExp633797 : ¬ 633797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633823 : Nat.Prime 633823 := by norm_num
theorem hc1633823 : (K28Cubic.c1 : ZMod 633823) ≠ 0 := by decide
theorem hpExp633823 : ¬ 633823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633833 : Nat.Prime 633833 := by norm_num
theorem hc1633833 : (K28Cubic.c1 : ZMod 633833) ≠ 0 := by decide
theorem hpExp633833 : ¬ 633833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633877 : Nat.Prime 633877 := by norm_num
theorem hc1633877 : (K28Cubic.c1 : ZMod 633877) ≠ 0 := by decide
theorem hpExp633877 : ¬ 633877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633883 : Nat.Prime 633883 := by norm_num
theorem hc1633883 : (K28Cubic.c1 : ZMod 633883) ≠ 0 := by decide
theorem hpExp633883 : ¬ 633883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633931 : Nat.Prime 633931 := by norm_num
theorem hc1633931 : (K28Cubic.c1 : ZMod 633931) ≠ 0 := by decide
theorem hpExp633931 : ¬ 633931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633937 : Nat.Prime 633937 := by norm_num
theorem hc1633937 : (K28Cubic.c1 : ZMod 633937) ≠ 0 := by decide
theorem hpExp633937 : ¬ 633937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633953 : Nat.Prime 633953 := by norm_num
theorem hc1633953 : (K28Cubic.c1 : ZMod 633953) ≠ 0 := by decide
theorem hpExp633953 : ¬ 633953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633967 : Nat.Prime 633967 := by norm_num
theorem hc1633967 : (K28Cubic.c1 : ZMod 633967) ≠ 0 := by decide
theorem hpExp633967 : ¬ 633967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634013 : Nat.Prime 634013 := by norm_num
theorem hc1634013 : (K28Cubic.c1 : ZMod 634013) ≠ 0 := by decide
theorem hpExp634013 : ¬ 634013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634031 : Nat.Prime 634031 := by norm_num
theorem hc1634031 : (K28Cubic.c1 : ZMod 634031) ≠ 0 := by decide
theorem hpExp634031 : ¬ 634031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634079 : Nat.Prime 634079 := by norm_num
theorem hc1634079 : (K28Cubic.c1 : ZMod 634079) ≠ 0 := by decide
theorem hpExp634079 : ¬ 634079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634091 : Nat.Prime 634091 := by norm_num
theorem hc1634091 : (K28Cubic.c1 : ZMod 634091) ≠ 0 := by decide
theorem hpExp634091 : ¬ 634091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634097 : Nat.Prime 634097 := by norm_num
theorem hc1634097 : (K28Cubic.c1 : ZMod 634097) ≠ 0 := by decide
theorem hpExp634097 : ¬ 634097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634103 : Nat.Prime 634103 := by norm_num
theorem hc1634103 : (K28Cubic.c1 : ZMod 634103) ≠ 0 := by decide
theorem hpExp634103 : ¬ 634103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634169 : Nat.Prime 634169 := by norm_num
theorem hc1634169 : (K28Cubic.c1 : ZMod 634169) ≠ 0 := by decide
theorem hpExp634169 : ¬ 634169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634177 : Nat.Prime 634177 := by norm_num
theorem hc1634177 : (K28Cubic.c1 : ZMod 634177) ≠ 0 := by decide
theorem hpExp634177 : ¬ 634177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634181 : Nat.Prime 634181 := by norm_num
theorem hc1634181 : (K28Cubic.c1 : ZMod 634181) ≠ 0 := by decide
theorem hpExp634181 : ¬ 634181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634187 : Nat.Prime 634187 := by norm_num
theorem hc1634187 : (K28Cubic.c1 : ZMod 634187) ≠ 0 := by decide
theorem hpExp634187 : ¬ 634187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634199 : Nat.Prime 634199 := by norm_num
theorem hc1634199 : (K28Cubic.c1 : ZMod 634199) ≠ 0 := by decide
theorem hpExp634199 : ¬ 634199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634223 : Nat.Prime 634223 := by norm_num
theorem hc1634223 : (K28Cubic.c1 : ZMod 634223) ≠ 0 := by decide
theorem hpExp634223 : ¬ 634223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634247 : Nat.Prime 634247 := by norm_num
theorem hc1634247 : (K28Cubic.c1 : ZMod 634247) ≠ 0 := by decide
theorem hpExp634247 : ¬ 634247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634267 : Nat.Prime 634267 := by norm_num
theorem hc1634267 : (K28Cubic.c1 : ZMod 634267) ≠ 0 := by decide
theorem hpExp634267 : ¬ 634267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634273 : Nat.Prime 634273 := by norm_num
theorem hc1634273 : (K28Cubic.c1 : ZMod 634273) ≠ 0 := by decide
theorem hpExp634273 : ¬ 634273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634279 : Nat.Prime 634279 := by norm_num
theorem hc1634279 : (K28Cubic.c1 : ZMod 634279) ≠ 0 := by decide
theorem hpExp634279 : ¬ 634279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634301 : Nat.Prime 634301 := by norm_num
theorem hc1634301 : (K28Cubic.c1 : ZMod 634301) ≠ 0 := by decide
theorem hpExp634301 : ¬ 634301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634307 : Nat.Prime 634307 := by norm_num
theorem hc1634307 : (K28Cubic.c1 : ZMod 634307) ≠ 0 := by decide
theorem hpExp634307 : ¬ 634307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634313 : Nat.Prime 634313 := by norm_num
theorem hc1634313 : (K28Cubic.c1 : ZMod 634313) ≠ 0 := by decide
theorem hpExp634313 : ¬ 634313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634327 : Nat.Prime 634327 := by norm_num
theorem hc1634327 : (K28Cubic.c1 : ZMod 634327) ≠ 0 := by decide
theorem hpExp634327 : ¬ 634327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634331 : Nat.Prime 634331 := by norm_num
theorem hc1634331 : (K28Cubic.c1 : ZMod 634331) ≠ 0 := by decide
theorem hpExp634331 : ¬ 634331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634343 : Nat.Prime 634343 := by norm_num
theorem hc1634343 : (K28Cubic.c1 : ZMod 634343) ≠ 0 := by decide
theorem hpExp634343 : ¬ 634343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634367 : Nat.Prime 634367 := by norm_num
theorem hc1634367 : (K28Cubic.c1 : ZMod 634367) ≠ 0 := by decide
theorem hpExp634367 : ¬ 634367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634373 : Nat.Prime 634373 := by norm_num
theorem hc1634373 : (K28Cubic.c1 : ZMod 634373) ≠ 0 := by decide
theorem hpExp634373 : ¬ 634373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634397 : Nat.Prime 634397 := by norm_num
theorem hc1634397 : (K28Cubic.c1 : ZMod 634397) ≠ 0 := by decide
theorem hpExp634397 : ¬ 634397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634421 : Nat.Prime 634421 := by norm_num
theorem hc1634421 : (K28Cubic.c1 : ZMod 634421) ≠ 0 := by decide
theorem hpExp634421 : ¬ 634421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634471 : Nat.Prime 634471 := by norm_num
theorem hc1634471 : (K28Cubic.c1 : ZMod 634471) ≠ 0 := by decide
theorem hpExp634471 : ¬ 634471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634499 : Nat.Prime 634499 := by norm_num
theorem hc1634499 : (K28Cubic.c1 : ZMod 634499) ≠ 0 := by decide
theorem hpExp634499 : ¬ 634499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634519 : Nat.Prime 634519 := by norm_num
theorem hc1634519 : (K28Cubic.c1 : ZMod 634519) ≠ 0 := by decide
theorem hpExp634519 : ¬ 634519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634541 : Nat.Prime 634541 := by norm_num
theorem hc1634541 : (K28Cubic.c1 : ZMod 634541) ≠ 0 := by decide
theorem hpExp634541 : ¬ 634541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634573 : Nat.Prime 634573 := by norm_num
theorem hc1634573 : (K28Cubic.c1 : ZMod 634573) ≠ 0 := by decide
theorem hpExp634573 : ¬ 634573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634577 : Nat.Prime 634577 := by norm_num
theorem hc1634577 : (K28Cubic.c1 : ZMod 634577) ≠ 0 := by decide
theorem hpExp634577 : ¬ 634577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634597 : Nat.Prime 634597 := by norm_num
theorem hc1634597 : (K28Cubic.c1 : ZMod 634597) ≠ 0 := by decide
theorem hpExp634597 : ¬ 634597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634609 : Nat.Prime 634609 := by norm_num
theorem hc1634609 : (K28Cubic.c1 : ZMod 634609) ≠ 0 := by decide
theorem hpExp634609 : ¬ 634609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634649 : Nat.Prime 634649 := by norm_num
theorem hc1634649 : (K28Cubic.c1 : ZMod 634649) ≠ 0 := by decide
theorem hpExp634649 : ¬ 634649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634651 : Nat.Prime 634651 := by norm_num
theorem hc1634651 : (K28Cubic.c1 : ZMod 634651) ≠ 0 := by decide
theorem hpExp634651 : ¬ 634651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634679 : Nat.Prime 634679 := by norm_num
theorem hc1634679 : (K28Cubic.c1 : ZMod 634679) ≠ 0 := by decide
theorem hpExp634679 : ¬ 634679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634687 : Nat.Prime 634687 := by norm_num
theorem hc1634687 : (K28Cubic.c1 : ZMod 634687) ≠ 0 := by decide
theorem hpExp634687 : ¬ 634687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634703 : Nat.Prime 634703 := by norm_num
theorem hc1634703 : (K28Cubic.c1 : ZMod 634703) ≠ 0 := by decide
theorem hpExp634703 : ¬ 634703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634717 : Nat.Prime 634717 := by norm_num
theorem hc1634717 : (K28Cubic.c1 : ZMod 634717) ≠ 0 := by decide
theorem hpExp634717 : ¬ 634717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634741 : Nat.Prime 634741 := by norm_num
theorem hc1634741 : (K28Cubic.c1 : ZMod 634741) ≠ 0 := by decide
theorem hpExp634741 : ¬ 634741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634747 : Nat.Prime 634747 := by norm_num
theorem hc1634747 : (K28Cubic.c1 : ZMod 634747) ≠ 0 := by decide
theorem hpExp634747 : ¬ 634747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634757 : Nat.Prime 634757 := by norm_num
theorem hc1634757 : (K28Cubic.c1 : ZMod 634757) ≠ 0 := by decide
theorem hpExp634757 : ¬ 634757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634759 : Nat.Prime 634759 := by norm_num
theorem hc1634759 : (K28Cubic.c1 : ZMod 634759) ≠ 0 := by decide
theorem hpExp634759 : ¬ 634759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634793 : Nat.Prime 634793 := by norm_num
theorem hc1634793 : (K28Cubic.c1 : ZMod 634793) ≠ 0 := by decide
theorem hpExp634793 : ¬ 634793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634807 : Nat.Prime 634807 := by norm_num
theorem hc1634807 : (K28Cubic.c1 : ZMod 634807) ≠ 0 := by decide
theorem hpExp634807 : ¬ 634807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634817 : Nat.Prime 634817 := by norm_num
theorem hc1634817 : (K28Cubic.c1 : ZMod 634817) ≠ 0 := by decide
theorem hpExp634817 : ¬ 634817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634841 : Nat.Prime 634841 := by norm_num
theorem hc1634841 : (K28Cubic.c1 : ZMod 634841) ≠ 0 := by decide
theorem hpExp634841 : ¬ 634841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634853 : Nat.Prime 634853 := by norm_num
theorem hc1634853 : (K28Cubic.c1 : ZMod 634853) ≠ 0 := by decide
theorem hpExp634853 : ¬ 634853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634859 : Nat.Prime 634859 := by norm_num
theorem hc1634859 : (K28Cubic.c1 : ZMod 634859) ≠ 0 := by decide
theorem hpExp634859 : ¬ 634859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634861 : Nat.Prime 634861 := by norm_num
theorem hc1634861 : (K28Cubic.c1 : ZMod 634861) ≠ 0 := by decide
theorem hpExp634861 : ¬ 634861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634871 : Nat.Prime 634871 := by norm_num
theorem hc1634871 : (K28Cubic.c1 : ZMod 634871) ≠ 0 := by decide
theorem hpExp634871 : ¬ 634871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634891 : Nat.Prime 634891 := by norm_num
theorem hc1634891 : (K28Cubic.c1 : ZMod 634891) ≠ 0 := by decide
theorem hpExp634891 : ¬ 634891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634903 : Nat.Prime 634903 := by norm_num
theorem hc1634903 : (K28Cubic.c1 : ZMod 634903) ≠ 0 := by decide
theorem hpExp634903 : ¬ 634903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634927 : Nat.Prime 634927 := by norm_num
theorem hc1634927 : (K28Cubic.c1 : ZMod 634927) ≠ 0 := by decide
theorem hpExp634927 : ¬ 634927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634937 : Nat.Prime 634937 := by norm_num
theorem hc1634937 : (K28Cubic.c1 : ZMod 634937) ≠ 0 := by decide
theorem hpExp634937 : ¬ 634937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634939 : Nat.Prime 634939 := by norm_num
theorem hc1634939 : (K28Cubic.c1 : ZMod 634939) ≠ 0 := by decide
theorem hpExp634939 : ¬ 634939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634943 : Nat.Prime 634943 := by norm_num
theorem hc1634943 : (K28Cubic.c1 : ZMod 634943) ≠ 0 := by decide
theorem hpExp634943 : ¬ 634943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634969 : Nat.Prime 634969 := by norm_num
theorem hc1634969 : (K28Cubic.c1 : ZMod 634969) ≠ 0 := by decide
theorem hpExp634969 : ¬ 634969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp634979 : Nat.Prime 634979 := by norm_num
theorem hc1634979 : (K28Cubic.c1 : ZMod 634979) ≠ 0 := by decide
theorem hpExp634979 : ¬ 634979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 634979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635039 : Nat.Prime 635039 := by norm_num
theorem hc1635039 : (K28Cubic.c1 : ZMod 635039) ≠ 0 := by decide
theorem hpExp635039 : ¬ 635039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635051 : Nat.Prime 635051 := by norm_num
theorem hc1635051 : (K28Cubic.c1 : ZMod 635051) ≠ 0 := by decide
theorem hpExp635051 : ¬ 635051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635057 : Nat.Prime 635057 := by norm_num
theorem hc1635057 : (K28Cubic.c1 : ZMod 635057) ≠ 0 := by decide
theorem hpExp635057 : ¬ 635057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635087 : Nat.Prime 635087 := by norm_num
theorem hc1635087 : (K28Cubic.c1 : ZMod 635087) ≠ 0 := by decide
theorem hpExp635087 : ¬ 635087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635147 : Nat.Prime 635147 := by norm_num
theorem hc1635147 : (K28Cubic.c1 : ZMod 635147) ≠ 0 := by decide
theorem hpExp635147 : ¬ 635147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635197 : Nat.Prime 635197 := by norm_num
theorem hc1635197 : (K28Cubic.c1 : ZMod 635197) ≠ 0 := by decide
theorem hpExp635197 : ¬ 635197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635203 : Nat.Prime 635203 := by norm_num
theorem hc1635203 : (K28Cubic.c1 : ZMod 635203) ≠ 0 := by decide
theorem hpExp635203 : ¬ 635203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635207 : Nat.Prime 635207 := by norm_num
theorem hc1635207 : (K28Cubic.c1 : ZMod 635207) ≠ 0 := by decide
theorem hpExp635207 : ¬ 635207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635249 : Nat.Prime 635249 := by norm_num
theorem hc1635249 : (K28Cubic.c1 : ZMod 635249) ≠ 0 := by decide
theorem hpExp635249 : ¬ 635249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635263 : Nat.Prime 635263 := by norm_num
theorem hc1635263 : (K28Cubic.c1 : ZMod 635263) ≠ 0 := by decide
theorem hpExp635263 : ¬ 635263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635279 : Nat.Prime 635279 := by norm_num
theorem hc1635279 : (K28Cubic.c1 : ZMod 635279) ≠ 0 := by decide
theorem hpExp635279 : ¬ 635279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635287 : Nat.Prime 635287 := by norm_num
theorem hc1635287 : (K28Cubic.c1 : ZMod 635287) ≠ 0 := by decide
theorem hpExp635287 : ¬ 635287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635291 : Nat.Prime 635291 := by norm_num
theorem hc1635291 : (K28Cubic.c1 : ZMod 635291) ≠ 0 := by decide
theorem hpExp635291 : ¬ 635291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635339 : Nat.Prime 635339 := by norm_num
theorem hc1635339 : (K28Cubic.c1 : ZMod 635339) ≠ 0 := by decide
theorem hpExp635339 : ¬ 635339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635347 : Nat.Prime 635347 := by norm_num
theorem hc1635347 : (K28Cubic.c1 : ZMod 635347) ≠ 0 := by decide
theorem hpExp635347 : ¬ 635347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635351 : Nat.Prime 635351 := by norm_num
theorem hc1635351 : (K28Cubic.c1 : ZMod 635351) ≠ 0 := by decide
theorem hpExp635351 : ¬ 635351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635353 : Nat.Prime 635353 := by norm_num
theorem hc1635353 : (K28Cubic.c1 : ZMod 635353) ≠ 0 := by decide
theorem hpExp635353 : ¬ 635353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635359 : Nat.Prime 635359 := by norm_num
theorem hc1635359 : (K28Cubic.c1 : ZMod 635359) ≠ 0 := by decide
theorem hpExp635359 : ¬ 635359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635363 : Nat.Prime 635363 := by norm_num
theorem hc1635363 : (K28Cubic.c1 : ZMod 635363) ≠ 0 := by decide
theorem hpExp635363 : ¬ 635363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635387 : Nat.Prime 635387 := by norm_num
theorem hc1635387 : (K28Cubic.c1 : ZMod 635387) ≠ 0 := by decide
theorem hpExp635387 : ¬ 635387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635389 : Nat.Prime 635389 := by norm_num
theorem hc1635389 : (K28Cubic.c1 : ZMod 635389) ≠ 0 := by decide
theorem hpExp635389 : ¬ 635389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635413 : Nat.Prime 635413 := by norm_num
theorem hc1635413 : (K28Cubic.c1 : ZMod 635413) ≠ 0 := by decide
theorem hpExp635413 : ¬ 635413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635423 : Nat.Prime 635423 := by norm_num
theorem hc1635423 : (K28Cubic.c1 : ZMod 635423) ≠ 0 := by decide
theorem hpExp635423 : ¬ 635423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635441 : Nat.Prime 635441 := by norm_num
theorem hc1635441 : (K28Cubic.c1 : ZMod 635441) ≠ 0 := by decide
theorem hpExp635441 : ¬ 635441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635449 : Nat.Prime 635449 := by norm_num
theorem hc1635449 : (K28Cubic.c1 : ZMod 635449) ≠ 0 := by decide
theorem hpExp635449 : ¬ 635449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635471 : Nat.Prime 635471 := by norm_num
theorem hc1635471 : (K28Cubic.c1 : ZMod 635471) ≠ 0 := by decide
theorem hpExp635471 : ¬ 635471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635483 : Nat.Prime 635483 := by norm_num
theorem hc1635483 : (K28Cubic.c1 : ZMod 635483) ≠ 0 := by decide
theorem hpExp635483 : ¬ 635483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635507 : Nat.Prime 635507 := by norm_num
theorem hc1635507 : (K28Cubic.c1 : ZMod 635507) ≠ 0 := by decide
theorem hpExp635507 : ¬ 635507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635519 : Nat.Prime 635519 := by norm_num
theorem hc1635519 : (K28Cubic.c1 : ZMod 635519) ≠ 0 := by decide
theorem hpExp635519 : ¬ 635519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635527 : Nat.Prime 635527 := by norm_num
theorem hc1635527 : (K28Cubic.c1 : ZMod 635527) ≠ 0 := by decide
theorem hpExp635527 : ¬ 635527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635533 : Nat.Prime 635533 := by norm_num
theorem hc1635533 : (K28Cubic.c1 : ZMod 635533) ≠ 0 := by decide
theorem hpExp635533 : ¬ 635533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635563 : Nat.Prime 635563 := by norm_num
theorem hc1635563 : (K28Cubic.c1 : ZMod 635563) ≠ 0 := by decide
theorem hpExp635563 : ¬ 635563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635567 : Nat.Prime 635567 := by norm_num
theorem hc1635567 : (K28Cubic.c1 : ZMod 635567) ≠ 0 := by decide
theorem hpExp635567 : ¬ 635567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635599 : Nat.Prime 635599 := by norm_num
theorem hc1635599 : (K28Cubic.c1 : ZMod 635599) ≠ 0 := by decide
theorem hpExp635599 : ¬ 635599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635603 : Nat.Prime 635603 := by norm_num
theorem hc1635603 : (K28Cubic.c1 : ZMod 635603) ≠ 0 := by decide
theorem hpExp635603 : ¬ 635603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635617 : Nat.Prime 635617 := by norm_num
theorem hc1635617 : (K28Cubic.c1 : ZMod 635617) ≠ 0 := by decide
theorem hpExp635617 : ¬ 635617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635639 : Nat.Prime 635639 := by norm_num
theorem hc1635639 : (K28Cubic.c1 : ZMod 635639) ≠ 0 := by decide
theorem hpExp635639 : ¬ 635639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635653 : Nat.Prime 635653 := by norm_num
theorem hc1635653 : (K28Cubic.c1 : ZMod 635653) ≠ 0 := by decide
theorem hpExp635653 : ¬ 635653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635659 : Nat.Prime 635659 := by norm_num
theorem hc1635659 : (K28Cubic.c1 : ZMod 635659) ≠ 0 := by decide
theorem hpExp635659 : ¬ 635659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635689 : Nat.Prime 635689 := by norm_num
theorem hc1635689 : (K28Cubic.c1 : ZMod 635689) ≠ 0 := by decide
theorem hpExp635689 : ¬ 635689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635707 : Nat.Prime 635707 := by norm_num
theorem hc1635707 : (K28Cubic.c1 : ZMod 635707) ≠ 0 := by decide
theorem hpExp635707 : ¬ 635707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635711 : Nat.Prime 635711 := by norm_num
theorem hc1635711 : (K28Cubic.c1 : ZMod 635711) ≠ 0 := by decide
theorem hpExp635711 : ¬ 635711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635729 : Nat.Prime 635729 := by norm_num
theorem hc1635729 : (K28Cubic.c1 : ZMod 635729) ≠ 0 := by decide
theorem hpExp635729 : ¬ 635729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635731 : Nat.Prime 635731 := by norm_num
theorem hc1635731 : (K28Cubic.c1 : ZMod 635731) ≠ 0 := by decide
theorem hpExp635731 : ¬ 635731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635737 : Nat.Prime 635737 := by norm_num
theorem hc1635737 : (K28Cubic.c1 : ZMod 635737) ≠ 0 := by decide
theorem hpExp635737 : ¬ 635737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635777 : Nat.Prime 635777 := by norm_num
theorem hc1635777 : (K28Cubic.c1 : ZMod 635777) ≠ 0 := by decide
theorem hpExp635777 : ¬ 635777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635801 : Nat.Prime 635801 := by norm_num
theorem hc1635801 : (K28Cubic.c1 : ZMod 635801) ≠ 0 := by decide
theorem hpExp635801 : ¬ 635801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635837 : Nat.Prime 635837 := by norm_num
theorem hc1635837 : (K28Cubic.c1 : ZMod 635837) ≠ 0 := by decide
theorem hpExp635837 : ¬ 635837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635867 : Nat.Prime 635867 := by norm_num
theorem hc1635867 : (K28Cubic.c1 : ZMod 635867) ≠ 0 := by decide
theorem hpExp635867 : ¬ 635867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635879 : Nat.Prime 635879 := by norm_num
theorem hc1635879 : (K28Cubic.c1 : ZMod 635879) ≠ 0 := by decide
theorem hpExp635879 : ¬ 635879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635891 : Nat.Prime 635891 := by norm_num
theorem hc1635891 : (K28Cubic.c1 : ZMod 635891) ≠ 0 := by decide
theorem hpExp635891 : ¬ 635891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635917 : Nat.Prime 635917 := by norm_num
theorem hc1635917 : (K28Cubic.c1 : ZMod 635917) ≠ 0 := by decide
theorem hpExp635917 : ¬ 635917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635923 : Nat.Prime 635923 := by norm_num
theorem hc1635923 : (K28Cubic.c1 : ZMod 635923) ≠ 0 := by decide
theorem hpExp635923 : ¬ 635923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635959 : Nat.Prime 635959 := by norm_num
theorem hc1635959 : (K28Cubic.c1 : ZMod 635959) ≠ 0 := by decide
theorem hpExp635959 : ¬ 635959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635969 : Nat.Prime 635969 := by norm_num
theorem hc1635969 : (K28Cubic.c1 : ZMod 635969) ≠ 0 := by decide
theorem hpExp635969 : ¬ 635969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635977 : Nat.Prime 635977 := by norm_num
theorem hc1635977 : (K28Cubic.c1 : ZMod 635977) ≠ 0 := by decide
theorem hpExp635977 : ¬ 635977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp635983 : Nat.Prime 635983 := by norm_num
theorem hc1635983 : (K28Cubic.c1 : ZMod 635983) ≠ 0 := by decide
theorem hpExp635983 : ¬ 635983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 635983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636017 : Nat.Prime 636017 := by norm_num
theorem hc1636017 : (K28Cubic.c1 : ZMod 636017) ≠ 0 := by decide
theorem hpExp636017 : ¬ 636017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636023 : Nat.Prime 636023 := by norm_num
theorem hc1636023 : (K28Cubic.c1 : ZMod 636023) ≠ 0 := by decide
theorem hpExp636023 : ¬ 636023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636059 : Nat.Prime 636059 := by norm_num
theorem hc1636059 : (K28Cubic.c1 : ZMod 636059) ≠ 0 := by decide
theorem hpExp636059 : ¬ 636059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636071 : Nat.Prime 636071 := by norm_num
theorem hc1636071 : (K28Cubic.c1 : ZMod 636071) ≠ 0 := by decide
theorem hpExp636071 : ¬ 636071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636073 : Nat.Prime 636073 := by norm_num
theorem hc1636073 : (K28Cubic.c1 : ZMod 636073) ≠ 0 := by decide
theorem hpExp636073 : ¬ 636073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636107 : Nat.Prime 636107 := by norm_num
theorem hc1636107 : (K28Cubic.c1 : ZMod 636107) ≠ 0 := by decide
theorem hpExp636107 : ¬ 636107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636109 : Nat.Prime 636109 := by norm_num
theorem hc1636109 : (K28Cubic.c1 : ZMod 636109) ≠ 0 := by decide
theorem hpExp636109 : ¬ 636109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636133 : Nat.Prime 636133 := by norm_num
theorem hc1636133 : (K28Cubic.c1 : ZMod 636133) ≠ 0 := by decide
theorem hpExp636133 : ¬ 636133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636137 : Nat.Prime 636137 := by norm_num
theorem hc1636137 : (K28Cubic.c1 : ZMod 636137) ≠ 0 := by decide
theorem hpExp636137 : ¬ 636137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636149 : Nat.Prime 636149 := by norm_num
theorem hc1636149 : (K28Cubic.c1 : ZMod 636149) ≠ 0 := by decide
theorem hpExp636149 : ¬ 636149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636193 : Nat.Prime 636193 := by norm_num
theorem hc1636193 : (K28Cubic.c1 : ZMod 636193) ≠ 0 := by decide
theorem hpExp636193 : ¬ 636193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636217 : Nat.Prime 636217 := by norm_num
theorem hc1636217 : (K28Cubic.c1 : ZMod 636217) ≠ 0 := by decide
theorem hpExp636217 : ¬ 636217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636241 : Nat.Prime 636241 := by norm_num
theorem hc1636241 : (K28Cubic.c1 : ZMod 636241) ≠ 0 := by decide
theorem hpExp636241 : ¬ 636241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636257 : Nat.Prime 636257 := by norm_num
theorem hc1636257 : (K28Cubic.c1 : ZMod 636257) ≠ 0 := by decide
theorem hpExp636257 : ¬ 636257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636263 : Nat.Prime 636263 := by norm_num
theorem hc1636263 : (K28Cubic.c1 : ZMod 636263) ≠ 0 := by decide
theorem hpExp636263 : ¬ 636263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636277 : Nat.Prime 636277 := by norm_num
theorem hc1636277 : (K28Cubic.c1 : ZMod 636277) ≠ 0 := by decide
theorem hpExp636277 : ¬ 636277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636301 : Nat.Prime 636301 := by norm_num
theorem hc1636301 : (K28Cubic.c1 : ZMod 636301) ≠ 0 := by decide
theorem hpExp636301 : ¬ 636301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636313 : Nat.Prime 636313 := by norm_num
theorem hc1636313 : (K28Cubic.c1 : ZMod 636313) ≠ 0 := by decide
theorem hpExp636313 : ¬ 636313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636319 : Nat.Prime 636319 := by norm_num
theorem hc1636319 : (K28Cubic.c1 : ZMod 636319) ≠ 0 := by decide
theorem hpExp636319 : ¬ 636319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636331 : Nat.Prime 636331 := by norm_num
theorem hc1636331 : (K28Cubic.c1 : ZMod 636331) ≠ 0 := by decide
theorem hpExp636331 : ¬ 636331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636343 : Nat.Prime 636343 := by norm_num
theorem hc1636343 : (K28Cubic.c1 : ZMod 636343) ≠ 0 := by decide
theorem hpExp636343 : ¬ 636343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636353 : Nat.Prime 636353 := by norm_num
theorem hc1636353 : (K28Cubic.c1 : ZMod 636353) ≠ 0 := by decide
theorem hpExp636353 : ¬ 636353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636359 : Nat.Prime 636359 := by norm_num
theorem hc1636359 : (K28Cubic.c1 : ZMod 636359) ≠ 0 := by decide
theorem hpExp636359 : ¬ 636359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636407 : Nat.Prime 636407 := by norm_num
theorem hc1636407 : (K28Cubic.c1 : ZMod 636407) ≠ 0 := by decide
theorem hpExp636407 : ¬ 636407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636421 : Nat.Prime 636421 := by norm_num
theorem hc1636421 : (K28Cubic.c1 : ZMod 636421) ≠ 0 := by decide
theorem hpExp636421 : ¬ 636421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636469 : Nat.Prime 636469 := by norm_num
theorem hc1636469 : (K28Cubic.c1 : ZMod 636469) ≠ 0 := by decide
theorem hpExp636469 : ¬ 636469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636473 : Nat.Prime 636473 := by norm_num
theorem hc1636473 : (K28Cubic.c1 : ZMod 636473) ≠ 0 := by decide
theorem hpExp636473 : ¬ 636473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636499 : Nat.Prime 636499 := by norm_num
theorem hc1636499 : (K28Cubic.c1 : ZMod 636499) ≠ 0 := by decide
theorem hpExp636499 : ¬ 636499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636533 : Nat.Prime 636533 := by norm_num
theorem hc1636533 : (K28Cubic.c1 : ZMod 636533) ≠ 0 := by decide
theorem hpExp636533 : ¬ 636533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636541 : Nat.Prime 636541 := by norm_num
theorem hc1636541 : (K28Cubic.c1 : ZMod 636541) ≠ 0 := by decide
theorem hpExp636541 : ¬ 636541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636547 : Nat.Prime 636547 := by norm_num
theorem hc1636547 : (K28Cubic.c1 : ZMod 636547) ≠ 0 := by decide
theorem hpExp636547 : ¬ 636547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636553 : Nat.Prime 636553 := by norm_num
theorem hc1636553 : (K28Cubic.c1 : ZMod 636553) ≠ 0 := by decide
theorem hpExp636553 : ¬ 636553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636563 : Nat.Prime 636563 := by norm_num
theorem hc1636563 : (K28Cubic.c1 : ZMod 636563) ≠ 0 := by decide
theorem hpExp636563 : ¬ 636563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block51456

/-- Raw-root certificates 51456 through 51711; original columns are stored explicitly. -/
def cert51456 : Fin 256 → RootCert := ![
  { original := ⟨51473, by norm_num⟩, p := 633571, hp := Block51456.hp633571, r := 553388, t := 500243, hrt := by decide, hc1 := Block51456.hc1633571, hpExp := Block51456.hpExp633571, ht := by decide },
  { original := ⟨51474, by norm_num⟩, p := 633613, hp := Block51456.hp633613, r := 221514, t := 445904, hrt := by decide, hc1 := Block51456.hc1633613, hpExp := Block51456.hpExp633613, ht := by decide },
  { original := ⟨51475, by norm_num⟩, p := 633629, hp := Block51456.hp633629, r := 338602, t := 141025, hrt := by decide, hc1 := Block51456.hc1633629, hpExp := Block51456.hpExp633629, ht := by decide },
  { original := ⟨51476, by norm_num⟩, p := 633667, hp := Block51456.hp633667, r := 42615, t := 506184, hrt := by decide, hc1 := Block51456.hc1633667, hpExp := Block51456.hpExp633667, ht := by decide },
  { original := ⟨51477, by norm_num⟩, p := 633739, hp := Block51456.hp633739, r := 50484, t := 150571, hrt := by decide, hc1 := Block51456.hc1633739, hpExp := Block51456.hpExp633739, ht := by decide },
  { original := ⟨51478, by norm_num⟩, p := 633739, hp := Block51456.hp633739, r := 92735, t := 232976, hrt := by decide, hc1 := Block51456.hc1633739, hpExp := Block51456.hpExp633739, ht := by decide },
  { original := ⟨51479, by norm_num⟩, p := 633739, hp := Block51456.hp633739, r := 172092, t := 250192, hrt := by decide, hc1 := Block51456.hc1633739, hpExp := Block51456.hpExp633739, ht := by decide },
  { original := ⟨51480, by norm_num⟩, p := 633751, hp := Block51456.hp633751, r := 61171, t := 153642, hrt := by decide, hc1 := Block51456.hc1633751, hpExp := Block51456.hpExp633751, ht := by decide },
  { original := ⟨51481, by norm_num⟩, p := 633751, hp := Block51456.hp633751, r := 200958, t := 454226, hrt := by decide, hc1 := Block51456.hc1633751, hpExp := Block51456.hpExp633751, ht := by decide },
  { original := ⟨51482, by norm_num⟩, p := 633751, hp := Block51456.hp633751, r := 546843, t := 25883, hrt := by decide, hc1 := Block51456.hc1633751, hpExp := Block51456.hpExp633751, ht := by decide },
  { original := ⟨51483, by norm_num⟩, p := 633757, hp := Block51456.hp633757, r := 498839, t := 250486, hrt := by decide, hc1 := Block51456.hc1633757, hpExp := Block51456.hpExp633757, ht := by decide },
  { original := ⟨51484, by norm_num⟩, p := 633767, hp := Block51456.hp633767, r := 68072, t := 414804, hrt := by decide, hc1 := Block51456.hc1633767, hpExp := Block51456.hpExp633767, ht := by decide },
  { original := ⟨51485, by norm_num⟩, p := 633781, hp := Block51456.hp633781, r := 15070, t := 107979, hrt := by decide, hc1 := Block51456.hc1633781, hpExp := Block51456.hpExp633781, ht := by decide },
  { original := ⟨51486, by norm_num⟩, p := 633791, hp := Block51456.hp633791, r := 79053, t := 493176, hrt := by decide, hc1 := Block51456.hc1633791, hpExp := Block51456.hpExp633791, ht := by decide },
  { original := ⟨51487, by norm_num⟩, p := 633793, hp := Block51456.hp633793, r := 457457, t := 4849, hrt := by decide, hc1 := Block51456.hc1633793, hpExp := Block51456.hpExp633793, ht := by decide },
  { original := ⟨51488, by norm_num⟩, p := 633797, hp := Block51456.hp633797, r := 287869, t := 617807, hrt := by decide, hc1 := Block51456.hc1633797, hpExp := Block51456.hpExp633797, ht := by decide },
  { original := ⟨51489, by norm_num⟩, p := 633823, hp := Block51456.hp633823, r := 462424, t := 486103, hrt := by decide, hc1 := Block51456.hc1633823, hpExp := Block51456.hpExp633823, ht := by decide },
  { original := ⟨51490, by norm_num⟩, p := 633833, hp := Block51456.hp633833, r := 502564, t := 513085, hrt := by decide, hc1 := Block51456.hc1633833, hpExp := Block51456.hpExp633833, ht := by decide },
  { original := ⟨51491, by norm_num⟩, p := 633877, hp := Block51456.hp633877, r := 216921, t := 533249, hrt := by decide, hc1 := Block51456.hc1633877, hpExp := Block51456.hpExp633877, ht := by decide },
  { original := ⟨51492, by norm_num⟩, p := 633883, hp := Block51456.hp633883, r := 141517, t := 563436, hrt := by decide, hc1 := Block51456.hc1633883, hpExp := Block51456.hpExp633883, ht := by decide },
  { original := ⟨51493, by norm_num⟩, p := 633883, hp := Block51456.hp633883, r := 305010, t := 181141, hrt := by decide, hc1 := Block51456.hc1633883, hpExp := Block51456.hpExp633883, ht := by decide },
  { original := ⟨51494, by norm_num⟩, p := 633883, hp := Block51456.hp633883, r := 323317, t := 523189, hrt := by decide, hc1 := Block51456.hc1633883, hpExp := Block51456.hpExp633883, ht := by decide },
  { original := ⟨51495, by norm_num⟩, p := 633931, hp := Block51456.hp633931, r := 608222, t := 305415, hrt := by decide, hc1 := Block51456.hc1633931, hpExp := Block51456.hpExp633931, ht := by decide },
  { original := ⟨51496, by norm_num⟩, p := 633937, hp := Block51456.hp633937, r := 81555, t := 213976, hrt := by decide, hc1 := Block51456.hc1633937, hpExp := Block51456.hpExp633937, ht := by decide },
  { original := ⟨51497, by norm_num⟩, p := 633953, hp := Block51456.hp633953, r := 258081, t := 150498, hrt := by decide, hc1 := Block51456.hc1633953, hpExp := Block51456.hpExp633953, ht := by decide },
  { original := ⟨51498, by norm_num⟩, p := 633967, hp := Block51456.hp633967, r := 198870, t := 359760, hrt := by decide, hc1 := Block51456.hc1633967, hpExp := Block51456.hpExp633967, ht := by decide },
  { original := ⟨51499, by norm_num⟩, p := 634013, hp := Block51456.hp634013, r := 383746, t := 602729, hrt := by decide, hc1 := Block51456.hc1634013, hpExp := Block51456.hpExp634013, ht := by decide },
  { original := ⟨51500, by norm_num⟩, p := 634031, hp := Block51456.hp634031, r := 381289, t := 25461, hrt := by decide, hc1 := Block51456.hc1634031, hpExp := Block51456.hpExp634031, ht := by decide },
  { original := ⟨51501, by norm_num⟩, p := 634079, hp := Block51456.hp634079, r := 213703, t := 467029, hrt := by decide, hc1 := Block51456.hc1634079, hpExp := Block51456.hpExp634079, ht := by decide },
  { original := ⟨51502, by norm_num⟩, p := 634079, hp := Block51456.hp634079, r := 305284, t := 319085, hrt := by decide, hc1 := Block51456.hc1634079, hpExp := Block51456.hpExp634079, ht := by decide },
  { original := ⟨51503, by norm_num⟩, p := 634079, hp := Block51456.hp634079, r := 421024, t := 482044, hrt := by decide, hc1 := Block51456.hc1634079, hpExp := Block51456.hpExp634079, ht := by decide },
  { original := ⟨51504, by norm_num⟩, p := 634091, hp := Block51456.hp634091, r := 130662, t := 378193, hrt := by decide, hc1 := Block51456.hc1634091, hpExp := Block51456.hpExp634091, ht := by decide },
  { original := ⟨51505, by norm_num⟩, p := 634097, hp := Block51456.hp634097, r := 405578, t := 208051, hrt := by decide, hc1 := Block51456.hc1634097, hpExp := Block51456.hpExp634097, ht := by decide },
  { original := ⟨51506, by norm_num⟩, p := 634103, hp := Block51456.hp634103, r := 418588, t := 147683, hrt := by decide, hc1 := Block51456.hc1634103, hpExp := Block51456.hpExp634103, ht := by decide },
  { original := ⟨51507, by norm_num⟩, p := 634169, hp := Block51456.hp634169, r := 61542, t := 549474, hrt := by decide, hc1 := Block51456.hc1634169, hpExp := Block51456.hpExp634169, ht := by decide },
  { original := ⟨51508, by norm_num⟩, p := 634177, hp := Block51456.hp634177, r := 400139, t := 400137, hrt := by decide, hc1 := Block51456.hc1634177, hpExp := Block51456.hpExp634177, ht := by decide },
  { original := ⟨51509, by norm_num⟩, p := 634177, hp := Block51456.hp634177, r := 605130, t := 594909, hrt := by decide, hc1 := Block51456.hc1634177, hpExp := Block51456.hpExp634177, ht := by decide },
  { original := ⟨51510, by norm_num⟩, p := 634177, hp := Block51456.hp634177, r := 621491, t := 273308, hrt := by decide, hc1 := Block51456.hc1634177, hpExp := Block51456.hpExp634177, ht := by decide },
  { original := ⟨51511, by norm_num⟩, p := 634181, hp := Block51456.hp634181, r := 386841, t := 281658, hrt := by decide, hc1 := Block51456.hc1634181, hpExp := Block51456.hpExp634181, ht := by decide },
  { original := ⟨51512, by norm_num⟩, p := 634187, hp := Block51456.hp634187, r := 20168, t := 354811, hrt := by decide, hc1 := Block51456.hc1634187, hpExp := Block51456.hpExp634187, ht := by decide },
  { original := ⟨51513, by norm_num⟩, p := 634199, hp := Block51456.hp634199, r := 484661, t := 389620, hrt := by decide, hc1 := Block51456.hc1634199, hpExp := Block51456.hpExp634199, ht := by decide },
  { original := ⟨51514, by norm_num⟩, p := 634223, hp := Block51456.hp634223, r := 76927, t := 62075, hrt := by decide, hc1 := Block51456.hc1634223, hpExp := Block51456.hpExp634223, ht := by decide },
  { original := ⟨51515, by norm_num⟩, p := 634247, hp := Block51456.hp634247, r := 9183, t := 316856, hrt := by decide, hc1 := Block51456.hc1634247, hpExp := Block51456.hpExp634247, ht := by decide },
  { original := ⟨51516, by norm_num⟩, p := 634267, hp := Block51456.hp634267, r := 29880, t := 329777, hrt := by decide, hc1 := Block51456.hc1634267, hpExp := Block51456.hpExp634267, ht := by decide },
  { original := ⟨51517, by norm_num⟩, p := 634273, hp := Block51456.hp634273, r := 401312, t := 569311, hrt := by decide, hc1 := Block51456.hc1634273, hpExp := Block51456.hpExp634273, ht := by decide },
  { original := ⟨51518, by norm_num⟩, p := 634279, hp := Block51456.hp634279, r := 172528, t := 193586, hrt := by decide, hc1 := Block51456.hc1634279, hpExp := Block51456.hpExp634279, ht := by decide },
  { original := ⟨51519, by norm_num⟩, p := 634301, hp := Block51456.hp634301, r := 370148, t := 381309, hrt := by decide, hc1 := Block51456.hc1634301, hpExp := Block51456.hpExp634301, ht := by decide },
  { original := ⟨51520, by norm_num⟩, p := 634301, hp := Block51456.hp634301, r := 433835, t := 190980, hrt := by decide, hc1 := Block51456.hc1634301, hpExp := Block51456.hpExp634301, ht := by decide },
  { original := ⟨51521, by norm_num⟩, p := 634301, hp := Block51456.hp634301, r := 583538, t := 62012, hrt := by decide, hc1 := Block51456.hc1634301, hpExp := Block51456.hpExp634301, ht := by decide },
  { original := ⟨51522, by norm_num⟩, p := 634307, hp := Block51456.hp634307, r := 78829, t := 132710, hrt := by decide, hc1 := Block51456.hc1634307, hpExp := Block51456.hpExp634307, ht := by decide },
  { original := ⟨51523, by norm_num⟩, p := 634307, hp := Block51456.hp634307, r := 271996, t := 549334, hrt := by decide, hc1 := Block51456.hc1634307, hpExp := Block51456.hpExp634307, ht := by decide },
  { original := ⟨51524, by norm_num⟩, p := 634307, hp := Block51456.hp634307, r := 372151, t := 586570, hrt := by decide, hc1 := Block51456.hc1634307, hpExp := Block51456.hpExp634307, ht := by decide },
  { original := ⟨51525, by norm_num⟩, p := 634313, hp := Block51456.hp634313, r := 125063, t := 608524, hrt := by decide, hc1 := Block51456.hc1634313, hpExp := Block51456.hpExp634313, ht := by decide },
  { original := ⟨51526, by norm_num⟩, p := 634313, hp := Block51456.hp634313, r := 263802, t := 124176, hrt := by decide, hc1 := Block51456.hc1634313, hpExp := Block51456.hpExp634313, ht := by decide },
  { original := ⟨51527, by norm_num⟩, p := 634313, hp := Block51456.hp634313, r := 300915, t := 535926, hrt := by decide, hc1 := Block51456.hc1634313, hpExp := Block51456.hpExp634313, ht := by decide },
  { original := ⟨51528, by norm_num⟩, p := 634327, hp := Block51456.hp634327, r := 573856, t := 124595, hrt := by decide, hc1 := Block51456.hc1634327, hpExp := Block51456.hpExp634327, ht := by decide },
  { original := ⟨51529, by norm_num⟩, p := 634331, hp := Block51456.hp634331, r := 237161, t := 121220, hrt := by decide, hc1 := Block51456.hc1634331, hpExp := Block51456.hpExp634331, ht := by decide },
  { original := ⟨51530, by norm_num⟩, p := 634343, hp := Block51456.hp634343, r := 239775, t := 301445, hrt := by decide, hc1 := Block51456.hc1634343, hpExp := Block51456.hpExp634343, ht := by decide },
  { original := ⟨51531, by norm_num⟩, p := 634367, hp := Block51456.hp634367, r := 124663, t := 601235, hrt := by decide, hc1 := Block51456.hc1634367, hpExp := Block51456.hpExp634367, ht := by decide },
  { original := ⟨51532, by norm_num⟩, p := 634367, hp := Block51456.hp634367, r := 251086, t := 192414, hrt := by decide, hc1 := Block51456.hc1634367, hpExp := Block51456.hpExp634367, ht := by decide },
  { original := ⟨51533, by norm_num⟩, p := 634367, hp := Block51456.hp634367, r := 552152, t := 475085, hrt := by decide, hc1 := Block51456.hc1634367, hpExp := Block51456.hpExp634367, ht := by decide },
  { original := ⟨51534, by norm_num⟩, p := 634373, hp := Block51456.hp634373, r := 78249, t := 210592, hrt := by decide, hc1 := Block51456.hc1634373, hpExp := Block51456.hpExp634373, ht := by decide },
  { original := ⟨51535, by norm_num⟩, p := 634373, hp := Block51456.hp634373, r := 304286, t := 585323, hrt := by decide, hc1 := Block51456.hc1634373, hpExp := Block51456.hpExp634373, ht := by decide },
  { original := ⟨51536, by norm_num⟩, p := 634373, hp := Block51456.hp634373, r := 510489, t := 472831, hrt := by decide, hc1 := Block51456.hc1634373, hpExp := Block51456.hpExp634373, ht := by decide },
  { original := ⟨51537, by norm_num⟩, p := 634397, hp := Block51456.hp634397, r := 228645, t := 295670, hrt := by decide, hc1 := Block51456.hc1634397, hpExp := Block51456.hpExp634397, ht := by decide },
  { original := ⟨51538, by norm_num⟩, p := 634397, hp := Block51456.hp634397, r := 356030, t := 569064, hrt := by decide, hc1 := Block51456.hc1634397, hpExp := Block51456.hpExp634397, ht := by decide },
  { original := ⟨51539, by norm_num⟩, p := 634397, hp := Block51456.hp634397, r := 508933, t := 404060, hrt := by decide, hc1 := Block51456.hc1634397, hpExp := Block51456.hpExp634397, ht := by decide },
  { original := ⟨51540, by norm_num⟩, p := 634421, hp := Block51456.hp634421, r := 155598, t := 385982, hrt := by decide, hc1 := Block51456.hc1634421, hpExp := Block51456.hpExp634421, ht := by decide },
  { original := ⟨51541, by norm_num⟩, p := 634471, hp := Block51456.hp634471, r := 18561, t := 30585, hrt := by decide, hc1 := Block51456.hc1634471, hpExp := Block51456.hpExp634471, ht := by decide },
  { original := ⟨51542, by norm_num⟩, p := 634471, hp := Block51456.hp634471, r := 252883, t := 150630, hrt := by decide, hc1 := Block51456.hc1634471, hpExp := Block51456.hpExp634471, ht := by decide },
  { original := ⟨51543, by norm_num⟩, p := 634471, hp := Block51456.hp634471, r := 330859, t := 453256, hrt := by decide, hc1 := Block51456.hc1634471, hpExp := Block51456.hpExp634471, ht := by decide },
  { original := ⟨51544, by norm_num⟩, p := 634499, hp := Block51456.hp634499, r := 32086, t := 177325, hrt := by decide, hc1 := Block51456.hc1634499, hpExp := Block51456.hpExp634499, ht := by decide },
  { original := ⟨51545, by norm_num⟩, p := 634519, hp := Block51456.hp634519, r := 302298, t := 459655, hrt := by decide, hc1 := Block51456.hc1634519, hpExp := Block51456.hpExp634519, ht := by decide },
  { original := ⟨51546, by norm_num⟩, p := 634519, hp := Block51456.hp634519, r := 308012, t := 589243, hrt := by decide, hc1 := Block51456.hc1634519, hpExp := Block51456.hpExp634519, ht := by decide },
  { original := ⟨51547, by norm_num⟩, p := 634519, hp := Block51456.hp634519, r := 318540, t := 220140, hrt := by decide, hc1 := Block51456.hc1634519, hpExp := Block51456.hpExp634519, ht := by decide },
  { original := ⟨51548, by norm_num⟩, p := 634541, hp := Block51456.hp634541, r := 41706, t := 590931, hrt := by decide, hc1 := Block51456.hc1634541, hpExp := Block51456.hpExp634541, ht := by decide },
  { original := ⟨51549, by norm_num⟩, p := 634541, hp := Block51456.hp634541, r := 326014, t := 22044, hrt := by decide, hc1 := Block51456.hc1634541, hpExp := Block51456.hpExp634541, ht := by decide },
  { original := ⟨51550, by norm_num⟩, p := 634541, hp := Block51456.hp634541, r := 550026, t := 21566, hrt := by decide, hc1 := Block51456.hc1634541, hpExp := Block51456.hpExp634541, ht := by decide },
  { original := ⟨51551, by norm_num⟩, p := 634573, hp := Block51456.hp634573, r := 175209, t := 53111, hrt := by decide, hc1 := Block51456.hc1634573, hpExp := Block51456.hpExp634573, ht := by decide },
  { original := ⟨51552, by norm_num⟩, p := 634577, hp := Block51456.hp634577, r := 507151, t := 301860, hrt := by decide, hc1 := Block51456.hc1634577, hpExp := Block51456.hpExp634577, ht := by decide },
  { original := ⟨51553, by norm_num⟩, p := 634597, hp := Block51456.hp634597, r := 123314, t := 38267, hrt := by decide, hc1 := Block51456.hc1634597, hpExp := Block51456.hpExp634597, ht := by decide },
  { original := ⟨51554, by norm_num⟩, p := 634609, hp := Block51456.hp634609, r := 385564, t := 84720, hrt := by decide, hc1 := Block51456.hc1634609, hpExp := Block51456.hpExp634609, ht := by decide },
  { original := ⟨51555, by norm_num⟩, p := 634649, hp := Block51456.hp634649, r := 526994, t := 79613, hrt := by decide, hc1 := Block51456.hc1634649, hpExp := Block51456.hpExp634649, ht := by decide },
  { original := ⟨51556, by norm_num⟩, p := 634651, hp := Block51456.hp634651, r := 127088, t := 311701, hrt := by decide, hc1 := Block51456.hc1634651, hpExp := Block51456.hpExp634651, ht := by decide },
  { original := ⟨51557, by norm_num⟩, p := 634679, hp := Block51456.hp634679, r := 40382, t := 282381, hrt := by decide, hc1 := Block51456.hc1634679, hpExp := Block51456.hpExp634679, ht := by decide },
  { original := ⟨51558, by norm_num⟩, p := 634687, hp := Block51456.hp634687, r := 606507, t := 284224, hrt := by decide, hc1 := Block51456.hc1634687, hpExp := Block51456.hpExp634687, ht := by decide },
  { original := ⟨51559, by norm_num⟩, p := 634703, hp := Block51456.hp634703, r := 259866, t := 494225, hrt := by decide, hc1 := Block51456.hc1634703, hpExp := Block51456.hpExp634703, ht := by decide },
  { original := ⟨51560, by norm_num⟩, p := 634717, hp := Block51456.hp634717, r := 577241, t := 330443, hrt := by decide, hc1 := Block51456.hc1634717, hpExp := Block51456.hpExp634717, ht := by decide },
  { original := ⟨51561, by norm_num⟩, p := 634741, hp := Block51456.hp634741, r := 182732, t := 84264, hrt := by decide, hc1 := Block51456.hc1634741, hpExp := Block51456.hpExp634741, ht := by decide },
  { original := ⟨51562, by norm_num⟩, p := 634741, hp := Block51456.hp634741, r := 473277, t := 301356, hrt := by decide, hc1 := Block51456.hc1634741, hpExp := Block51456.hpExp634741, ht := by decide },
  { original := ⟨51563, by norm_num⟩, p := 634741, hp := Block51456.hp634741, r := 517430, t := 249121, hrt := by decide, hc1 := Block51456.hc1634741, hpExp := Block51456.hpExp634741, ht := by decide },
  { original := ⟨51564, by norm_num⟩, p := 634747, hp := Block51456.hp634747, r := 53186, t := 387234, hrt := by decide, hc1 := Block51456.hc1634747, hpExp := Block51456.hpExp634747, ht := by decide },
  { original := ⟨51565, by norm_num⟩, p := 634747, hp := Block51456.hp634747, r := 308437, t := 60924, hrt := by decide, hc1 := Block51456.hc1634747, hpExp := Block51456.hpExp634747, ht := by decide },
  { original := ⟨51566, by norm_num⟩, p := 634747, hp := Block51456.hp634747, r := 494695, t := 186589, hrt := by decide, hc1 := Block51456.hc1634747, hpExp := Block51456.hpExp634747, ht := by decide },
  { original := ⟨51567, by norm_num⟩, p := 634757, hp := Block51456.hp634757, r := 466396, t := 367399, hrt := by decide, hc1 := Block51456.hc1634757, hpExp := Block51456.hpExp634757, ht := by decide },
  { original := ⟨51568, by norm_num⟩, p := 634759, hp := Block51456.hp634759, r := 440332, t := 134631, hrt := by decide, hc1 := Block51456.hc1634759, hpExp := Block51456.hpExp634759, ht := by decide },
  { original := ⟨51569, by norm_num⟩, p := 634793, hp := Block51456.hp634793, r := 198664, t := 607550, hrt := by decide, hc1 := Block51456.hc1634793, hpExp := Block51456.hpExp634793, ht := by decide },
  { original := ⟨51570, by norm_num⟩, p := 634807, hp := Block51456.hp634807, r := 328023, t := 597653, hrt := by decide, hc1 := Block51456.hc1634807, hpExp := Block51456.hpExp634807, ht := by decide },
  { original := ⟨51571, by norm_num⟩, p := 634807, hp := Block51456.hp634807, r := 423405, t := 574722, hrt := by decide, hc1 := Block51456.hc1634807, hpExp := Block51456.hpExp634807, ht := by decide },
  { original := ⟨51572, by norm_num⟩, p := 634807, hp := Block51456.hp634807, r := 442493, t := 97239, hrt := by decide, hc1 := Block51456.hc1634807, hpExp := Block51456.hpExp634807, ht := by decide },
  { original := ⟨51573, by norm_num⟩, p := 634817, hp := Block51456.hp634817, r := 260290, t := 1673, hrt := by decide, hc1 := Block51456.hc1634817, hpExp := Block51456.hpExp634817, ht := by decide },
  { original := ⟨51574, by norm_num⟩, p := 634841, hp := Block51456.hp634841, r := 240257, t := 551578, hrt := by decide, hc1 := Block51456.hc1634841, hpExp := Block51456.hpExp634841, ht := by decide },
  { original := ⟨51575, by norm_num⟩, p := 634853, hp := Block51456.hp634853, r := 449424, t := 43804, hrt := by decide, hc1 := Block51456.hc1634853, hpExp := Block51456.hpExp634853, ht := by decide },
  { original := ⟨51576, by norm_num⟩, p := 634859, hp := Block51456.hp634859, r := 201165, t := 51843, hrt := by decide, hc1 := Block51456.hc1634859, hpExp := Block51456.hpExp634859, ht := by decide },
  { original := ⟨51577, by norm_num⟩, p := 634861, hp := Block51456.hp634861, r := 206486, t := 243191, hrt := by decide, hc1 := Block51456.hc1634861, hpExp := Block51456.hpExp634861, ht := by decide },
  { original := ⟨51578, by norm_num⟩, p := 634871, hp := Block51456.hp634871, r := 514143, t := 109106, hrt := by decide, hc1 := Block51456.hc1634871, hpExp := Block51456.hpExp634871, ht := by decide },
  { original := ⟨51579, by norm_num⟩, p := 634891, hp := Block51456.hp634891, r := 624762, t := 352521, hrt := by decide, hc1 := Block51456.hc1634891, hpExp := Block51456.hpExp634891, ht := by decide },
  { original := ⟨51580, by norm_num⟩, p := 634903, hp := Block51456.hp634903, r := 306713, t := 409076, hrt := by decide, hc1 := Block51456.hc1634903, hpExp := Block51456.hpExp634903, ht := by decide },
  { original := ⟨51581, by norm_num⟩, p := 634927, hp := Block51456.hp634927, r := 350053, t := 618401, hrt := by decide, hc1 := Block51456.hc1634927, hpExp := Block51456.hpExp634927, ht := by decide },
  { original := ⟨51582, by norm_num⟩, p := 634937, hp := Block51456.hp634937, r := 403823, t := 74875, hrt := by decide, hc1 := Block51456.hc1634937, hpExp := Block51456.hpExp634937, ht := by decide },
  { original := ⟨51583, by norm_num⟩, p := 634939, hp := Block51456.hp634939, r := 563280, t := 293080, hrt := by decide, hc1 := Block51456.hc1634939, hpExp := Block51456.hpExp634939, ht := by decide },
  { original := ⟨51584, by norm_num⟩, p := 634943, hp := Block51456.hp634943, r := 620241, t := 75441, hrt := by decide, hc1 := Block51456.hc1634943, hpExp := Block51456.hpExp634943, ht := by decide },
  { original := ⟨51585, by norm_num⟩, p := 634969, hp := Block51456.hp634969, r := 326435, t := 430051, hrt := by decide, hc1 := Block51456.hc1634969, hpExp := Block51456.hpExp634969, ht := by decide },
  { original := ⟨51586, by norm_num⟩, p := 634979, hp := Block51456.hp634979, r := 221875, t := 48479, hrt := by decide, hc1 := Block51456.hc1634979, hpExp := Block51456.hpExp634979, ht := by decide },
  { original := ⟨51587, by norm_num⟩, p := 634979, hp := Block51456.hp634979, r := 225344, t := 109162, hrt := by decide, hc1 := Block51456.hc1634979, hpExp := Block51456.hpExp634979, ht := by decide },
  { original := ⟨51588, by norm_num⟩, p := 634979, hp := Block51456.hp634979, r := 306956, t := 477338, hrt := by decide, hc1 := Block51456.hc1634979, hpExp := Block51456.hpExp634979, ht := by decide },
  { original := ⟨51589, by norm_num⟩, p := 635039, hp := Block51456.hp635039, r := 398519, t := 361090, hrt := by decide, hc1 := Block51456.hc1635039, hpExp := Block51456.hpExp635039, ht := by decide },
  { original := ⟨51590, by norm_num⟩, p := 635051, hp := Block51456.hp635051, r := 129993, t := 588443, hrt := by decide, hc1 := Block51456.hc1635051, hpExp := Block51456.hpExp635051, ht := by decide },
  { original := ⟨51591, by norm_num⟩, p := 635057, hp := Block51456.hp635057, r := 501844, t := 169642, hrt := by decide, hc1 := Block51456.hc1635057, hpExp := Block51456.hpExp635057, ht := by decide },
  { original := ⟨51592, by norm_num⟩, p := 635087, hp := Block51456.hp635087, r := 519275, t := 230260, hrt := by decide, hc1 := Block51456.hc1635087, hpExp := Block51456.hpExp635087, ht := by decide },
  { original := ⟨51593, by norm_num⟩, p := 635147, hp := Block51456.hp635147, r := 124241, t := 34374, hrt := by decide, hc1 := Block51456.hc1635147, hpExp := Block51456.hpExp635147, ht := by decide },
  { original := ⟨51594, by norm_num⟩, p := 635197, hp := Block51456.hp635197, r := 31771, t := 514503, hrt := by decide, hc1 := Block51456.hc1635197, hpExp := Block51456.hpExp635197, ht := by decide },
  { original := ⟨51595, by norm_num⟩, p := 635197, hp := Block51456.hp635197, r := 82904, t := 630621, hrt := by decide, hc1 := Block51456.hc1635197, hpExp := Block51456.hpExp635197, ht := by decide },
  { original := ⟨51596, by norm_num⟩, p := 635197, hp := Block51456.hp635197, r := 431768, t := 125270, hrt := by decide, hc1 := Block51456.hc1635197, hpExp := Block51456.hpExp635197, ht := by decide },
  { original := ⟨51597, by norm_num⟩, p := 635203, hp := Block51456.hp635203, r := 4853, t := 517783, hrt := by decide, hc1 := Block51456.hc1635203, hpExp := Block51456.hpExp635203, ht := by decide },
  { original := ⟨51598, by norm_num⟩, p := 635207, hp := Block51456.hp635207, r := 493895, t := 68431, hrt := by decide, hc1 := Block51456.hc1635207, hpExp := Block51456.hpExp635207, ht := by decide },
  { original := ⟨51599, by norm_num⟩, p := 635249, hp := Block51456.hp635249, r := 525372, t := 67095, hrt := by decide, hc1 := Block51456.hc1635249, hpExp := Block51456.hpExp635249, ht := by decide },
  { original := ⟨51600, by norm_num⟩, p := 635263, hp := Block51456.hp635263, r := 211454, t := 420335, hrt := by decide, hc1 := Block51456.hc1635263, hpExp := Block51456.hpExp635263, ht := by decide },
  { original := ⟨51601, by norm_num⟩, p := 635279, hp := Block51456.hp635279, r := 73830, t := 192663, hrt := by decide, hc1 := Block51456.hc1635279, hpExp := Block51456.hpExp635279, ht := by decide },
  { original := ⟨51602, by norm_num⟩, p := 635279, hp := Block51456.hp635279, r := 205845, t := 381228, hrt := by decide, hc1 := Block51456.hc1635279, hpExp := Block51456.hpExp635279, ht := by decide },
  { original := ⟨51603, by norm_num⟩, p := 635279, hp := Block51456.hp635279, r := 600122, t := 61388, hrt := by decide, hc1 := Block51456.hc1635279, hpExp := Block51456.hpExp635279, ht := by decide },
  { original := ⟨51604, by norm_num⟩, p := 635287, hp := Block51456.hp635287, r := 241739, t := 427911, hrt := by decide, hc1 := Block51456.hc1635287, hpExp := Block51456.hpExp635287, ht := by decide },
  { original := ⟨51605, by norm_num⟩, p := 635287, hp := Block51456.hp635287, r := 443446, t := 146644, hrt := by decide, hc1 := Block51456.hc1635287, hpExp := Block51456.hpExp635287, ht := by decide },
  { original := ⟨51606, by norm_num⟩, p := 635287, hp := Block51456.hp635287, r := 463678, t := 60732, hrt := by decide, hc1 := Block51456.hc1635287, hpExp := Block51456.hpExp635287, ht := by decide },
  { original := ⟨51607, by norm_num⟩, p := 635291, hp := Block51456.hp635291, r := 560134, t := 374763, hrt := by decide, hc1 := Block51456.hc1635291, hpExp := Block51456.hpExp635291, ht := by decide },
  { original := ⟨51608, by norm_num⟩, p := 635339, hp := Block51456.hp635339, r := 238134, t := 447831, hrt := by decide, hc1 := Block51456.hc1635339, hpExp := Block51456.hpExp635339, ht := by decide },
  { original := ⟨51609, by norm_num⟩, p := 635347, hp := Block51456.hp635347, r := 123732, t := 179266, hrt := by decide, hc1 := Block51456.hc1635347, hpExp := Block51456.hpExp635347, ht := by decide },
  { original := ⟨51610, by norm_num⟩, p := 635347, hp := Block51456.hp635347, r := 370804, t := 221536, hrt := by decide, hc1 := Block51456.hc1635347, hpExp := Block51456.hpExp635347, ht := by decide },
  { original := ⟨51611, by norm_num⟩, p := 635347, hp := Block51456.hp635347, r := 564022, t := 234545, hrt := by decide, hc1 := Block51456.hc1635347, hpExp := Block51456.hpExp635347, ht := by decide },
  { original := ⟨51612, by norm_num⟩, p := 635351, hp := Block51456.hp635351, r := 461905, t := 612889, hrt := by decide, hc1 := Block51456.hc1635351, hpExp := Block51456.hpExp635351, ht := by decide },
  { original := ⟨51613, by norm_num⟩, p := 635353, hp := Block51456.hp635353, r := 225385, t := 377919, hrt := by decide, hc1 := Block51456.hc1635353, hpExp := Block51456.hpExp635353, ht := by decide },
  { original := ⟨51614, by norm_num⟩, p := 635359, hp := Block51456.hp635359, r := 619222, t := 539637, hrt := by decide, hc1 := Block51456.hc1635359, hpExp := Block51456.hpExp635359, ht := by decide },
  { original := ⟨51615, by norm_num⟩, p := 635363, hp := Block51456.hp635363, r := 95728, t := 96425, hrt := by decide, hc1 := Block51456.hc1635363, hpExp := Block51456.hpExp635363, ht := by decide },
  { original := ⟨51616, by norm_num⟩, p := 635363, hp := Block51456.hp635363, r := 97621, t := 592220, hrt := by decide, hc1 := Block51456.hc1635363, hpExp := Block51456.hpExp635363, ht := by decide },
  { original := ⟨51617, by norm_num⟩, p := 635363, hp := Block51456.hp635363, r := 503478, t := 582081, hrt := by decide, hc1 := Block51456.hc1635363, hpExp := Block51456.hpExp635363, ht := by decide },
  { original := ⟨51618, by norm_num⟩, p := 635387, hp := Block51456.hp635387, r := 36817, t := 459643, hrt := by decide, hc1 := Block51456.hc1635387, hpExp := Block51456.hpExp635387, ht := by decide },
  { original := ⟨51619, by norm_num⟩, p := 635389, hp := Block51456.hp635389, r := 61034, t := 185261, hrt := by decide, hc1 := Block51456.hc1635389, hpExp := Block51456.hpExp635389, ht := by decide },
  { original := ⟨51620, by norm_num⟩, p := 635389, hp := Block51456.hp635389, r := 112938, t := 293492, hrt := by decide, hc1 := Block51456.hc1635389, hpExp := Block51456.hpExp635389, ht := by decide },
  { original := ⟨51621, by norm_num⟩, p := 635389, hp := Block51456.hp635389, r := 537496, t := 156636, hrt := by decide, hc1 := Block51456.hc1635389, hpExp := Block51456.hpExp635389, ht := by decide },
  { original := ⟨51622, by norm_num⟩, p := 635413, hp := Block51456.hp635413, r := 435095, t := 495602, hrt := by decide, hc1 := Block51456.hc1635413, hpExp := Block51456.hpExp635413, ht := by decide },
  { original := ⟨51623, by norm_num⟩, p := 635423, hp := Block51456.hp635423, r := 353235, t := 371562, hrt := by decide, hc1 := Block51456.hc1635423, hpExp := Block51456.hpExp635423, ht := by decide },
  { original := ⟨51624, by norm_num⟩, p := 635441, hp := Block51456.hp635441, r := 364195, t := 145050, hrt := by decide, hc1 := Block51456.hc1635441, hpExp := Block51456.hpExp635441, ht := by decide },
  { original := ⟨51625, by norm_num⟩, p := 635441, hp := Block51456.hp635441, r := 553921, t := 415958, hrt := by decide, hc1 := Block51456.hc1635441, hpExp := Block51456.hpExp635441, ht := by decide },
  { original := ⟨51626, by norm_num⟩, p := 635441, hp := Block51456.hp635441, r := 615112, t := 74433, hrt := by decide, hc1 := Block51456.hc1635441, hpExp := Block51456.hpExp635441, ht := by decide },
  { original := ⟨51627, by norm_num⟩, p := 635449, hp := Block51456.hp635449, r := 259681, t := 374161, hrt := by decide, hc1 := Block51456.hc1635449, hpExp := Block51456.hpExp635449, ht := by decide },
  { original := ⟨51628, by norm_num⟩, p := 635449, hp := Block51456.hp635449, r := 386532, t := 124776, hrt := by decide, hc1 := Block51456.hc1635449, hpExp := Block51456.hpExp635449, ht := by decide },
  { original := ⟨51629, by norm_num⟩, p := 635449, hp := Block51456.hp635449, r := 565664, t := 136512, hrt := by decide, hc1 := Block51456.hc1635449, hpExp := Block51456.hpExp635449, ht := by decide },
  { original := ⟨51630, by norm_num⟩, p := 635471, hp := Block51456.hp635471, r := 279993, t := 477404, hrt := by decide, hc1 := Block51456.hc1635471, hpExp := Block51456.hpExp635471, ht := by decide },
  { original := ⟨51631, by norm_num⟩, p := 635483, hp := Block51456.hp635483, r := 95270, t := 175448, hrt := by decide, hc1 := Block51456.hc1635483, hpExp := Block51456.hpExp635483, ht := by decide },
  { original := ⟨51632, by norm_num⟩, p := 635483, hp := Block51456.hp635483, r := 107943, t := 473185, hrt := by decide, hc1 := Block51456.hc1635483, hpExp := Block51456.hpExp635483, ht := by decide },
  { original := ⟨51633, by norm_num⟩, p := 635483, hp := Block51456.hp635483, r := 272453, t := 622333, hrt := by decide, hc1 := Block51456.hc1635483, hpExp := Block51456.hpExp635483, ht := by decide },
  { original := ⟨51634, by norm_num⟩, p := 635507, hp := Block51456.hp635507, r := 214177, t := 366186, hrt := by decide, hc1 := Block51456.hc1635507, hpExp := Block51456.hpExp635507, ht := by decide },
  { original := ⟨51635, by norm_num⟩, p := 635507, hp := Block51456.hp635507, r := 470123, t := 594012, hrt := by decide, hc1 := Block51456.hc1635507, hpExp := Block51456.hpExp635507, ht := by decide },
  { original := ⟨51636, by norm_num⟩, p := 635507, hp := Block51456.hp635507, r := 526868, t := 310816, hrt := by decide, hc1 := Block51456.hc1635507, hpExp := Block51456.hpExp635507, ht := by decide },
  { original := ⟨51637, by norm_num⟩, p := 635519, hp := Block51456.hp635519, r := 402695, t := 93249, hrt := by decide, hc1 := Block51456.hc1635519, hpExp := Block51456.hpExp635519, ht := by decide },
  { original := ⟨51638, by norm_num⟩, p := 635527, hp := Block51456.hp635527, r := 133869, t := 200877, hrt := by decide, hc1 := Block51456.hc1635527, hpExp := Block51456.hpExp635527, ht := by decide },
  { original := ⟨51639, by norm_num⟩, p := 635533, hp := Block51456.hp635533, r := 130408, t := 152164, hrt := by decide, hc1 := Block51456.hc1635533, hpExp := Block51456.hpExp635533, ht := by decide },
  { original := ⟨51640, by norm_num⟩, p := 635563, hp := Block51456.hp635563, r := 508428, t := 583929, hrt := by decide, hc1 := Block51456.hc1635563, hpExp := Block51456.hpExp635563, ht := by decide },
  { original := ⟨51641, by norm_num⟩, p := 635567, hp := Block51456.hp635567, r := 11405, t := 141955, hrt := by decide, hc1 := Block51456.hc1635567, hpExp := Block51456.hpExp635567, ht := by decide },
  { original := ⟨51642, by norm_num⟩, p := 635567, hp := Block51456.hp635567, r := 201141, t := 212129, hrt := by decide, hc1 := Block51456.hc1635567, hpExp := Block51456.hpExp635567, ht := by decide },
  { original := ⟨51643, by norm_num⟩, p := 635567, hp := Block51456.hp635567, r := 216323, t := 281483, hrt := by decide, hc1 := Block51456.hc1635567, hpExp := Block51456.hpExp635567, ht := by decide },
  { original := ⟨51644, by norm_num⟩, p := 635599, hp := Block51456.hp635599, r := 184505, t := 583931, hrt := by decide, hc1 := Block51456.hc1635599, hpExp := Block51456.hpExp635599, ht := by decide },
  { original := ⟨51645, by norm_num⟩, p := 635599, hp := Block51456.hp635599, r := 375651, t := 84572, hrt := by decide, hc1 := Block51456.hc1635599, hpExp := Block51456.hpExp635599, ht := by decide },
  { original := ⟨51646, by norm_num⟩, p := 635599, hp := Block51456.hp635599, r := 378147, t := 602695, hrt := by decide, hc1 := Block51456.hc1635599, hpExp := Block51456.hpExp635599, ht := by decide },
  { original := ⟨51647, by norm_num⟩, p := 635603, hp := Block51456.hp635603, r := 570060, t := 420783, hrt := by decide, hc1 := Block51456.hc1635603, hpExp := Block51456.hpExp635603, ht := by decide },
  { original := ⟨51648, by norm_num⟩, p := 635617, hp := Block51456.hp635617, r := 40801, t := 270484, hrt := by decide, hc1 := Block51456.hc1635617, hpExp := Block51456.hpExp635617, ht := by decide },
  { original := ⟨51649, by norm_num⟩, p := 635617, hp := Block51456.hp635617, r := 98013, t := 430143, hrt := by decide, hc1 := Block51456.hc1635617, hpExp := Block51456.hpExp635617, ht := by decide },
  { original := ⟨51650, by norm_num⟩, p := 635617, hp := Block51456.hp635617, r := 596729, t := 570607, hrt := by decide, hc1 := Block51456.hc1635617, hpExp := Block51456.hpExp635617, ht := by decide },
  { original := ⟨51651, by norm_num⟩, p := 635639, hp := Block51456.hp635639, r := 526402, t := 313855, hrt := by decide, hc1 := Block51456.hc1635639, hpExp := Block51456.hpExp635639, ht := by decide },
  { original := ⟨51652, by norm_num⟩, p := 635653, hp := Block51456.hp635653, r := 436450, t := 48474, hrt := by decide, hc1 := Block51456.hc1635653, hpExp := Block51456.hpExp635653, ht := by decide },
  { original := ⟨51653, by norm_num⟩, p := 635659, hp := Block51456.hp635659, r := 84355, t := 251570, hrt := by decide, hc1 := Block51456.hc1635659, hpExp := Block51456.hpExp635659, ht := by decide },
  { original := ⟨51654, by norm_num⟩, p := 635689, hp := Block51456.hp635689, r := 621284, t := 557523, hrt := by decide, hc1 := Block51456.hc1635689, hpExp := Block51456.hpExp635689, ht := by decide },
  { original := ⟨51655, by norm_num⟩, p := 635707, hp := Block51456.hp635707, r := 140907, t := 291532, hrt := by decide, hc1 := Block51456.hc1635707, hpExp := Block51456.hpExp635707, ht := by decide },
  { original := ⟨51656, by norm_num⟩, p := 635711, hp := Block51456.hp635711, r := 119195, t := 553307, hrt := by decide, hc1 := Block51456.hc1635711, hpExp := Block51456.hpExp635711, ht := by decide },
  { original := ⟨51657, by norm_num⟩, p := 635711, hp := Block51456.hp635711, r := 314726, t := 410304, hrt := by decide, hc1 := Block51456.hc1635711, hpExp := Block51456.hpExp635711, ht := by decide },
  { original := ⟨51658, by norm_num⟩, p := 635711, hp := Block51456.hp635711, r := 633080, t := 307811, hrt := by decide, hc1 := Block51456.hc1635711, hpExp := Block51456.hpExp635711, ht := by decide },
  { original := ⟨51659, by norm_num⟩, p := 635729, hp := Block51456.hp635729, r := 163666, t := 452843, hrt := by decide, hc1 := Block51456.hc1635729, hpExp := Block51456.hpExp635729, ht := by decide },
  { original := ⟨51660, by norm_num⟩, p := 635731, hp := Block51456.hp635731, r := 520868, t := 345032, hrt := by decide, hc1 := Block51456.hc1635731, hpExp := Block51456.hpExp635731, ht := by decide },
  { original := ⟨51661, by norm_num⟩, p := 635737, hp := Block51456.hp635737, r := 371357, t := 40594, hrt := by decide, hc1 := Block51456.hc1635737, hpExp := Block51456.hpExp635737, ht := by decide },
  { original := ⟨51662, by norm_num⟩, p := 635737, hp := Block51456.hp635737, r := 429265, t := 474620, hrt := by decide, hc1 := Block51456.hc1635737, hpExp := Block51456.hpExp635737, ht := by decide },
  { original := ⟨51663, by norm_num⟩, p := 635737, hp := Block51456.hp635737, r := 462960, t := 120523, hrt := by decide, hc1 := Block51456.hc1635737, hpExp := Block51456.hpExp635737, ht := by decide },
  { original := ⟨51664, by norm_num⟩, p := 635777, hp := Block51456.hp635777, r := 305365, t := 297871, hrt := by decide, hc1 := Block51456.hc1635777, hpExp := Block51456.hpExp635777, ht := by decide },
  { original := ⟨51665, by norm_num⟩, p := 635801, hp := Block51456.hp635801, r := 242925, t := 584242, hrt := by decide, hc1 := Block51456.hc1635801, hpExp := Block51456.hpExp635801, ht := by decide },
  { original := ⟨51666, by norm_num⟩, p := 635837, hp := Block51456.hp635837, r := 32594, t := 230210, hrt := by decide, hc1 := Block51456.hc1635837, hpExp := Block51456.hpExp635837, ht := by decide },
  { original := ⟨51667, by norm_num⟩, p := 635837, hp := Block51456.hp635837, r := 222034, t := 277264, hrt := by decide, hc1 := Block51456.hc1635837, hpExp := Block51456.hpExp635837, ht := by decide },
  { original := ⟨51668, by norm_num⟩, p := 635837, hp := Block51456.hp635837, r := 448007, t := 128363, hrt := by decide, hc1 := Block51456.hc1635837, hpExp := Block51456.hpExp635837, ht := by decide },
  { original := ⟨51669, by norm_num⟩, p := 635867, hp := Block51456.hp635867, r := 355820, t := 260187, hrt := by decide, hc1 := Block51456.hc1635867, hpExp := Block51456.hpExp635867, ht := by decide },
  { original := ⟨51670, by norm_num⟩, p := 635879, hp := Block51456.hp635879, r := 519729, t := 105799, hrt := by decide, hc1 := Block51456.hc1635879, hpExp := Block51456.hpExp635879, ht := by decide },
  { original := ⟨51671, by norm_num⟩, p := 635891, hp := Block51456.hp635891, r := 16173, t := 629326, hrt := by decide, hc1 := Block51456.hc1635891, hpExp := Block51456.hpExp635891, ht := by decide },
  { original := ⟨51672, by norm_num⟩, p := 635917, hp := Block51456.hp635917, r := 143374, t := 166813, hrt := by decide, hc1 := Block51456.hc1635917, hpExp := Block51456.hpExp635917, ht := by decide },
  { original := ⟨51673, by norm_num⟩, p := 635917, hp := Block51456.hp635917, r := 205374, t := 304986, hrt := by decide, hc1 := Block51456.hc1635917, hpExp := Block51456.hpExp635917, ht := by decide },
  { original := ⟨51674, by norm_num⟩, p := 635917, hp := Block51456.hp635917, r := 210431, t := 164118, hrt := by decide, hc1 := Block51456.hc1635917, hpExp := Block51456.hpExp635917, ht := by decide },
  { original := ⟨51675, by norm_num⟩, p := 635923, hp := Block51456.hp635923, r := 412111, t := 452092, hrt := by decide, hc1 := Block51456.hc1635923, hpExp := Block51456.hpExp635923, ht := by decide },
  { original := ⟨51676, by norm_num⟩, p := 635959, hp := Block51456.hp635959, r := 238403, t := 312443, hrt := by decide, hc1 := Block51456.hc1635959, hpExp := Block51456.hpExp635959, ht := by decide },
  { original := ⟨51677, by norm_num⟩, p := 635969, hp := Block51456.hp635969, r := 226157, t := 145841, hrt := by decide, hc1 := Block51456.hc1635969, hpExp := Block51456.hpExp635969, ht := by decide },
  { original := ⟨51678, by norm_num⟩, p := 635977, hp := Block51456.hp635977, r := 189960, t := 384894, hrt := by decide, hc1 := Block51456.hc1635977, hpExp := Block51456.hpExp635977, ht := by decide },
  { original := ⟨51679, by norm_num⟩, p := 635977, hp := Block51456.hp635977, r := 242072, t := 517032, hrt := by decide, hc1 := Block51456.hc1635977, hpExp := Block51456.hpExp635977, ht := by decide },
  { original := ⟨51680, by norm_num⟩, p := 635977, hp := Block51456.hp635977, r := 498038, t := 370028, hrt := by decide, hc1 := Block51456.hc1635977, hpExp := Block51456.hpExp635977, ht := by decide },
  { original := ⟨51681, by norm_num⟩, p := 635983, hp := Block51456.hp635983, r := 221086, t := 403526, hrt := by decide, hc1 := Block51456.hc1635983, hpExp := Block51456.hpExp635983, ht := by decide },
  { original := ⟨51682, by norm_num⟩, p := 635983, hp := Block51456.hp635983, r := 356355, t := 338635, hrt := by decide, hc1 := Block51456.hc1635983, hpExp := Block51456.hpExp635983, ht := by decide },
  { original := ⟨51683, by norm_num⟩, p := 635983, hp := Block51456.hp635983, r := 489445, t := 529805, hrt := by decide, hc1 := Block51456.hc1635983, hpExp := Block51456.hpExp635983, ht := by decide },
  { original := ⟨51684, by norm_num⟩, p := 636017, hp := Block51456.hp636017, r := 57735, t := 371784, hrt := by decide, hc1 := Block51456.hc1636017, hpExp := Block51456.hpExp636017, ht := by decide },
  { original := ⟨51685, by norm_num⟩, p := 636023, hp := Block51456.hp636023, r := 431270, t := 396214, hrt := by decide, hc1 := Block51456.hc1636023, hpExp := Block51456.hpExp636023, ht := by decide },
  { original := ⟨51686, by norm_num⟩, p := 636023, hp := Block51456.hp636023, r := 470799, t := 210942, hrt := by decide, hc1 := Block51456.hc1636023, hpExp := Block51456.hpExp636023, ht := by decide },
  { original := ⟨51687, by norm_num⟩, p := 636023, hp := Block51456.hp636023, r := 587295, t := 28867, hrt := by decide, hc1 := Block51456.hc1636023, hpExp := Block51456.hpExp636023, ht := by decide },
  { original := ⟨51688, by norm_num⟩, p := 636059, hp := Block51456.hp636059, r := 318133, t := 73909, hrt := by decide, hc1 := Block51456.hc1636059, hpExp := Block51456.hpExp636059, ht := by decide },
  { original := ⟨51689, by norm_num⟩, p := 636071, hp := Block51456.hp636071, r := 381096, t := 2997, hrt := by decide, hc1 := Block51456.hc1636071, hpExp := Block51456.hpExp636071, ht := by decide },
  { original := ⟨51690, by norm_num⟩, p := 636073, hp := Block51456.hp636073, r := 274606, t := 59654, hrt := by decide, hc1 := Block51456.hc1636073, hpExp := Block51456.hpExp636073, ht := by decide },
  { original := ⟨51691, by norm_num⟩, p := 636107, hp := Block51456.hp636107, r := 531850, t := 410167, hrt := by decide, hc1 := Block51456.hc1636107, hpExp := Block51456.hpExp636107, ht := by decide },
  { original := ⟨51692, by norm_num⟩, p := 636109, hp := Block51456.hp636109, r := 124854, t := 363250, hrt := by decide, hc1 := Block51456.hc1636109, hpExp := Block51456.hpExp636109, ht := by decide },
  { original := ⟨51693, by norm_num⟩, p := 636133, hp := Block51456.hp636133, r := 169288, t := 104756, hrt := by decide, hc1 := Block51456.hc1636133, hpExp := Block51456.hpExp636133, ht := by decide },
  { original := ⟨51694, by norm_num⟩, p := 636137, hp := Block51456.hp636137, r := 132043, t := 414271, hrt := by decide, hc1 := Block51456.hc1636137, hpExp := Block51456.hpExp636137, ht := by decide },
  { original := ⟨51695, by norm_num⟩, p := 636137, hp := Block51456.hp636137, r := 467014, t := 505896, hrt := by decide, hc1 := Block51456.hc1636137, hpExp := Block51456.hpExp636137, ht := by decide },
  { original := ⟨51696, by norm_num⟩, p := 636137, hp := Block51456.hp636137, r := 604699, t := 352107, hrt := by decide, hc1 := Block51456.hc1636137, hpExp := Block51456.hpExp636137, ht := by decide },
  { original := ⟨51697, by norm_num⟩, p := 636149, hp := Block51456.hp636149, r := 473171, t := 408593, hrt := by decide, hc1 := Block51456.hc1636149, hpExp := Block51456.hpExp636149, ht := by decide },
  { original := ⟨51698, by norm_num⟩, p := 636193, hp := Block51456.hp636193, r := 597600, t := 480889, hrt := by decide, hc1 := Block51456.hc1636193, hpExp := Block51456.hpExp636193, ht := by decide },
  { original := ⟨51699, by norm_num⟩, p := 636217, hp := Block51456.hp636217, r := 83978, t := 329911, hrt := by decide, hc1 := Block51456.hc1636217, hpExp := Block51456.hpExp636217, ht := by decide },
  { original := ⟨51700, by norm_num⟩, p := 636217, hp := Block51456.hp636217, r := 176403, t := 357334, hrt := by decide, hc1 := Block51456.hc1636217, hpExp := Block51456.hpExp636217, ht := by decide },
  { original := ⟨51701, by norm_num⟩, p := 636217, hp := Block51456.hp636217, r := 270436, t := 585189, hrt := by decide, hc1 := Block51456.hc1636217, hpExp := Block51456.hpExp636217, ht := by decide },
  { original := ⟨51702, by norm_num⟩, p := 636241, hp := Block51456.hp636241, r := 312824, t := 200430, hrt := by decide, hc1 := Block51456.hc1636241, hpExp := Block51456.hpExp636241, ht := by decide },
  { original := ⟨51703, by norm_num⟩, p := 636257, hp := Block51456.hp636257, r := 424922, t := 416704, hrt := by decide, hc1 := Block51456.hc1636257, hpExp := Block51456.hpExp636257, ht := by decide },
  { original := ⟨51704, by norm_num⟩, p := 636263, hp := Block51456.hp636263, r := 93078, t := 343397, hrt := by decide, hc1 := Block51456.hc1636263, hpExp := Block51456.hpExp636263, ht := by decide },
  { original := ⟨51705, by norm_num⟩, p := 636263, hp := Block51456.hp636263, r := 390127, t := 400725, hrt := by decide, hc1 := Block51456.hc1636263, hpExp := Block51456.hpExp636263, ht := by decide },
  { original := ⟨51706, by norm_num⟩, p := 636263, hp := Block51456.hp636263, r := 543642, t := 528404, hrt := by decide, hc1 := Block51456.hc1636263, hpExp := Block51456.hpExp636263, ht := by decide },
  { original := ⟨51707, by norm_num⟩, p := 636277, hp := Block51456.hp636277, r := 235245, t := 562973, hrt := by decide, hc1 := Block51456.hc1636277, hpExp := Block51456.hpExp636277, ht := by decide },
  { original := ⟨51708, by norm_num⟩, p := 636301, hp := Block51456.hp636301, r := 212947, t := 201432, hrt := by decide, hc1 := Block51456.hc1636301, hpExp := Block51456.hpExp636301, ht := by decide },
  { original := ⟨51709, by norm_num⟩, p := 636313, hp := Block51456.hp636313, r := 381917, t := 191456, hrt := by decide, hc1 := Block51456.hc1636313, hpExp := Block51456.hpExp636313, ht := by decide },
  { original := ⟨51710, by norm_num⟩, p := 636319, hp := Block51456.hp636319, r := 194224, t := 16870, hrt := by decide, hc1 := Block51456.hc1636319, hpExp := Block51456.hpExp636319, ht := by decide },
  { original := ⟨51711, by norm_num⟩, p := 636331, hp := Block51456.hp636331, r := 257415, t := 606305, hrt := by decide, hc1 := Block51456.hc1636331, hpExp := Block51456.hpExp636331, ht := by decide },
  { original := ⟨51712, by norm_num⟩, p := 636343, hp := Block51456.hp636343, r := 247330, t := 129495, hrt := by decide, hc1 := Block51456.hc1636343, hpExp := Block51456.hpExp636343, ht := by decide },
  { original := ⟨51713, by norm_num⟩, p := 636353, hp := Block51456.hp636353, r := 383898, t := 99297, hrt := by decide, hc1 := Block51456.hc1636353, hpExp := Block51456.hpExp636353, ht := by decide },
  { original := ⟨51714, by norm_num⟩, p := 636359, hp := Block51456.hp636359, r := 135202, t := 149925, hrt := by decide, hc1 := Block51456.hc1636359, hpExp := Block51456.hpExp636359, ht := by decide },
  { original := ⟨51715, by norm_num⟩, p := 636407, hp := Block51456.hp636407, r := 56443, t := 474947, hrt := by decide, hc1 := Block51456.hc1636407, hpExp := Block51456.hpExp636407, ht := by decide },
  { original := ⟨51716, by norm_num⟩, p := 636407, hp := Block51456.hp636407, r := 164296, t := 587147, hrt := by decide, hc1 := Block51456.hc1636407, hpExp := Block51456.hpExp636407, ht := by decide },
  { original := ⟨51717, by norm_num⟩, p := 636407, hp := Block51456.hp636407, r := 616016, t := 210720, hrt := by decide, hc1 := Block51456.hc1636407, hpExp := Block51456.hpExp636407, ht := by decide },
  { original := ⟨51718, by norm_num⟩, p := 636421, hp := Block51456.hp636421, r := 511512, t := 195494, hrt := by decide, hc1 := Block51456.hc1636421, hpExp := Block51456.hpExp636421, ht := by decide },
  { original := ⟨51719, by norm_num⟩, p := 636469, hp := Block51456.hp636469, r := 218802, t := 105233, hrt := by decide, hc1 := Block51456.hc1636469, hpExp := Block51456.hpExp636469, ht := by decide },
  { original := ⟨51720, by norm_num⟩, p := 636473, hp := Block51456.hp636473, r := 172882, t := 498847, hrt := by decide, hc1 := Block51456.hc1636473, hpExp := Block51456.hpExp636473, ht := by decide },
  { original := ⟨51721, by norm_num⟩, p := 636499, hp := Block51456.hp636499, r := 38356, t := 497511, hrt := by decide, hc1 := Block51456.hc1636499, hpExp := Block51456.hpExp636499, ht := by decide },
  { original := ⟨51722, by norm_num⟩, p := 636533, hp := Block51456.hp636533, r := 499203, t := 214430, hrt := by decide, hc1 := Block51456.hc1636533, hpExp := Block51456.hpExp636533, ht := by decide },
  { original := ⟨51723, by norm_num⟩, p := 636541, hp := Block51456.hp636541, r := 598852, t := 346124, hrt := by decide, hc1 := Block51456.hc1636541, hpExp := Block51456.hpExp636541, ht := by decide },
  { original := ⟨51724, by norm_num⟩, p := 636547, hp := Block51456.hp636547, r := 13733, t := 466723, hrt := by decide, hc1 := Block51456.hc1636547, hpExp := Block51456.hpExp636547, ht := by decide },
  { original := ⟨51725, by norm_num⟩, p := 636547, hp := Block51456.hp636547, r := 70143, t := 519446, hrt := by decide, hc1 := Block51456.hc1636547, hpExp := Block51456.hpExp636547, ht := by decide },
  { original := ⟨51726, by norm_num⟩, p := 636547, hp := Block51456.hp636547, r := 391565, t := 286925, hrt := by decide, hc1 := Block51456.hc1636547, hpExp := Block51456.hpExp636547, ht := by decide },
  { original := ⟨51727, by norm_num⟩, p := 636553, hp := Block51456.hp636553, r := 477503, t := 152270, hrt := by decide, hc1 := Block51456.hc1636553, hpExp := Block51456.hpExp636553, ht := by decide },
  { original := ⟨51728, by norm_num⟩, p := 636563, hp := Block51456.hp636563, r := 439007, t := 162306, hrt := by decide, hc1 := Block51456.hc1636563, hpExp := Block51456.hpExp636563, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime51456 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert51456 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert51456_original : CertSeq 51456 cert51456 := by intro i; fin_cases i <;> rfl

theorem cert51456_rawRoot (i : Fin 256) : rawEval (cert51456 i).p (cert51456 i).r = 0 := by
  exact cert_rawRoot (cert51456 i)

@[simp] theorem prime51456_absNorm (i : Fin 256) :
    (prime51456 i).asIdeal.absNorm = (cert51456 i).p := by
  simp [prime51456]

@[simp] theorem prime51456_inertiaDeg (i : Fin 256) :
    (prime51456 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime51456]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert51456_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert51456_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51456_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51456_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
