import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block17408
theorem hp192571 : Nat.Prime 192571 := by norm_num
theorem hc1192571 : (K28Cubic.c1 : ZMod 192571) ≠ 0 := by decide
theorem hpExp192571 : ¬ 192571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192583 : Nat.Prime 192583 := by norm_num
theorem hc1192583 : (K28Cubic.c1 : ZMod 192583) ≠ 0 := by decide
theorem hpExp192583 : ¬ 192583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192587 : Nat.Prime 192587 := by norm_num
theorem hc1192587 : (K28Cubic.c1 : ZMod 192587) ≠ 0 := by decide
theorem hpExp192587 : ¬ 192587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192611 : Nat.Prime 192611 := by norm_num
theorem hc1192611 : (K28Cubic.c1 : ZMod 192611) ≠ 0 := by decide
theorem hpExp192611 : ¬ 192611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192613 : Nat.Prime 192613 := by norm_num
theorem hc1192613 : (K28Cubic.c1 : ZMod 192613) ≠ 0 := by decide
theorem hpExp192613 : ¬ 192613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192629 : Nat.Prime 192629 := by norm_num
theorem hc1192629 : (K28Cubic.c1 : ZMod 192629) ≠ 0 := by decide
theorem hpExp192629 : ¬ 192629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192677 : Nat.Prime 192677 := by norm_num
theorem hc1192677 : (K28Cubic.c1 : ZMod 192677) ≠ 0 := by decide
theorem hpExp192677 : ¬ 192677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192737 : Nat.Prime 192737 := by norm_num
theorem hc1192737 : (K28Cubic.c1 : ZMod 192737) ≠ 0 := by decide
theorem hpExp192737 : ¬ 192737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192749 : Nat.Prime 192749 := by norm_num
theorem hc1192749 : (K28Cubic.c1 : ZMod 192749) ≠ 0 := by decide
theorem hpExp192749 : ¬ 192749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192757 : Nat.Prime 192757 := by norm_num
theorem hc1192757 : (K28Cubic.c1 : ZMod 192757) ≠ 0 := by decide
theorem hpExp192757 : ¬ 192757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192791 : Nat.Prime 192791 := by norm_num
theorem hc1192791 : (K28Cubic.c1 : ZMod 192791) ≠ 0 := by decide
theorem hpExp192791 : ¬ 192791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192799 : Nat.Prime 192799 := by norm_num
theorem hc1192799 : (K28Cubic.c1 : ZMod 192799) ≠ 0 := by decide
theorem hpExp192799 : ¬ 192799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192811 : Nat.Prime 192811 := by norm_num
theorem hc1192811 : (K28Cubic.c1 : ZMod 192811) ≠ 0 := by decide
theorem hpExp192811 : ¬ 192811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192817 : Nat.Prime 192817 := by norm_num
theorem hc1192817 : (K28Cubic.c1 : ZMod 192817) ≠ 0 := by decide
theorem hpExp192817 : ¬ 192817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192833 : Nat.Prime 192833 := by norm_num
theorem hc1192833 : (K28Cubic.c1 : ZMod 192833) ≠ 0 := by decide
theorem hpExp192833 : ¬ 192833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192853 : Nat.Prime 192853 := by norm_num
theorem hc1192853 : (K28Cubic.c1 : ZMod 192853) ≠ 0 := by decide
theorem hpExp192853 : ¬ 192853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192877 : Nat.Prime 192877 := by norm_num
theorem hc1192877 : (K28Cubic.c1 : ZMod 192877) ≠ 0 := by decide
theorem hpExp192877 : ¬ 192877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192883 : Nat.Prime 192883 := by norm_num
theorem hc1192883 : (K28Cubic.c1 : ZMod 192883) ≠ 0 := by decide
theorem hpExp192883 : ¬ 192883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192887 : Nat.Prime 192887 := by norm_num
theorem hc1192887 : (K28Cubic.c1 : ZMod 192887) ≠ 0 := by decide
theorem hpExp192887 : ¬ 192887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192889 : Nat.Prime 192889 := by norm_num
theorem hc1192889 : (K28Cubic.c1 : ZMod 192889) ≠ 0 := by decide
theorem hpExp192889 : ¬ 192889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192923 : Nat.Prime 192923 := by norm_num
theorem hc1192923 : (K28Cubic.c1 : ZMod 192923) ≠ 0 := by decide
theorem hpExp192923 : ¬ 192923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192961 : Nat.Prime 192961 := by norm_num
theorem hc1192961 : (K28Cubic.c1 : ZMod 192961) ≠ 0 := by decide
theorem hpExp192961 : ¬ 192961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192971 : Nat.Prime 192971 := by norm_num
theorem hc1192971 : (K28Cubic.c1 : ZMod 192971) ≠ 0 := by decide
theorem hpExp192971 : ¬ 192971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192977 : Nat.Prime 192977 := by norm_num
theorem hc1192977 : (K28Cubic.c1 : ZMod 192977) ≠ 0 := by decide
theorem hpExp192977 : ¬ 192977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp192991 : Nat.Prime 192991 := by norm_num
theorem hc1192991 : (K28Cubic.c1 : ZMod 192991) ≠ 0 := by decide
theorem hpExp192991 : ¬ 192991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 192991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193031 : Nat.Prime 193031 := by norm_num
theorem hc1193031 : (K28Cubic.c1 : ZMod 193031) ≠ 0 := by decide
theorem hpExp193031 : ¬ 193031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193043 : Nat.Prime 193043 := by norm_num
theorem hc1193043 : (K28Cubic.c1 : ZMod 193043) ≠ 0 := by decide
theorem hpExp193043 : ¬ 193043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193051 : Nat.Prime 193051 := by norm_num
theorem hc1193051 : (K28Cubic.c1 : ZMod 193051) ≠ 0 := by decide
theorem hpExp193051 : ¬ 193051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193057 : Nat.Prime 193057 := by norm_num
theorem hc1193057 : (K28Cubic.c1 : ZMod 193057) ≠ 0 := by decide
theorem hpExp193057 : ¬ 193057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193133 : Nat.Prime 193133 := by norm_num
theorem hc1193133 : (K28Cubic.c1 : ZMod 193133) ≠ 0 := by decide
theorem hpExp193133 : ¬ 193133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193139 : Nat.Prime 193139 := by norm_num
theorem hc1193139 : (K28Cubic.c1 : ZMod 193139) ≠ 0 := by decide
theorem hpExp193139 : ¬ 193139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193147 : Nat.Prime 193147 := by norm_num
theorem hc1193147 : (K28Cubic.c1 : ZMod 193147) ≠ 0 := by decide
theorem hpExp193147 : ¬ 193147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193153 : Nat.Prime 193153 := by norm_num
theorem hc1193153 : (K28Cubic.c1 : ZMod 193153) ≠ 0 := by decide
theorem hpExp193153 : ¬ 193153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193163 : Nat.Prime 193163 := by norm_num
theorem hc1193163 : (K28Cubic.c1 : ZMod 193163) ≠ 0 := by decide
theorem hpExp193163 : ¬ 193163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193181 : Nat.Prime 193181 := by norm_num
theorem hc1193181 : (K28Cubic.c1 : ZMod 193181) ≠ 0 := by decide
theorem hpExp193181 : ¬ 193181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193183 : Nat.Prime 193183 := by norm_num
theorem hc1193183 : (K28Cubic.c1 : ZMod 193183) ≠ 0 := by decide
theorem hpExp193183 : ¬ 193183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193189 : Nat.Prime 193189 := by norm_num
theorem hc1193189 : (K28Cubic.c1 : ZMod 193189) ≠ 0 := by decide
theorem hpExp193189 : ¬ 193189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193201 : Nat.Prime 193201 := by norm_num
theorem hc1193201 : (K28Cubic.c1 : ZMod 193201) ≠ 0 := by decide
theorem hpExp193201 : ¬ 193201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193243 : Nat.Prime 193243 := by norm_num
theorem hc1193243 : (K28Cubic.c1 : ZMod 193243) ≠ 0 := by decide
theorem hpExp193243 : ¬ 193243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193261 : Nat.Prime 193261 := by norm_num
theorem hc1193261 : (K28Cubic.c1 : ZMod 193261) ≠ 0 := by decide
theorem hpExp193261 : ¬ 193261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193283 : Nat.Prime 193283 := by norm_num
theorem hc1193283 : (K28Cubic.c1 : ZMod 193283) ≠ 0 := by decide
theorem hpExp193283 : ¬ 193283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193301 : Nat.Prime 193301 := by norm_num
theorem hc1193301 : (K28Cubic.c1 : ZMod 193301) ≠ 0 := by decide
theorem hpExp193301 : ¬ 193301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193337 : Nat.Prime 193337 := by norm_num
theorem hc1193337 : (K28Cubic.c1 : ZMod 193337) ≠ 0 := by decide
theorem hpExp193337 : ¬ 193337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193367 : Nat.Prime 193367 := by norm_num
theorem hc1193367 : (K28Cubic.c1 : ZMod 193367) ≠ 0 := by decide
theorem hpExp193367 : ¬ 193367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193373 : Nat.Prime 193373 := by norm_num
theorem hc1193373 : (K28Cubic.c1 : ZMod 193373) ≠ 0 := by decide
theorem hpExp193373 : ¬ 193373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193387 : Nat.Prime 193387 := by norm_num
theorem hc1193387 : (K28Cubic.c1 : ZMod 193387) ≠ 0 := by decide
theorem hpExp193387 : ¬ 193387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193441 : Nat.Prime 193441 := by norm_num
theorem hc1193441 : (K28Cubic.c1 : ZMod 193441) ≠ 0 := by decide
theorem hpExp193441 : ¬ 193441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193463 : Nat.Prime 193463 := by norm_num
theorem hc1193463 : (K28Cubic.c1 : ZMod 193463) ≠ 0 := by decide
theorem hpExp193463 : ¬ 193463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193469 : Nat.Prime 193469 := by norm_num
theorem hc1193469 : (K28Cubic.c1 : ZMod 193469) ≠ 0 := by decide
theorem hpExp193469 : ¬ 193469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193507 : Nat.Prime 193507 := by norm_num
theorem hc1193507 : (K28Cubic.c1 : ZMod 193507) ≠ 0 := by decide
theorem hpExp193507 : ¬ 193507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193513 : Nat.Prime 193513 := by norm_num
theorem hc1193513 : (K28Cubic.c1 : ZMod 193513) ≠ 0 := by decide
theorem hpExp193513 : ¬ 193513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193541 : Nat.Prime 193541 := by norm_num
theorem hc1193541 : (K28Cubic.c1 : ZMod 193541) ≠ 0 := by decide
theorem hpExp193541 : ¬ 193541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193549 : Nat.Prime 193549 := by norm_num
theorem hc1193549 : (K28Cubic.c1 : ZMod 193549) ≠ 0 := by decide
theorem hpExp193549 : ¬ 193549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193577 : Nat.Prime 193577 := by norm_num
theorem hc1193577 : (K28Cubic.c1 : ZMod 193577) ≠ 0 := by decide
theorem hpExp193577 : ¬ 193577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193603 : Nat.Prime 193603 := by norm_num
theorem hc1193603 : (K28Cubic.c1 : ZMod 193603) ≠ 0 := by decide
theorem hpExp193603 : ¬ 193603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193619 : Nat.Prime 193619 := by norm_num
theorem hc1193619 : (K28Cubic.c1 : ZMod 193619) ≠ 0 := by decide
theorem hpExp193619 : ¬ 193619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193649 : Nat.Prime 193649 := by norm_num
theorem hc1193649 : (K28Cubic.c1 : ZMod 193649) ≠ 0 := by decide
theorem hpExp193649 : ¬ 193649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193663 : Nat.Prime 193663 := by norm_num
theorem hc1193663 : (K28Cubic.c1 : ZMod 193663) ≠ 0 := by decide
theorem hpExp193663 : ¬ 193663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193679 : Nat.Prime 193679 := by norm_num
theorem hc1193679 : (K28Cubic.c1 : ZMod 193679) ≠ 0 := by decide
theorem hpExp193679 : ¬ 193679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193703 : Nat.Prime 193703 := by norm_num
theorem hc1193703 : (K28Cubic.c1 : ZMod 193703) ≠ 0 := by decide
theorem hpExp193703 : ¬ 193703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193727 : Nat.Prime 193727 := by norm_num
theorem hc1193727 : (K28Cubic.c1 : ZMod 193727) ≠ 0 := by decide
theorem hpExp193727 : ¬ 193727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193741 : Nat.Prime 193741 := by norm_num
theorem hc1193741 : (K28Cubic.c1 : ZMod 193741) ≠ 0 := by decide
theorem hpExp193741 : ¬ 193741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193771 : Nat.Prime 193771 := by norm_num
theorem hc1193771 : (K28Cubic.c1 : ZMod 193771) ≠ 0 := by decide
theorem hpExp193771 : ¬ 193771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193793 : Nat.Prime 193793 := by norm_num
theorem hc1193793 : (K28Cubic.c1 : ZMod 193793) ≠ 0 := by decide
theorem hpExp193793 : ¬ 193793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193799 : Nat.Prime 193799 := by norm_num
theorem hc1193799 : (K28Cubic.c1 : ZMod 193799) ≠ 0 := by decide
theorem hpExp193799 : ¬ 193799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193811 : Nat.Prime 193811 := by norm_num
theorem hc1193811 : (K28Cubic.c1 : ZMod 193811) ≠ 0 := by decide
theorem hpExp193811 : ¬ 193811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193813 : Nat.Prime 193813 := by norm_num
theorem hc1193813 : (K28Cubic.c1 : ZMod 193813) ≠ 0 := by decide
theorem hpExp193813 : ¬ 193813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193841 : Nat.Prime 193841 := by norm_num
theorem hc1193841 : (K28Cubic.c1 : ZMod 193841) ≠ 0 := by decide
theorem hpExp193841 : ¬ 193841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193859 : Nat.Prime 193859 := by norm_num
theorem hc1193859 : (K28Cubic.c1 : ZMod 193859) ≠ 0 := by decide
theorem hpExp193859 : ¬ 193859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193861 : Nat.Prime 193861 := by norm_num
theorem hc1193861 : (K28Cubic.c1 : ZMod 193861) ≠ 0 := by decide
theorem hpExp193861 : ¬ 193861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193873 : Nat.Prime 193873 := by norm_num
theorem hc1193873 : (K28Cubic.c1 : ZMod 193873) ≠ 0 := by decide
theorem hpExp193873 : ¬ 193873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193877 : Nat.Prime 193877 := by norm_num
theorem hc1193877 : (K28Cubic.c1 : ZMod 193877) ≠ 0 := by decide
theorem hpExp193877 : ¬ 193877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193883 : Nat.Prime 193883 := by norm_num
theorem hc1193883 : (K28Cubic.c1 : ZMod 193883) ≠ 0 := by decide
theorem hpExp193883 : ¬ 193883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193939 : Nat.Prime 193939 := by norm_num
theorem hc1193939 : (K28Cubic.c1 : ZMod 193939) ≠ 0 := by decide
theorem hpExp193939 : ¬ 193939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193951 : Nat.Prime 193951 := by norm_num
theorem hc1193951 : (K28Cubic.c1 : ZMod 193951) ≠ 0 := by decide
theorem hpExp193951 : ¬ 193951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193957 : Nat.Prime 193957 := by norm_num
theorem hc1193957 : (K28Cubic.c1 : ZMod 193957) ≠ 0 := by decide
theorem hpExp193957 : ¬ 193957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp193979 : Nat.Prime 193979 := by norm_num
theorem hc1193979 : (K28Cubic.c1 : ZMod 193979) ≠ 0 := by decide
theorem hpExp193979 : ¬ 193979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194003 : Nat.Prime 194003 := by norm_num
theorem hc1194003 : (K28Cubic.c1 : ZMod 194003) ≠ 0 := by decide
theorem hpExp194003 : ¬ 194003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194017 : Nat.Prime 194017 := by norm_num
theorem hc1194017 : (K28Cubic.c1 : ZMod 194017) ≠ 0 := by decide
theorem hpExp194017 : ¬ 194017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194027 : Nat.Prime 194027 := by norm_num
theorem hc1194027 : (K28Cubic.c1 : ZMod 194027) ≠ 0 := by decide
theorem hpExp194027 : ¬ 194027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194069 : Nat.Prime 194069 := by norm_num
theorem hc1194069 : (K28Cubic.c1 : ZMod 194069) ≠ 0 := by decide
theorem hpExp194069 : ¬ 194069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194071 : Nat.Prime 194071 := by norm_num
theorem hc1194071 : (K28Cubic.c1 : ZMod 194071) ≠ 0 := by decide
theorem hpExp194071 : ¬ 194071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194083 : Nat.Prime 194083 := by norm_num
theorem hc1194083 : (K28Cubic.c1 : ZMod 194083) ≠ 0 := by decide
theorem hpExp194083 : ¬ 194083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194113 : Nat.Prime 194113 := by norm_num
theorem hc1194113 : (K28Cubic.c1 : ZMod 194113) ≠ 0 := by decide
theorem hpExp194113 : ¬ 194113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194179 : Nat.Prime 194179 := by norm_num
theorem hc1194179 : (K28Cubic.c1 : ZMod 194179) ≠ 0 := by decide
theorem hpExp194179 : ¬ 194179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194263 : Nat.Prime 194263 := by norm_num
theorem hc1194263 : (K28Cubic.c1 : ZMod 194263) ≠ 0 := by decide
theorem hpExp194263 : ¬ 194263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194269 : Nat.Prime 194269 := by norm_num
theorem hc1194269 : (K28Cubic.c1 : ZMod 194269) ≠ 0 := by decide
theorem hpExp194269 : ¬ 194269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194309 : Nat.Prime 194309 := by norm_num
theorem hc1194309 : (K28Cubic.c1 : ZMod 194309) ≠ 0 := by decide
theorem hpExp194309 : ¬ 194309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194353 : Nat.Prime 194353 := by norm_num
theorem hc1194353 : (K28Cubic.c1 : ZMod 194353) ≠ 0 := by decide
theorem hpExp194353 : ¬ 194353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194377 : Nat.Prime 194377 := by norm_num
theorem hc1194377 : (K28Cubic.c1 : ZMod 194377) ≠ 0 := by decide
theorem hpExp194377 : ¬ 194377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194413 : Nat.Prime 194413 := by norm_num
theorem hc1194413 : (K28Cubic.c1 : ZMod 194413) ≠ 0 := by decide
theorem hpExp194413 : ¬ 194413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194431 : Nat.Prime 194431 := by norm_num
theorem hc1194431 : (K28Cubic.c1 : ZMod 194431) ≠ 0 := by decide
theorem hpExp194431 : ¬ 194431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194443 : Nat.Prime 194443 := by norm_num
theorem hc1194443 : (K28Cubic.c1 : ZMod 194443) ≠ 0 := by decide
theorem hpExp194443 : ¬ 194443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194471 : Nat.Prime 194471 := by norm_num
theorem hc1194471 : (K28Cubic.c1 : ZMod 194471) ≠ 0 := by decide
theorem hpExp194471 : ¬ 194471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194479 : Nat.Prime 194479 := by norm_num
theorem hc1194479 : (K28Cubic.c1 : ZMod 194479) ≠ 0 := by decide
theorem hpExp194479 : ¬ 194479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194527 : Nat.Prime 194527 := by norm_num
theorem hc1194527 : (K28Cubic.c1 : ZMod 194527) ≠ 0 := by decide
theorem hpExp194527 : ¬ 194527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194543 : Nat.Prime 194543 := by norm_num
theorem hc1194543 : (K28Cubic.c1 : ZMod 194543) ≠ 0 := by decide
theorem hpExp194543 : ¬ 194543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194591 : Nat.Prime 194591 := by norm_num
theorem hc1194591 : (K28Cubic.c1 : ZMod 194591) ≠ 0 := by decide
theorem hpExp194591 : ¬ 194591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194659 : Nat.Prime 194659 := by norm_num
theorem hc1194659 : (K28Cubic.c1 : ZMod 194659) ≠ 0 := by decide
theorem hpExp194659 : ¬ 194659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194671 : Nat.Prime 194671 := by norm_num
theorem hc1194671 : (K28Cubic.c1 : ZMod 194671) ≠ 0 := by decide
theorem hpExp194671 : ¬ 194671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194681 : Nat.Prime 194681 := by norm_num
theorem hc1194681 : (K28Cubic.c1 : ZMod 194681) ≠ 0 := by decide
theorem hpExp194681 : ¬ 194681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194687 : Nat.Prime 194687 := by norm_num
theorem hc1194687 : (K28Cubic.c1 : ZMod 194687) ≠ 0 := by decide
theorem hpExp194687 : ¬ 194687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194707 : Nat.Prime 194707 := by norm_num
theorem hc1194707 : (K28Cubic.c1 : ZMod 194707) ≠ 0 := by decide
theorem hpExp194707 : ¬ 194707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194713 : Nat.Prime 194713 := by norm_num
theorem hc1194713 : (K28Cubic.c1 : ZMod 194713) ≠ 0 := by decide
theorem hpExp194713 : ¬ 194713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194723 : Nat.Prime 194723 := by norm_num
theorem hc1194723 : (K28Cubic.c1 : ZMod 194723) ≠ 0 := by decide
theorem hpExp194723 : ¬ 194723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194729 : Nat.Prime 194729 := by norm_num
theorem hc1194729 : (K28Cubic.c1 : ZMod 194729) ≠ 0 := by decide
theorem hpExp194729 : ¬ 194729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194749 : Nat.Prime 194749 := by norm_num
theorem hc1194749 : (K28Cubic.c1 : ZMod 194749) ≠ 0 := by decide
theorem hpExp194749 : ¬ 194749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194771 : Nat.Prime 194771 := by norm_num
theorem hc1194771 : (K28Cubic.c1 : ZMod 194771) ≠ 0 := by decide
theorem hpExp194771 : ¬ 194771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194813 : Nat.Prime 194813 := by norm_num
theorem hc1194813 : (K28Cubic.c1 : ZMod 194813) ≠ 0 := by decide
theorem hpExp194813 : ¬ 194813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194819 : Nat.Prime 194819 := by norm_num
theorem hc1194819 : (K28Cubic.c1 : ZMod 194819) ≠ 0 := by decide
theorem hpExp194819 : ¬ 194819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194839 : Nat.Prime 194839 := by norm_num
theorem hc1194839 : (K28Cubic.c1 : ZMod 194839) ≠ 0 := by decide
theorem hpExp194839 : ¬ 194839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194863 : Nat.Prime 194863 := by norm_num
theorem hc1194863 : (K28Cubic.c1 : ZMod 194863) ≠ 0 := by decide
theorem hpExp194863 : ¬ 194863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194867 : Nat.Prime 194867 := by norm_num
theorem hc1194867 : (K28Cubic.c1 : ZMod 194867) ≠ 0 := by decide
theorem hpExp194867 : ¬ 194867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194869 : Nat.Prime 194869 := by norm_num
theorem hc1194869 : (K28Cubic.c1 : ZMod 194869) ≠ 0 := by decide
theorem hpExp194869 : ¬ 194869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194899 : Nat.Prime 194899 := by norm_num
theorem hc1194899 : (K28Cubic.c1 : ZMod 194899) ≠ 0 := by decide
theorem hpExp194899 : ¬ 194899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194911 : Nat.Prime 194911 := by norm_num
theorem hc1194911 : (K28Cubic.c1 : ZMod 194911) ≠ 0 := by decide
theorem hpExp194911 : ¬ 194911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194963 : Nat.Prime 194963 := by norm_num
theorem hc1194963 : (K28Cubic.c1 : ZMod 194963) ≠ 0 := by decide
theorem hpExp194963 : ¬ 194963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194977 : Nat.Prime 194977 := by norm_num
theorem hc1194977 : (K28Cubic.c1 : ZMod 194977) ≠ 0 := by decide
theorem hpExp194977 : ¬ 194977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194981 : Nat.Prime 194981 := by norm_num
theorem hc1194981 : (K28Cubic.c1 : ZMod 194981) ≠ 0 := by decide
theorem hpExp194981 : ¬ 194981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp194989 : Nat.Prime 194989 := by norm_num
theorem hc1194989 : (K28Cubic.c1 : ZMod 194989) ≠ 0 := by decide
theorem hpExp194989 : ¬ 194989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 194989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195043 : Nat.Prime 195043 := by norm_num
theorem hc1195043 : (K28Cubic.c1 : ZMod 195043) ≠ 0 := by decide
theorem hpExp195043 : ¬ 195043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195047 : Nat.Prime 195047 := by norm_num
theorem hc1195047 : (K28Cubic.c1 : ZMod 195047) ≠ 0 := by decide
theorem hpExp195047 : ¬ 195047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195053 : Nat.Prime 195053 := by norm_num
theorem hc1195053 : (K28Cubic.c1 : ZMod 195053) ≠ 0 := by decide
theorem hpExp195053 : ¬ 195053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195071 : Nat.Prime 195071 := by norm_num
theorem hc1195071 : (K28Cubic.c1 : ZMod 195071) ≠ 0 := by decide
theorem hpExp195071 : ¬ 195071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195077 : Nat.Prime 195077 := by norm_num
theorem hc1195077 : (K28Cubic.c1 : ZMod 195077) ≠ 0 := by decide
theorem hpExp195077 : ¬ 195077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195089 : Nat.Prime 195089 := by norm_num
theorem hc1195089 : (K28Cubic.c1 : ZMod 195089) ≠ 0 := by decide
theorem hpExp195089 : ¬ 195089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195127 : Nat.Prime 195127 := by norm_num
theorem hc1195127 : (K28Cubic.c1 : ZMod 195127) ≠ 0 := by decide
theorem hpExp195127 : ¬ 195127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195157 : Nat.Prime 195157 := by norm_num
theorem hc1195157 : (K28Cubic.c1 : ZMod 195157) ≠ 0 := by decide
theorem hpExp195157 : ¬ 195157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195161 : Nat.Prime 195161 := by norm_num
theorem hc1195161 : (K28Cubic.c1 : ZMod 195161) ≠ 0 := by decide
theorem hpExp195161 : ¬ 195161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195197 : Nat.Prime 195197 := by norm_num
theorem hc1195197 : (K28Cubic.c1 : ZMod 195197) ≠ 0 := by decide
theorem hpExp195197 : ¬ 195197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195203 : Nat.Prime 195203 := by norm_num
theorem hc1195203 : (K28Cubic.c1 : ZMod 195203) ≠ 0 := by decide
theorem hpExp195203 : ¬ 195203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195229 : Nat.Prime 195229 := by norm_num
theorem hc1195229 : (K28Cubic.c1 : ZMod 195229) ≠ 0 := by decide
theorem hpExp195229 : ¬ 195229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195253 : Nat.Prime 195253 := by norm_num
theorem hc1195253 : (K28Cubic.c1 : ZMod 195253) ≠ 0 := by decide
theorem hpExp195253 : ¬ 195253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195259 : Nat.Prime 195259 := by norm_num
theorem hc1195259 : (K28Cubic.c1 : ZMod 195259) ≠ 0 := by decide
theorem hpExp195259 : ¬ 195259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195277 : Nat.Prime 195277 := by norm_num
theorem hc1195277 : (K28Cubic.c1 : ZMod 195277) ≠ 0 := by decide
theorem hpExp195277 : ¬ 195277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195281 : Nat.Prime 195281 := by norm_num
theorem hc1195281 : (K28Cubic.c1 : ZMod 195281) ≠ 0 := by decide
theorem hpExp195281 : ¬ 195281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195311 : Nat.Prime 195311 := by norm_num
theorem hc1195311 : (K28Cubic.c1 : ZMod 195311) ≠ 0 := by decide
theorem hpExp195311 : ¬ 195311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195329 : Nat.Prime 195329 := by norm_num
theorem hc1195329 : (K28Cubic.c1 : ZMod 195329) ≠ 0 := by decide
theorem hpExp195329 : ¬ 195329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195341 : Nat.Prime 195341 := by norm_num
theorem hc1195341 : (K28Cubic.c1 : ZMod 195341) ≠ 0 := by decide
theorem hpExp195341 : ¬ 195341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195343 : Nat.Prime 195343 := by norm_num
theorem hc1195343 : (K28Cubic.c1 : ZMod 195343) ≠ 0 := by decide
theorem hpExp195343 : ¬ 195343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195389 : Nat.Prime 195389 := by norm_num
theorem hc1195389 : (K28Cubic.c1 : ZMod 195389) ≠ 0 := by decide
theorem hpExp195389 : ¬ 195389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195401 : Nat.Prime 195401 := by norm_num
theorem hc1195401 : (K28Cubic.c1 : ZMod 195401) ≠ 0 := by decide
theorem hpExp195401 : ¬ 195401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195413 : Nat.Prime 195413 := by norm_num
theorem hc1195413 : (K28Cubic.c1 : ZMod 195413) ≠ 0 := by decide
theorem hpExp195413 : ¬ 195413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195427 : Nat.Prime 195427 := by norm_num
theorem hc1195427 : (K28Cubic.c1 : ZMod 195427) ≠ 0 := by decide
theorem hpExp195427 : ¬ 195427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195457 : Nat.Prime 195457 := by norm_num
theorem hc1195457 : (K28Cubic.c1 : ZMod 195457) ≠ 0 := by decide
theorem hpExp195457 : ¬ 195457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195497 : Nat.Prime 195497 := by norm_num
theorem hc1195497 : (K28Cubic.c1 : ZMod 195497) ≠ 0 := by decide
theorem hpExp195497 : ¬ 195497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195527 : Nat.Prime 195527 := by norm_num
theorem hc1195527 : (K28Cubic.c1 : ZMod 195527) ≠ 0 := by decide
theorem hpExp195527 : ¬ 195527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195539 : Nat.Prime 195539 := by norm_num
theorem hc1195539 : (K28Cubic.c1 : ZMod 195539) ≠ 0 := by decide
theorem hpExp195539 : ¬ 195539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195541 : Nat.Prime 195541 := by norm_num
theorem hc1195541 : (K28Cubic.c1 : ZMod 195541) ≠ 0 := by decide
theorem hpExp195541 : ¬ 195541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195581 : Nat.Prime 195581 := by norm_num
theorem hc1195581 : (K28Cubic.c1 : ZMod 195581) ≠ 0 := by decide
theorem hpExp195581 : ¬ 195581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195593 : Nat.Prime 195593 := by norm_num
theorem hc1195593 : (K28Cubic.c1 : ZMod 195593) ≠ 0 := by decide
theorem hpExp195593 : ¬ 195593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195659 : Nat.Prime 195659 := by norm_num
theorem hc1195659 : (K28Cubic.c1 : ZMod 195659) ≠ 0 := by decide
theorem hpExp195659 : ¬ 195659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195677 : Nat.Prime 195677 := by norm_num
theorem hc1195677 : (K28Cubic.c1 : ZMod 195677) ≠ 0 := by decide
theorem hpExp195677 : ¬ 195677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195691 : Nat.Prime 195691 := by norm_num
theorem hc1195691 : (K28Cubic.c1 : ZMod 195691) ≠ 0 := by decide
theorem hpExp195691 : ¬ 195691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195697 : Nat.Prime 195697 := by norm_num
theorem hc1195697 : (K28Cubic.c1 : ZMod 195697) ≠ 0 := by decide
theorem hpExp195697 : ¬ 195697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195731 : Nat.Prime 195731 := by norm_num
theorem hc1195731 : (K28Cubic.c1 : ZMod 195731) ≠ 0 := by decide
theorem hpExp195731 : ¬ 195731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195733 : Nat.Prime 195733 := by norm_num
theorem hc1195733 : (K28Cubic.c1 : ZMod 195733) ≠ 0 := by decide
theorem hpExp195733 : ¬ 195733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195737 : Nat.Prime 195737 := by norm_num
theorem hc1195737 : (K28Cubic.c1 : ZMod 195737) ≠ 0 := by decide
theorem hpExp195737 : ¬ 195737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195743 : Nat.Prime 195743 := by norm_num
theorem hc1195743 : (K28Cubic.c1 : ZMod 195743) ≠ 0 := by decide
theorem hpExp195743 : ¬ 195743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195751 : Nat.Prime 195751 := by norm_num
theorem hc1195751 : (K28Cubic.c1 : ZMod 195751) ≠ 0 := by decide
theorem hpExp195751 : ¬ 195751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195761 : Nat.Prime 195761 := by norm_num
theorem hc1195761 : (K28Cubic.c1 : ZMod 195761) ≠ 0 := by decide
theorem hpExp195761 : ¬ 195761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195787 : Nat.Prime 195787 := by norm_num
theorem hc1195787 : (K28Cubic.c1 : ZMod 195787) ≠ 0 := by decide
theorem hpExp195787 : ¬ 195787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195791 : Nat.Prime 195791 := by norm_num
theorem hc1195791 : (K28Cubic.c1 : ZMod 195791) ≠ 0 := by decide
theorem hpExp195791 : ¬ 195791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195817 : Nat.Prime 195817 := by norm_num
theorem hc1195817 : (K28Cubic.c1 : ZMod 195817) ≠ 0 := by decide
theorem hpExp195817 : ¬ 195817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195863 : Nat.Prime 195863 := by norm_num
theorem hc1195863 : (K28Cubic.c1 : ZMod 195863) ≠ 0 := by decide
theorem hpExp195863 : ¬ 195863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195883 : Nat.Prime 195883 := by norm_num
theorem hc1195883 : (K28Cubic.c1 : ZMod 195883) ≠ 0 := by decide
theorem hpExp195883 : ¬ 195883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195887 : Nat.Prime 195887 := by norm_num
theorem hc1195887 : (K28Cubic.c1 : ZMod 195887) ≠ 0 := by decide
theorem hpExp195887 : ¬ 195887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195893 : Nat.Prime 195893 := by norm_num
theorem hc1195893 : (K28Cubic.c1 : ZMod 195893) ≠ 0 := by decide
theorem hpExp195893 : ¬ 195893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195907 : Nat.Prime 195907 := by norm_num
theorem hc1195907 : (K28Cubic.c1 : ZMod 195907) ≠ 0 := by decide
theorem hpExp195907 : ¬ 195907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195913 : Nat.Prime 195913 := by norm_num
theorem hc1195913 : (K28Cubic.c1 : ZMod 195913) ≠ 0 := by decide
theorem hpExp195913 : ¬ 195913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195919 : Nat.Prime 195919 := by norm_num
theorem hc1195919 : (K28Cubic.c1 : ZMod 195919) ≠ 0 := by decide
theorem hpExp195919 : ¬ 195919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195967 : Nat.Prime 195967 := by norm_num
theorem hc1195967 : (K28Cubic.c1 : ZMod 195967) ≠ 0 := by decide
theorem hpExp195967 : ¬ 195967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195971 : Nat.Prime 195971 := by norm_num
theorem hc1195971 : (K28Cubic.c1 : ZMod 195971) ≠ 0 := by decide
theorem hpExp195971 : ¬ 195971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195977 : Nat.Prime 195977 := by norm_num
theorem hc1195977 : (K28Cubic.c1 : ZMod 195977) ≠ 0 := by decide
theorem hpExp195977 : ¬ 195977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block17408

/-- Raw-root certificates 17408 through 17663; original columns are stored explicitly. -/
def cert17408 : Fin 256 → RootCert := ![
  { original := ⟨17425, by norm_num⟩, p := 192571, hp := Block17408.hp192571, r := 58994, t := 368, hrt := by decide, hc1 := Block17408.hc1192571, hpExp := Block17408.hpExp192571, ht := by decide },
  { original := ⟨17426, by norm_num⟩, p := 192583, hp := Block17408.hp192583, r := 32582, t := 21574, hrt := by decide, hc1 := Block17408.hc1192583, hpExp := Block17408.hpExp192583, ht := by decide },
  { original := ⟨17427, by norm_num⟩, p := 192587, hp := Block17408.hp192587, r := 84178, t := 50906, hrt := by decide, hc1 := Block17408.hc1192587, hpExp := Block17408.hpExp192587, ht := by decide },
  { original := ⟨17428, by norm_num⟩, p := 192611, hp := Block17408.hp192611, r := 70020, t := 146450, hrt := by decide, hc1 := Block17408.hc1192611, hpExp := Block17408.hpExp192611, ht := by decide },
  { original := ⟨17429, by norm_num⟩, p := 192613, hp := Block17408.hp192613, r := 75488, t := 114865, hrt := by decide, hc1 := Block17408.hc1192613, hpExp := Block17408.hpExp192613, ht := by decide },
  { original := ⟨17430, by norm_num⟩, p := 192613, hp := Block17408.hp192613, r := 82113, t := 12017, hrt := by decide, hc1 := Block17408.hc1192613, hpExp := Block17408.hpExp192613, ht := by decide },
  { original := ⟨17431, by norm_num⟩, p := 192613, hp := Block17408.hp192613, r := 94553, t := 65731, hrt := by decide, hc1 := Block17408.hc1192613, hpExp := Block17408.hpExp192613, ht := by decide },
  { original := ⟨17432, by norm_num⟩, p := 192629, hp := Block17408.hp192629, r := 93651, t := 42071, hrt := by decide, hc1 := Block17408.hc1192629, hpExp := Block17408.hpExp192629, ht := by decide },
  { original := ⟨17433, by norm_num⟩, p := 192677, hp := Block17408.hp192677, r := 191006, t := 54575, hrt := by decide, hc1 := Block17408.hc1192677, hpExp := Block17408.hpExp192677, ht := by decide },
  { original := ⟨17434, by norm_num⟩, p := 192737, hp := Block17408.hp192737, r := 121475, t := 147026, hrt := by decide, hc1 := Block17408.hc1192737, hpExp := Block17408.hpExp192737, ht := by decide },
  { original := ⟨17435, by norm_num⟩, p := 192749, hp := Block17408.hp192749, r := 169096, t := 22960, hrt := by decide, hc1 := Block17408.hc1192749, hpExp := Block17408.hpExp192749, ht := by decide },
  { original := ⟨17436, by norm_num⟩, p := 192757, hp := Block17408.hp192757, r := 45924, t := 121309, hrt := by decide, hc1 := Block17408.hc1192757, hpExp := Block17408.hpExp192757, ht := by decide },
  { original := ⟨17437, by norm_num⟩, p := 192791, hp := Block17408.hp192791, r := 120542, t := 119930, hrt := by decide, hc1 := Block17408.hc1192791, hpExp := Block17408.hpExp192791, ht := by decide },
  { original := ⟨17438, by norm_num⟩, p := 192799, hp := Block17408.hp192799, r := 41107, t := 153782, hrt := by decide, hc1 := Block17408.hc1192799, hpExp := Block17408.hpExp192799, ht := by decide },
  { original := ⟨17439, by norm_num⟩, p := 192799, hp := Block17408.hp192799, r := 126132, t := 26617, hrt := by decide, hc1 := Block17408.hc1192799, hpExp := Block17408.hpExp192799, ht := by decide },
  { original := ⟨17440, by norm_num⟩, p := 192799, hp := Block17408.hp192799, r := 140171, t := 12400, hrt := by decide, hc1 := Block17408.hc1192799, hpExp := Block17408.hpExp192799, ht := by decide },
  { original := ⟨17441, by norm_num⟩, p := 192811, hp := Block17408.hp192811, r := 138344, t := 181255, hrt := by decide, hc1 := Block17408.hc1192811, hpExp := Block17408.hpExp192811, ht := by decide },
  { original := ⟨17442, by norm_num⟩, p := 192817, hp := Block17408.hp192817, r := 191869, t := 24997, hrt := by decide, hc1 := Block17408.hc1192817, hpExp := Block17408.hpExp192817, ht := by decide },
  { original := ⟨17443, by norm_num⟩, p := 192833, hp := Block17408.hp192833, r := 400, t := 98307, hrt := by decide, hc1 := Block17408.hc1192833, hpExp := Block17408.hpExp192833, ht := by decide },
  { original := ⟨17444, by norm_num⟩, p := 192833, hp := Block17408.hp192833, r := 82794, t := 45516, hrt := by decide, hc1 := Block17408.hc1192833, hpExp := Block17408.hpExp192833, ht := by decide },
  { original := ⟨17445, by norm_num⟩, p := 192833, hp := Block17408.hp192833, r := 172455, t := 49010, hrt := by decide, hc1 := Block17408.hc1192833, hpExp := Block17408.hpExp192833, ht := by decide },
  { original := ⟨17446, by norm_num⟩, p := 192853, hp := Block17408.hp192853, r := 44724, t := 128243, hrt := by decide, hc1 := Block17408.hc1192853, hpExp := Block17408.hpExp192853, ht := by decide },
  { original := ⟨17447, by norm_num⟩, p := 192877, hp := Block17408.hp192877, r := 17565, t := 121574, hrt := by decide, hc1 := Block17408.hc1192877, hpExp := Block17408.hpExp192877, ht := by decide },
  { original := ⟨17448, by norm_num⟩, p := 192883, hp := Block17408.hp192883, r := 115130, t := 22955, hrt := by decide, hc1 := Block17408.hc1192883, hpExp := Block17408.hpExp192883, ht := by decide },
  { original := ⟨17449, by norm_num⟩, p := 192883, hp := Block17408.hp192883, r := 122434, t := 172476, hrt := by decide, hc1 := Block17408.hc1192883, hpExp := Block17408.hpExp192883, ht := by decide },
  { original := ⟨17450, by norm_num⟩, p := 192883, hp := Block17408.hp192883, r := 150839, t := 190335, hrt := by decide, hc1 := Block17408.hc1192883, hpExp := Block17408.hpExp192883, ht := by decide },
  { original := ⟨17451, by norm_num⟩, p := 192887, hp := Block17408.hp192887, r := 43622, t := 90020, hrt := by decide, hc1 := Block17408.hc1192887, hpExp := Block17408.hpExp192887, ht := by decide },
  { original := ⟨17452, by norm_num⟩, p := 192887, hp := Block17408.hp192887, r := 76873, t := 23734, hrt := by decide, hc1 := Block17408.hc1192887, hpExp := Block17408.hpExp192887, ht := by decide },
  { original := ⟨17453, by norm_num⟩, p := 192887, hp := Block17408.hp192887, r := 113925, t := 79133, hrt := by decide, hc1 := Block17408.hc1192887, hpExp := Block17408.hpExp192887, ht := by decide },
  { original := ⟨17454, by norm_num⟩, p := 192889, hp := Block17408.hp192889, r := 104492, t := 32854, hrt := by decide, hc1 := Block17408.hc1192889, hpExp := Block17408.hpExp192889, ht := by decide },
  { original := ⟨17455, by norm_num⟩, p := 192923, hp := Block17408.hp192923, r := 100740, t := 66607, hrt := by decide, hc1 := Block17408.hc1192923, hpExp := Block17408.hpExp192923, ht := by decide },
  { original := ⟨17456, by norm_num⟩, p := 192961, hp := Block17408.hp192961, r := 104174, t := 99857, hrt := by decide, hc1 := Block17408.hc1192961, hpExp := Block17408.hpExp192961, ht := by decide },
  { original := ⟨17457, by norm_num⟩, p := 192971, hp := Block17408.hp192971, r := 30736, t := 85901, hrt := by decide, hc1 := Block17408.hc1192971, hpExp := Block17408.hpExp192971, ht := by decide },
  { original := ⟨17458, by norm_num⟩, p := 192971, hp := Block17408.hp192971, r := 114686, t := 31748, hrt := by decide, hc1 := Block17408.hc1192971, hpExp := Block17408.hpExp192971, ht := by decide },
  { original := ⟨17459, by norm_num⟩, p := 192971, hp := Block17408.hp192971, r := 160938, t := 75322, hrt := by decide, hc1 := Block17408.hc1192971, hpExp := Block17408.hpExp192971, ht := by decide },
  { original := ⟨17460, by norm_num⟩, p := 192977, hp := Block17408.hp192977, r := 56882, t := 161253, hrt := by decide, hc1 := Block17408.hc1192977, hpExp := Block17408.hpExp192977, ht := by decide },
  { original := ⟨17461, by norm_num⟩, p := 192977, hp := Block17408.hp192977, r := 60619, t := 21188, hrt := by decide, hc1 := Block17408.hc1192977, hpExp := Block17408.hpExp192977, ht := by decide },
  { original := ⟨17462, by norm_num⟩, p := 192977, hp := Block17408.hp192977, r := 105485, t := 10536, hrt := by decide, hc1 := Block17408.hc1192977, hpExp := Block17408.hpExp192977, ht := by decide },
  { original := ⟨17463, by norm_num⟩, p := 192991, hp := Block17408.hp192991, r := 95450, t := 77862, hrt := by decide, hc1 := Block17408.hc1192991, hpExp := Block17408.hpExp192991, ht := by decide },
  { original := ⟨17464, by norm_num⟩, p := 193031, hp := Block17408.hp193031, r := 164258, t := 101020, hrt := by decide, hc1 := Block17408.hc1193031, hpExp := Block17408.hpExp193031, ht := by decide },
  { original := ⟨17465, by norm_num⟩, p := 193043, hp := Block17408.hp193043, r := 51815, t := 34408, hrt := by decide, hc1 := Block17408.hc1193043, hpExp := Block17408.hpExp193043, ht := by decide },
  { original := ⟨17466, by norm_num⟩, p := 193051, hp := Block17408.hp193051, r := 182593, t := 75411, hrt := by decide, hc1 := Block17408.hc1193051, hpExp := Block17408.hpExp193051, ht := by decide },
  { original := ⟨17467, by norm_num⟩, p := 193057, hp := Block17408.hp193057, r := 123647, t := 56951, hrt := by decide, hc1 := Block17408.hc1193057, hpExp := Block17408.hpExp193057, ht := by decide },
  { original := ⟨17468, by norm_num⟩, p := 193133, hp := Block17408.hp193133, r := 130796, t := 8754, hrt := by decide, hc1 := Block17408.hc1193133, hpExp := Block17408.hpExp193133, ht := by decide },
  { original := ⟨17469, by norm_num⟩, p := 193139, hp := Block17408.hp193139, r := 165338, t := 103911, hrt := by decide, hc1 := Block17408.hc1193139, hpExp := Block17408.hpExp193139, ht := by decide },
  { original := ⟨17470, by norm_num⟩, p := 193147, hp := Block17408.hp193147, r := 6456, t := 94135, hrt := by decide, hc1 := Block17408.hc1193147, hpExp := Block17408.hpExp193147, ht := by decide },
  { original := ⟨17471, by norm_num⟩, p := 193153, hp := Block17408.hp193153, r := 72774, t := 189451, hrt := by decide, hc1 := Block17408.hc1193153, hpExp := Block17408.hpExp193153, ht := by decide },
  { original := ⟨17472, by norm_num⟩, p := 193153, hp := Block17408.hp193153, r := 178075, t := 41585, hrt := by decide, hc1 := Block17408.hc1193153, hpExp := Block17408.hpExp193153, ht := by decide },
  { original := ⟨17473, by norm_num⟩, p := 193153, hp := Block17408.hp193153, r := 190382, t := 155270, hrt := by decide, hc1 := Block17408.hc1193153, hpExp := Block17408.hpExp193153, ht := by decide },
  { original := ⟨17474, by norm_num⟩, p := 193163, hp := Block17408.hp193163, r := 74105, t := 135453, hrt := by decide, hc1 := Block17408.hc1193163, hpExp := Block17408.hpExp193163, ht := by decide },
  { original := ⟨17475, by norm_num⟩, p := 193181, hp := Block17408.hp193181, r := 84093, t := 58768, hrt := by decide, hc1 := Block17408.hc1193181, hpExp := Block17408.hpExp193181, ht := by decide },
  { original := ⟨17476, by norm_num⟩, p := 193181, hp := Block17408.hp193181, r := 114686, t := 185366, hrt := by decide, hc1 := Block17408.hc1193181, hpExp := Block17408.hpExp193181, ht := by decide },
  { original := ⟨17477, by norm_num⟩, p := 193181, hp := Block17408.hp193181, r := 123409, t := 142228, hrt := by decide, hc1 := Block17408.hc1193181, hpExp := Block17408.hpExp193181, ht := by decide },
  { original := ⟨17478, by norm_num⟩, p := 193183, hp := Block17408.hp193183, r := 149874, t := 80381, hrt := by decide, hc1 := Block17408.hc1193183, hpExp := Block17408.hpExp193183, ht := by decide },
  { original := ⟨17479, by norm_num⟩, p := 193189, hp := Block17408.hp193189, r := 189836, t := 93033, hrt := by decide, hc1 := Block17408.hc1193189, hpExp := Block17408.hpExp193189, ht := by decide },
  { original := ⟨17480, by norm_num⟩, p := 193201, hp := Block17408.hp193201, r := 43645, t := 18576, hrt := by decide, hc1 := Block17408.hc1193201, hpExp := Block17408.hpExp193201, ht := by decide },
  { original := ⟨17481, by norm_num⟩, p := 193243, hp := Block17408.hp193243, r := 108807, t := 174494, hrt := by decide, hc1 := Block17408.hc1193243, hpExp := Block17408.hpExp193243, ht := by decide },
  { original := ⟨17482, by norm_num⟩, p := 193261, hp := Block17408.hp193261, r := 94354, t := 110517, hrt := by decide, hc1 := Block17408.hc1193261, hpExp := Block17408.hpExp193261, ht := by decide },
  { original := ⟨17483, by norm_num⟩, p := 193283, hp := Block17408.hp193283, r := 52639, t := 69859, hrt := by decide, hc1 := Block17408.hc1193283, hpExp := Block17408.hpExp193283, ht := by decide },
  { original := ⟨17484, by norm_num⟩, p := 193301, hp := Block17408.hp193301, r := 134849, t := 129242, hrt := by decide, hc1 := Block17408.hc1193301, hpExp := Block17408.hpExp193301, ht := by decide },
  { original := ⟨17485, by norm_num⟩, p := 193301, hp := Block17408.hp193301, r := 139840, t := 25933, hrt := by decide, hc1 := Block17408.hc1193301, hpExp := Block17408.hpExp193301, ht := by decide },
  { original := ⟨17486, by norm_num⟩, p := 193301, hp := Block17408.hp193301, r := 150064, t := 38126, hrt := by decide, hc1 := Block17408.hc1193301, hpExp := Block17408.hpExp193301, ht := by decide },
  { original := ⟨17487, by norm_num⟩, p := 193337, hp := Block17408.hp193337, r := 8964, t := 163494, hrt := by decide, hc1 := Block17408.hc1193337, hpExp := Block17408.hpExp193337, ht := by decide },
  { original := ⟨17488, by norm_num⟩, p := 193337, hp := Block17408.hp193337, r := 21113, t := 148911, hrt := by decide, hc1 := Block17408.hc1193337, hpExp := Block17408.hpExp193337, ht := by decide },
  { original := ⟨17489, by norm_num⟩, p := 193337, hp := Block17408.hp193337, r := 67361, t := 74269, hrt := by decide, hc1 := Block17408.hc1193337, hpExp := Block17408.hpExp193337, ht := by decide },
  { original := ⟨17490, by norm_num⟩, p := 193367, hp := Block17408.hp193367, r := 162801, t := 175751, hrt := by decide, hc1 := Block17408.hc1193367, hpExp := Block17408.hpExp193367, ht := by decide },
  { original := ⟨17491, by norm_num⟩, p := 193373, hp := Block17408.hp193373, r := 10197, t := 109538, hrt := by decide, hc1 := Block17408.hc1193373, hpExp := Block17408.hpExp193373, ht := by decide },
  { original := ⟨17492, by norm_num⟩, p := 193373, hp := Block17408.hp193373, r := 22515, t := 174672, hrt := by decide, hc1 := Block17408.hc1193373, hpExp := Block17408.hpExp193373, ht := by decide },
  { original := ⟨17493, by norm_num⟩, p := 193373, hp := Block17408.hp193373, r := 159530, t := 102536, hrt := by decide, hc1 := Block17408.hc1193373, hpExp := Block17408.hpExp193373, ht := by decide },
  { original := ⟨17494, by norm_num⟩, p := 193387, hp := Block17408.hp193387, r := 119742, t := 117207, hrt := by decide, hc1 := Block17408.hc1193387, hpExp := Block17408.hpExp193387, ht := by decide },
  { original := ⟨17495, by norm_num⟩, p := 193441, hp := Block17408.hp193441, r := 137116, t := 131946, hrt := by decide, hc1 := Block17408.hc1193441, hpExp := Block17408.hpExp193441, ht := by decide },
  { original := ⟨17496, by norm_num⟩, p := 193463, hp := Block17408.hp193463, r := 48679, t := 24169, hrt := by decide, hc1 := Block17408.hc1193463, hpExp := Block17408.hpExp193463, ht := by decide },
  { original := ⟨17497, by norm_num⟩, p := 193469, hp := Block17408.hp193469, r := 151556, t := 51579, hrt := by decide, hc1 := Block17408.hc1193469, hpExp := Block17408.hpExp193469, ht := by decide },
  { original := ⟨17498, by norm_num⟩, p := 193507, hp := Block17408.hp193507, r := 3619, t := 142169, hrt := by decide, hc1 := Block17408.hc1193507, hpExp := Block17408.hpExp193507, ht := by decide },
  { original := ⟨17499, by norm_num⟩, p := 193513, hp := Block17408.hp193513, r := 114143, t := 12428, hrt := by decide, hc1 := Block17408.hc1193513, hpExp := Block17408.hpExp193513, ht := by decide },
  { original := ⟨17500, by norm_num⟩, p := 193541, hp := Block17408.hp193541, r := 178153, t := 141113, hrt := by decide, hc1 := Block17408.hc1193541, hpExp := Block17408.hpExp193541, ht := by decide },
  { original := ⟨17501, by norm_num⟩, p := 193549, hp := Block17408.hp193549, r := 187, t := 5338, hrt := by decide, hc1 := Block17408.hc1193549, hpExp := Block17408.hpExp193549, ht := by decide },
  { original := ⟨17502, by norm_num⟩, p := 193577, hp := Block17408.hp193577, r := 103390, t := 2302, hrt := by decide, hc1 := Block17408.hc1193577, hpExp := Block17408.hpExp193577, ht := by decide },
  { original := ⟨17503, by norm_num⟩, p := 193603, hp := Block17408.hp193603, r := 154220, t := 60244, hrt := by decide, hc1 := Block17408.hc1193603, hpExp := Block17408.hpExp193603, ht := by decide },
  { original := ⟨17504, by norm_num⟩, p := 193619, hp := Block17408.hp193619, r := 58304, t := 19615, hrt := by decide, hc1 := Block17408.hc1193619, hpExp := Block17408.hpExp193619, ht := by decide },
  { original := ⟨17505, by norm_num⟩, p := 193619, hp := Block17408.hp193619, r := 68115, t := 19559, hrt := by decide, hc1 := Block17408.hc1193619, hpExp := Block17408.hpExp193619, ht := by decide },
  { original := ⟨17506, by norm_num⟩, p := 193619, hp := Block17408.hp193619, r := 161812, t := 154445, hrt := by decide, hc1 := Block17408.hc1193619, hpExp := Block17408.hpExp193619, ht := by decide },
  { original := ⟨17507, by norm_num⟩, p := 193649, hp := Block17408.hp193649, r := 156140, t := 87260, hrt := by decide, hc1 := Block17408.hc1193649, hpExp := Block17408.hpExp193649, ht := by decide },
  { original := ⟨17508, by norm_num⟩, p := 193663, hp := Block17408.hp193663, r := 100230, t := 94371, hrt := by decide, hc1 := Block17408.hc1193663, hpExp := Block17408.hpExp193663, ht := by decide },
  { original := ⟨17509, by norm_num⟩, p := 193679, hp := Block17408.hp193679, r := 38752, t := 10920, hrt := by decide, hc1 := Block17408.hc1193679, hpExp := Block17408.hpExp193679, ht := by decide },
  { original := ⟨17510, by norm_num⟩, p := 193703, hp := Block17408.hp193703, r := 23299, t := 43128, hrt := by decide, hc1 := Block17408.hc1193703, hpExp := Block17408.hpExp193703, ht := by decide },
  { original := ⟨17511, by norm_num⟩, p := 193703, hp := Block17408.hp193703, r := 46971, t := 44841, hrt := by decide, hc1 := Block17408.hc1193703, hpExp := Block17408.hpExp193703, ht := by decide },
  { original := ⟨17512, by norm_num⟩, p := 193703, hp := Block17408.hp193703, r := 165318, t := 105734, hrt := by decide, hc1 := Block17408.hc1193703, hpExp := Block17408.hpExp193703, ht := by decide },
  { original := ⟨17513, by norm_num⟩, p := 193727, hp := Block17408.hp193727, r := 2152, t := 161538, hrt := by decide, hc1 := Block17408.hc1193727, hpExp := Block17408.hpExp193727, ht := by decide },
  { original := ⟨17514, by norm_num⟩, p := 193727, hp := Block17408.hp193727, r := 7130, t := 127532, hrt := by decide, hc1 := Block17408.hc1193727, hpExp := Block17408.hpExp193727, ht := by decide },
  { original := ⟨17515, by norm_num⟩, p := 193727, hp := Block17408.hp193727, r := 122098, t := 98384, hrt := by decide, hc1 := Block17408.hc1193727, hpExp := Block17408.hpExp193727, ht := by decide },
  { original := ⟨17516, by norm_num⟩, p := 193741, hp := Block17408.hp193741, r := 108215, t := 174566, hrt := by decide, hc1 := Block17408.hc1193741, hpExp := Block17408.hpExp193741, ht := by decide },
  { original := ⟨17517, by norm_num⟩, p := 193771, hp := Block17408.hp193771, r := 73298, t := 158606, hrt := by decide, hc1 := Block17408.hc1193771, hpExp := Block17408.hpExp193771, ht := by decide },
  { original := ⟨17518, by norm_num⟩, p := 193771, hp := Block17408.hp193771, r := 84765, t := 169820, hrt := by decide, hc1 := Block17408.hc1193771, hpExp := Block17408.hpExp193771, ht := by decide },
  { original := ⟨17519, by norm_num⟩, p := 193771, hp := Block17408.hp193771, r := 192152, t := 59116, hrt := by decide, hc1 := Block17408.hc1193771, hpExp := Block17408.hpExp193771, ht := by decide },
  { original := ⟨17520, by norm_num⟩, p := 193793, hp := Block17408.hp193793, r := 154950, t := 70296, hrt := by decide, hc1 := Block17408.hc1193793, hpExp := Block17408.hpExp193793, ht := by decide },
  { original := ⟨17521, by norm_num⟩, p := 193799, hp := Block17408.hp193799, r := 100748, t := 127608, hrt := by decide, hc1 := Block17408.hc1193799, hpExp := Block17408.hpExp193799, ht := by decide },
  { original := ⟨17522, by norm_num⟩, p := 193811, hp := Block17408.hp193811, r := 191155, t := 68571, hrt := by decide, hc1 := Block17408.hc1193811, hpExp := Block17408.hpExp193811, ht := by decide },
  { original := ⟨17523, by norm_num⟩, p := 193813, hp := Block17408.hp193813, r := 65778, t := 37749, hrt := by decide, hc1 := Block17408.hc1193813, hpExp := Block17408.hpExp193813, ht := by decide },
  { original := ⟨17524, by norm_num⟩, p := 193841, hp := Block17408.hp193841, r := 55109, t := 165193, hrt := by decide, hc1 := Block17408.hc1193841, hpExp := Block17408.hpExp193841, ht := by decide },
  { original := ⟨17525, by norm_num⟩, p := 193859, hp := Block17408.hp193859, r := 48753, t := 118789, hrt := by decide, hc1 := Block17408.hc1193859, hpExp := Block17408.hpExp193859, ht := by decide },
  { original := ⟨17526, by norm_num⟩, p := 193861, hp := Block17408.hp193861, r := 171965, t := 174101, hrt := by decide, hc1 := Block17408.hc1193861, hpExp := Block17408.hpExp193861, ht := by decide },
  { original := ⟨17527, by norm_num⟩, p := 193873, hp := Block17408.hp193873, r := 91377, t := 96262, hrt := by decide, hc1 := Block17408.hc1193873, hpExp := Block17408.hpExp193873, ht := by decide },
  { original := ⟨17528, by norm_num⟩, p := 193877, hp := Block17408.hp193877, r := 125190, t := 73949, hrt := by decide, hc1 := Block17408.hc1193877, hpExp := Block17408.hpExp193877, ht := by decide },
  { original := ⟨17529, by norm_num⟩, p := 193883, hp := Block17408.hp193883, r := 137576, t := 79464, hrt := by decide, hc1 := Block17408.hc1193883, hpExp := Block17408.hpExp193883, ht := by decide },
  { original := ⟨17530, by norm_num⟩, p := 193939, hp := Block17408.hp193939, r := 56268, t := 57882, hrt := by decide, hc1 := Block17408.hc1193939, hpExp := Block17408.hpExp193939, ht := by decide },
  { original := ⟨17531, by norm_num⟩, p := 193951, hp := Block17408.hp193951, r := 66436, t := 100003, hrt := by decide, hc1 := Block17408.hc1193951, hpExp := Block17408.hpExp193951, ht := by decide },
  { original := ⟨17532, by norm_num⟩, p := 193957, hp := Block17408.hp193957, r := 129863, t := 140041, hrt := by decide, hc1 := Block17408.hc1193957, hpExp := Block17408.hpExp193957, ht := by decide },
  { original := ⟨17533, by norm_num⟩, p := 193957, hp := Block17408.hp193957, r := 146616, t := 149172, hrt := by decide, hc1 := Block17408.hc1193957, hpExp := Block17408.hpExp193957, ht := by decide },
  { original := ⟨17534, by norm_num⟩, p := 193957, hp := Block17408.hp193957, r := 149156, t := 98701, hrt := by decide, hc1 := Block17408.hc1193957, hpExp := Block17408.hpExp193957, ht := by decide },
  { original := ⟨17535, by norm_num⟩, p := 193979, hp := Block17408.hp193979, r := 188538, t := 59405, hrt := by decide, hc1 := Block17408.hc1193979, hpExp := Block17408.hpExp193979, ht := by decide },
  { original := ⟨17536, by norm_num⟩, p := 194003, hp := Block17408.hp194003, r := 86091, t := 169128, hrt := by decide, hc1 := Block17408.hc1194003, hpExp := Block17408.hpExp194003, ht := by decide },
  { original := ⟨17537, by norm_num⟩, p := 194017, hp := Block17408.hp194017, r := 54575, t := 85734, hrt := by decide, hc1 := Block17408.hc1194017, hpExp := Block17408.hpExp194017, ht := by decide },
  { original := ⟨17538, by norm_num⟩, p := 194017, hp := Block17408.hp194017, r := 141585, t := 162308, hrt := by decide, hc1 := Block17408.hc1194017, hpExp := Block17408.hpExp194017, ht := by decide },
  { original := ⟨17539, by norm_num⟩, p := 194017, hp := Block17408.hp194017, r := 182155, t := 139992, hrt := by decide, hc1 := Block17408.hc1194017, hpExp := Block17408.hpExp194017, ht := by decide },
  { original := ⟨17540, by norm_num⟩, p := 194027, hp := Block17408.hp194027, r := 160589, t := 136838, hrt := by decide, hc1 := Block17408.hc1194027, hpExp := Block17408.hpExp194027, ht := by decide },
  { original := ⟨17541, by norm_num⟩, p := 194069, hp := Block17408.hp194069, r := 60418, t := 59600, hrt := by decide, hc1 := Block17408.hc1194069, hpExp := Block17408.hpExp194069, ht := by decide },
  { original := ⟨17542, by norm_num⟩, p := 194071, hp := Block17408.hp194071, r := 121617, t := 191769, hrt := by decide, hc1 := Block17408.hc1194071, hpExp := Block17408.hpExp194071, ht := by decide },
  { original := ⟨17543, by norm_num⟩, p := 194083, hp := Block17408.hp194083, r := 53038, t := 178899, hrt := by decide, hc1 := Block17408.hc1194083, hpExp := Block17408.hpExp194083, ht := by decide },
  { original := ⟨17544, by norm_num⟩, p := 194113, hp := Block17408.hp194113, r := 97487, t := 1397, hrt := by decide, hc1 := Block17408.hc1194113, hpExp := Block17408.hpExp194113, ht := by decide },
  { original := ⟨17545, by norm_num⟩, p := 194179, hp := Block17408.hp194179, r := 169636, t := 180189, hrt := by decide, hc1 := Block17408.hc1194179, hpExp := Block17408.hpExp194179, ht := by decide },
  { original := ⟨17546, by norm_num⟩, p := 194263, hp := Block17408.hp194263, r := 144291, t := 173583, hrt := by decide, hc1 := Block17408.hc1194263, hpExp := Block17408.hpExp194263, ht := by decide },
  { original := ⟨17547, by norm_num⟩, p := 194269, hp := Block17408.hp194269, r := 105849, t := 105981, hrt := by decide, hc1 := Block17408.hc1194269, hpExp := Block17408.hpExp194269, ht := by decide },
  { original := ⟨17548, by norm_num⟩, p := 194309, hp := Block17408.hp194309, r := 29343, t := 63906, hrt := by decide, hc1 := Block17408.hc1194309, hpExp := Block17408.hpExp194309, ht := by decide },
  { original := ⟨17549, by norm_num⟩, p := 194353, hp := Block17408.hp194353, r := 130585, t := 156189, hrt := by decide, hc1 := Block17408.hc1194353, hpExp := Block17408.hpExp194353, ht := by decide },
  { original := ⟨17550, by norm_num⟩, p := 194377, hp := Block17408.hp194377, r := 96731, t := 67310, hrt := by decide, hc1 := Block17408.hc1194377, hpExp := Block17408.hpExp194377, ht := by decide },
  { original := ⟨17551, by norm_num⟩, p := 194413, hp := Block17408.hp194413, r := 63001, t := 69169, hrt := by decide, hc1 := Block17408.hc1194413, hpExp := Block17408.hpExp194413, ht := by decide },
  { original := ⟨17552, by norm_num⟩, p := 194431, hp := Block17408.hp194431, r := 93412, t := 134179, hrt := by decide, hc1 := Block17408.hc1194431, hpExp := Block17408.hpExp194431, ht := by decide },
  { original := ⟨17553, by norm_num⟩, p := 194431, hp := Block17408.hp194431, r := 141821, t := 182117, hrt := by decide, hc1 := Block17408.hc1194431, hpExp := Block17408.hpExp194431, ht := by decide },
  { original := ⟨17554, by norm_num⟩, p := 194431, hp := Block17408.hp194431, r := 170493, t := 72566, hrt := by decide, hc1 := Block17408.hc1194431, hpExp := Block17408.hpExp194431, ht := by decide },
  { original := ⟨17555, by norm_num⟩, p := 194443, hp := Block17408.hp194443, r := 179647, t := 88155, hrt := by decide, hc1 := Block17408.hc1194443, hpExp := Block17408.hpExp194443, ht := by decide },
  { original := ⟨17556, by norm_num⟩, p := 194471, hp := Block17408.hp194471, r := 125318, t := 93987, hrt := by decide, hc1 := Block17408.hc1194471, hpExp := Block17408.hpExp194471, ht := by decide },
  { original := ⟨17557, by norm_num⟩, p := 194479, hp := Block17408.hp194479, r := 16024, t := 27672, hrt := by decide, hc1 := Block17408.hc1194479, hpExp := Block17408.hpExp194479, ht := by decide },
  { original := ⟨17558, by norm_num⟩, p := 194479, hp := Block17408.hp194479, r := 134948, t := 166658, hrt := by decide, hc1 := Block17408.hc1194479, hpExp := Block17408.hpExp194479, ht := by decide },
  { original := ⟨17559, by norm_num⟩, p := 194479, hp := Block17408.hp194479, r := 158223, t := 149, hrt := by decide, hc1 := Block17408.hc1194479, hpExp := Block17408.hpExp194479, ht := by decide },
  { original := ⟨17560, by norm_num⟩, p := 194527, hp := Block17408.hp194527, r := 150897, t := 59239, hrt := by decide, hc1 := Block17408.hc1194527, hpExp := Block17408.hpExp194527, ht := by decide },
  { original := ⟨17561, by norm_num⟩, p := 194543, hp := Block17408.hp194543, r := 185621, t := 114226, hrt := by decide, hc1 := Block17408.hc1194543, hpExp := Block17408.hpExp194543, ht := by decide },
  { original := ⟨17562, by norm_num⟩, p := 194591, hp := Block17408.hp194591, r := 89600, t := 115441, hrt := by decide, hc1 := Block17408.hc1194591, hpExp := Block17408.hpExp194591, ht := by decide },
  { original := ⟨17563, by norm_num⟩, p := 194659, hp := Block17408.hp194659, r := 7100, t := 141756, hrt := by decide, hc1 := Block17408.hc1194659, hpExp := Block17408.hpExp194659, ht := by decide },
  { original := ⟨17564, by norm_num⟩, p := 194659, hp := Block17408.hp194659, r := 139557, t := 4803, hrt := by decide, hc1 := Block17408.hc1194659, hpExp := Block17408.hpExp194659, ht := by decide },
  { original := ⟨17565, by norm_num⟩, p := 194659, hp := Block17408.hp194659, r := 159192, t := 48100, hrt := by decide, hc1 := Block17408.hc1194659, hpExp := Block17408.hpExp194659, ht := by decide },
  { original := ⟨17566, by norm_num⟩, p := 194671, hp := Block17408.hp194671, r := 57401, t := 119610, hrt := by decide, hc1 := Block17408.hc1194671, hpExp := Block17408.hpExp194671, ht := by decide },
  { original := ⟨17567, by norm_num⟩, p := 194681, hp := Block17408.hp194681, r := 31461, t := 84185, hrt := by decide, hc1 := Block17408.hc1194681, hpExp := Block17408.hpExp194681, ht := by decide },
  { original := ⟨17568, by norm_num⟩, p := 194681, hp := Block17408.hp194681, r := 119053, t := 141311, hrt := by decide, hc1 := Block17408.hc1194681, hpExp := Block17408.hpExp194681, ht := by decide },
  { original := ⟨17569, by norm_num⟩, p := 194681, hp := Block17408.hp194681, r := 193012, t := 163866, hrt := by decide, hc1 := Block17408.hc1194681, hpExp := Block17408.hpExp194681, ht := by decide },
  { original := ⟨17570, by norm_num⟩, p := 194687, hp := Block17408.hp194687, r := 126471, t := 96563, hrt := by decide, hc1 := Block17408.hc1194687, hpExp := Block17408.hpExp194687, ht := by decide },
  { original := ⟨17571, by norm_num⟩, p := 194707, hp := Block17408.hp194707, r := 147403, t := 161019, hrt := by decide, hc1 := Block17408.hc1194707, hpExp := Block17408.hpExp194707, ht := by decide },
  { original := ⟨17572, by norm_num⟩, p := 194713, hp := Block17408.hp194713, r := 40166, t := 48280, hrt := by decide, hc1 := Block17408.hc1194713, hpExp := Block17408.hpExp194713, ht := by decide },
  { original := ⟨17573, by norm_num⟩, p := 194723, hp := Block17408.hp194723, r := 1170, t := 180875, hrt := by decide, hc1 := Block17408.hc1194723, hpExp := Block17408.hpExp194723, ht := by decide },
  { original := ⟨17574, by norm_num⟩, p := 194723, hp := Block17408.hp194723, r := 31566, t := 61407, hrt := by decide, hc1 := Block17408.hc1194723, hpExp := Block17408.hpExp194723, ht := by decide },
  { original := ⟨17575, by norm_num⟩, p := 194723, hp := Block17408.hp194723, r := 143146, t := 147164, hrt := by decide, hc1 := Block17408.hc1194723, hpExp := Block17408.hpExp194723, ht := by decide },
  { original := ⟨17576, by norm_num⟩, p := 194729, hp := Block17408.hp194729, r := 184262, t := 49665, hrt := by decide, hc1 := Block17408.hc1194729, hpExp := Block17408.hpExp194729, ht := by decide },
  { original := ⟨17577, by norm_num⟩, p := 194749, hp := Block17408.hp194749, r := 88456, t := 72048, hrt := by decide, hc1 := Block17408.hc1194749, hpExp := Block17408.hpExp194749, ht := by decide },
  { original := ⟨17578, by norm_num⟩, p := 194749, hp := Block17408.hp194749, r := 104809, t := 172759, hrt := by decide, hc1 := Block17408.hc1194749, hpExp := Block17408.hpExp194749, ht := by decide },
  { original := ⟨17579, by norm_num⟩, p := 194749, hp := Block17408.hp194749, r := 125334, t := 144691, hrt := by decide, hc1 := Block17408.hc1194749, hpExp := Block17408.hpExp194749, ht := by decide },
  { original := ⟨17580, by norm_num⟩, p := 194771, hp := Block17408.hp194771, r := 39953, t := 43711, hrt := by decide, hc1 := Block17408.hc1194771, hpExp := Block17408.hpExp194771, ht := by decide },
  { original := ⟨17581, by norm_num⟩, p := 194771, hp := Block17408.hp194771, r := 43672, t := 98458, hrt := by decide, hc1 := Block17408.hc1194771, hpExp := Block17408.hpExp194771, ht := by decide },
  { original := ⟨17582, by norm_num⟩, p := 194771, hp := Block17408.hp194771, r := 120960, t := 52602, hrt := by decide, hc1 := Block17408.hc1194771, hpExp := Block17408.hpExp194771, ht := by decide },
  { original := ⟨17583, by norm_num⟩, p := 194813, hp := Block17408.hp194813, r := 82555, t := 50537, hrt := by decide, hc1 := Block17408.hc1194813, hpExp := Block17408.hpExp194813, ht := by decide },
  { original := ⟨17584, by norm_num⟩, p := 194813, hp := Block17408.hp194813, r := 88650, t := 86146, hrt := by decide, hc1 := Block17408.hc1194813, hpExp := Block17408.hpExp194813, ht := by decide },
  { original := ⟨17585, by norm_num⟩, p := 194813, hp := Block17408.hp194813, r := 93281, t := 58130, hrt := by decide, hc1 := Block17408.hc1194813, hpExp := Block17408.hpExp194813, ht := by decide },
  { original := ⟨17586, by norm_num⟩, p := 194819, hp := Block17408.hp194819, r := 58448, t := 102377, hrt := by decide, hc1 := Block17408.hc1194819, hpExp := Block17408.hpExp194819, ht := by decide },
  { original := ⟨17587, by norm_num⟩, p := 194819, hp := Block17408.hp194819, r := 102546, t := 70759, hrt := by decide, hc1 := Block17408.hc1194819, hpExp := Block17408.hpExp194819, ht := by decide },
  { original := ⟨17588, by norm_num⟩, p := 194819, hp := Block17408.hp194819, r := 163069, t := 21683, hrt := by decide, hc1 := Block17408.hc1194819, hpExp := Block17408.hpExp194819, ht := by decide },
  { original := ⟨17589, by norm_num⟩, p := 194839, hp := Block17408.hp194839, r := 184757, t := 15904, hrt := by decide, hc1 := Block17408.hc1194839, hpExp := Block17408.hpExp194839, ht := by decide },
  { original := ⟨17590, by norm_num⟩, p := 194863, hp := Block17408.hp194863, r := 86051, t := 130728, hrt := by decide, hc1 := Block17408.hc1194863, hpExp := Block17408.hpExp194863, ht := by decide },
  { original := ⟨17591, by norm_num⟩, p := 194867, hp := Block17408.hp194867, r := 26789, t := 188244, hrt := by decide, hc1 := Block17408.hc1194867, hpExp := Block17408.hpExp194867, ht := by decide },
  { original := ⟨17592, by norm_num⟩, p := 194869, hp := Block17408.hp194869, r := 158893, t := 7112, hrt := by decide, hc1 := Block17408.hc1194869, hpExp := Block17408.hpExp194869, ht := by decide },
  { original := ⟨17593, by norm_num⟩, p := 194899, hp := Block17408.hp194899, r := 159099, t := 115160, hrt := by decide, hc1 := Block17408.hc1194899, hpExp := Block17408.hpExp194899, ht := by decide },
  { original := ⟨17594, by norm_num⟩, p := 194911, hp := Block17408.hp194911, r := 68734, t := 188147, hrt := by decide, hc1 := Block17408.hc1194911, hpExp := Block17408.hpExp194911, ht := by decide },
  { original := ⟨17595, by norm_num⟩, p := 194963, hp := Block17408.hp194963, r := 186718, t := 80297, hrt := by decide, hc1 := Block17408.hc1194963, hpExp := Block17408.hpExp194963, ht := by decide },
  { original := ⟨17596, by norm_num⟩, p := 194977, hp := Block17408.hp194977, r := 15391, t := 37404, hrt := by decide, hc1 := Block17408.hc1194977, hpExp := Block17408.hpExp194977, ht := by decide },
  { original := ⟨17597, by norm_num⟩, p := 194977, hp := Block17408.hp194977, r := 134279, t := 60998, hrt := by decide, hc1 := Block17408.hc1194977, hpExp := Block17408.hpExp194977, ht := by decide },
  { original := ⟨17598, by norm_num⟩, p := 194977, hp := Block17408.hp194977, r := 157246, t := 96575, hrt := by decide, hc1 := Block17408.hc1194977, hpExp := Block17408.hpExp194977, ht := by decide },
  { original := ⟨17599, by norm_num⟩, p := 194981, hp := Block17408.hp194981, r := 35281, t := 155579, hrt := by decide, hc1 := Block17408.hc1194981, hpExp := Block17408.hpExp194981, ht := by decide },
  { original := ⟨17600, by norm_num⟩, p := 194989, hp := Block17408.hp194989, r := 38452, t := 36580, hrt := by decide, hc1 := Block17408.hc1194989, hpExp := Block17408.hpExp194989, ht := by decide },
  { original := ⟨17601, by norm_num⟩, p := 195043, hp := Block17408.hp195043, r := 135738, t := 130956, hrt := by decide, hc1 := Block17408.hc1195043, hpExp := Block17408.hpExp195043, ht := by decide },
  { original := ⟨17602, by norm_num⟩, p := 195047, hp := Block17408.hp195047, r := 178590, t := 75587, hrt := by decide, hc1 := Block17408.hc1195047, hpExp := Block17408.hpExp195047, ht := by decide },
  { original := ⟨17603, by norm_num⟩, p := 195053, hp := Block17408.hp195053, r := 40328, t := 55224, hrt := by decide, hc1 := Block17408.hc1195053, hpExp := Block17408.hpExp195053, ht := by decide },
  { original := ⟨17604, by norm_num⟩, p := 195053, hp := Block17408.hp195053, r := 42811, t := 167391, hrt := by decide, hc1 := Block17408.hc1195053, hpExp := Block17408.hpExp195053, ht := by decide },
  { original := ⟨17605, by norm_num⟩, p := 195053, hp := Block17408.hp195053, r := 85934, t := 167491, hrt := by decide, hc1 := Block17408.hc1195053, hpExp := Block17408.hpExp195053, ht := by decide },
  { original := ⟨17606, by norm_num⟩, p := 195071, hp := Block17408.hp195071, r := 159262, t := 150518, hrt := by decide, hc1 := Block17408.hc1195071, hpExp := Block17408.hpExp195071, ht := by decide },
  { original := ⟨17607, by norm_num⟩, p := 195077, hp := Block17408.hp195077, r := 89152, t := 106568, hrt := by decide, hc1 := Block17408.hc1195077, hpExp := Block17408.hpExp195077, ht := by decide },
  { original := ⟨17608, by norm_num⟩, p := 195089, hp := Block17408.hp195089, r := 84325, t := 92790, hrt := by decide, hc1 := Block17408.hc1195089, hpExp := Block17408.hpExp195089, ht := by decide },
  { original := ⟨17609, by norm_num⟩, p := 195127, hp := Block17408.hp195127, r := 80370, t := 37457, hrt := by decide, hc1 := Block17408.hc1195127, hpExp := Block17408.hpExp195127, ht := by decide },
  { original := ⟨17610, by norm_num⟩, p := 195127, hp := Block17408.hp195127, r := 97516, t := 176449, hrt := by decide, hc1 := Block17408.hc1195127, hpExp := Block17408.hpExp195127, ht := by decide },
  { original := ⟨17611, by norm_num⟩, p := 195127, hp := Block17408.hp195127, r := 153431, t := 176348, hrt := by decide, hc1 := Block17408.hc1195127, hpExp := Block17408.hpExp195127, ht := by decide },
  { original := ⟨17612, by norm_num⟩, p := 195157, hp := Block17408.hp195157, r := 47933, t := 79217, hrt := by decide, hc1 := Block17408.hc1195157, hpExp := Block17408.hpExp195157, ht := by decide },
  { original := ⟨17613, by norm_num⟩, p := 195157, hp := Block17408.hp195157, r := 141224, t := 151866, hrt := by decide, hc1 := Block17408.hc1195157, hpExp := Block17408.hpExp195157, ht := by decide },
  { original := ⟨17614, by norm_num⟩, p := 195157, hp := Block17408.hp195157, r := 174082, t := 159231, hrt := by decide, hc1 := Block17408.hc1195157, hpExp := Block17408.hpExp195157, ht := by decide },
  { original := ⟨17615, by norm_num⟩, p := 195161, hp := Block17408.hp195161, r := 158222, t := 157690, hrt := by decide, hc1 := Block17408.hc1195161, hpExp := Block17408.hpExp195161, ht := by decide },
  { original := ⟨17616, by norm_num⟩, p := 195197, hp := Block17408.hp195197, r := 193961, t := 86944, hrt := by decide, hc1 := Block17408.hc1195197, hpExp := Block17408.hpExp195197, ht := by decide },
  { original := ⟨17617, by norm_num⟩, p := 195203, hp := Block17408.hp195203, r := 48630, t := 20606, hrt := by decide, hc1 := Block17408.hc1195203, hpExp := Block17408.hpExp195203, ht := by decide },
  { original := ⟨17618, by norm_num⟩, p := 195203, hp := Block17408.hp195203, r := 63355, t := 155190, hrt := by decide, hc1 := Block17408.hc1195203, hpExp := Block17408.hpExp195203, ht := by decide },
  { original := ⟨17619, by norm_num⟩, p := 195203, hp := Block17408.hp195203, r := 75362, t := 19407, hrt := by decide, hc1 := Block17408.hc1195203, hpExp := Block17408.hpExp195203, ht := by decide },
  { original := ⟨17620, by norm_num⟩, p := 195229, hp := Block17408.hp195229, r := 57080, t := 30105, hrt := by decide, hc1 := Block17408.hc1195229, hpExp := Block17408.hpExp195229, ht := by decide },
  { original := ⟨17621, by norm_num⟩, p := 195253, hp := Block17408.hp195253, r := 7383, t := 97585, hrt := by decide, hc1 := Block17408.hc1195253, hpExp := Block17408.hpExp195253, ht := by decide },
  { original := ⟨17622, by norm_num⟩, p := 195259, hp := Block17408.hp195259, r := 41029, t := 60957, hrt := by decide, hc1 := Block17408.hc1195259, hpExp := Block17408.hpExp195259, ht := by decide },
  { original := ⟨17623, by norm_num⟩, p := 195259, hp := Block17408.hp195259, r := 54910, t := 184536, hrt := by decide, hc1 := Block17408.hc1195259, hpExp := Block17408.hpExp195259, ht := by decide },
  { original := ⟨17624, by norm_num⟩, p := 195259, hp := Block17408.hp195259, r := 103234, t := 145025, hrt := by decide, hc1 := Block17408.hc1195259, hpExp := Block17408.hpExp195259, ht := by decide },
  { original := ⟨17625, by norm_num⟩, p := 195277, hp := Block17408.hp195277, r := 103530, t := 48652, hrt := by decide, hc1 := Block17408.hc1195277, hpExp := Block17408.hpExp195277, ht := by decide },
  { original := ⟨17626, by norm_num⟩, p := 195281, hp := Block17408.hp195281, r := 185109, t := 44711, hrt := by decide, hc1 := Block17408.hc1195281, hpExp := Block17408.hpExp195281, ht := by decide },
  { original := ⟨17627, by norm_num⟩, p := 195311, hp := Block17408.hp195311, r := 137333, t := 62094, hrt := by decide, hc1 := Block17408.hc1195311, hpExp := Block17408.hpExp195311, ht := by decide },
  { original := ⟨17628, by norm_num⟩, p := 195329, hp := Block17408.hp195329, r := 68256, t := 44435, hrt := by decide, hc1 := Block17408.hc1195329, hpExp := Block17408.hpExp195329, ht := by decide },
  { original := ⟨17629, by norm_num⟩, p := 195341, hp := Block17408.hp195341, r := 101534, t := 84677, hrt := by decide, hc1 := Block17408.hc1195341, hpExp := Block17408.hpExp195341, ht := by decide },
  { original := ⟨17630, by norm_num⟩, p := 195343, hp := Block17408.hp195343, r := 154761, t := 176289, hrt := by decide, hc1 := Block17408.hc1195343, hpExp := Block17408.hpExp195343, ht := by decide },
  { original := ⟨17631, by norm_num⟩, p := 195389, hp := Block17408.hp195389, r := 19796, t := 75224, hrt := by decide, hc1 := Block17408.hc1195389, hpExp := Block17408.hpExp195389, ht := by decide },
  { original := ⟨17632, by norm_num⟩, p := 195389, hp := Block17408.hp195389, r := 33846, t := 22056, hrt := by decide, hc1 := Block17408.hc1195389, hpExp := Block17408.hpExp195389, ht := by decide },
  { original := ⟨17633, by norm_num⟩, p := 195389, hp := Block17408.hp195389, r := 50270, t := 98109, hrt := by decide, hc1 := Block17408.hc1195389, hpExp := Block17408.hpExp195389, ht := by decide },
  { original := ⟨17634, by norm_num⟩, p := 195401, hp := Block17408.hp195401, r := 181797, t := 98838, hrt := by decide, hc1 := Block17408.hc1195401, hpExp := Block17408.hpExp195401, ht := by decide },
  { original := ⟨17635, by norm_num⟩, p := 195413, hp := Block17408.hp195413, r := 123088, t := 132332, hrt := by decide, hc1 := Block17408.hc1195413, hpExp := Block17408.hpExp195413, ht := by decide },
  { original := ⟨17636, by norm_num⟩, p := 195413, hp := Block17408.hp195413, r := 142720, t := 161049, hrt := by decide, hc1 := Block17408.hc1195413, hpExp := Block17408.hpExp195413, ht := by decide },
  { original := ⟨17637, by norm_num⟩, p := 195413, hp := Block17408.hp195413, r := 170974, t := 97445, hrt := by decide, hc1 := Block17408.hc1195413, hpExp := Block17408.hpExp195413, ht := by decide },
  { original := ⟨17638, by norm_num⟩, p := 195427, hp := Block17408.hp195427, r := 46908, t := 84029, hrt := by decide, hc1 := Block17408.hc1195427, hpExp := Block17408.hpExp195427, ht := by decide },
  { original := ⟨17639, by norm_num⟩, p := 195457, hp := Block17408.hp195457, r := 16587, t := 61828, hrt := by decide, hc1 := Block17408.hc1195457, hpExp := Block17408.hpExp195457, ht := by decide },
  { original := ⟨17640, by norm_num⟩, p := 195457, hp := Block17408.hp195457, r := 28330, t := 60502, hrt := by decide, hc1 := Block17408.hc1195457, hpExp := Block17408.hpExp195457, ht := by decide },
  { original := ⟨17641, by norm_num⟩, p := 195457, hp := Block17408.hp195457, r := 72329, t := 73127, hrt := by decide, hc1 := Block17408.hc1195457, hpExp := Block17408.hpExp195457, ht := by decide },
  { original := ⟨17642, by norm_num⟩, p := 195497, hp := Block17408.hp195497, r := 132947, t := 194766, hrt := by decide, hc1 := Block17408.hc1195497, hpExp := Block17408.hpExp195497, ht := by decide },
  { original := ⟨17643, by norm_num⟩, p := 195527, hp := Block17408.hp195527, r := 173581, t := 89962, hrt := by decide, hc1 := Block17408.hc1195527, hpExp := Block17408.hpExp195527, ht := by decide },
  { original := ⟨17644, by norm_num⟩, p := 195539, hp := Block17408.hp195539, r := 16109, t := 192422, hrt := by decide, hc1 := Block17408.hc1195539, hpExp := Block17408.hpExp195539, ht := by decide },
  { original := ⟨17645, by norm_num⟩, p := 195539, hp := Block17408.hp195539, r := 27611, t := 121703, hrt := by decide, hc1 := Block17408.hc1195539, hpExp := Block17408.hpExp195539, ht := by decide },
  { original := ⟨17646, by norm_num⟩, p := 195539, hp := Block17408.hp195539, r := 192802, t := 76953, hrt := by decide, hc1 := Block17408.hc1195539, hpExp := Block17408.hpExp195539, ht := by decide },
  { original := ⟨17647, by norm_num⟩, p := 195541, hp := Block17408.hp195541, r := 59614, t := 37268, hrt := by decide, hc1 := Block17408.hc1195541, hpExp := Block17408.hpExp195541, ht := by decide },
  { original := ⟨17648, by norm_num⟩, p := 195541, hp := Block17408.hp195541, r := 150756, t := 15194, hrt := by decide, hc1 := Block17408.hc1195541, hpExp := Block17408.hpExp195541, ht := by decide },
  { original := ⟨17649, by norm_num⟩, p := 195541, hp := Block17408.hp195541, r := 181305, t := 143079, hrt := by decide, hc1 := Block17408.hc1195541, hpExp := Block17408.hpExp195541, ht := by decide },
  { original := ⟨17650, by norm_num⟩, p := 195581, hp := Block17408.hp195581, r := 15636, t := 182877, hrt := by decide, hc1 := Block17408.hc1195581, hpExp := Block17408.hpExp195581, ht := by decide },
  { original := ⟨17651, by norm_num⟩, p := 195593, hp := Block17408.hp195593, r := 138155, t := 37859, hrt := by decide, hc1 := Block17408.hc1195593, hpExp := Block17408.hpExp195593, ht := by decide },
  { original := ⟨17652, by norm_num⟩, p := 195659, hp := Block17408.hp195659, r := 73155, t := 80912, hrt := by decide, hc1 := Block17408.hc1195659, hpExp := Block17408.hpExp195659, ht := by decide },
  { original := ⟨17653, by norm_num⟩, p := 195659, hp := Block17408.hp195659, r := 145747, t := 115596, hrt := by decide, hc1 := Block17408.hc1195659, hpExp := Block17408.hpExp195659, ht := by decide },
  { original := ⟨17654, by norm_num⟩, p := 195659, hp := Block17408.hp195659, r := 154307, t := 194810, hrt := by decide, hc1 := Block17408.hc1195659, hpExp := Block17408.hpExp195659, ht := by decide },
  { original := ⟨17655, by norm_num⟩, p := 195677, hp := Block17408.hp195677, r := 83809, t := 33148, hrt := by decide, hc1 := Block17408.hc1195677, hpExp := Block17408.hpExp195677, ht := by decide },
  { original := ⟨17656, by norm_num⟩, p := 195691, hp := Block17408.hp195691, r := 12213, t := 16944, hrt := by decide, hc1 := Block17408.hc1195691, hpExp := Block17408.hpExp195691, ht := by decide },
  { original := ⟨17657, by norm_num⟩, p := 195697, hp := Block17408.hp195697, r := 138049, t := 186138, hrt := by decide, hc1 := Block17408.hc1195697, hpExp := Block17408.hpExp195697, ht := by decide },
  { original := ⟨17658, by norm_num⟩, p := 195731, hp := Block17408.hp195731, r := 65577, t := 90359, hrt := by decide, hc1 := Block17408.hc1195731, hpExp := Block17408.hpExp195731, ht := by decide },
  { original := ⟨17659, by norm_num⟩, p := 195733, hp := Block17408.hp195733, r := 126092, t := 46846, hrt := by decide, hc1 := Block17408.hc1195733, hpExp := Block17408.hpExp195733, ht := by decide },
  { original := ⟨17660, by norm_num⟩, p := 195737, hp := Block17408.hp195737, r := 161797, t := 126974, hrt := by decide, hc1 := Block17408.hc1195737, hpExp := Block17408.hpExp195737, ht := by decide },
  { original := ⟨17661, by norm_num⟩, p := 195743, hp := Block17408.hp195743, r := 148943, t := 140138, hrt := by decide, hc1 := Block17408.hc1195743, hpExp := Block17408.hpExp195743, ht := by decide },
  { original := ⟨17662, by norm_num⟩, p := 195751, hp := Block17408.hp195751, r := 109776, t := 173431, hrt := by decide, hc1 := Block17408.hc1195751, hpExp := Block17408.hpExp195751, ht := by decide },
  { original := ⟨17663, by norm_num⟩, p := 195761, hp := Block17408.hp195761, r := 49953, t := 20791, hrt := by decide, hc1 := Block17408.hc1195761, hpExp := Block17408.hpExp195761, ht := by decide },
  { original := ⟨17664, by norm_num⟩, p := 195787, hp := Block17408.hp195787, r := 1998, t := 18345, hrt := by decide, hc1 := Block17408.hc1195787, hpExp := Block17408.hpExp195787, ht := by decide },
  { original := ⟨17665, by norm_num⟩, p := 195787, hp := Block17408.hp195787, r := 111512, t := 170033, hrt := by decide, hc1 := Block17408.hc1195787, hpExp := Block17408.hpExp195787, ht := by decide },
  { original := ⟨17666, by norm_num⟩, p := 195787, hp := Block17408.hp195787, r := 120521, t := 7409, hrt := by decide, hc1 := Block17408.hc1195787, hpExp := Block17408.hpExp195787, ht := by decide },
  { original := ⟨17667, by norm_num⟩, p := 195791, hp := Block17408.hp195791, r := 1111, t := 134224, hrt := by decide, hc1 := Block17408.hc1195791, hpExp := Block17408.hpExp195791, ht := by decide },
  { original := ⟨17668, by norm_num⟩, p := 195791, hp := Block17408.hp195791, r := 61958, t := 26553, hrt := by decide, hc1 := Block17408.hc1195791, hpExp := Block17408.hpExp195791, ht := by decide },
  { original := ⟨17669, by norm_num⟩, p := 195791, hp := Block17408.hp195791, r := 106823, t := 35014, hrt := by decide, hc1 := Block17408.hc1195791, hpExp := Block17408.hpExp195791, ht := by decide },
  { original := ⟨17670, by norm_num⟩, p := 195817, hp := Block17408.hp195817, r := 105162, t := 31685, hrt := by decide, hc1 := Block17408.hc1195817, hpExp := Block17408.hpExp195817, ht := by decide },
  { original := ⟨17671, by norm_num⟩, p := 195863, hp := Block17408.hp195863, r := 98361, t := 19519, hrt := by decide, hc1 := Block17408.hc1195863, hpExp := Block17408.hpExp195863, ht := by decide },
  { original := ⟨17672, by norm_num⟩, p := 195883, hp := Block17408.hp195883, r := 140241, t := 85310, hrt := by decide, hc1 := Block17408.hc1195883, hpExp := Block17408.hpExp195883, ht := by decide },
  { original := ⟨17673, by norm_num⟩, p := 195887, hp := Block17408.hp195887, r := 42829, t := 28825, hrt := by decide, hc1 := Block17408.hc1195887, hpExp := Block17408.hpExp195887, ht := by decide },
  { original := ⟨17674, by norm_num⟩, p := 195893, hp := Block17408.hp195893, r := 67920, t := 191957, hrt := by decide, hc1 := Block17408.hc1195893, hpExp := Block17408.hpExp195893, ht := by decide },
  { original := ⟨17675, by norm_num⟩, p := 195907, hp := Block17408.hp195907, r := 151609, t := 8766, hrt := by decide, hc1 := Block17408.hc1195907, hpExp := Block17408.hpExp195907, ht := by decide },
  { original := ⟨17676, by norm_num⟩, p := 195913, hp := Block17408.hp195913, r := 11483, t := 28557, hrt := by decide, hc1 := Block17408.hc1195913, hpExp := Block17408.hpExp195913, ht := by decide },
  { original := ⟨17677, by norm_num⟩, p := 195919, hp := Block17408.hp195919, r := 189519, t := 5549, hrt := by decide, hc1 := Block17408.hc1195919, hpExp := Block17408.hpExp195919, ht := by decide },
  { original := ⟨17678, by norm_num⟩, p := 195967, hp := Block17408.hp195967, r := 167765, t := 35182, hrt := by decide, hc1 := Block17408.hc1195967, hpExp := Block17408.hpExp195967, ht := by decide },
  { original := ⟨17679, by norm_num⟩, p := 195971, hp := Block17408.hp195971, r := 29365, t := 19905, hrt := by decide, hc1 := Block17408.hc1195971, hpExp := Block17408.hpExp195971, ht := by decide },
  { original := ⟨17680, by norm_num⟩, p := 195977, hp := Block17408.hp195977, r := 129082, t := 137273, hrt := by decide, hc1 := Block17408.hc1195977, hpExp := Block17408.hpExp195977, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime17408 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert17408 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert17408_original : CertSeq 17408 cert17408 := by intro i; fin_cases i <;> rfl

theorem cert17408_rawRoot (i : Fin 256) : rawEval (cert17408 i).p (cert17408 i).r = 0 := by
  exact cert_rawRoot (cert17408 i)

@[simp] theorem prime17408_absNorm (i : Fin 256) :
    (prime17408 i).asIdeal.absNorm = (cert17408 i).p := by
  simp [prime17408]

@[simp] theorem prime17408_inertiaDeg (i : Fin 256) :
    (prime17408 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime17408]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert17408_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert17408_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17408_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17408_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
