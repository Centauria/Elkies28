import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block70912
theorem hp896927 : Nat.Prime 896927 := by norm_num
theorem hc1896927 : (K28Cubic.c1 : ZMod 896927) ≠ 0 := by decide
theorem hpExp896927 : ¬ 896927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896947 : Nat.Prime 896947 := by norm_num
theorem hc1896947 : (K28Cubic.c1 : ZMod 896947) ≠ 0 := by decide
theorem hpExp896947 : ¬ 896947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896963 : Nat.Prime 896963 := by norm_num
theorem hc1896963 : (K28Cubic.c1 : ZMod 896963) ≠ 0 := by decide
theorem hpExp896963 : ¬ 896963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897007 : Nat.Prime 897007 := by norm_num
theorem hc1897007 : (K28Cubic.c1 : ZMod 897007) ≠ 0 := by decide
theorem hpExp897007 : ¬ 897007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897011 : Nat.Prime 897011 := by norm_num
theorem hc1897011 : (K28Cubic.c1 : ZMod 897011) ≠ 0 := by decide
theorem hpExp897011 : ¬ 897011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897049 : Nat.Prime 897049 := by norm_num
theorem hc1897049 : (K28Cubic.c1 : ZMod 897049) ≠ 0 := by decide
theorem hpExp897049 : ¬ 897049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897059 : Nat.Prime 897059 := by norm_num
theorem hc1897059 : (K28Cubic.c1 : ZMod 897059) ≠ 0 := by decide
theorem hpExp897059 : ¬ 897059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897077 : Nat.Prime 897077 := by norm_num
theorem hc1897077 : (K28Cubic.c1 : ZMod 897077) ≠ 0 := by decide
theorem hpExp897077 : ¬ 897077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897103 : Nat.Prime 897103 := by norm_num
theorem hc1897103 : (K28Cubic.c1 : ZMod 897103) ≠ 0 := by decide
theorem hpExp897103 : ¬ 897103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897137 : Nat.Prime 897137 := by norm_num
theorem hc1897137 : (K28Cubic.c1 : ZMod 897137) ≠ 0 := by decide
theorem hpExp897137 : ¬ 897137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897157 : Nat.Prime 897157 := by norm_num
theorem hc1897157 : (K28Cubic.c1 : ZMod 897157) ≠ 0 := by decide
theorem hpExp897157 : ¬ 897157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897229 : Nat.Prime 897229 := by norm_num
theorem hc1897229 : (K28Cubic.c1 : ZMod 897229) ≠ 0 := by decide
theorem hpExp897229 : ¬ 897229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897241 : Nat.Prime 897241 := by norm_num
theorem hc1897241 : (K28Cubic.c1 : ZMod 897241) ≠ 0 := by decide
theorem hpExp897241 : ¬ 897241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897251 : Nat.Prime 897251 := by norm_num
theorem hc1897251 : (K28Cubic.c1 : ZMod 897251) ≠ 0 := by decide
theorem hpExp897251 : ¬ 897251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897269 : Nat.Prime 897269 := by norm_num
theorem hc1897269 : (K28Cubic.c1 : ZMod 897269) ≠ 0 := by decide
theorem hpExp897269 : ¬ 897269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897317 : Nat.Prime 897317 := by norm_num
theorem hc1897317 : (K28Cubic.c1 : ZMod 897317) ≠ 0 := by decide
theorem hpExp897317 : ¬ 897317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897319 : Nat.Prime 897319 := by norm_num
theorem hc1897319 : (K28Cubic.c1 : ZMod 897319) ≠ 0 := by decide
theorem hpExp897319 : ¬ 897319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897329 : Nat.Prime 897329 := by norm_num
theorem hc1897329 : (K28Cubic.c1 : ZMod 897329) ≠ 0 := by decide
theorem hpExp897329 : ¬ 897329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897373 : Nat.Prime 897373 := by norm_num
theorem hc1897373 : (K28Cubic.c1 : ZMod 897373) ≠ 0 := by decide
theorem hpExp897373 : ¬ 897373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897443 : Nat.Prime 897443 := by norm_num
theorem hc1897443 : (K28Cubic.c1 : ZMod 897443) ≠ 0 := by decide
theorem hpExp897443 : ¬ 897443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897461 : Nat.Prime 897461 := by norm_num
theorem hc1897461 : (K28Cubic.c1 : ZMod 897461) ≠ 0 := by decide
theorem hpExp897461 : ¬ 897461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897469 : Nat.Prime 897469 := by norm_num
theorem hc1897469 : (K28Cubic.c1 : ZMod 897469) ≠ 0 := by decide
theorem hpExp897469 : ¬ 897469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897517 : Nat.Prime 897517 := by norm_num
theorem hc1897517 : (K28Cubic.c1 : ZMod 897517) ≠ 0 := by decide
theorem hpExp897517 : ¬ 897517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897527 : Nat.Prime 897527 := by norm_num
theorem hc1897527 : (K28Cubic.c1 : ZMod 897527) ≠ 0 := by decide
theorem hpExp897527 : ¬ 897527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897593 : Nat.Prime 897593 := by norm_num
theorem hc1897593 : (K28Cubic.c1 : ZMod 897593) ≠ 0 := by decide
theorem hpExp897593 : ¬ 897593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897607 : Nat.Prime 897607 := by norm_num
theorem hc1897607 : (K28Cubic.c1 : ZMod 897607) ≠ 0 := by decide
theorem hpExp897607 : ¬ 897607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897629 : Nat.Prime 897629 := by norm_num
theorem hc1897629 : (K28Cubic.c1 : ZMod 897629) ≠ 0 := by decide
theorem hpExp897629 : ¬ 897629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897647 : Nat.Prime 897647 := by norm_num
theorem hc1897647 : (K28Cubic.c1 : ZMod 897647) ≠ 0 := by decide
theorem hpExp897647 : ¬ 897647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897649 : Nat.Prime 897649 := by norm_num
theorem hc1897649 : (K28Cubic.c1 : ZMod 897649) ≠ 0 := by decide
theorem hpExp897649 : ¬ 897649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897671 : Nat.Prime 897671 := by norm_num
theorem hc1897671 : (K28Cubic.c1 : ZMod 897671) ≠ 0 := by decide
theorem hpExp897671 : ¬ 897671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897703 : Nat.Prime 897703 := by norm_num
theorem hc1897703 : (K28Cubic.c1 : ZMod 897703) ≠ 0 := by decide
theorem hpExp897703 : ¬ 897703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897707 : Nat.Prime 897707 := by norm_num
theorem hc1897707 : (K28Cubic.c1 : ZMod 897707) ≠ 0 := by decide
theorem hpExp897707 : ¬ 897707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897727 : Nat.Prime 897727 := by norm_num
theorem hc1897727 : (K28Cubic.c1 : ZMod 897727) ≠ 0 := by decide
theorem hpExp897727 : ¬ 897727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897779 : Nat.Prime 897779 := by norm_num
theorem hc1897779 : (K28Cubic.c1 : ZMod 897779) ≠ 0 := by decide
theorem hpExp897779 : ¬ 897779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897781 : Nat.Prime 897781 := by norm_num
theorem hc1897781 : (K28Cubic.c1 : ZMod 897781) ≠ 0 := by decide
theorem hpExp897781 : ¬ 897781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897817 : Nat.Prime 897817 := by norm_num
theorem hc1897817 : (K28Cubic.c1 : ZMod 897817) ≠ 0 := by decide
theorem hpExp897817 : ¬ 897817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897829 : Nat.Prime 897829 := by norm_num
theorem hc1897829 : (K28Cubic.c1 : ZMod 897829) ≠ 0 := by decide
theorem hpExp897829 : ¬ 897829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897847 : Nat.Prime 897847 := by norm_num
theorem hc1897847 : (K28Cubic.c1 : ZMod 897847) ≠ 0 := by decide
theorem hpExp897847 : ¬ 897847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897877 : Nat.Prime 897877 := by norm_num
theorem hc1897877 : (K28Cubic.c1 : ZMod 897877) ≠ 0 := by decide
theorem hpExp897877 : ¬ 897877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897887 : Nat.Prime 897887 := by norm_num
theorem hc1897887 : (K28Cubic.c1 : ZMod 897887) ≠ 0 := by decide
theorem hpExp897887 : ¬ 897887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897947 : Nat.Prime 897947 := by norm_num
theorem hc1897947 : (K28Cubic.c1 : ZMod 897947) ≠ 0 := by decide
theorem hpExp897947 : ¬ 897947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897971 : Nat.Prime 897971 := by norm_num
theorem hc1897971 : (K28Cubic.c1 : ZMod 897971) ≠ 0 := by decide
theorem hpExp897971 : ¬ 897971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp897983 : Nat.Prime 897983 := by norm_num
theorem hc1897983 : (K28Cubic.c1 : ZMod 897983) ≠ 0 := by decide
theorem hpExp897983 : ¬ 897983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 897983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898013 : Nat.Prime 898013 := by norm_num
theorem hc1898013 : (K28Cubic.c1 : ZMod 898013) ≠ 0 := by decide
theorem hpExp898013 : ¬ 898013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898019 : Nat.Prime 898019 := by norm_num
theorem hc1898019 : (K28Cubic.c1 : ZMod 898019) ≠ 0 := by decide
theorem hpExp898019 : ¬ 898019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898033 : Nat.Prime 898033 := by norm_num
theorem hc1898033 : (K28Cubic.c1 : ZMod 898033) ≠ 0 := by decide
theorem hpExp898033 : ¬ 898033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898063 : Nat.Prime 898063 := by norm_num
theorem hc1898063 : (K28Cubic.c1 : ZMod 898063) ≠ 0 := by decide
theorem hpExp898063 : ¬ 898063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898067 : Nat.Prime 898067 := by norm_num
theorem hc1898067 : (K28Cubic.c1 : ZMod 898067) ≠ 0 := by decide
theorem hpExp898067 : ¬ 898067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898069 : Nat.Prime 898069 := by norm_num
theorem hc1898069 : (K28Cubic.c1 : ZMod 898069) ≠ 0 := by decide
theorem hpExp898069 : ¬ 898069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898091 : Nat.Prime 898091 := by norm_num
theorem hc1898091 : (K28Cubic.c1 : ZMod 898091) ≠ 0 := by decide
theorem hpExp898091 : ¬ 898091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898097 : Nat.Prime 898097 := by norm_num
theorem hc1898097 : (K28Cubic.c1 : ZMod 898097) ≠ 0 := by decide
theorem hpExp898097 : ¬ 898097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898133 : Nat.Prime 898133 := by norm_num
theorem hc1898133 : (K28Cubic.c1 : ZMod 898133) ≠ 0 := by decide
theorem hpExp898133 : ¬ 898133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898147 : Nat.Prime 898147 := by norm_num
theorem hc1898147 : (K28Cubic.c1 : ZMod 898147) ≠ 0 := by decide
theorem hpExp898147 : ¬ 898147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898153 : Nat.Prime 898153 := by norm_num
theorem hc1898153 : (K28Cubic.c1 : ZMod 898153) ≠ 0 := by decide
theorem hpExp898153 : ¬ 898153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898189 : Nat.Prime 898189 := by norm_num
theorem hc1898189 : (K28Cubic.c1 : ZMod 898189) ≠ 0 := by decide
theorem hpExp898189 : ¬ 898189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898199 : Nat.Prime 898199 := by norm_num
theorem hc1898199 : (K28Cubic.c1 : ZMod 898199) ≠ 0 := by decide
theorem hpExp898199 : ¬ 898199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898211 : Nat.Prime 898211 := by norm_num
theorem hc1898211 : (K28Cubic.c1 : ZMod 898211) ≠ 0 := by decide
theorem hpExp898211 : ¬ 898211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898213 : Nat.Prime 898213 := by norm_num
theorem hc1898213 : (K28Cubic.c1 : ZMod 898213) ≠ 0 := by decide
theorem hpExp898213 : ¬ 898213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898223 : Nat.Prime 898223 := by norm_num
theorem hc1898223 : (K28Cubic.c1 : ZMod 898223) ≠ 0 := by decide
theorem hpExp898223 : ¬ 898223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898231 : Nat.Prime 898231 := by norm_num
theorem hc1898231 : (K28Cubic.c1 : ZMod 898231) ≠ 0 := by decide
theorem hpExp898231 : ¬ 898231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898241 : Nat.Prime 898241 := by norm_num
theorem hc1898241 : (K28Cubic.c1 : ZMod 898241) ≠ 0 := by decide
theorem hpExp898241 : ¬ 898241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898259 : Nat.Prime 898259 := by norm_num
theorem hc1898259 : (K28Cubic.c1 : ZMod 898259) ≠ 0 := by decide
theorem hpExp898259 : ¬ 898259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898291 : Nat.Prime 898291 := by norm_num
theorem hc1898291 : (K28Cubic.c1 : ZMod 898291) ≠ 0 := by decide
theorem hpExp898291 : ¬ 898291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898319 : Nat.Prime 898319 := by norm_num
theorem hc1898319 : (K28Cubic.c1 : ZMod 898319) ≠ 0 := by decide
theorem hpExp898319 : ¬ 898319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898327 : Nat.Prime 898327 := by norm_num
theorem hc1898327 : (K28Cubic.c1 : ZMod 898327) ≠ 0 := by decide
theorem hpExp898327 : ¬ 898327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898361 : Nat.Prime 898361 := by norm_num
theorem hc1898361 : (K28Cubic.c1 : ZMod 898361) ≠ 0 := by decide
theorem hpExp898361 : ¬ 898361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898409 : Nat.Prime 898409 := by norm_num
theorem hc1898409 : (K28Cubic.c1 : ZMod 898409) ≠ 0 := by decide
theorem hpExp898409 : ¬ 898409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898423 : Nat.Prime 898423 := by norm_num
theorem hc1898423 : (K28Cubic.c1 : ZMod 898423) ≠ 0 := by decide
theorem hpExp898423 : ¬ 898423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898427 : Nat.Prime 898427 := by norm_num
theorem hc1898427 : (K28Cubic.c1 : ZMod 898427) ≠ 0 := by decide
theorem hpExp898427 : ¬ 898427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898439 : Nat.Prime 898439 := by norm_num
theorem hc1898439 : (K28Cubic.c1 : ZMod 898439) ≠ 0 := by decide
theorem hpExp898439 : ¬ 898439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898459 : Nat.Prime 898459 := by norm_num
theorem hc1898459 : (K28Cubic.c1 : ZMod 898459) ≠ 0 := by decide
theorem hpExp898459 : ¬ 898459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898477 : Nat.Prime 898477 := by norm_num
theorem hc1898477 : (K28Cubic.c1 : ZMod 898477) ≠ 0 := by decide
theorem hpExp898477 : ¬ 898477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898493 : Nat.Prime 898493 := by norm_num
theorem hc1898493 : (K28Cubic.c1 : ZMod 898493) ≠ 0 := by decide
theorem hpExp898493 : ¬ 898493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898519 : Nat.Prime 898519 := by norm_num
theorem hc1898519 : (K28Cubic.c1 : ZMod 898519) ≠ 0 := by decide
theorem hpExp898519 : ¬ 898519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898543 : Nat.Prime 898543 := by norm_num
theorem hc1898543 : (K28Cubic.c1 : ZMod 898543) ≠ 0 := by decide
theorem hpExp898543 : ¬ 898543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898553 : Nat.Prime 898553 := by norm_num
theorem hc1898553 : (K28Cubic.c1 : ZMod 898553) ≠ 0 := by decide
theorem hpExp898553 : ¬ 898553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898561 : Nat.Prime 898561 := by norm_num
theorem hc1898561 : (K28Cubic.c1 : ZMod 898561) ≠ 0 := by decide
theorem hpExp898561 : ¬ 898561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898607 : Nat.Prime 898607 := by norm_num
theorem hc1898607 : (K28Cubic.c1 : ZMod 898607) ≠ 0 := by decide
theorem hpExp898607 : ¬ 898607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898613 : Nat.Prime 898613 := by norm_num
theorem hc1898613 : (K28Cubic.c1 : ZMod 898613) ≠ 0 := by decide
theorem hpExp898613 : ¬ 898613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898661 : Nat.Prime 898661 := by norm_num
theorem hc1898661 : (K28Cubic.c1 : ZMod 898661) ≠ 0 := by decide
theorem hpExp898661 : ¬ 898661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898663 : Nat.Prime 898663 := by norm_num
theorem hc1898663 : (K28Cubic.c1 : ZMod 898663) ≠ 0 := by decide
theorem hpExp898663 : ¬ 898663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898673 : Nat.Prime 898673 := by norm_num
theorem hc1898673 : (K28Cubic.c1 : ZMod 898673) ≠ 0 := by decide
theorem hpExp898673 : ¬ 898673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898691 : Nat.Prime 898691 := by norm_num
theorem hc1898691 : (K28Cubic.c1 : ZMod 898691) ≠ 0 := by decide
theorem hpExp898691 : ¬ 898691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898717 : Nat.Prime 898717 := by norm_num
theorem hc1898717 : (K28Cubic.c1 : ZMod 898717) ≠ 0 := by decide
theorem hpExp898717 : ¬ 898717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898753 : Nat.Prime 898753 := by norm_num
theorem hc1898753 : (K28Cubic.c1 : ZMod 898753) ≠ 0 := by decide
theorem hpExp898753 : ¬ 898753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898769 : Nat.Prime 898769 := by norm_num
theorem hc1898769 : (K28Cubic.c1 : ZMod 898769) ≠ 0 := by decide
theorem hpExp898769 : ¬ 898769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898787 : Nat.Prime 898787 := by norm_num
theorem hc1898787 : (K28Cubic.c1 : ZMod 898787) ≠ 0 := by decide
theorem hpExp898787 : ¬ 898787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898819 : Nat.Prime 898819 := by norm_num
theorem hc1898819 : (K28Cubic.c1 : ZMod 898819) ≠ 0 := by decide
theorem hpExp898819 : ¬ 898819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898853 : Nat.Prime 898853 := by norm_num
theorem hc1898853 : (K28Cubic.c1 : ZMod 898853) ≠ 0 := by decide
theorem hpExp898853 : ¬ 898853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898867 : Nat.Prime 898867 := by norm_num
theorem hc1898867 : (K28Cubic.c1 : ZMod 898867) ≠ 0 := by decide
theorem hpExp898867 : ¬ 898867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898921 : Nat.Prime 898921 := by norm_num
theorem hc1898921 : (K28Cubic.c1 : ZMod 898921) ≠ 0 := by decide
theorem hpExp898921 : ¬ 898921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898927 : Nat.Prime 898927 := by norm_num
theorem hc1898927 : (K28Cubic.c1 : ZMod 898927) ≠ 0 := by decide
theorem hpExp898927 : ¬ 898927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898951 : Nat.Prime 898951 := by norm_num
theorem hc1898951 : (K28Cubic.c1 : ZMod 898951) ≠ 0 := by decide
theorem hpExp898951 : ¬ 898951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp898987 : Nat.Prime 898987 := by norm_num
theorem hc1898987 : (K28Cubic.c1 : ZMod 898987) ≠ 0 := by decide
theorem hpExp898987 : ¬ 898987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 898987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899009 : Nat.Prime 899009 := by norm_num
theorem hc1899009 : (K28Cubic.c1 : ZMod 899009) ≠ 0 := by decide
theorem hpExp899009 : ¬ 899009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899051 : Nat.Prime 899051 := by norm_num
theorem hc1899051 : (K28Cubic.c1 : ZMod 899051) ≠ 0 := by decide
theorem hpExp899051 : ¬ 899051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899057 : Nat.Prime 899057 := by norm_num
theorem hc1899057 : (K28Cubic.c1 : ZMod 899057) ≠ 0 := by decide
theorem hpExp899057 : ¬ 899057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899069 : Nat.Prime 899069 := by norm_num
theorem hc1899069 : (K28Cubic.c1 : ZMod 899069) ≠ 0 := by decide
theorem hpExp899069 : ¬ 899069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899123 : Nat.Prime 899123 := by norm_num
theorem hc1899123 : (K28Cubic.c1 : ZMod 899123) ≠ 0 := by decide
theorem hpExp899123 : ¬ 899123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899153 : Nat.Prime 899153 := by norm_num
theorem hc1899153 : (K28Cubic.c1 : ZMod 899153) ≠ 0 := by decide
theorem hpExp899153 : ¬ 899153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899161 : Nat.Prime 899161 := by norm_num
theorem hc1899161 : (K28Cubic.c1 : ZMod 899161) ≠ 0 := by decide
theorem hpExp899161 : ¬ 899161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899179 : Nat.Prime 899179 := by norm_num
theorem hc1899179 : (K28Cubic.c1 : ZMod 899179) ≠ 0 := by decide
theorem hpExp899179 : ¬ 899179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899183 : Nat.Prime 899183 := by norm_num
theorem hc1899183 : (K28Cubic.c1 : ZMod 899183) ≠ 0 := by decide
theorem hpExp899183 : ¬ 899183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899189 : Nat.Prime 899189 := by norm_num
theorem hc1899189 : (K28Cubic.c1 : ZMod 899189) ≠ 0 := by decide
theorem hpExp899189 : ¬ 899189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899221 : Nat.Prime 899221 := by norm_num
theorem hc1899221 : (K28Cubic.c1 : ZMod 899221) ≠ 0 := by decide
theorem hpExp899221 : ¬ 899221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899237 : Nat.Prime 899237 := by norm_num
theorem hc1899237 : (K28Cubic.c1 : ZMod 899237) ≠ 0 := by decide
theorem hpExp899237 : ¬ 899237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899309 : Nat.Prime 899309 := by norm_num
theorem hc1899309 : (K28Cubic.c1 : ZMod 899309) ≠ 0 := by decide
theorem hpExp899309 : ¬ 899309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899387 : Nat.Prime 899387 := by norm_num
theorem hc1899387 : (K28Cubic.c1 : ZMod 899387) ≠ 0 := by decide
theorem hpExp899387 : ¬ 899387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899401 : Nat.Prime 899401 := by norm_num
theorem hc1899401 : (K28Cubic.c1 : ZMod 899401) ≠ 0 := by decide
theorem hpExp899401 : ¬ 899401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899413 : Nat.Prime 899413 := by norm_num
theorem hc1899413 : (K28Cubic.c1 : ZMod 899413) ≠ 0 := by decide
theorem hpExp899413 : ¬ 899413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899429 : Nat.Prime 899429 := by norm_num
theorem hc1899429 : (K28Cubic.c1 : ZMod 899429) ≠ 0 := by decide
theorem hpExp899429 : ¬ 899429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899447 : Nat.Prime 899447 := by norm_num
theorem hc1899447 : (K28Cubic.c1 : ZMod 899447) ≠ 0 := by decide
theorem hpExp899447 : ¬ 899447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899473 : Nat.Prime 899473 := by norm_num
theorem hc1899473 : (K28Cubic.c1 : ZMod 899473) ≠ 0 := by decide
theorem hpExp899473 : ¬ 899473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899491 : Nat.Prime 899491 := by norm_num
theorem hc1899491 : (K28Cubic.c1 : ZMod 899491) ≠ 0 := by decide
theorem hpExp899491 : ¬ 899491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899531 : Nat.Prime 899531 := by norm_num
theorem hc1899531 : (K28Cubic.c1 : ZMod 899531) ≠ 0 := by decide
theorem hpExp899531 : ¬ 899531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899611 : Nat.Prime 899611 := by norm_num
theorem hc1899611 : (K28Cubic.c1 : ZMod 899611) ≠ 0 := by decide
theorem hpExp899611 : ¬ 899611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899617 : Nat.Prime 899617 := by norm_num
theorem hc1899617 : (K28Cubic.c1 : ZMod 899617) ≠ 0 := by decide
theorem hpExp899617 : ¬ 899617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899671 : Nat.Prime 899671 := by norm_num
theorem hc1899671 : (K28Cubic.c1 : ZMod 899671) ≠ 0 := by decide
theorem hpExp899671 : ¬ 899671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899681 : Nat.Prime 899681 := by norm_num
theorem hc1899681 : (K28Cubic.c1 : ZMod 899681) ≠ 0 := by decide
theorem hpExp899681 : ¬ 899681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899693 : Nat.Prime 899693 := by norm_num
theorem hc1899693 : (K28Cubic.c1 : ZMod 899693) ≠ 0 := by decide
theorem hpExp899693 : ¬ 899693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899719 : Nat.Prime 899719 := by norm_num
theorem hc1899719 : (K28Cubic.c1 : ZMod 899719) ≠ 0 := by decide
theorem hpExp899719 : ¬ 899719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899749 : Nat.Prime 899749 := by norm_num
theorem hc1899749 : (K28Cubic.c1 : ZMod 899749) ≠ 0 := by decide
theorem hpExp899749 : ¬ 899749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899753 : Nat.Prime 899753 := by norm_num
theorem hc1899753 : (K28Cubic.c1 : ZMod 899753) ≠ 0 := by decide
theorem hpExp899753 : ¬ 899753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899761 : Nat.Prime 899761 := by norm_num
theorem hc1899761 : (K28Cubic.c1 : ZMod 899761) ≠ 0 := by decide
theorem hpExp899761 : ¬ 899761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899791 : Nat.Prime 899791 := by norm_num
theorem hc1899791 : (K28Cubic.c1 : ZMod 899791) ≠ 0 := by decide
theorem hpExp899791 : ¬ 899791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899807 : Nat.Prime 899807 := by norm_num
theorem hc1899807 : (K28Cubic.c1 : ZMod 899807) ≠ 0 := by decide
theorem hpExp899807 : ¬ 899807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899831 : Nat.Prime 899831 := by norm_num
theorem hc1899831 : (K28Cubic.c1 : ZMod 899831) ≠ 0 := by decide
theorem hpExp899831 : ¬ 899831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899849 : Nat.Prime 899849 := by norm_num
theorem hc1899849 : (K28Cubic.c1 : ZMod 899849) ≠ 0 := by decide
theorem hpExp899849 : ¬ 899849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899863 : Nat.Prime 899863 := by norm_num
theorem hc1899863 : (K28Cubic.c1 : ZMod 899863) ≠ 0 := by decide
theorem hpExp899863 : ¬ 899863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899881 : Nat.Prime 899881 := by norm_num
theorem hc1899881 : (K28Cubic.c1 : ZMod 899881) ≠ 0 := by decide
theorem hpExp899881 : ¬ 899881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899891 : Nat.Prime 899891 := by norm_num
theorem hc1899891 : (K28Cubic.c1 : ZMod 899891) ≠ 0 := by decide
theorem hpExp899891 : ¬ 899891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899893 : Nat.Prime 899893 := by norm_num
theorem hc1899893 : (K28Cubic.c1 : ZMod 899893) ≠ 0 := by decide
theorem hpExp899893 : ¬ 899893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899917 : Nat.Prime 899917 := by norm_num
theorem hc1899917 : (K28Cubic.c1 : ZMod 899917) ≠ 0 := by decide
theorem hpExp899917 : ¬ 899917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp899939 : Nat.Prime 899939 := by norm_num
theorem hc1899939 : (K28Cubic.c1 : ZMod 899939) ≠ 0 := by decide
theorem hpExp899939 : ¬ 899939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 899939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900037 : Nat.Prime 900037 := by norm_num
theorem hc1900037 : (K28Cubic.c1 : ZMod 900037) ≠ 0 := by decide
theorem hpExp900037 : ¬ 900037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900089 : Nat.Prime 900089 := by norm_num
theorem hc1900089 : (K28Cubic.c1 : ZMod 900089) ≠ 0 := by decide
theorem hpExp900089 : ¬ 900089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900091 : Nat.Prime 900091 := by norm_num
theorem hc1900091 : (K28Cubic.c1 : ZMod 900091) ≠ 0 := by decide
theorem hpExp900091 : ¬ 900091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900103 : Nat.Prime 900103 := by norm_num
theorem hc1900103 : (K28Cubic.c1 : ZMod 900103) ≠ 0 := by decide
theorem hpExp900103 : ¬ 900103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900121 : Nat.Prime 900121 := by norm_num
theorem hc1900121 : (K28Cubic.c1 : ZMod 900121) ≠ 0 := by decide
theorem hpExp900121 : ¬ 900121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900139 : Nat.Prime 900139 := by norm_num
theorem hc1900139 : (K28Cubic.c1 : ZMod 900139) ≠ 0 := by decide
theorem hpExp900139 : ¬ 900139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900143 : Nat.Prime 900143 := by norm_num
theorem hc1900143 : (K28Cubic.c1 : ZMod 900143) ≠ 0 := by decide
theorem hpExp900143 : ¬ 900143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900157 : Nat.Prime 900157 := by norm_num
theorem hc1900157 : (K28Cubic.c1 : ZMod 900157) ≠ 0 := by decide
theorem hpExp900157 : ¬ 900157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900161 : Nat.Prime 900161 := by norm_num
theorem hc1900161 : (K28Cubic.c1 : ZMod 900161) ≠ 0 := by decide
theorem hpExp900161 : ¬ 900161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900169 : Nat.Prime 900169 := by norm_num
theorem hc1900169 : (K28Cubic.c1 : ZMod 900169) ≠ 0 := by decide
theorem hpExp900169 : ¬ 900169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900187 : Nat.Prime 900187 := by norm_num
theorem hc1900187 : (K28Cubic.c1 : ZMod 900187) ≠ 0 := by decide
theorem hpExp900187 : ¬ 900187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900233 : Nat.Prime 900233 := by norm_num
theorem hc1900233 : (K28Cubic.c1 : ZMod 900233) ≠ 0 := by decide
theorem hpExp900233 : ¬ 900233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900241 : Nat.Prime 900241 := by norm_num
theorem hc1900241 : (K28Cubic.c1 : ZMod 900241) ≠ 0 := by decide
theorem hpExp900241 : ¬ 900241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900253 : Nat.Prime 900253 := by norm_num
theorem hc1900253 : (K28Cubic.c1 : ZMod 900253) ≠ 0 := by decide
theorem hpExp900253 : ¬ 900253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900283 : Nat.Prime 900283 := by norm_num
theorem hc1900283 : (K28Cubic.c1 : ZMod 900283) ≠ 0 := by decide
theorem hpExp900283 : ¬ 900283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900287 : Nat.Prime 900287 := by norm_num
theorem hc1900287 : (K28Cubic.c1 : ZMod 900287) ≠ 0 := by decide
theorem hpExp900287 : ¬ 900287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900293 : Nat.Prime 900293 := by norm_num
theorem hc1900293 : (K28Cubic.c1 : ZMod 900293) ≠ 0 := by decide
theorem hpExp900293 : ¬ 900293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900329 : Nat.Prime 900329 := by norm_num
theorem hc1900329 : (K28Cubic.c1 : ZMod 900329) ≠ 0 := by decide
theorem hpExp900329 : ¬ 900329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900349 : Nat.Prime 900349 := by norm_num
theorem hc1900349 : (K28Cubic.c1 : ZMod 900349) ≠ 0 := by decide
theorem hpExp900349 : ¬ 900349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900397 : Nat.Prime 900397 := by norm_num
theorem hc1900397 : (K28Cubic.c1 : ZMod 900397) ≠ 0 := by decide
theorem hpExp900397 : ¬ 900397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900409 : Nat.Prime 900409 := by norm_num
theorem hc1900409 : (K28Cubic.c1 : ZMod 900409) ≠ 0 := by decide
theorem hpExp900409 : ¬ 900409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900443 : Nat.Prime 900443 := by norm_num
theorem hc1900443 : (K28Cubic.c1 : ZMod 900443) ≠ 0 := by decide
theorem hpExp900443 : ¬ 900443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900461 : Nat.Prime 900461 := by norm_num
theorem hc1900461 : (K28Cubic.c1 : ZMod 900461) ≠ 0 := by decide
theorem hpExp900461 : ¬ 900461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900481 : Nat.Prime 900481 := by norm_num
theorem hc1900481 : (K28Cubic.c1 : ZMod 900481) ≠ 0 := by decide
theorem hpExp900481 : ¬ 900481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900491 : Nat.Prime 900491 := by norm_num
theorem hc1900491 : (K28Cubic.c1 : ZMod 900491) ≠ 0 := by decide
theorem hpExp900491 : ¬ 900491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900539 : Nat.Prime 900539 := by norm_num
theorem hc1900539 : (K28Cubic.c1 : ZMod 900539) ≠ 0 := by decide
theorem hpExp900539 : ¬ 900539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900551 : Nat.Prime 900551 := by norm_num
theorem hc1900551 : (K28Cubic.c1 : ZMod 900551) ≠ 0 := by decide
theorem hpExp900551 : ¬ 900551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900553 : Nat.Prime 900553 := by norm_num
theorem hc1900553 : (K28Cubic.c1 : ZMod 900553) ≠ 0 := by decide
theorem hpExp900553 : ¬ 900553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900569 : Nat.Prime 900569 := by norm_num
theorem hc1900569 : (K28Cubic.c1 : ZMod 900569) ≠ 0 := by decide
theorem hpExp900569 : ¬ 900569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900577 : Nat.Prime 900577 := by norm_num
theorem hc1900577 : (K28Cubic.c1 : ZMod 900577) ≠ 0 := by decide
theorem hpExp900577 : ¬ 900577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp900587 : Nat.Prime 900587 := by norm_num
theorem hc1900587 : (K28Cubic.c1 : ZMod 900587) ≠ 0 := by decide
theorem hpExp900587 : ¬ 900587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 900587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block70912

/-- Raw-root certificates 70912 through 71167; original columns are stored explicitly. -/
def cert70912 : Fin 256 → RootCert := ![
  { original := ⟨70929, by norm_num⟩, p := 896927, hp := Block70912.hp896927, r := 892264, t := 5185, hrt := by decide, hc1 := Block70912.hc1896927, hpExp := Block70912.hpExp896927, ht := by decide },
  { original := ⟨70930, by norm_num⟩, p := 896947, hp := Block70912.hp896947, r := 131346, t := 532019, hrt := by decide, hc1 := Block70912.hc1896947, hpExp := Block70912.hpExp896947, ht := by decide },
  { original := ⟨70931, by norm_num⟩, p := 896947, hp := Block70912.hp896947, r := 804157, t := 179794, hrt := by decide, hc1 := Block70912.hc1896947, hpExp := Block70912.hpExp896947, ht := by decide },
  { original := ⟨70932, by norm_num⟩, p := 896947, hp := Block70912.hp896947, r := 838317, t := 185134, hrt := by decide, hc1 := Block70912.hc1896947, hpExp := Block70912.hpExp896947, ht := by decide },
  { original := ⟨70933, by norm_num⟩, p := 896963, hp := Block70912.hp896963, r := 4118, t := 127134, hrt := by decide, hc1 := Block70912.hc1896963, hpExp := Block70912.hpExp896963, ht := by decide },
  { original := ⟨70934, by norm_num⟩, p := 896963, hp := Block70912.hp896963, r := 84347, t := 522805, hrt := by decide, hc1 := Block70912.hc1896963, hpExp := Block70912.hpExp896963, ht := by decide },
  { original := ⟨70935, by norm_num⟩, p := 896963, hp := Block70912.hp896963, r := 656502, t := 247024, hrt := by decide, hc1 := Block70912.hc1896963, hpExp := Block70912.hpExp896963, ht := by decide },
  { original := ⟨70936, by norm_num⟩, p := 897007, hp := Block70912.hp897007, r := 839195, t := 593215, hrt := by decide, hc1 := Block70912.hc1897007, hpExp := Block70912.hpExp897007, ht := by decide },
  { original := ⟨70937, by norm_num⟩, p := 897011, hp := Block70912.hp897011, r := 802493, t := 292077, hrt := by decide, hc1 := Block70912.hc1897011, hpExp := Block70912.hpExp897011, ht := by decide },
  { original := ⟨70938, by norm_num⟩, p := 897049, hp := Block70912.hp897049, r := 488851, t := 33480, hrt := by decide, hc1 := Block70912.hc1897049, hpExp := Block70912.hpExp897049, ht := by decide },
  { original := ⟨70939, by norm_num⟩, p := 897059, hp := Block70912.hp897059, r := 504567, t := 327218, hrt := by decide, hc1 := Block70912.hc1897059, hpExp := Block70912.hpExp897059, ht := by decide },
  { original := ⟨70940, by norm_num⟩, p := 897077, hp := Block70912.hp897077, r := 166742, t := 646917, hrt := by decide, hc1 := Block70912.hc1897077, hpExp := Block70912.hpExp897077, ht := by decide },
  { original := ⟨70941, by norm_num⟩, p := 897077, hp := Block70912.hp897077, r := 205988, t := 861531, hrt := by decide, hc1 := Block70912.hc1897077, hpExp := Block70912.hpExp897077, ht := by decide },
  { original := ⟨70942, by norm_num⟩, p := 897077, hp := Block70912.hp897077, r := 507983, t := 285706, hrt := by decide, hc1 := Block70912.hc1897077, hpExp := Block70912.hpExp897077, ht := by decide },
  { original := ⟨70943, by norm_num⟩, p := 897103, hp := Block70912.hp897103, r := 594915, t := 726498, hrt := by decide, hc1 := Block70912.hc1897103, hpExp := Block70912.hpExp897103, ht := by decide },
  { original := ⟨70944, by norm_num⟩, p := 897137, hp := Block70912.hp897137, r := 271184, t := 168626, hrt := by decide, hc1 := Block70912.hc1897137, hpExp := Block70912.hpExp897137, ht := by decide },
  { original := ⟨70945, by norm_num⟩, p := 897137, hp := Block70912.hp897137, r := 443479, t := 819554, hrt := by decide, hc1 := Block70912.hc1897137, hpExp := Block70912.hpExp897137, ht := by decide },
  { original := ⟨70946, by norm_num⟩, p := 897137, hp := Block70912.hp897137, r := 712009, t := 806094, hrt := by decide, hc1 := Block70912.hc1897137, hpExp := Block70912.hpExp897137, ht := by decide },
  { original := ⟨70947, by norm_num⟩, p := 897157, hp := Block70912.hp897157, r := 596472, t := 847862, hrt := by decide, hc1 := Block70912.hc1897157, hpExp := Block70912.hpExp897157, ht := by decide },
  { original := ⟨70948, by norm_num⟩, p := 897229, hp := Block70912.hp897229, r := 90673, t := 774333, hrt := by decide, hc1 := Block70912.hc1897229, hpExp := Block70912.hpExp897229, ht := by decide },
  { original := ⟨70949, by norm_num⟩, p := 897229, hp := Block70912.hp897229, r := 120546, t := 242583, hrt := by decide, hc1 := Block70912.hc1897229, hpExp := Block70912.hpExp897229, ht := by decide },
  { original := ⟨70950, by norm_num⟩, p := 897229, hp := Block70912.hp897229, r := 486814, t := 777542, hrt := by decide, hc1 := Block70912.hc1897229, hpExp := Block70912.hpExp897229, ht := by decide },
  { original := ⟨70951, by norm_num⟩, p := 897241, hp := Block70912.hp897241, r := 105816, t := 366068, hrt := by decide, hc1 := Block70912.hc1897241, hpExp := Block70912.hpExp897241, ht := by decide },
  { original := ⟨70952, by norm_num⟩, p := 897241, hp := Block70912.hp897241, r := 534866, t := 445764, hrt := by decide, hc1 := Block70912.hc1897241, hpExp := Block70912.hpExp897241, ht := by decide },
  { original := ⟨70953, by norm_num⟩, p := 897241, hp := Block70912.hp897241, r := 571799, t := 85409, hrt := by decide, hc1 := Block70912.hc1897241, hpExp := Block70912.hpExp897241, ht := by decide },
  { original := ⟨70954, by norm_num⟩, p := 897251, hp := Block70912.hp897251, r := 428700, t := 441230, hrt := by decide, hc1 := Block70912.hc1897251, hpExp := Block70912.hpExp897251, ht := by decide },
  { original := ⟨70955, by norm_num⟩, p := 897269, hp := Block70912.hp897269, r := 40189, t := 214794, hrt := by decide, hc1 := Block70912.hc1897269, hpExp := Block70912.hpExp897269, ht := by decide },
  { original := ⟨70956, by norm_num⟩, p := 897317, hp := Block70912.hp897317, r := 657639, t := 256202, hrt := by decide, hc1 := Block70912.hc1897317, hpExp := Block70912.hpExp897317, ht := by decide },
  { original := ⟨70957, by norm_num⟩, p := 897319, hp := Block70912.hp897319, r := 544139, t := 679726, hrt := by decide, hc1 := Block70912.hc1897319, hpExp := Block70912.hpExp897319, ht := by decide },
  { original := ⟨70958, by norm_num⟩, p := 897329, hp := Block70912.hp897329, r := 689091, t := 432797, hrt := by decide, hc1 := Block70912.hc1897329, hpExp := Block70912.hpExp897329, ht := by decide },
  { original := ⟨70959, by norm_num⟩, p := 897373, hp := Block70912.hp897373, r := 301464, t := 61812, hrt := by decide, hc1 := Block70912.hc1897373, hpExp := Block70912.hpExp897373, ht := by decide },
  { original := ⟨70960, by norm_num⟩, p := 897443, hp := Block70912.hp897443, r := 181630, t := 866190, hrt := by decide, hc1 := Block70912.hc1897443, hpExp := Block70912.hpExp897443, ht := by decide },
  { original := ⟨70961, by norm_num⟩, p := 897461, hp := Block70912.hp897461, r := 294358, t := 167718, hrt := by decide, hc1 := Block70912.hc1897461, hpExp := Block70912.hpExp897461, ht := by decide },
  { original := ⟨70962, by norm_num⟩, p := 897469, hp := Block70912.hp897469, r := 115516, t := 473381, hrt := by decide, hc1 := Block70912.hc1897469, hpExp := Block70912.hpExp897469, ht := by decide },
  { original := ⟨70963, by norm_num⟩, p := 897469, hp := Block70912.hp897469, r := 228522, t := 534250, hrt := by decide, hc1 := Block70912.hc1897469, hpExp := Block70912.hpExp897469, ht := by decide },
  { original := ⟨70964, by norm_num⟩, p := 897469, hp := Block70912.hp897469, r := 289298, t := 787307, hrt := by decide, hc1 := Block70912.hc1897469, hpExp := Block70912.hpExp897469, ht := by decide },
  { original := ⟨70965, by norm_num⟩, p := 897517, hp := Block70912.hp897517, r := 332297, t := 585975, hrt := by decide, hc1 := Block70912.hc1897517, hpExp := Block70912.hpExp897517, ht := by decide },
  { original := ⟨70966, by norm_num⟩, p := 897527, hp := Block70912.hp897527, r := 239797, t := 804142, hrt := by decide, hc1 := Block70912.hc1897527, hpExp := Block70912.hpExp897527, ht := by decide },
  { original := ⟨70967, by norm_num⟩, p := 897527, hp := Block70912.hp897527, r := 705989, t := 307202, hrt := by decide, hc1 := Block70912.hc1897527, hpExp := Block70912.hpExp897527, ht := by decide },
  { original := ⟨70968, by norm_num⟩, p := 897527, hp := Block70912.hp897527, r := 751797, t := 683710, hrt := by decide, hc1 := Block70912.hc1897527, hpExp := Block70912.hpExp897527, ht := by decide },
  { original := ⟨70969, by norm_num⟩, p := 897593, hp := Block70912.hp897593, r := 426185, t := 267373, hrt := by decide, hc1 := Block70912.hc1897593, hpExp := Block70912.hpExp897593, ht := by decide },
  { original := ⟨70970, by norm_num⟩, p := 897607, hp := Block70912.hp897607, r := 131783, t := 333915, hrt := by decide, hc1 := Block70912.hc1897607, hpExp := Block70912.hpExp897607, ht := by decide },
  { original := ⟨70971, by norm_num⟩, p := 897607, hp := Block70912.hp897607, r := 422988, t := 825485, hrt := by decide, hc1 := Block70912.hc1897607, hpExp := Block70912.hpExp897607, ht := by decide },
  { original := ⟨70972, by norm_num⟩, p := 897607, hp := Block70912.hp897607, r := 601427, t := 635814, hrt := by decide, hc1 := Block70912.hc1897607, hpExp := Block70912.hpExp897607, ht := by decide },
  { original := ⟨70973, by norm_num⟩, p := 897629, hp := Block70912.hp897629, r := 50304, t := 196286, hrt := by decide, hc1 := Block70912.hc1897629, hpExp := Block70912.hpExp897629, ht := by decide },
  { original := ⟨70974, by norm_num⟩, p := 897647, hp := Block70912.hp897647, r := 86155, t := 261180, hrt := by decide, hc1 := Block70912.hc1897647, hpExp := Block70912.hpExp897647, ht := by decide },
  { original := ⟨70975, by norm_num⟩, p := 897647, hp := Block70912.hp897647, r := 405049, t := 839633, hrt := by decide, hc1 := Block70912.hc1897647, hpExp := Block70912.hpExp897647, ht := by decide },
  { original := ⟨70976, by norm_num⟩, p := 897647, hp := Block70912.hp897647, r := 728045, t := 694481, hrt := by decide, hc1 := Block70912.hc1897647, hpExp := Block70912.hpExp897647, ht := by decide },
  { original := ⟨70977, by norm_num⟩, p := 897649, hp := Block70912.hp897649, r := 815954, t := 742086, hrt := by decide, hc1 := Block70912.hc1897649, hpExp := Block70912.hpExp897649, ht := by decide },
  { original := ⟨70978, by norm_num⟩, p := 897671, hp := Block70912.hp897671, r := 161192, t := 751504, hrt := by decide, hc1 := Block70912.hc1897671, hpExp := Block70912.hpExp897671, ht := by decide },
  { original := ⟨70979, by norm_num⟩, p := 897703, hp := Block70912.hp897703, r := 133363, t := 376040, hrt := by decide, hc1 := Block70912.hc1897703, hpExp := Block70912.hpExp897703, ht := by decide },
  { original := ⟨70980, by norm_num⟩, p := 897703, hp := Block70912.hp897703, r := 573996, t := 603645, hrt := by decide, hc1 := Block70912.hc1897703, hpExp := Block70912.hpExp897703, ht := by decide },
  { original := ⟨70981, by norm_num⟩, p := 897703, hp := Block70912.hp897703, r := 622333, t := 815721, hrt := by decide, hc1 := Block70912.hc1897703, hpExp := Block70912.hpExp897703, ht := by decide },
  { original := ⟨70982, by norm_num⟩, p := 897707, hp := Block70912.hp897707, r := 319981, t := 816130, hrt := by decide, hc1 := Block70912.hc1897707, hpExp := Block70912.hpExp897707, ht := by decide },
  { original := ⟨70983, by norm_num⟩, p := 897727, hp := Block70912.hp897727, r := 423415, t := 862749, hrt := by decide, hc1 := Block70912.hc1897727, hpExp := Block70912.hpExp897727, ht := by decide },
  { original := ⟨70984, by norm_num⟩, p := 897779, hp := Block70912.hp897779, r := 822783, t := 886740, hrt := by decide, hc1 := Block70912.hc1897779, hpExp := Block70912.hpExp897779, ht := by decide },
  { original := ⟨70985, by norm_num⟩, p := 897781, hp := Block70912.hp897781, r := 81455, t := 610473, hrt := by decide, hc1 := Block70912.hc1897781, hpExp := Block70912.hpExp897781, ht := by decide },
  { original := ⟨70986, by norm_num⟩, p := 897781, hp := Block70912.hp897781, r := 156988, t := 296781, hrt := by decide, hc1 := Block70912.hc1897781, hpExp := Block70912.hpExp897781, ht := by decide },
  { original := ⟨70987, by norm_num⟩, p := 897781, hp := Block70912.hp897781, r := 748331, t := 888308, hrt := by decide, hc1 := Block70912.hc1897781, hpExp := Block70912.hpExp897781, ht := by decide },
  { original := ⟨70988, by norm_num⟩, p := 897817, hp := Block70912.hp897817, r := 199944, t := 725450, hrt := by decide, hc1 := Block70912.hc1897817, hpExp := Block70912.hpExp897817, ht := by decide },
  { original := ⟨70989, by norm_num⟩, p := 897829, hp := Block70912.hp897829, r := 390469, t := 168870, hrt := by decide, hc1 := Block70912.hc1897829, hpExp := Block70912.hpExp897829, ht := by decide },
  { original := ⟨70990, by norm_num⟩, p := 897847, hp := Block70912.hp897847, r := 387867, t := 531203, hrt := by decide, hc1 := Block70912.hc1897847, hpExp := Block70912.hpExp897847, ht := by decide },
  { original := ⟨70991, by norm_num⟩, p := 897877, hp := Block70912.hp897877, r := 711458, t := 699386, hrt := by decide, hc1 := Block70912.hc1897877, hpExp := Block70912.hpExp897877, ht := by decide },
  { original := ⟨70992, by norm_num⟩, p := 897887, hp := Block70912.hp897887, r := 45311, t := 770880, hrt := by decide, hc1 := Block70912.hc1897887, hpExp := Block70912.hpExp897887, ht := by decide },
  { original := ⟨70993, by norm_num⟩, p := 897887, hp := Block70912.hp897887, r := 692113, t := 703051, hrt := by decide, hc1 := Block70912.hc1897887, hpExp := Block70912.hpExp897887, ht := by decide },
  { original := ⟨70994, by norm_num⟩, p := 897887, hp := Block70912.hp897887, r := 713426, t := 321843, hrt := by decide, hc1 := Block70912.hc1897887, hpExp := Block70912.hpExp897887, ht := by decide },
  { original := ⟨70995, by norm_num⟩, p := 897947, hp := Block70912.hp897947, r := 284127, t := 197054, hrt := by decide, hc1 := Block70912.hc1897947, hpExp := Block70912.hpExp897947, ht := by decide },
  { original := ⟨70996, by norm_num⟩, p := 897947, hp := Block70912.hp897947, r := 308584, t := 660849, hrt := by decide, hc1 := Block70912.hc1897947, hpExp := Block70912.hpExp897947, ht := by decide },
  { original := ⟨70997, by norm_num⟩, p := 897947, hp := Block70912.hp897947, r := 515109, t := 40044, hrt := by decide, hc1 := Block70912.hc1897947, hpExp := Block70912.hpExp897947, ht := by decide },
  { original := ⟨70998, by norm_num⟩, p := 897971, hp := Block70912.hp897971, r := 194232, t := 762933, hrt := by decide, hc1 := Block70912.hc1897971, hpExp := Block70912.hpExp897971, ht := by decide },
  { original := ⟨70999, by norm_num⟩, p := 897983, hp := Block70912.hp897983, r := 305335, t := 484251, hrt := by decide, hc1 := Block70912.hc1897983, hpExp := Block70912.hpExp897983, ht := by decide },
  { original := ⟨71000, by norm_num⟩, p := 898013, hp := Block70912.hp898013, r := 826234, t := 34999, hrt := by decide, hc1 := Block70912.hc1898013, hpExp := Block70912.hpExp898013, ht := by decide },
  { original := ⟨71001, by norm_num⟩, p := 898013, hp := Block70912.hp898013, r := 869585, t := 24665, hrt := by decide, hc1 := Block70912.hc1898013, hpExp := Block70912.hpExp898013, ht := by decide },
  { original := ⟨71002, by norm_num⟩, p := 898013, hp := Block70912.hp898013, r := 882266, t := 838349, hrt := by decide, hc1 := Block70912.hc1898013, hpExp := Block70912.hpExp898013, ht := by decide },
  { original := ⟨71003, by norm_num⟩, p := 898019, hp := Block70912.hp898019, r := 715155, t := 20821, hrt := by decide, hc1 := Block70912.hc1898019, hpExp := Block70912.hpExp898019, ht := by decide },
  { original := ⟨71004, by norm_num⟩, p := 898033, hp := Block70912.hp898033, r := 112944, t := 105289, hrt := by decide, hc1 := Block70912.hc1898033, hpExp := Block70912.hpExp898033, ht := by decide },
  { original := ⟨71005, by norm_num⟩, p := 898063, hp := Block70912.hp898063, r := 362165, t := 515035, hrt := by decide, hc1 := Block70912.hc1898063, hpExp := Block70912.hpExp898063, ht := by decide },
  { original := ⟨71006, by norm_num⟩, p := 898063, hp := Block70912.hp898063, r := 506479, t := 598434, hrt := by decide, hc1 := Block70912.hc1898063, hpExp := Block70912.hpExp898063, ht := by decide },
  { original := ⟨71007, by norm_num⟩, p := 898063, hp := Block70912.hp898063, r := 634182, t := 682657, hrt := by decide, hc1 := Block70912.hc1898063, hpExp := Block70912.hpExp898063, ht := by decide },
  { original := ⟨71008, by norm_num⟩, p := 898067, hp := Block70912.hp898067, r := 429074, t := 825250, hrt := by decide, hc1 := Block70912.hc1898067, hpExp := Block70912.hpExp898067, ht := by decide },
  { original := ⟨71009, by norm_num⟩, p := 898069, hp := Block70912.hp898069, r := 890271, t := 459398, hrt := by decide, hc1 := Block70912.hc1898069, hpExp := Block70912.hpExp898069, ht := by decide },
  { original := ⟨71010, by norm_num⟩, p := 898091, hp := Block70912.hp898091, r := 349901, t := 893172, hrt := by decide, hc1 := Block70912.hc1898091, hpExp := Block70912.hpExp898091, ht := by decide },
  { original := ⟨71011, by norm_num⟩, p := 898091, hp := Block70912.hp898091, r := 702107, t := 383814, hrt := by decide, hc1 := Block70912.hc1898091, hpExp := Block70912.hpExp898091, ht := by decide },
  { original := ⟨71012, by norm_num⟩, p := 898091, hp := Block70912.hp898091, r := 754507, t := 519196, hrt := by decide, hc1 := Block70912.hc1898091, hpExp := Block70912.hpExp898091, ht := by decide },
  { original := ⟨71013, by norm_num⟩, p := 898097, hp := Block70912.hp898097, r := 71111, t := 863370, hrt := by decide, hc1 := Block70912.hc1898097, hpExp := Block70912.hpExp898097, ht := by decide },
  { original := ⟨71014, by norm_num⟩, p := 898097, hp := Block70912.hp898097, r := 514652, t := 280980, hrt := by decide, hc1 := Block70912.hc1898097, hpExp := Block70912.hpExp898097, ht := by decide },
  { original := ⟨71015, by norm_num⟩, p := 898097, hp := Block70912.hp898097, r := 557174, t := 651844, hrt := by decide, hc1 := Block70912.hc1898097, hpExp := Block70912.hpExp898097, ht := by decide },
  { original := ⟨71016, by norm_num⟩, p := 898133, hp := Block70912.hp898133, r := 22450, t := 259556, hrt := by decide, hc1 := Block70912.hc1898133, hpExp := Block70912.hpExp898133, ht := by decide },
  { original := ⟨71017, by norm_num⟩, p := 898133, hp := Block70912.hp898133, r := 457082, t := 872213, hrt := by decide, hc1 := Block70912.hc1898133, hpExp := Block70912.hpExp898133, ht := by decide },
  { original := ⟨71018, by norm_num⟩, p := 898133, hp := Block70912.hp898133, r := 633199, t := 664497, hrt := by decide, hc1 := Block70912.hc1898133, hpExp := Block70912.hpExp898133, ht := by decide },
  { original := ⟨71019, by norm_num⟩, p := 898147, hp := Block70912.hp898147, r := 183081, t := 841994, hrt := by decide, hc1 := Block70912.hc1898147, hpExp := Block70912.hpExp898147, ht := by decide },
  { original := ⟨71020, by norm_num⟩, p := 898153, hp := Block70912.hp898153, r := 402275, t := 667672, hrt := by decide, hc1 := Block70912.hc1898153, hpExp := Block70912.hpExp898153, ht := by decide },
  { original := ⟨71021, by norm_num⟩, p := 898189, hp := Block70912.hp898189, r := 386892, t := 428904, hrt := by decide, hc1 := Block70912.hc1898189, hpExp := Block70912.hpExp898189, ht := by decide },
  { original := ⟨71022, by norm_num⟩, p := 898199, hp := Block70912.hp898199, r := 255613, t := 41126, hrt := by decide, hc1 := Block70912.hc1898199, hpExp := Block70912.hpExp898199, ht := by decide },
  { original := ⟨71023, by norm_num⟩, p := 898199, hp := Block70912.hp898199, r := 423551, t := 407983, hrt := by decide, hc1 := Block70912.hc1898199, hpExp := Block70912.hpExp898199, ht := by decide },
  { original := ⟨71024, by norm_num⟩, p := 898199, hp := Block70912.hp898199, r := 565754, t := 449090, hrt := by decide, hc1 := Block70912.hc1898199, hpExp := Block70912.hpExp898199, ht := by decide },
  { original := ⟨71025, by norm_num⟩, p := 898211, hp := Block70912.hp898211, r := 320789, t := 839098, hrt := by decide, hc1 := Block70912.hc1898211, hpExp := Block70912.hpExp898211, ht := by decide },
  { original := ⟨71026, by norm_num⟩, p := 898213, hp := Block70912.hp898213, r := 617848, t := 801041, hrt := by decide, hc1 := Block70912.hc1898213, hpExp := Block70912.hpExp898213, ht := by decide },
  { original := ⟨71027, by norm_num⟩, p := 898223, hp := Block70912.hp898223, r := 6604, t := 597769, hrt := by decide, hc1 := Block70912.hc1898223, hpExp := Block70912.hpExp898223, ht := by decide },
  { original := ⟨71028, by norm_num⟩, p := 898231, hp := Block70912.hp898231, r := 662835, t := 550175, hrt := by decide, hc1 := Block70912.hc1898231, hpExp := Block70912.hpExp898231, ht := by decide },
  { original := ⟨71029, by norm_num⟩, p := 898241, hp := Block70912.hp898241, r := 388059, t := 255233, hrt := by decide, hc1 := Block70912.hc1898241, hpExp := Block70912.hpExp898241, ht := by decide },
  { original := ⟨71030, by norm_num⟩, p := 898259, hp := Block70912.hp898259, r := 108312, t := 219327, hrt := by decide, hc1 := Block70912.hc1898259, hpExp := Block70912.hpExp898259, ht := by decide },
  { original := ⟨71031, by norm_num⟩, p := 898291, hp := Block70912.hp898291, r := 60681, t := 870493, hrt := by decide, hc1 := Block70912.hc1898291, hpExp := Block70912.hpExp898291, ht := by decide },
  { original := ⟨71032, by norm_num⟩, p := 898319, hp := Block70912.hp898319, r := 330711, t := 888623, hrt := by decide, hc1 := Block70912.hc1898319, hpExp := Block70912.hpExp898319, ht := by decide },
  { original := ⟨71033, by norm_num⟩, p := 898327, hp := Block70912.hp898327, r := 289254, t := 898252, hrt := by decide, hc1 := Block70912.hc1898327, hpExp := Block70912.hpExp898327, ht := by decide },
  { original := ⟨71034, by norm_num⟩, p := 898361, hp := Block70912.hp898361, r := 381223, t := 833158, hrt := by decide, hc1 := Block70912.hc1898361, hpExp := Block70912.hpExp898361, ht := by decide },
  { original := ⟨71035, by norm_num⟩, p := 898409, hp := Block70912.hp898409, r := 98471, t := 322829, hrt := by decide, hc1 := Block70912.hc1898409, hpExp := Block70912.hpExp898409, ht := by decide },
  { original := ⟨71036, by norm_num⟩, p := 898423, hp := Block70912.hp898423, r := 598452, t := 255373, hrt := by decide, hc1 := Block70912.hc1898423, hpExp := Block70912.hpExp898423, ht := by decide },
  { original := ⟨71037, by norm_num⟩, p := 898427, hp := Block70912.hp898427, r := 142236, t := 59957, hrt := by decide, hc1 := Block70912.hc1898427, hpExp := Block70912.hpExp898427, ht := by decide },
  { original := ⟨71038, by norm_num⟩, p := 898427, hp := Block70912.hp898427, r := 427494, t := 83920, hrt := by decide, hc1 := Block70912.hc1898427, hpExp := Block70912.hpExp898427, ht := by decide },
  { original := ⟨71039, by norm_num⟩, p := 898427, hp := Block70912.hp898427, r := 489715, t := 754550, hrt := by decide, hc1 := Block70912.hc1898427, hpExp := Block70912.hpExp898427, ht := by decide },
  { original := ⟨71040, by norm_num⟩, p := 898439, hp := Block70912.hp898439, r := 762725, t := 503571, hrt := by decide, hc1 := Block70912.hc1898439, hpExp := Block70912.hpExp898439, ht := by decide },
  { original := ⟨71041, by norm_num⟩, p := 898459, hp := Block70912.hp898459, r := 21536, t := 737443, hrt := by decide, hc1 := Block70912.hc1898459, hpExp := Block70912.hpExp898459, ht := by decide },
  { original := ⟨71042, by norm_num⟩, p := 898459, hp := Block70912.hp898459, r := 584519, t := 357845, hrt := by decide, hc1 := Block70912.hc1898459, hpExp := Block70912.hpExp898459, ht := by decide },
  { original := ⟨71043, by norm_num⟩, p := 898459, hp := Block70912.hp898459, r := 817580, t := 701630, hrt := by decide, hc1 := Block70912.hc1898459, hpExp := Block70912.hpExp898459, ht := by decide },
  { original := ⟨71044, by norm_num⟩, p := 898477, hp := Block70912.hp898477, r := 607682, t := 144727, hrt := by decide, hc1 := Block70912.hc1898477, hpExp := Block70912.hpExp898477, ht := by decide },
  { original := ⟨71045, by norm_num⟩, p := 898493, hp := Block70912.hp898493, r := 713166, t := 854541, hrt := by decide, hc1 := Block70912.hc1898493, hpExp := Block70912.hpExp898493, ht := by decide },
  { original := ⟨71046, by norm_num⟩, p := 898519, hp := Block70912.hp898519, r := 262812, t := 336443, hrt := by decide, hc1 := Block70912.hc1898519, hpExp := Block70912.hpExp898519, ht := by decide },
  { original := ⟨71047, by norm_num⟩, p := 898543, hp := Block70912.hp898543, r := 413047, t := 52342, hrt := by decide, hc1 := Block70912.hc1898543, hpExp := Block70912.hpExp898543, ht := by decide },
  { original := ⟨71048, by norm_num⟩, p := 898543, hp := Block70912.hp898543, r := 521780, t := 657147, hrt := by decide, hc1 := Block70912.hc1898543, hpExp := Block70912.hpExp898543, ht := by decide },
  { original := ⟨71049, by norm_num⟩, p := 898543, hp := Block70912.hp898543, r := 524928, t := 189054, hrt := by decide, hc1 := Block70912.hc1898543, hpExp := Block70912.hpExp898543, ht := by decide },
  { original := ⟨71050, by norm_num⟩, p := 898553, hp := Block70912.hp898553, r := 93295, t := 898410, hrt := by decide, hc1 := Block70912.hc1898553, hpExp := Block70912.hpExp898553, ht := by decide },
  { original := ⟨71051, by norm_num⟩, p := 898553, hp := Block70912.hp898553, r := 138196, t := 226030, hrt := by decide, hc1 := Block70912.hc1898553, hpExp := Block70912.hpExp898553, ht := by decide },
  { original := ⟨71052, by norm_num⟩, p := 898553, hp := Block70912.hp898553, r := 882362, t := 672666, hrt := by decide, hc1 := Block70912.hc1898553, hpExp := Block70912.hpExp898553, ht := by decide },
  { original := ⟨71053, by norm_num⟩, p := 898561, hp := Block70912.hp898561, r := 848350, t := 230654, hrt := by decide, hc1 := Block70912.hc1898561, hpExp := Block70912.hpExp898561, ht := by decide },
  { original := ⟨71054, by norm_num⟩, p := 898607, hp := Block70912.hp898607, r := 708566, t := 123597, hrt := by decide, hc1 := Block70912.hc1898607, hpExp := Block70912.hpExp898607, ht := by decide },
  { original := ⟨71055, by norm_num⟩, p := 898613, hp := Block70912.hp898613, r := 64543, t := 518034, hrt := by decide, hc1 := Block70912.hc1898613, hpExp := Block70912.hpExp898613, ht := by decide },
  { original := ⟨71056, by norm_num⟩, p := 898661, hp := Block70912.hp898661, r := 438596, t := 509215, hrt := by decide, hc1 := Block70912.hc1898661, hpExp := Block70912.hpExp898661, ht := by decide },
  { original := ⟨71057, by norm_num⟩, p := 898663, hp := Block70912.hp898663, r := 597848, t := 53701, hrt := by decide, hc1 := Block70912.hc1898663, hpExp := Block70912.hpExp898663, ht := by decide },
  { original := ⟨71058, by norm_num⟩, p := 898673, hp := Block70912.hp898673, r := 104627, t := 338021, hrt := by decide, hc1 := Block70912.hc1898673, hpExp := Block70912.hpExp898673, ht := by decide },
  { original := ⟨71059, by norm_num⟩, p := 898691, hp := Block70912.hp898691, r := 34576, t := 251965, hrt := by decide, hc1 := Block70912.hc1898691, hpExp := Block70912.hpExp898691, ht := by decide },
  { original := ⟨71060, by norm_num⟩, p := 898717, hp := Block70912.hp898717, r := 188405, t := 97231, hrt := by decide, hc1 := Block70912.hc1898717, hpExp := Block70912.hpExp898717, ht := by decide },
  { original := ⟨71061, by norm_num⟩, p := 898717, hp := Block70912.hp898717, r := 476401, t := 39614, hrt := by decide, hc1 := Block70912.hc1898717, hpExp := Block70912.hpExp898717, ht := by decide },
  { original := ⟨71062, by norm_num⟩, p := 898717, hp := Block70912.hp898717, r := 886861, t := 761872, hrt := by decide, hc1 := Block70912.hc1898717, hpExp := Block70912.hpExp898717, ht := by decide },
  { original := ⟨71063, by norm_num⟩, p := 898753, hp := Block70912.hp898753, r := 892926, t := 447867, hrt := by decide, hc1 := Block70912.hc1898753, hpExp := Block70912.hpExp898753, ht := by decide },
  { original := ⟨71064, by norm_num⟩, p := 898769, hp := Block70912.hp898769, r := 390209, t := 61504, hrt := by decide, hc1 := Block70912.hc1898769, hpExp := Block70912.hpExp898769, ht := by decide },
  { original := ⟨71065, by norm_num⟩, p := 898769, hp := Block70912.hp898769, r := 840961, t := 692276, hrt := by decide, hc1 := Block70912.hc1898769, hpExp := Block70912.hpExp898769, ht := by decide },
  { original := ⟨71066, by norm_num⟩, p := 898769, hp := Block70912.hp898769, r := 895254, t := 144989, hrt := by decide, hc1 := Block70912.hc1898769, hpExp := Block70912.hpExp898769, ht := by decide },
  { original := ⟨71067, by norm_num⟩, p := 898787, hp := Block70912.hp898787, r := 149349, t := 53535, hrt := by decide, hc1 := Block70912.hc1898787, hpExp := Block70912.hpExp898787, ht := by decide },
  { original := ⟨71068, by norm_num⟩, p := 898787, hp := Block70912.hp898787, r := 154554, t := 710370, hrt := by decide, hc1 := Block70912.hc1898787, hpExp := Block70912.hpExp898787, ht := by decide },
  { original := ⟨71069, by norm_num⟩, p := 898787, hp := Block70912.hp898787, r := 340962, t := 134882, hrt := by decide, hc1 := Block70912.hc1898787, hpExp := Block70912.hpExp898787, ht := by decide },
  { original := ⟨71070, by norm_num⟩, p := 898819, hp := Block70912.hp898819, r := 384574, t := 308195, hrt := by decide, hc1 := Block70912.hc1898819, hpExp := Block70912.hpExp898819, ht := by decide },
  { original := ⟨71071, by norm_num⟩, p := 898853, hp := Block70912.hp898853, r := 102903, t := 532252, hrt := by decide, hc1 := Block70912.hc1898853, hpExp := Block70912.hpExp898853, ht := by decide },
  { original := ⟨71072, by norm_num⟩, p := 898867, hp := Block70912.hp898867, r := 304595, t := 153361, hrt := by decide, hc1 := Block70912.hc1898867, hpExp := Block70912.hpExp898867, ht := by decide },
  { original := ⟨71073, by norm_num⟩, p := 898867, hp := Block70912.hp898867, r := 629577, t := 850033, hrt := by decide, hc1 := Block70912.hc1898867, hpExp := Block70912.hpExp898867, ht := by decide },
  { original := ⟨71074, by norm_num⟩, p := 898867, hp := Block70912.hp898867, r := 893076, t := 794340, hrt := by decide, hc1 := Block70912.hc1898867, hpExp := Block70912.hpExp898867, ht := by decide },
  { original := ⟨71075, by norm_num⟩, p := 898921, hp := Block70912.hp898921, r := 403019, t := 406595, hrt := by decide, hc1 := Block70912.hc1898921, hpExp := Block70912.hpExp898921, ht := by decide },
  { original := ⟨71076, by norm_num⟩, p := 898927, hp := Block70912.hp898927, r := 406230, t := 372873, hrt := by decide, hc1 := Block70912.hc1898927, hpExp := Block70912.hpExp898927, ht := by decide },
  { original := ⟨71077, by norm_num⟩, p := 898951, hp := Block70912.hp898951, r := 887317, t := 622068, hrt := by decide, hc1 := Block70912.hc1898951, hpExp := Block70912.hpExp898951, ht := by decide },
  { original := ⟨71078, by norm_num⟩, p := 898987, hp := Block70912.hp898987, r := 28252, t := 393921, hrt := by decide, hc1 := Block70912.hc1898987, hpExp := Block70912.hpExp898987, ht := by decide },
  { original := ⟨71079, by norm_num⟩, p := 898987, hp := Block70912.hp898987, r := 398251, t := 180346, hrt := by decide, hc1 := Block70912.hc1898987, hpExp := Block70912.hpExp898987, ht := by decide },
  { original := ⟨71080, by norm_num⟩, p := 898987, hp := Block70912.hp898987, r := 641871, t := 324720, hrt := by decide, hc1 := Block70912.hc1898987, hpExp := Block70912.hpExp898987, ht := by decide },
  { original := ⟨71081, by norm_num⟩, p := 899009, hp := Block70912.hp899009, r := 743206, t := 337138, hrt := by decide, hc1 := Block70912.hc1899009, hpExp := Block70912.hpExp899009, ht := by decide },
  { original := ⟨71082, by norm_num⟩, p := 899051, hp := Block70912.hp899051, r := 125425, t := 76384, hrt := by decide, hc1 := Block70912.hc1899051, hpExp := Block70912.hpExp899051, ht := by decide },
  { original := ⟨71083, by norm_num⟩, p := 899051, hp := Block70912.hp899051, r := 382765, t := 488965, hrt := by decide, hc1 := Block70912.hc1899051, hpExp := Block70912.hpExp899051, ht := by decide },
  { original := ⟨71084, by norm_num⟩, p := 899051, hp := Block70912.hp899051, r := 511674, t := 333702, hrt := by decide, hc1 := Block70912.hc1899051, hpExp := Block70912.hpExp899051, ht := by decide },
  { original := ⟨71085, by norm_num⟩, p := 899057, hp := Block70912.hp899057, r := 363787, t := 688245, hrt := by decide, hc1 := Block70912.hc1899057, hpExp := Block70912.hpExp899057, ht := by decide },
  { original := ⟨71086, by norm_num⟩, p := 899069, hp := Block70912.hp899069, r := 135042, t := 267757, hrt := by decide, hc1 := Block70912.hc1899069, hpExp := Block70912.hpExp899069, ht := by decide },
  { original := ⟨71087, by norm_num⟩, p := 899123, hp := Block70912.hp899123, r := 182804, t := 540183, hrt := by decide, hc1 := Block70912.hc1899123, hpExp := Block70912.hpExp899123, ht := by decide },
  { original := ⟨71088, by norm_num⟩, p := 899153, hp := Block70912.hp899153, r := 408657, t := 856562, hrt := by decide, hc1 := Block70912.hc1899153, hpExp := Block70912.hpExp899153, ht := by decide },
  { original := ⟨71089, by norm_num⟩, p := 899161, hp := Block70912.hp899161, r := 527301, t := 351280, hrt := by decide, hc1 := Block70912.hc1899161, hpExp := Block70912.hpExp899161, ht := by decide },
  { original := ⟨71090, by norm_num⟩, p := 899179, hp := Block70912.hp899179, r := 63855, t := 109225, hrt := by decide, hc1 := Block70912.hc1899179, hpExp := Block70912.hpExp899179, ht := by decide },
  { original := ⟨71091, by norm_num⟩, p := 899179, hp := Block70912.hp899179, r := 290526, t := 363215, hrt := by decide, hc1 := Block70912.hc1899179, hpExp := Block70912.hpExp899179, ht := by decide },
  { original := ⟨71092, by norm_num⟩, p := 899179, hp := Block70912.hp899179, r := 414000, t := 426739, hrt := by decide, hc1 := Block70912.hc1899179, hpExp := Block70912.hpExp899179, ht := by decide },
  { original := ⟨71093, by norm_num⟩, p := 899183, hp := Block70912.hp899183, r := 311366, t := 766671, hrt := by decide, hc1 := Block70912.hc1899183, hpExp := Block70912.hpExp899183, ht := by decide },
  { original := ⟨71094, by norm_num⟩, p := 899183, hp := Block70912.hp899183, r := 332658, t := 504132, hrt := by decide, hc1 := Block70912.hc1899183, hpExp := Block70912.hpExp899183, ht := by decide },
  { original := ⟨71095, by norm_num⟩, p := 899183, hp := Block70912.hp899183, r := 790708, t := 527563, hrt := by decide, hc1 := Block70912.hc1899183, hpExp := Block70912.hpExp899183, ht := by decide },
  { original := ⟨71096, by norm_num⟩, p := 899189, hp := Block70912.hp899189, r := 249656, t := 420778, hrt := by decide, hc1 := Block70912.hc1899189, hpExp := Block70912.hpExp899189, ht := by decide },
  { original := ⟨71097, by norm_num⟩, p := 899189, hp := Block70912.hp899189, r := 257925, t := 217218, hrt := by decide, hc1 := Block70912.hc1899189, hpExp := Block70912.hpExp899189, ht := by decide },
  { original := ⟨71098, by norm_num⟩, p := 899189, hp := Block70912.hp899189, r := 299848, t := 261193, hrt := by decide, hc1 := Block70912.hc1899189, hpExp := Block70912.hpExp899189, ht := by decide },
  { original := ⟨71099, by norm_num⟩, p := 899221, hp := Block70912.hp899221, r := 2323, t := 573747, hrt := by decide, hc1 := Block70912.hc1899221, hpExp := Block70912.hpExp899221, ht := by decide },
  { original := ⟨71100, by norm_num⟩, p := 899237, hp := Block70912.hp899237, r := 294023, t := 515445, hrt := by decide, hc1 := Block70912.hc1899237, hpExp := Block70912.hpExp899237, ht := by decide },
  { original := ⟨71101, by norm_num⟩, p := 899309, hp := Block70912.hp899309, r := 72207, t := 166626, hrt := by decide, hc1 := Block70912.hc1899309, hpExp := Block70912.hpExp899309, ht := by decide },
  { original := ⟨71102, by norm_num⟩, p := 899387, hp := Block70912.hp899387, r := 16240, t := 694800, hrt := by decide, hc1 := Block70912.hc1899387, hpExp := Block70912.hpExp899387, ht := by decide },
  { original := ⟨71103, by norm_num⟩, p := 899401, hp := Block70912.hp899401, r := 682731, t := 674200, hrt := by decide, hc1 := Block70912.hc1899401, hpExp := Block70912.hpExp899401, ht := by decide },
  { original := ⟨71104, by norm_num⟩, p := 899413, hp := Block70912.hp899413, r := 475727, t := 854239, hrt := by decide, hc1 := Block70912.hc1899413, hpExp := Block70912.hpExp899413, ht := by decide },
  { original := ⟨71105, by norm_num⟩, p := 899429, hp := Block70912.hp899429, r := 308888, t := 595400, hrt := by decide, hc1 := Block70912.hc1899429, hpExp := Block70912.hpExp899429, ht := by decide },
  { original := ⟨71106, by norm_num⟩, p := 899429, hp := Block70912.hp899429, r := 688949, t := 848716, hrt := by decide, hc1 := Block70912.hc1899429, hpExp := Block70912.hpExp899429, ht := by decide },
  { original := ⟨71107, by norm_num⟩, p := 899429, hp := Block70912.hp899429, r := 896182, t := 354742, hrt := by decide, hc1 := Block70912.hc1899429, hpExp := Block70912.hpExp899429, ht := by decide },
  { original := ⟨71108, by norm_num⟩, p := 899447, hp := Block70912.hp899447, r := 469228, t := 599028, hrt := by decide, hc1 := Block70912.hc1899447, hpExp := Block70912.hpExp899447, ht := by decide },
  { original := ⟨71109, by norm_num⟩, p := 899447, hp := Block70912.hp899447, r := 711512, t := 546509, hrt := by decide, hc1 := Block70912.hc1899447, hpExp := Block70912.hpExp899447, ht := by decide },
  { original := ⟨71110, by norm_num⟩, p := 899447, hp := Block70912.hp899447, r := 747346, t := 653357, hrt := by decide, hc1 := Block70912.hc1899447, hpExp := Block70912.hpExp899447, ht := by decide },
  { original := ⟨71111, by norm_num⟩, p := 899473, hp := Block70912.hp899473, r := 530314, t := 781291, hrt := by decide, hc1 := Block70912.hc1899473, hpExp := Block70912.hpExp899473, ht := by decide },
  { original := ⟨71112, by norm_num⟩, p := 899491, hp := Block70912.hp899491, r := 548164, t := 592754, hrt := by decide, hc1 := Block70912.hc1899491, hpExp := Block70912.hpExp899491, ht := by decide },
  { original := ⟨71113, by norm_num⟩, p := 899531, hp := Block70912.hp899531, r := 727525, t := 229822, hrt := by decide, hc1 := Block70912.hc1899531, hpExp := Block70912.hpExp899531, ht := by decide },
  { original := ⟨71114, by norm_num⟩, p := 899611, hp := Block70912.hp899611, r := 540616, t := 178211, hrt := by decide, hc1 := Block70912.hc1899611, hpExp := Block70912.hpExp899611, ht := by decide },
  { original := ⟨71115, by norm_num⟩, p := 899617, hp := Block70912.hp899617, r := 261400, t := 182550, hrt := by decide, hc1 := Block70912.hc1899617, hpExp := Block70912.hpExp899617, ht := by decide },
  { original := ⟨71116, by norm_num⟩, p := 899617, hp := Block70912.hp899617, r := 570834, t := 858908, hrt := by decide, hc1 := Block70912.hc1899617, hpExp := Block70912.hpExp899617, ht := by decide },
  { original := ⟨71117, by norm_num⟩, p := 899617, hp := Block70912.hp899617, r := 746324, t := 757776, hrt := by decide, hc1 := Block70912.hc1899617, hpExp := Block70912.hpExp899617, ht := by decide },
  { original := ⟨71118, by norm_num⟩, p := 899671, hp := Block70912.hp899671, r := 346831, t := 498280, hrt := by decide, hc1 := Block70912.hc1899671, hpExp := Block70912.hpExp899671, ht := by decide },
  { original := ⟨71119, by norm_num⟩, p := 899681, hp := Block70912.hp899681, r := 220446, t := 44058, hrt := by decide, hc1 := Block70912.hc1899681, hpExp := Block70912.hpExp899681, ht := by decide },
  { original := ⟨71120, by norm_num⟩, p := 899693, hp := Block70912.hp899693, r := 352524, t := 232185, hrt := by decide, hc1 := Block70912.hc1899693, hpExp := Block70912.hpExp899693, ht := by decide },
  { original := ⟨71121, by norm_num⟩, p := 899693, hp := Block70912.hp899693, r := 766510, t := 581336, hrt := by decide, hc1 := Block70912.hc1899693, hpExp := Block70912.hpExp899693, ht := by decide },
  { original := ⟨71122, by norm_num⟩, p := 899693, hp := Block70912.hp899693, r := 839623, t := 86172, hrt := by decide, hc1 := Block70912.hc1899693, hpExp := Block70912.hpExp899693, ht := by decide },
  { original := ⟨71123, by norm_num⟩, p := 899719, hp := Block70912.hp899719, r := 611062, t := 605009, hrt := by decide, hc1 := Block70912.hc1899719, hpExp := Block70912.hpExp899719, ht := by decide },
  { original := ⟨71124, by norm_num⟩, p := 899749, hp := Block70912.hp899749, r := 40008, t := 607297, hrt := by decide, hc1 := Block70912.hc1899749, hpExp := Block70912.hpExp899749, ht := by decide },
  { original := ⟨71125, by norm_num⟩, p := 899753, hp := Block70912.hp899753, r := 164345, t := 66800, hrt := by decide, hc1 := Block70912.hc1899753, hpExp := Block70912.hpExp899753, ht := by decide },
  { original := ⟨71126, by norm_num⟩, p := 899753, hp := Block70912.hp899753, r := 240352, t := 602418, hrt := by decide, hc1 := Block70912.hc1899753, hpExp := Block70912.hpExp899753, ht := by decide },
  { original := ⟨71127, by norm_num⟩, p := 899753, hp := Block70912.hp899753, r := 896639, t := 230535, hrt := by decide, hc1 := Block70912.hc1899753, hpExp := Block70912.hpExp899753, ht := by decide },
  { original := ⟨71128, by norm_num⟩, p := 899761, hp := Block70912.hp899761, r := 496024, t := 243323, hrt := by decide, hc1 := Block70912.hc1899761, hpExp := Block70912.hpExp899761, ht := by decide },
  { original := ⟨71129, by norm_num⟩, p := 899761, hp := Block70912.hp899761, r := 580627, t := 357707, hrt := by decide, hc1 := Block70912.hc1899761, hpExp := Block70912.hpExp899761, ht := by decide },
  { original := ⟨71130, by norm_num⟩, p := 899761, hp := Block70912.hp899761, r := 864741, t := 298731, hrt := by decide, hc1 := Block70912.hc1899761, hpExp := Block70912.hpExp899761, ht := by decide },
  { original := ⟨71131, by norm_num⟩, p := 899791, hp := Block70912.hp899791, r := 776128, t := 188539, hrt := by decide, hc1 := Block70912.hc1899791, hpExp := Block70912.hpExp899791, ht := by decide },
  { original := ⟨71132, by norm_num⟩, p := 899807, hp := Block70912.hp899807, r := 37498, t := 365211, hrt := by decide, hc1 := Block70912.hc1899807, hpExp := Block70912.hpExp899807, ht := by decide },
  { original := ⟨71133, by norm_num⟩, p := 899831, hp := Block70912.hp899831, r := 195478, t := 754966, hrt := by decide, hc1 := Block70912.hc1899831, hpExp := Block70912.hpExp899831, ht := by decide },
  { original := ⟨71134, by norm_num⟩, p := 899849, hp := Block70912.hp899849, r := 39977, t := 649282, hrt := by decide, hc1 := Block70912.hc1899849, hpExp := Block70912.hpExp899849, ht := by decide },
  { original := ⟨71135, by norm_num⟩, p := 899863, hp := Block70912.hp899863, r := 414158, t := 587454, hrt := by decide, hc1 := Block70912.hc1899863, hpExp := Block70912.hpExp899863, ht := by decide },
  { original := ⟨71136, by norm_num⟩, p := 899881, hp := Block70912.hp899881, r := 87566, t := 507731, hrt := by decide, hc1 := Block70912.hc1899881, hpExp := Block70912.hpExp899881, ht := by decide },
  { original := ⟨71137, by norm_num⟩, p := 899881, hp := Block70912.hp899881, r := 517507, t := 102736, hrt := by decide, hc1 := Block70912.hc1899881, hpExp := Block70912.hpExp899881, ht := by decide },
  { original := ⟨71138, by norm_num⟩, p := 899881, hp := Block70912.hp899881, r := 821388, t := 289414, hrt := by decide, hc1 := Block70912.hc1899881, hpExp := Block70912.hpExp899881, ht := by decide },
  { original := ⟨71139, by norm_num⟩, p := 899891, hp := Block70912.hp899891, r := 663930, t := 500943, hrt := by decide, hc1 := Block70912.hc1899891, hpExp := Block70912.hpExp899891, ht := by decide },
  { original := ⟨71140, by norm_num⟩, p := 899893, hp := Block70912.hp899893, r := 79314, t := 781635, hrt := by decide, hc1 := Block70912.hc1899893, hpExp := Block70912.hpExp899893, ht := by decide },
  { original := ⟨71141, by norm_num⟩, p := 899917, hp := Block70912.hp899917, r := 63936, t := 594552, hrt := by decide, hc1 := Block70912.hc1899917, hpExp := Block70912.hpExp899917, ht := by decide },
  { original := ⟨71142, by norm_num⟩, p := 899939, hp := Block70912.hp899939, r := 609598, t := 581898, hrt := by decide, hc1 := Block70912.hc1899939, hpExp := Block70912.hpExp899939, ht := by decide },
  { original := ⟨71143, by norm_num⟩, p := 900037, hp := Block70912.hp900037, r := 155756, t := 321659, hrt := by decide, hc1 := Block70912.hc1900037, hpExp := Block70912.hpExp900037, ht := by decide },
  { original := ⟨71144, by norm_num⟩, p := 900089, hp := Block70912.hp900089, r := 191416, t := 607532, hrt := by decide, hc1 := Block70912.hc1900089, hpExp := Block70912.hpExp900089, ht := by decide },
  { original := ⟨71145, by norm_num⟩, p := 900091, hp := Block70912.hp900091, r := 866302, t := 810688, hrt := by decide, hc1 := Block70912.hc1900091, hpExp := Block70912.hpExp900091, ht := by decide },
  { original := ⟨71146, by norm_num⟩, p := 900103, hp := Block70912.hp900103, r := 23993, t := 525809, hrt := by decide, hc1 := Block70912.hc1900103, hpExp := Block70912.hpExp900103, ht := by decide },
  { original := ⟨71147, by norm_num⟩, p := 900103, hp := Block70912.hp900103, r := 368544, t := 799753, hrt := by decide, hc1 := Block70912.hc1900103, hpExp := Block70912.hpExp900103, ht := by decide },
  { original := ⟨71148, by norm_num⟩, p := 900103, hp := Block70912.hp900103, r := 734745, t := 474644, hrt := by decide, hc1 := Block70912.hc1900103, hpExp := Block70912.hpExp900103, ht := by decide },
  { original := ⟨71149, by norm_num⟩, p := 900121, hp := Block70912.hp900121, r := 390916, t := 778913, hrt := by decide, hc1 := Block70912.hc1900121, hpExp := Block70912.hpExp900121, ht := by decide },
  { original := ⟨71150, by norm_num⟩, p := 900139, hp := Block70912.hp900139, r := 219012, t := 61561, hrt := by decide, hc1 := Block70912.hc1900139, hpExp := Block70912.hpExp900139, ht := by decide },
  { original := ⟨71151, by norm_num⟩, p := 900143, hp := Block70912.hp900143, r := 97619, t := 703639, hrt := by decide, hc1 := Block70912.hc1900143, hpExp := Block70912.hpExp900143, ht := by decide },
  { original := ⟨71152, by norm_num⟩, p := 900143, hp := Block70912.hp900143, r := 617743, t := 312629, hrt := by decide, hc1 := Block70912.hc1900143, hpExp := Block70912.hpExp900143, ht := by decide },
  { original := ⟨71153, by norm_num⟩, p := 900143, hp := Block70912.hp900143, r := 830531, t := 784018, hrt := by decide, hc1 := Block70912.hc1900143, hpExp := Block70912.hpExp900143, ht := by decide },
  { original := ⟨71154, by norm_num⟩, p := 900157, hp := Block70912.hp900157, r := 530329, t := 562513, hrt := by decide, hc1 := Block70912.hc1900157, hpExp := Block70912.hpExp900157, ht := by decide },
  { original := ⟨71155, by norm_num⟩, p := 900157, hp := Block70912.hp900157, r := 677030, t := 389135, hrt := by decide, hc1 := Block70912.hc1900157, hpExp := Block70912.hpExp900157, ht := by decide },
  { original := ⟨71156, by norm_num⟩, p := 900157, hp := Block70912.hp900157, r := 863761, t := 848666, hrt := by decide, hc1 := Block70912.hc1900157, hpExp := Block70912.hpExp900157, ht := by decide },
  { original := ⟨71157, by norm_num⟩, p := 900161, hp := Block70912.hp900161, r := 266978, t := 809172, hrt := by decide, hc1 := Block70912.hc1900161, hpExp := Block70912.hpExp900161, ht := by decide },
  { original := ⟨71158, by norm_num⟩, p := 900169, hp := Block70912.hp900169, r := 506435, t := 350533, hrt := by decide, hc1 := Block70912.hc1900169, hpExp := Block70912.hpExp900169, ht := by decide },
  { original := ⟨71159, by norm_num⟩, p := 900187, hp := Block70912.hp900187, r := 385884, t := 433153, hrt := by decide, hc1 := Block70912.hc1900187, hpExp := Block70912.hpExp900187, ht := by decide },
  { original := ⟨71160, by norm_num⟩, p := 900233, hp := Block70912.hp900233, r := 55827, t := 328494, hrt := by decide, hc1 := Block70912.hc1900233, hpExp := Block70912.hpExp900233, ht := by decide },
  { original := ⟨71161, by norm_num⟩, p := 900241, hp := Block70912.hp900241, r := 62683, t := 403037, hrt := by decide, hc1 := Block70912.hc1900241, hpExp := Block70912.hpExp900241, ht := by decide },
  { original := ⟨71162, by norm_num⟩, p := 900253, hp := Block70912.hp900253, r := 74654, t := 79746, hrt := by decide, hc1 := Block70912.hc1900253, hpExp := Block70912.hpExp900253, ht := by decide },
  { original := ⟨71163, by norm_num⟩, p := 900253, hp := Block70912.hp900253, r := 139188, t := 688155, hrt := by decide, hc1 := Block70912.hc1900253, hpExp := Block70912.hpExp900253, ht := by decide },
  { original := ⟨71164, by norm_num⟩, p := 900253, hp := Block70912.hp900253, r := 785398, t := 132352, hrt := by decide, hc1 := Block70912.hc1900253, hpExp := Block70912.hpExp900253, ht := by decide },
  { original := ⟨71165, by norm_num⟩, p := 900283, hp := Block70912.hp900283, r := 780352, t := 339648, hrt := by decide, hc1 := Block70912.hc1900283, hpExp := Block70912.hpExp900283, ht := by decide },
  { original := ⟨71166, by norm_num⟩, p := 900287, hp := Block70912.hp900287, r := 379524, t := 87949, hrt := by decide, hc1 := Block70912.hc1900287, hpExp := Block70912.hpExp900287, ht := by decide },
  { original := ⟨71167, by norm_num⟩, p := 900293, hp := Block70912.hp900293, r := 48123, t := 644001, hrt := by decide, hc1 := Block70912.hc1900293, hpExp := Block70912.hpExp900293, ht := by decide },
  { original := ⟨71168, by norm_num⟩, p := 900329, hp := Block70912.hp900329, r := 852941, t := 577930, hrt := by decide, hc1 := Block70912.hc1900329, hpExp := Block70912.hpExp900329, ht := by decide },
  { original := ⟨71169, by norm_num⟩, p := 900349, hp := Block70912.hp900349, r := 231335, t := 242030, hrt := by decide, hc1 := Block70912.hc1900349, hpExp := Block70912.hpExp900349, ht := by decide },
  { original := ⟨71170, by norm_num⟩, p := 900397, hp := Block70912.hp900397, r := 383737, t := 465036, hrt := by decide, hc1 := Block70912.hc1900397, hpExp := Block70912.hpExp900397, ht := by decide },
  { original := ⟨71171, by norm_num⟩, p := 900409, hp := Block70912.hp900409, r := 294870, t := 309510, hrt := by decide, hc1 := Block70912.hc1900409, hpExp := Block70912.hpExp900409, ht := by decide },
  { original := ⟨71172, by norm_num⟩, p := 900443, hp := Block70912.hp900443, r := 505116, t := 333495, hrt := by decide, hc1 := Block70912.hc1900443, hpExp := Block70912.hpExp900443, ht := by decide },
  { original := ⟨71173, by norm_num⟩, p := 900461, hp := Block70912.hp900461, r := 450199, t := 267839, hrt := by decide, hc1 := Block70912.hc1900461, hpExp := Block70912.hpExp900461, ht := by decide },
  { original := ⟨71174, by norm_num⟩, p := 900481, hp := Block70912.hp900481, r := 277581, t := 236298, hrt := by decide, hc1 := Block70912.hc1900481, hpExp := Block70912.hpExp900481, ht := by decide },
  { original := ⟨71175, by norm_num⟩, p := 900491, hp := Block70912.hp900491, r := 243936, t := 808779, hrt := by decide, hc1 := Block70912.hc1900491, hpExp := Block70912.hpExp900491, ht := by decide },
  { original := ⟨71176, by norm_num⟩, p := 900539, hp := Block70912.hp900539, r := 68903, t := 124483, hrt := by decide, hc1 := Block70912.hc1900539, hpExp := Block70912.hpExp900539, ht := by decide },
  { original := ⟨71177, by norm_num⟩, p := 900539, hp := Block70912.hp900539, r := 266046, t := 62216, hrt := by decide, hc1 := Block70912.hc1900539, hpExp := Block70912.hpExp900539, ht := by decide },
  { original := ⟨71178, by norm_num⟩, p := 900539, hp := Block70912.hp900539, r := 350531, t := 713840, hrt := by decide, hc1 := Block70912.hc1900539, hpExp := Block70912.hpExp900539, ht := by decide },
  { original := ⟨71179, by norm_num⟩, p := 900551, hp := Block70912.hp900551, r := 691482, t := 619639, hrt := by decide, hc1 := Block70912.hc1900551, hpExp := Block70912.hpExp900551, ht := by decide },
  { original := ⟨71180, by norm_num⟩, p := 900553, hp := Block70912.hp900553, r := 580427, t := 802416, hrt := by decide, hc1 := Block70912.hc1900553, hpExp := Block70912.hpExp900553, ht := by decide },
  { original := ⟨71181, by norm_num⟩, p := 900569, hp := Block70912.hp900569, r := 621116, t := 393839, hrt := by decide, hc1 := Block70912.hc1900569, hpExp := Block70912.hpExp900569, ht := by decide },
  { original := ⟨71182, by norm_num⟩, p := 900577, hp := Block70912.hp900577, r := 661233, t := 836742, hrt := by decide, hc1 := Block70912.hc1900577, hpExp := Block70912.hpExp900577, ht := by decide },
  { original := ⟨71183, by norm_num⟩, p := 900587, hp := Block70912.hp900587, r := 130952, t := 19711, hrt := by decide, hc1 := Block70912.hc1900587, hpExp := Block70912.hpExp900587, ht := by decide },
  { original := ⟨71184, by norm_num⟩, p := 900587, hp := Block70912.hp900587, r := 576126, t := 743832, hrt := by decide, hc1 := Block70912.hc1900587, hpExp := Block70912.hpExp900587, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime70912 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert70912 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert70912_original : CertSeq 70912 cert70912 := by intro i; fin_cases i <;> rfl

theorem cert70912_rawRoot (i : Fin 256) : rawEval (cert70912 i).p (cert70912 i).r = 0 := by
  exact cert_rawRoot (cert70912 i)

@[simp] theorem prime70912_absNorm (i : Fin 256) :
    (prime70912 i).asIdeal.absNorm = (cert70912 i).p := by
  simp [prime70912]

@[simp] theorem prime70912_inertiaDeg (i : Fin 256) :
    (prime70912 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime70912]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert70912_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert70912_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70912_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70912_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
