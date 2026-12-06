import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block84480
theorem hp1083541 : Nat.Prime 1083541 := by norm_num
theorem hc11083541 : (K28Cubic.c1 : ZMod 1083541) ≠ 0 := by decide
theorem hpExp1083541 : ¬ 1083541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083559 : Nat.Prime 1083559 := by norm_num
theorem hc11083559 : (K28Cubic.c1 : ZMod 1083559) ≠ 0 := by decide
theorem hpExp1083559 : ¬ 1083559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083571 : Nat.Prime 1083571 := by norm_num
theorem hc11083571 : (K28Cubic.c1 : ZMod 1083571) ≠ 0 := by decide
theorem hpExp1083571 : ¬ 1083571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083583 : Nat.Prime 1083583 := by norm_num
theorem hc11083583 : (K28Cubic.c1 : ZMod 1083583) ≠ 0 := by decide
theorem hpExp1083583 : ¬ 1083583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083601 : Nat.Prime 1083601 := by norm_num
theorem hc11083601 : (K28Cubic.c1 : ZMod 1083601) ≠ 0 := by decide
theorem hpExp1083601 : ¬ 1083601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083611 : Nat.Prime 1083611 := by norm_num
theorem hc11083611 : (K28Cubic.c1 : ZMod 1083611) ≠ 0 := by decide
theorem hpExp1083611 : ¬ 1083611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083613 : Nat.Prime 1083613 := by norm_num
theorem hc11083613 : (K28Cubic.c1 : ZMod 1083613) ≠ 0 := by decide
theorem hpExp1083613 : ¬ 1083613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083659 : Nat.Prime 1083659 := by norm_num
theorem hc11083659 : (K28Cubic.c1 : ZMod 1083659) ≠ 0 := by decide
theorem hpExp1083659 : ¬ 1083659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083689 : Nat.Prime 1083689 := by norm_num
theorem hc11083689 : (K28Cubic.c1 : ZMod 1083689) ≠ 0 := by decide
theorem hpExp1083689 : ¬ 1083689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083793 : Nat.Prime 1083793 := by norm_num
theorem hc11083793 : (K28Cubic.c1 : ZMod 1083793) ≠ 0 := by decide
theorem hpExp1083793 : ¬ 1083793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083827 : Nat.Prime 1083827 := by norm_num
theorem hc11083827 : (K28Cubic.c1 : ZMod 1083827) ≠ 0 := by decide
theorem hpExp1083827 : ¬ 1083827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083839 : Nat.Prime 1083839 := by norm_num
theorem hc11083839 : (K28Cubic.c1 : ZMod 1083839) ≠ 0 := by decide
theorem hpExp1083839 : ¬ 1083839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083847 : Nat.Prime 1083847 := by norm_num
theorem hc11083847 : (K28Cubic.c1 : ZMod 1083847) ≠ 0 := by decide
theorem hpExp1083847 : ¬ 1083847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083871 : Nat.Prime 1083871 := by norm_num
theorem hc11083871 : (K28Cubic.c1 : ZMod 1083871) ≠ 0 := by decide
theorem hpExp1083871 : ¬ 1083871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083881 : Nat.Prime 1083881 := by norm_num
theorem hc11083881 : (K28Cubic.c1 : ZMod 1083881) ≠ 0 := by decide
theorem hpExp1083881 : ¬ 1083881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083899 : Nat.Prime 1083899 := by norm_num
theorem hc11083899 : (K28Cubic.c1 : ZMod 1083899) ≠ 0 := by decide
theorem hpExp1083899 : ¬ 1083899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083911 : Nat.Prime 1083911 := by norm_num
theorem hc11083911 : (K28Cubic.c1 : ZMod 1083911) ≠ 0 := by decide
theorem hpExp1083911 : ¬ 1083911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083913 : Nat.Prime 1083913 := by norm_num
theorem hc11083913 : (K28Cubic.c1 : ZMod 1083913) ≠ 0 := by decide
theorem hpExp1083913 : ¬ 1083913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083947 : Nat.Prime 1083947 := by norm_num
theorem hc11083947 : (K28Cubic.c1 : ZMod 1083947) ≠ 0 := by decide
theorem hpExp1083947 : ¬ 1083947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083949 : Nat.Prime 1083949 := by norm_num
theorem hc11083949 : (K28Cubic.c1 : ZMod 1083949) ≠ 0 := by decide
theorem hpExp1083949 : ¬ 1083949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1083983 : Nat.Prime 1083983 := by norm_num
theorem hc11083983 : (K28Cubic.c1 : ZMod 1083983) ≠ 0 := by decide
theorem hpExp1083983 : ¬ 1083983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1083983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084001 : Nat.Prime 1084001 := by norm_num
theorem hc11084001 : (K28Cubic.c1 : ZMod 1084001) ≠ 0 := by decide
theorem hpExp1084001 : ¬ 1084001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084043 : Nat.Prime 1084043 := by norm_num
theorem hc11084043 : (K28Cubic.c1 : ZMod 1084043) ≠ 0 := by decide
theorem hpExp1084043 : ¬ 1084043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084051 : Nat.Prime 1084051 := by norm_num
theorem hc11084051 : (K28Cubic.c1 : ZMod 1084051) ≠ 0 := by decide
theorem hpExp1084051 : ¬ 1084051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084067 : Nat.Prime 1084067 := by norm_num
theorem hc11084067 : (K28Cubic.c1 : ZMod 1084067) ≠ 0 := by decide
theorem hpExp1084067 : ¬ 1084067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084079 : Nat.Prime 1084079 := by norm_num
theorem hc11084079 : (K28Cubic.c1 : ZMod 1084079) ≠ 0 := by decide
theorem hpExp1084079 : ¬ 1084079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084103 : Nat.Prime 1084103 := by norm_num
theorem hc11084103 : (K28Cubic.c1 : ZMod 1084103) ≠ 0 := by decide
theorem hpExp1084103 : ¬ 1084103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084133 : Nat.Prime 1084133 := by norm_num
theorem hc11084133 : (K28Cubic.c1 : ZMod 1084133) ≠ 0 := by decide
theorem hpExp1084133 : ¬ 1084133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084147 : Nat.Prime 1084147 := by norm_num
theorem hc11084147 : (K28Cubic.c1 : ZMod 1084147) ≠ 0 := by decide
theorem hpExp1084147 : ¬ 1084147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084157 : Nat.Prime 1084157 := by norm_num
theorem hc11084157 : (K28Cubic.c1 : ZMod 1084157) ≠ 0 := by decide
theorem hpExp1084157 : ¬ 1084157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084177 : Nat.Prime 1084177 := by norm_num
theorem hc11084177 : (K28Cubic.c1 : ZMod 1084177) ≠ 0 := by decide
theorem hpExp1084177 : ¬ 1084177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084217 : Nat.Prime 1084217 := by norm_num
theorem hc11084217 : (K28Cubic.c1 : ZMod 1084217) ≠ 0 := by decide
theorem hpExp1084217 : ¬ 1084217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084219 : Nat.Prime 1084219 := by norm_num
theorem hc11084219 : (K28Cubic.c1 : ZMod 1084219) ≠ 0 := by decide
theorem hpExp1084219 : ¬ 1084219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084247 : Nat.Prime 1084247 := by norm_num
theorem hc11084247 : (K28Cubic.c1 : ZMod 1084247) ≠ 0 := by decide
theorem hpExp1084247 : ¬ 1084247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084253 : Nat.Prime 1084253 := by norm_num
theorem hc11084253 : (K28Cubic.c1 : ZMod 1084253) ≠ 0 := by decide
theorem hpExp1084253 : ¬ 1084253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084267 : Nat.Prime 1084267 := by norm_num
theorem hc11084267 : (K28Cubic.c1 : ZMod 1084267) ≠ 0 := by decide
theorem hpExp1084267 : ¬ 1084267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084297 : Nat.Prime 1084297 := by norm_num
theorem hc11084297 : (K28Cubic.c1 : ZMod 1084297) ≠ 0 := by decide
theorem hpExp1084297 : ¬ 1084297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084301 : Nat.Prime 1084301 := by norm_num
theorem hc11084301 : (K28Cubic.c1 : ZMod 1084301) ≠ 0 := by decide
theorem hpExp1084301 : ¬ 1084301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084333 : Nat.Prime 1084333 := by norm_num
theorem hc11084333 : (K28Cubic.c1 : ZMod 1084333) ≠ 0 := by decide
theorem hpExp1084333 : ¬ 1084333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084373 : Nat.Prime 1084373 := by norm_num
theorem hc11084373 : (K28Cubic.c1 : ZMod 1084373) ≠ 0 := by decide
theorem hpExp1084373 : ¬ 1084373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084403 : Nat.Prime 1084403 := by norm_num
theorem hc11084403 : (K28Cubic.c1 : ZMod 1084403) ≠ 0 := by decide
theorem hpExp1084403 : ¬ 1084403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084423 : Nat.Prime 1084423 := by norm_num
theorem hc11084423 : (K28Cubic.c1 : ZMod 1084423) ≠ 0 := by decide
theorem hpExp1084423 : ¬ 1084423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084429 : Nat.Prime 1084429 := by norm_num
theorem hc11084429 : (K28Cubic.c1 : ZMod 1084429) ≠ 0 := by decide
theorem hpExp1084429 : ¬ 1084429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084451 : Nat.Prime 1084451 := by norm_num
theorem hc11084451 : (K28Cubic.c1 : ZMod 1084451) ≠ 0 := by decide
theorem hpExp1084451 : ¬ 1084451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084459 : Nat.Prime 1084459 := by norm_num
theorem hc11084459 : (K28Cubic.c1 : ZMod 1084459) ≠ 0 := by decide
theorem hpExp1084459 : ¬ 1084459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084471 : Nat.Prime 1084471 := by norm_num
theorem hc11084471 : (K28Cubic.c1 : ZMod 1084471) ≠ 0 := by decide
theorem hpExp1084471 : ¬ 1084471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084477 : Nat.Prime 1084477 := by norm_num
theorem hc11084477 : (K28Cubic.c1 : ZMod 1084477) ≠ 0 := by decide
theorem hpExp1084477 : ¬ 1084477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084483 : Nat.Prime 1084483 := by norm_num
theorem hc11084483 : (K28Cubic.c1 : ZMod 1084483) ≠ 0 := by decide
theorem hpExp1084483 : ¬ 1084483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084493 : Nat.Prime 1084493 := by norm_num
theorem hc11084493 : (K28Cubic.c1 : ZMod 1084493) ≠ 0 := by decide
theorem hpExp1084493 : ¬ 1084493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084547 : Nat.Prime 1084547 := by norm_num
theorem hc11084547 : (K28Cubic.c1 : ZMod 1084547) ≠ 0 := by decide
theorem hpExp1084547 : ¬ 1084547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084579 : Nat.Prime 1084579 := by norm_num
theorem hc11084579 : (K28Cubic.c1 : ZMod 1084579) ≠ 0 := by decide
theorem hpExp1084579 : ¬ 1084579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084609 : Nat.Prime 1084609 := by norm_num
theorem hc11084609 : (K28Cubic.c1 : ZMod 1084609) ≠ 0 := by decide
theorem hpExp1084609 : ¬ 1084609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084613 : Nat.Prime 1084613 := by norm_num
theorem hc11084613 : (K28Cubic.c1 : ZMod 1084613) ≠ 0 := by decide
theorem hpExp1084613 : ¬ 1084613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084621 : Nat.Prime 1084621 := by norm_num
theorem hc11084621 : (K28Cubic.c1 : ZMod 1084621) ≠ 0 := by decide
theorem hpExp1084621 : ¬ 1084621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084627 : Nat.Prime 1084627 := by norm_num
theorem hc11084627 : (K28Cubic.c1 : ZMod 1084627) ≠ 0 := by decide
theorem hpExp1084627 : ¬ 1084627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084649 : Nat.Prime 1084649 := by norm_num
theorem hc11084649 : (K28Cubic.c1 : ZMod 1084649) ≠ 0 := by decide
theorem hpExp1084649 : ¬ 1084649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084661 : Nat.Prime 1084661 := by norm_num
theorem hc11084661 : (K28Cubic.c1 : ZMod 1084661) ≠ 0 := by decide
theorem hpExp1084661 : ¬ 1084661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084673 : Nat.Prime 1084673 := by norm_num
theorem hc11084673 : (K28Cubic.c1 : ZMod 1084673) ≠ 0 := by decide
theorem hpExp1084673 : ¬ 1084673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084711 : Nat.Prime 1084711 := by norm_num
theorem hc11084711 : (K28Cubic.c1 : ZMod 1084711) ≠ 0 := by decide
theorem hpExp1084711 : ¬ 1084711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084757 : Nat.Prime 1084757 := by norm_num
theorem hc11084757 : (K28Cubic.c1 : ZMod 1084757) ≠ 0 := by decide
theorem hpExp1084757 : ¬ 1084757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084771 : Nat.Prime 1084771 := by norm_num
theorem hc11084771 : (K28Cubic.c1 : ZMod 1084771) ≠ 0 := by decide
theorem hpExp1084771 : ¬ 1084771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084777 : Nat.Prime 1084777 := by norm_num
theorem hc11084777 : (K28Cubic.c1 : ZMod 1084777) ≠ 0 := by decide
theorem hpExp1084777 : ¬ 1084777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084799 : Nat.Prime 1084799 := by norm_num
theorem hc11084799 : (K28Cubic.c1 : ZMod 1084799) ≠ 0 := by decide
theorem hpExp1084799 : ¬ 1084799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084823 : Nat.Prime 1084823 := by norm_num
theorem hc11084823 : (K28Cubic.c1 : ZMod 1084823) ≠ 0 := by decide
theorem hpExp1084823 : ¬ 1084823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084829 : Nat.Prime 1084829 := by norm_num
theorem hc11084829 : (K28Cubic.c1 : ZMod 1084829) ≠ 0 := by decide
theorem hpExp1084829 : ¬ 1084829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084859 : Nat.Prime 1084859 := by norm_num
theorem hc11084859 : (K28Cubic.c1 : ZMod 1084859) ≠ 0 := by decide
theorem hpExp1084859 : ¬ 1084859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084871 : Nat.Prime 1084871 := by norm_num
theorem hc11084871 : (K28Cubic.c1 : ZMod 1084871) ≠ 0 := by decide
theorem hpExp1084871 : ¬ 1084871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084927 : Nat.Prime 1084927 := by norm_num
theorem hc11084927 : (K28Cubic.c1 : ZMod 1084927) ≠ 0 := by decide
theorem hpExp1084927 : ¬ 1084927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084939 : Nat.Prime 1084939 := by norm_num
theorem hc11084939 : (K28Cubic.c1 : ZMod 1084939) ≠ 0 := by decide
theorem hpExp1084939 : ¬ 1084939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084943 : Nat.Prime 1084943 := by norm_num
theorem hc11084943 : (K28Cubic.c1 : ZMod 1084943) ≠ 0 := by decide
theorem hpExp1084943 : ¬ 1084943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084949 : Nat.Prime 1084949 := by norm_num
theorem hc11084949 : (K28Cubic.c1 : ZMod 1084949) ≠ 0 := by decide
theorem hpExp1084949 : ¬ 1084949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084981 : Nat.Prime 1084981 := by norm_num
theorem hc11084981 : (K28Cubic.c1 : ZMod 1084981) ≠ 0 := by decide
theorem hpExp1084981 : ¬ 1084981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1084997 : Nat.Prime 1084997 := by norm_num
theorem hc11084997 : (K28Cubic.c1 : ZMod 1084997) ≠ 0 := by decide
theorem hpExp1084997 : ¬ 1084997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1084997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085011 : Nat.Prime 1085011 := by norm_num
theorem hc11085011 : (K28Cubic.c1 : ZMod 1085011) ≠ 0 := by decide
theorem hpExp1085011 : ¬ 1085011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085017 : Nat.Prime 1085017 := by norm_num
theorem hc11085017 : (K28Cubic.c1 : ZMod 1085017) ≠ 0 := by decide
theorem hpExp1085017 : ¬ 1085017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085023 : Nat.Prime 1085023 := by norm_num
theorem hc11085023 : (K28Cubic.c1 : ZMod 1085023) ≠ 0 := by decide
theorem hpExp1085023 : ¬ 1085023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085047 : Nat.Prime 1085047 := by norm_num
theorem hc11085047 : (K28Cubic.c1 : ZMod 1085047) ≠ 0 := by decide
theorem hpExp1085047 : ¬ 1085047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085101 : Nat.Prime 1085101 := by norm_num
theorem hc11085101 : (K28Cubic.c1 : ZMod 1085101) ≠ 0 := by decide
theorem hpExp1085101 : ¬ 1085101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085111 : Nat.Prime 1085111 := by norm_num
theorem hc11085111 : (K28Cubic.c1 : ZMod 1085111) ≠ 0 := by decide
theorem hpExp1085111 : ¬ 1085111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085113 : Nat.Prime 1085113 := by norm_num
theorem hc11085113 : (K28Cubic.c1 : ZMod 1085113) ≠ 0 := by decide
theorem hpExp1085113 : ¬ 1085113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085131 : Nat.Prime 1085131 := by norm_num
theorem hc11085131 : (K28Cubic.c1 : ZMod 1085131) ≠ 0 := by decide
theorem hpExp1085131 : ¬ 1085131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085137 : Nat.Prime 1085137 := by norm_num
theorem hc11085137 : (K28Cubic.c1 : ZMod 1085137) ≠ 0 := by decide
theorem hpExp1085137 : ¬ 1085137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085141 : Nat.Prime 1085141 := by norm_num
theorem hc11085141 : (K28Cubic.c1 : ZMod 1085141) ≠ 0 := by decide
theorem hpExp1085141 : ¬ 1085141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085159 : Nat.Prime 1085159 := by norm_num
theorem hc11085159 : (K28Cubic.c1 : ZMod 1085159) ≠ 0 := by decide
theorem hpExp1085159 : ¬ 1085159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085197 : Nat.Prime 1085197 := by norm_num
theorem hc11085197 : (K28Cubic.c1 : ZMod 1085197) ≠ 0 := by decide
theorem hpExp1085197 : ¬ 1085197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085221 : Nat.Prime 1085221 := by norm_num
theorem hc11085221 : (K28Cubic.c1 : ZMod 1085221) ≠ 0 := by decide
theorem hpExp1085221 : ¬ 1085221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085269 : Nat.Prime 1085269 := by norm_num
theorem hc11085269 : (K28Cubic.c1 : ZMod 1085269) ≠ 0 := by decide
theorem hpExp1085269 : ¬ 1085269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085353 : Nat.Prime 1085353 := by norm_num
theorem hc11085353 : (K28Cubic.c1 : ZMod 1085353) ≠ 0 := by decide
theorem hpExp1085353 : ¬ 1085353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085369 : Nat.Prime 1085369 := by norm_num
theorem hc11085369 : (K28Cubic.c1 : ZMod 1085369) ≠ 0 := by decide
theorem hpExp1085369 : ¬ 1085369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085389 : Nat.Prime 1085389 := by norm_num
theorem hc11085389 : (K28Cubic.c1 : ZMod 1085389) ≠ 0 := by decide
theorem hpExp1085389 : ¬ 1085389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085419 : Nat.Prime 1085419 := by norm_num
theorem hc11085419 : (K28Cubic.c1 : ZMod 1085419) ≠ 0 := by decide
theorem hpExp1085419 : ¬ 1085419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085429 : Nat.Prime 1085429 := by norm_num
theorem hc11085429 : (K28Cubic.c1 : ZMod 1085429) ≠ 0 := by decide
theorem hpExp1085429 : ¬ 1085429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085443 : Nat.Prime 1085443 := by norm_num
theorem hc11085443 : (K28Cubic.c1 : ZMod 1085443) ≠ 0 := by decide
theorem hpExp1085443 : ¬ 1085443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085473 : Nat.Prime 1085473 := by norm_num
theorem hc11085473 : (K28Cubic.c1 : ZMod 1085473) ≠ 0 := by decide
theorem hpExp1085473 : ¬ 1085473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085509 : Nat.Prime 1085509 := by norm_num
theorem hc11085509 : (K28Cubic.c1 : ZMod 1085509) ≠ 0 := by decide
theorem hpExp1085509 : ¬ 1085509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085521 : Nat.Prime 1085521 := by norm_num
theorem hc11085521 : (K28Cubic.c1 : ZMod 1085521) ≠ 0 := by decide
theorem hpExp1085521 : ¬ 1085521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085551 : Nat.Prime 1085551 := by norm_num
theorem hc11085551 : (K28Cubic.c1 : ZMod 1085551) ≠ 0 := by decide
theorem hpExp1085551 : ¬ 1085551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085587 : Nat.Prime 1085587 := by norm_num
theorem hc11085587 : (K28Cubic.c1 : ZMod 1085587) ≠ 0 := by decide
theorem hpExp1085587 : ¬ 1085587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085627 : Nat.Prime 1085627 := by norm_num
theorem hc11085627 : (K28Cubic.c1 : ZMod 1085627) ≠ 0 := by decide
theorem hpExp1085627 : ¬ 1085627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085633 : Nat.Prime 1085633 := by norm_num
theorem hc11085633 : (K28Cubic.c1 : ZMod 1085633) ≠ 0 := by decide
theorem hpExp1085633 : ¬ 1085633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085657 : Nat.Prime 1085657 := by norm_num
theorem hc11085657 : (K28Cubic.c1 : ZMod 1085657) ≠ 0 := by decide
theorem hpExp1085657 : ¬ 1085657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085663 : Nat.Prime 1085663 := by norm_num
theorem hc11085663 : (K28Cubic.c1 : ZMod 1085663) ≠ 0 := by decide
theorem hpExp1085663 : ¬ 1085663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085677 : Nat.Prime 1085677 := by norm_num
theorem hc11085677 : (K28Cubic.c1 : ZMod 1085677) ≠ 0 := by decide
theorem hpExp1085677 : ¬ 1085677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085681 : Nat.Prime 1085681 := by norm_num
theorem hc11085681 : (K28Cubic.c1 : ZMod 1085681) ≠ 0 := by decide
theorem hpExp1085681 : ¬ 1085681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085687 : Nat.Prime 1085687 := by norm_num
theorem hc11085687 : (K28Cubic.c1 : ZMod 1085687) ≠ 0 := by decide
theorem hpExp1085687 : ¬ 1085687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085719 : Nat.Prime 1085719 := by norm_num
theorem hc11085719 : (K28Cubic.c1 : ZMod 1085719) ≠ 0 := by decide
theorem hpExp1085719 : ¬ 1085719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085753 : Nat.Prime 1085753 := by norm_num
theorem hc11085753 : (K28Cubic.c1 : ZMod 1085753) ≠ 0 := by decide
theorem hpExp1085753 : ¬ 1085753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085767 : Nat.Prime 1085767 := by norm_num
theorem hc11085767 : (K28Cubic.c1 : ZMod 1085767) ≠ 0 := by decide
theorem hpExp1085767 : ¬ 1085767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085771 : Nat.Prime 1085771 := by norm_num
theorem hc11085771 : (K28Cubic.c1 : ZMod 1085771) ≠ 0 := by decide
theorem hpExp1085771 : ¬ 1085771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085779 : Nat.Prime 1085779 := by norm_num
theorem hc11085779 : (K28Cubic.c1 : ZMod 1085779) ≠ 0 := by decide
theorem hpExp1085779 : ¬ 1085779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085801 : Nat.Prime 1085801 := by norm_num
theorem hc11085801 : (K28Cubic.c1 : ZMod 1085801) ≠ 0 := by decide
theorem hpExp1085801 : ¬ 1085801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085813 : Nat.Prime 1085813 := by norm_num
theorem hc11085813 : (K28Cubic.c1 : ZMod 1085813) ≠ 0 := by decide
theorem hpExp1085813 : ¬ 1085813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085827 : Nat.Prime 1085827 := by norm_num
theorem hc11085827 : (K28Cubic.c1 : ZMod 1085827) ≠ 0 := by decide
theorem hpExp1085827 : ¬ 1085827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085857 : Nat.Prime 1085857 := by norm_num
theorem hc11085857 : (K28Cubic.c1 : ZMod 1085857) ≠ 0 := by decide
theorem hpExp1085857 : ¬ 1085857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085873 : Nat.Prime 1085873 := by norm_num
theorem hc11085873 : (K28Cubic.c1 : ZMod 1085873) ≠ 0 := by decide
theorem hpExp1085873 : ¬ 1085873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085881 : Nat.Prime 1085881 := by norm_num
theorem hc11085881 : (K28Cubic.c1 : ZMod 1085881) ≠ 0 := by decide
theorem hpExp1085881 : ¬ 1085881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085891 : Nat.Prime 1085891 := by norm_num
theorem hc11085891 : (K28Cubic.c1 : ZMod 1085891) ≠ 0 := by decide
theorem hpExp1085891 : ¬ 1085891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085911 : Nat.Prime 1085911 := by norm_num
theorem hc11085911 : (K28Cubic.c1 : ZMod 1085911) ≠ 0 := by decide
theorem hpExp1085911 : ¬ 1085911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085957 : Nat.Prime 1085957 := by norm_num
theorem hc11085957 : (K28Cubic.c1 : ZMod 1085957) ≠ 0 := by decide
theorem hpExp1085957 : ¬ 1085957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085971 : Nat.Prime 1085971 := by norm_num
theorem hc11085971 : (K28Cubic.c1 : ZMod 1085971) ≠ 0 := by decide
theorem hpExp1085971 : ¬ 1085971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1085989 : Nat.Prime 1085989 := by norm_num
theorem hc11085989 : (K28Cubic.c1 : ZMod 1085989) ≠ 0 := by decide
theorem hpExp1085989 : ¬ 1085989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1085989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086031 : Nat.Prime 1086031 := by norm_num
theorem hc11086031 : (K28Cubic.c1 : ZMod 1086031) ≠ 0 := by decide
theorem hpExp1086031 : ¬ 1086031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086047 : Nat.Prime 1086047 := by norm_num
theorem hc11086047 : (K28Cubic.c1 : ZMod 1086047) ≠ 0 := by decide
theorem hpExp1086047 : ¬ 1086047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086073 : Nat.Prime 1086073 := by norm_num
theorem hc11086073 : (K28Cubic.c1 : ZMod 1086073) ≠ 0 := by decide
theorem hpExp1086073 : ¬ 1086073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086091 : Nat.Prime 1086091 := by norm_num
theorem hc11086091 : (K28Cubic.c1 : ZMod 1086091) ≠ 0 := by decide
theorem hpExp1086091 : ¬ 1086091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086101 : Nat.Prime 1086101 := by norm_num
theorem hc11086101 : (K28Cubic.c1 : ZMod 1086101) ≠ 0 := by decide
theorem hpExp1086101 : ¬ 1086101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086103 : Nat.Prime 1086103 := by norm_num
theorem hc11086103 : (K28Cubic.c1 : ZMod 1086103) ≠ 0 := by decide
theorem hpExp1086103 : ¬ 1086103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086119 : Nat.Prime 1086119 := by norm_num
theorem hc11086119 : (K28Cubic.c1 : ZMod 1086119) ≠ 0 := by decide
theorem hpExp1086119 : ¬ 1086119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086139 : Nat.Prime 1086139 := by norm_num
theorem hc11086139 : (K28Cubic.c1 : ZMod 1086139) ≠ 0 := by decide
theorem hpExp1086139 : ¬ 1086139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086149 : Nat.Prime 1086149 := by norm_num
theorem hc11086149 : (K28Cubic.c1 : ZMod 1086149) ≠ 0 := by decide
theorem hpExp1086149 : ¬ 1086149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086191 : Nat.Prime 1086191 := by norm_num
theorem hc11086191 : (K28Cubic.c1 : ZMod 1086191) ≠ 0 := by decide
theorem hpExp1086191 : ¬ 1086191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086193 : Nat.Prime 1086193 := by norm_num
theorem hc11086193 : (K28Cubic.c1 : ZMod 1086193) ≠ 0 := by decide
theorem hpExp1086193 : ¬ 1086193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086199 : Nat.Prime 1086199 := by norm_num
theorem hc11086199 : (K28Cubic.c1 : ZMod 1086199) ≠ 0 := by decide
theorem hpExp1086199 : ¬ 1086199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086203 : Nat.Prime 1086203 := by norm_num
theorem hc11086203 : (K28Cubic.c1 : ZMod 1086203) ≠ 0 := by decide
theorem hpExp1086203 : ¬ 1086203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086247 : Nat.Prime 1086247 := by norm_num
theorem hc11086247 : (K28Cubic.c1 : ZMod 1086247) ≠ 0 := by decide
theorem hpExp1086247 : ¬ 1086247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086257 : Nat.Prime 1086257 := by norm_num
theorem hc11086257 : (K28Cubic.c1 : ZMod 1086257) ≠ 0 := by decide
theorem hpExp1086257 : ¬ 1086257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086259 : Nat.Prime 1086259 := by norm_num
theorem hc11086259 : (K28Cubic.c1 : ZMod 1086259) ≠ 0 := by decide
theorem hpExp1086259 : ¬ 1086259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086299 : Nat.Prime 1086299 := by norm_num
theorem hc11086299 : (K28Cubic.c1 : ZMod 1086299) ≠ 0 := by decide
theorem hpExp1086299 : ¬ 1086299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086307 : Nat.Prime 1086307 := by norm_num
theorem hc11086307 : (K28Cubic.c1 : ZMod 1086307) ≠ 0 := by decide
theorem hpExp1086307 : ¬ 1086307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086343 : Nat.Prime 1086343 := by norm_num
theorem hc11086343 : (K28Cubic.c1 : ZMod 1086343) ≠ 0 := by decide
theorem hpExp1086343 : ¬ 1086343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086347 : Nat.Prime 1086347 := by norm_num
theorem hc11086347 : (K28Cubic.c1 : ZMod 1086347) ≠ 0 := by decide
theorem hpExp1086347 : ¬ 1086347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086353 : Nat.Prime 1086353 := by norm_num
theorem hc11086353 : (K28Cubic.c1 : ZMod 1086353) ≠ 0 := by decide
theorem hpExp1086353 : ¬ 1086353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086361 : Nat.Prime 1086361 := by norm_num
theorem hc11086361 : (K28Cubic.c1 : ZMod 1086361) ≠ 0 := by decide
theorem hpExp1086361 : ¬ 1086361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086373 : Nat.Prime 1086373 := by norm_num
theorem hc11086373 : (K28Cubic.c1 : ZMod 1086373) ≠ 0 := by decide
theorem hpExp1086373 : ¬ 1086373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086389 : Nat.Prime 1086389 := by norm_num
theorem hc11086389 : (K28Cubic.c1 : ZMod 1086389) ≠ 0 := by decide
theorem hpExp1086389 : ¬ 1086389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086433 : Nat.Prime 1086433 := by norm_num
theorem hc11086433 : (K28Cubic.c1 : ZMod 1086433) ≠ 0 := by decide
theorem hpExp1086433 : ¬ 1086433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086443 : Nat.Prime 1086443 := by norm_num
theorem hc11086443 : (K28Cubic.c1 : ZMod 1086443) ≠ 0 := by decide
theorem hpExp1086443 : ¬ 1086443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086461 : Nat.Prime 1086461 := by norm_num
theorem hc11086461 : (K28Cubic.c1 : ZMod 1086461) ≠ 0 := by decide
theorem hpExp1086461 : ¬ 1086461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086493 : Nat.Prime 1086493 := by norm_num
theorem hc11086493 : (K28Cubic.c1 : ZMod 1086493) ≠ 0 := by decide
theorem hpExp1086493 : ¬ 1086493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086509 : Nat.Prime 1086509 := by norm_num
theorem hc11086509 : (K28Cubic.c1 : ZMod 1086509) ≠ 0 := by decide
theorem hpExp1086509 : ¬ 1086509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086511 : Nat.Prime 1086511 := by norm_num
theorem hc11086511 : (K28Cubic.c1 : ZMod 1086511) ≠ 0 := by decide
theorem hpExp1086511 : ¬ 1086511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086523 : Nat.Prime 1086523 := by norm_num
theorem hc11086523 : (K28Cubic.c1 : ZMod 1086523) ≠ 0 := by decide
theorem hpExp1086523 : ¬ 1086523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086529 : Nat.Prime 1086529 := by norm_num
theorem hc11086529 : (K28Cubic.c1 : ZMod 1086529) ≠ 0 := by decide
theorem hpExp1086529 : ¬ 1086529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086557 : Nat.Prime 1086557 := by norm_num
theorem hc11086557 : (K28Cubic.c1 : ZMod 1086557) ≠ 0 := by decide
theorem hpExp1086557 : ¬ 1086557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086559 : Nat.Prime 1086559 := by norm_num
theorem hc11086559 : (K28Cubic.c1 : ZMod 1086559) ≠ 0 := by decide
theorem hpExp1086559 : ¬ 1086559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086587 : Nat.Prime 1086587 := by norm_num
theorem hc11086587 : (K28Cubic.c1 : ZMod 1086587) ≠ 0 := by decide
theorem hpExp1086587 : ¬ 1086587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086607 : Nat.Prime 1086607 := by norm_num
theorem hc11086607 : (K28Cubic.c1 : ZMod 1086607) ≠ 0 := by decide
theorem hpExp1086607 : ¬ 1086607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086637 : Nat.Prime 1086637 := by norm_num
theorem hc11086637 : (K28Cubic.c1 : ZMod 1086637) ≠ 0 := by decide
theorem hpExp1086637 : ¬ 1086637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086641 : Nat.Prime 1086641 := by norm_num
theorem hc11086641 : (K28Cubic.c1 : ZMod 1086641) ≠ 0 := by decide
theorem hpExp1086641 : ¬ 1086641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086647 : Nat.Prime 1086647 := by norm_num
theorem hc11086647 : (K28Cubic.c1 : ZMod 1086647) ≠ 0 := by decide
theorem hpExp1086647 : ¬ 1086647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086677 : Nat.Prime 1086677 := by norm_num
theorem hc11086677 : (K28Cubic.c1 : ZMod 1086677) ≠ 0 := by decide
theorem hpExp1086677 : ¬ 1086677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086749 : Nat.Prime 1086749 := by norm_num
theorem hc11086749 : (K28Cubic.c1 : ZMod 1086749) ≠ 0 := by decide
theorem hpExp1086749 : ¬ 1086749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086763 : Nat.Prime 1086763 := by norm_num
theorem hc11086763 : (K28Cubic.c1 : ZMod 1086763) ≠ 0 := by decide
theorem hpExp1086763 : ¬ 1086763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086769 : Nat.Prime 1086769 := by norm_num
theorem hc11086769 : (K28Cubic.c1 : ZMod 1086769) ≠ 0 := by decide
theorem hpExp1086769 : ¬ 1086769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086791 : Nat.Prime 1086791 := by norm_num
theorem hc11086791 : (K28Cubic.c1 : ZMod 1086791) ≠ 0 := by decide
theorem hpExp1086791 : ¬ 1086791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1086809 : Nat.Prime 1086809 := by norm_num
theorem hc11086809 : (K28Cubic.c1 : ZMod 1086809) ≠ 0 := by decide
theorem hpExp1086809 : ¬ 1086809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1086809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block84480

/-- Raw-root certificates 84480 through 84735; original columns are stored explicitly. -/
def cert84480 : Fin 256 → RootCert := ![
  { original := ⟨84497, by norm_num⟩, p := 1083541, hp := Block84480.hp1083541, r := 260213, t := 44802, hrt := by decide, hc1 := Block84480.hc11083541, hpExp := Block84480.hpExp1083541, ht := by decide },
  { original := ⟨84498, by norm_num⟩, p := 1083559, hp := Block84480.hp1083559, r := 262051, t := 518680, hrt := by decide, hc1 := Block84480.hc11083559, hpExp := Block84480.hpExp1083559, ht := by decide },
  { original := ⟨84499, by norm_num⟩, p := 1083571, hp := Block84480.hp1083571, r := 92579, t := 346890, hrt := by decide, hc1 := Block84480.hc11083571, hpExp := Block84480.hpExp1083571, ht := by decide },
  { original := ⟨84500, by norm_num⟩, p := 1083571, hp := Block84480.hp1083571, r := 211325, t := 89614, hrt := by decide, hc1 := Block84480.hc11083571, hpExp := Block84480.hpExp1083571, ht := by decide },
  { original := ⟨84501, by norm_num⟩, p := 1083571, hp := Block84480.hp1083571, r := 826487, t := 647067, hrt := by decide, hc1 := Block84480.hc11083571, hpExp := Block84480.hpExp1083571, ht := by decide },
  { original := ⟨84502, by norm_num⟩, p := 1083583, hp := Block84480.hp1083583, r := 515992, t := 293063, hrt := by decide, hc1 := Block84480.hc11083583, hpExp := Block84480.hpExp1083583, ht := by decide },
  { original := ⟨84503, by norm_num⟩, p := 1083601, hp := Block84480.hp1083601, r := 314644, t := 1034284, hrt := by decide, hc1 := Block84480.hc11083601, hpExp := Block84480.hpExp1083601, ht := by decide },
  { original := ⟨84504, by norm_num⟩, p := 1083601, hp := Block84480.hp1083601, r := 365560, t := 486163, hrt := by decide, hc1 := Block84480.hc11083601, hpExp := Block84480.hpExp1083601, ht := by decide },
  { original := ⟨84505, by norm_num⟩, p := 1083601, hp := Block84480.hp1083601, r := 1009864, t := 646755, hrt := by decide, hc1 := Block84480.hc11083601, hpExp := Block84480.hpExp1083601, ht := by decide },
  { original := ⟨84506, by norm_num⟩, p := 1083611, hp := Block84480.hp1083611, r := 439040, t := 403887, hrt := by decide, hc1 := Block84480.hc11083611, hpExp := Block84480.hpExp1083611, ht := by decide },
  { original := ⟨84507, by norm_num⟩, p := 1083613, hp := Block84480.hp1083613, r := 366853, t := 403669, hrt := by decide, hc1 := Block84480.hc11083613, hpExp := Block84480.hpExp1083613, ht := by decide },
  { original := ⟨84508, by norm_num⟩, p := 1083659, hp := Block84480.hp1083659, r := 280076, t := 452768, hrt := by decide, hc1 := Block84480.hc11083659, hpExp := Block84480.hpExp1083659, ht := by decide },
  { original := ⟨84509, by norm_num⟩, p := 1083689, hp := Block84480.hp1083689, r := 931813, t := 61042, hrt := by decide, hc1 := Block84480.hc11083689, hpExp := Block84480.hpExp1083689, ht := by decide },
  { original := ⟨84510, by norm_num⟩, p := 1083793, hp := Block84480.hp1083793, r := 677737, t := 432502, hrt := by decide, hc1 := Block84480.hc11083793, hpExp := Block84480.hpExp1083793, ht := by decide },
  { original := ⟨84511, by norm_num⟩, p := 1083827, hp := Block84480.hp1083827, r := 234359, t := 296553, hrt := by decide, hc1 := Block84480.hc11083827, hpExp := Block84480.hpExp1083827, ht := by decide },
  { original := ⟨84512, by norm_num⟩, p := 1083827, hp := Block84480.hp1083827, r := 257093, t := 455662, hrt := by decide, hc1 := Block84480.hc11083827, hpExp := Block84480.hpExp1083827, ht := by decide },
  { original := ⟨84513, by norm_num⟩, p := 1083827, hp := Block84480.hp1083827, r := 832524, t := 331612, hrt := by decide, hc1 := Block84480.hc11083827, hpExp := Block84480.hpExp1083827, ht := by decide },
  { original := ⟨84514, by norm_num⟩, p := 1083839, hp := Block84480.hp1083839, r := 634536, t := 76668, hrt := by decide, hc1 := Block84480.hc11083839, hpExp := Block84480.hpExp1083839, ht := by decide },
  { original := ⟨84515, by norm_num⟩, p := 1083847, hp := Block84480.hp1083847, r := 942423, t := 858172, hrt := by decide, hc1 := Block84480.hc11083847, hpExp := Block84480.hpExp1083847, ht := by decide },
  { original := ⟨84516, by norm_num⟩, p := 1083871, hp := Block84480.hp1083871, r := 191226, t := 298097, hrt := by decide, hc1 := Block84480.hc11083871, hpExp := Block84480.hpExp1083871, ht := by decide },
  { original := ⟨84517, by norm_num⟩, p := 1083881, hp := Block84480.hp1083881, r := 79979, t := 101299, hrt := by decide, hc1 := Block84480.hc11083881, hpExp := Block84480.hpExp1083881, ht := by decide },
  { original := ⟨84518, by norm_num⟩, p := 1083899, hp := Block84480.hp1083899, r := 134190, t := 706866, hrt := by decide, hc1 := Block84480.hc11083899, hpExp := Block84480.hpExp1083899, ht := by decide },
  { original := ⟨84519, by norm_num⟩, p := 1083899, hp := Block84480.hp1083899, r := 176628, t := 704822, hrt := by decide, hc1 := Block84480.hc11083899, hpExp := Block84480.hpExp1083899, ht := by decide },
  { original := ⟨84520, by norm_num⟩, p := 1083899, hp := Block84480.hp1083899, r := 471421, t := 756110, hrt := by decide, hc1 := Block84480.hc11083899, hpExp := Block84480.hpExp1083899, ht := by decide },
  { original := ⟨84521, by norm_num⟩, p := 1083911, hp := Block84480.hp1083911, r := 750726, t := 439492, hrt := by decide, hc1 := Block84480.hc11083911, hpExp := Block84480.hpExp1083911, ht := by decide },
  { original := ⟨84522, by norm_num⟩, p := 1083913, hp := Block84480.hp1083913, r := 345230, t := 567679, hrt := by decide, hc1 := Block84480.hc11083913, hpExp := Block84480.hpExp1083913, ht := by decide },
  { original := ⟨84523, by norm_num⟩, p := 1083947, hp := Block84480.hp1083947, r := 279671, t := 371229, hrt := by decide, hc1 := Block84480.hc11083947, hpExp := Block84480.hpExp1083947, ht := by decide },
  { original := ⟨84524, by norm_num⟩, p := 1083949, hp := Block84480.hp1083949, r := 594337, t := 447420, hrt := by decide, hc1 := Block84480.hc11083949, hpExp := Block84480.hpExp1083949, ht := by decide },
  { original := ⟨84525, by norm_num⟩, p := 1083983, hp := Block84480.hp1083983, r := 106064, t := 344871, hrt := by decide, hc1 := Block84480.hc11083983, hpExp := Block84480.hpExp1083983, ht := by decide },
  { original := ⟨84526, by norm_num⟩, p := 1083983, hp := Block84480.hp1083983, r := 409654, t := 717710, hrt := by decide, hc1 := Block84480.hc11083983, hpExp := Block84480.hpExp1083983, ht := by decide },
  { original := ⟨84527, by norm_num⟩, p := 1083983, hp := Block84480.hp1083983, r := 437942, t := 21402, hrt := by decide, hc1 := Block84480.hc11083983, hpExp := Block84480.hpExp1083983, ht := by decide },
  { original := ⟨84528, by norm_num⟩, p := 1084001, hp := Block84480.hp1084001, r := 559441, t := 1038683, hrt := by decide, hc1 := Block84480.hc11084001, hpExp := Block84480.hpExp1084001, ht := by decide },
  { original := ⟨84529, by norm_num⟩, p := 1084043, hp := Block84480.hp1084043, r := 596668, t := 205482, hrt := by decide, hc1 := Block84480.hc11084043, hpExp := Block84480.hpExp1084043, ht := by decide },
  { original := ⟨84530, by norm_num⟩, p := 1084051, hp := Block84480.hp1084051, r := 648310, t := 672930, hrt := by decide, hc1 := Block84480.hc11084051, hpExp := Block84480.hpExp1084051, ht := by decide },
  { original := ⟨84531, by norm_num⟩, p := 1084067, hp := Block84480.hp1084067, r := 145366, t := 147979, hrt := by decide, hc1 := Block84480.hc11084067, hpExp := Block84480.hpExp1084067, ht := by decide },
  { original := ⟨84532, by norm_num⟩, p := 1084079, hp := Block84480.hp1084079, r := 208118, t := 597212, hrt := by decide, hc1 := Block84480.hc11084079, hpExp := Block84480.hpExp1084079, ht := by decide },
  { original := ⟨84533, by norm_num⟩, p := 1084103, hp := Block84480.hp1084103, r := 945218, t := 92194, hrt := by decide, hc1 := Block84480.hc11084103, hpExp := Block84480.hpExp1084103, ht := by decide },
  { original := ⟨84534, by norm_num⟩, p := 1084133, hp := Block84480.hp1084133, r := 462668, t := 997470, hrt := by decide, hc1 := Block84480.hc11084133, hpExp := Block84480.hpExp1084133, ht := by decide },
  { original := ⟨84535, by norm_num⟩, p := 1084147, hp := Block84480.hp1084147, r := 707053, t := 822446, hrt := by decide, hc1 := Block84480.hc11084147, hpExp := Block84480.hpExp1084147, ht := by decide },
  { original := ⟨84536, by norm_num⟩, p := 1084157, hp := Block84480.hp1084157, r := 87428, t := 43588, hrt := by decide, hc1 := Block84480.hc11084157, hpExp := Block84480.hpExp1084157, ht := by decide },
  { original := ⟨84537, by norm_num⟩, p := 1084157, hp := Block84480.hp1084157, r := 686413, t := 656346, hrt := by decide, hc1 := Block84480.hc11084157, hpExp := Block84480.hpExp1084157, ht := by decide },
  { original := ⟨84538, by norm_num⟩, p := 1084157, hp := Block84480.hp1084157, r := 1052978, t := 384223, hrt := by decide, hc1 := Block84480.hc11084157, hpExp := Block84480.hpExp1084157, ht := by decide },
  { original := ⟨84539, by norm_num⟩, p := 1084177, hp := Block84480.hp1084177, r := 803646, t := 837622, hrt := by decide, hc1 := Block84480.hc11084177, hpExp := Block84480.hpExp1084177, ht := by decide },
  { original := ⟨84540, by norm_num⟩, p := 1084217, hp := Block84480.hp1084217, r := 736604, t := 133846, hrt := by decide, hc1 := Block84480.hc11084217, hpExp := Block84480.hpExp1084217, ht := by decide },
  { original := ⟨84541, by norm_num⟩, p := 1084219, hp := Block84480.hp1084219, r := 442248, t := 290153, hrt := by decide, hc1 := Block84480.hc11084219, hpExp := Block84480.hpExp1084219, ht := by decide },
  { original := ⟨84542, by norm_num⟩, p := 1084247, hp := Block84480.hp1084247, r := 1037950, t := 687194, hrt := by decide, hc1 := Block84480.hc11084247, hpExp := Block84480.hpExp1084247, ht := by decide },
  { original := ⟨84543, by norm_num⟩, p := 1084253, hp := Block84480.hp1084253, r := 278690, t := 103179, hrt := by decide, hc1 := Block84480.hc11084253, hpExp := Block84480.hpExp1084253, ht := by decide },
  { original := ⟨84544, by norm_num⟩, p := 1084267, hp := Block84480.hp1084267, r := 344770, t := 934174, hrt := by decide, hc1 := Block84480.hc11084267, hpExp := Block84480.hpExp1084267, ht := by decide },
  { original := ⟨84545, by norm_num⟩, p := 1084267, hp := Block84480.hp1084267, r := 375612, t := 866508, hrt := by decide, hc1 := Block84480.hc11084267, hpExp := Block84480.hpExp1084267, ht := by decide },
  { original := ⟨84546, by norm_num⟩, p := 1084267, hp := Block84480.hp1084267, r := 769001, t := 367852, hrt := by decide, hc1 := Block84480.hc11084267, hpExp := Block84480.hpExp1084267, ht := by decide },
  { original := ⟨84547, by norm_num⟩, p := 1084297, hp := Block84480.hp1084297, r := 339890, t := 586759, hrt := by decide, hc1 := Block84480.hc11084297, hpExp := Block84480.hpExp1084297, ht := by decide },
  { original := ⟨84548, by norm_num⟩, p := 1084297, hp := Block84480.hp1084297, r := 624277, t := 191850, hrt := by decide, hc1 := Block84480.hc11084297, hpExp := Block84480.hpExp1084297, ht := by decide },
  { original := ⟨84549, by norm_num⟩, p := 1084297, hp := Block84480.hp1084297, r := 904474, t := 305688, hrt := by decide, hc1 := Block84480.hc11084297, hpExp := Block84480.hpExp1084297, ht := by decide },
  { original := ⟨84550, by norm_num⟩, p := 1084301, hp := Block84480.hp1084301, r := 694150, t := 191096, hrt := by decide, hc1 := Block84480.hc11084301, hpExp := Block84480.hpExp1084301, ht := by decide },
  { original := ⟨84551, by norm_num⟩, p := 1084333, hp := Block84480.hp1084333, r := 155911, t := 543964, hrt := by decide, hc1 := Block84480.hc11084333, hpExp := Block84480.hpExp1084333, ht := by decide },
  { original := ⟨84552, by norm_num⟩, p := 1084373, hp := Block84480.hp1084373, r := 142379, t := 1008789, hrt := by decide, hc1 := Block84480.hc11084373, hpExp := Block84480.hpExp1084373, ht := by decide },
  { original := ⟨84553, by norm_num⟩, p := 1084373, hp := Block84480.hp1084373, r := 502865, t := 1069202, hrt := by decide, hc1 := Block84480.hc11084373, hpExp := Block84480.hpExp1084373, ht := by decide },
  { original := ⟨84554, by norm_num⟩, p := 1084373, hp := Block84480.hp1084373, r := 547680, t := 90755, hrt := by decide, hc1 := Block84480.hc11084373, hpExp := Block84480.hpExp1084373, ht := by decide },
  { original := ⟨84555, by norm_num⟩, p := 1084403, hp := Block84480.hp1084403, r := 116114, t := 796747, hrt := by decide, hc1 := Block84480.hc11084403, hpExp := Block84480.hpExp1084403, ht := by decide },
  { original := ⟨84556, by norm_num⟩, p := 1084403, hp := Block84480.hp1084403, r := 918803, t := 841538, hrt := by decide, hc1 := Block84480.hc11084403, hpExp := Block84480.hpExp1084403, ht := by decide },
  { original := ⟨84557, by norm_num⟩, p := 1084403, hp := Block84480.hp1084403, r := 1067605, t := 530521, hrt := by decide, hc1 := Block84480.hc11084403, hpExp := Block84480.hpExp1084403, ht := by decide },
  { original := ⟨84558, by norm_num⟩, p := 1084423, hp := Block84480.hp1084423, r := 328360, t := 492878, hrt := by decide, hc1 := Block84480.hc11084423, hpExp := Block84480.hpExp1084423, ht := by decide },
  { original := ⟨84559, by norm_num⟩, p := 1084423, hp := Block84480.hp1084423, r := 618321, t := 506434, hrt := by decide, hc1 := Block84480.hc11084423, hpExp := Block84480.hpExp1084423, ht := by decide },
  { original := ⟨84560, by norm_num⟩, p := 1084423, hp := Block84480.hp1084423, r := 799476, t := 85111, hrt := by decide, hc1 := Block84480.hc11084423, hpExp := Block84480.hpExp1084423, ht := by decide },
  { original := ⟨84561, by norm_num⟩, p := 1084429, hp := Block84480.hp1084429, r := 891975, t := 503365, hrt := by decide, hc1 := Block84480.hc11084429, hpExp := Block84480.hpExp1084429, ht := by decide },
  { original := ⟨84562, by norm_num⟩, p := 1084451, hp := Block84480.hp1084451, r := 146438, t := 643397, hrt := by decide, hc1 := Block84480.hc11084451, hpExp := Block84480.hpExp1084451, ht := by decide },
  { original := ⟨84563, by norm_num⟩, p := 1084451, hp := Block84480.hp1084451, r := 479540, t := 830208, hrt := by decide, hc1 := Block84480.hc11084451, hpExp := Block84480.hpExp1084451, ht := by decide },
  { original := ⟨84564, by norm_num⟩, p := 1084451, hp := Block84480.hp1084451, r := 722247, t := 695297, hrt := by decide, hc1 := Block84480.hc11084451, hpExp := Block84480.hpExp1084451, ht := by decide },
  { original := ⟨84565, by norm_num⟩, p := 1084459, hp := Block84480.hp1084459, r := 226252, t := 106478, hrt := by decide, hc1 := Block84480.hc11084459, hpExp := Block84480.hpExp1084459, ht := by decide },
  { original := ⟨84566, by norm_num⟩, p := 1084471, hp := Block84480.hp1084471, r := 31666, t := 379898, hrt := by decide, hc1 := Block84480.hc11084471, hpExp := Block84480.hpExp1084471, ht := by decide },
  { original := ⟨84567, by norm_num⟩, p := 1084471, hp := Block84480.hp1084471, r := 546345, t := 492176, hrt := by decide, hc1 := Block84480.hc11084471, hpExp := Block84480.hpExp1084471, ht := by decide },
  { original := ⟨84568, by norm_num⟩, p := 1084471, hp := Block84480.hp1084471, r := 874075, t := 212397, hrt := by decide, hc1 := Block84480.hc11084471, hpExp := Block84480.hpExp1084471, ht := by decide },
  { original := ⟨84569, by norm_num⟩, p := 1084477, hp := Block84480.hp1084477, r := 319201, t := 40681, hrt := by decide, hc1 := Block84480.hc11084477, hpExp := Block84480.hpExp1084477, ht := by decide },
  { original := ⟨84570, by norm_num⟩, p := 1084477, hp := Block84480.hp1084477, r := 460177, t := 141373, hrt := by decide, hc1 := Block84480.hc11084477, hpExp := Block84480.hpExp1084477, ht := by decide },
  { original := ⟨84571, by norm_num⟩, p := 1084477, hp := Block84480.hp1084477, r := 580419, t := 902423, hrt := by decide, hc1 := Block84480.hc11084477, hpExp := Block84480.hpExp1084477, ht := by decide },
  { original := ⟨84572, by norm_num⟩, p := 1084483, hp := Block84480.hp1084483, r := 503519, t := 920520, hrt := by decide, hc1 := Block84480.hc11084483, hpExp := Block84480.hpExp1084483, ht := by decide },
  { original := ⟨84573, by norm_num⟩, p := 1084493, hp := Block84480.hp1084493, r := 239066, t := 1034675, hrt := by decide, hc1 := Block84480.hc11084493, hpExp := Block84480.hpExp1084493, ht := by decide },
  { original := ⟨84574, by norm_num⟩, p := 1084547, hp := Block84480.hp1084547, r := 662617, t := 432251, hrt := by decide, hc1 := Block84480.hc11084547, hpExp := Block84480.hpExp1084547, ht := by decide },
  { original := ⟨84575, by norm_num⟩, p := 1084579, hp := Block84480.hp1084579, r := 458569, t := 928197, hrt := by decide, hc1 := Block84480.hc11084579, hpExp := Block84480.hpExp1084579, ht := by decide },
  { original := ⟨84576, by norm_num⟩, p := 1084609, hp := Block84480.hp1084609, r := 567856, t := 734812, hrt := by decide, hc1 := Block84480.hc11084609, hpExp := Block84480.hpExp1084609, ht := by decide },
  { original := ⟨84577, by norm_num⟩, p := 1084613, hp := Block84480.hp1084613, r := 16679, t := 503057, hrt := by decide, hc1 := Block84480.hc11084613, hpExp := Block84480.hpExp1084613, ht := by decide },
  { original := ⟨84578, by norm_num⟩, p := 1084613, hp := Block84480.hp1084613, r := 247703, t := 774473, hrt := by decide, hc1 := Block84480.hc11084613, hpExp := Block84480.hpExp1084613, ht := by decide },
  { original := ⟨84579, by norm_num⟩, p := 1084613, hp := Block84480.hp1084613, r := 550708, t := 891696, hrt := by decide, hc1 := Block84480.hc11084613, hpExp := Block84480.hpExp1084613, ht := by decide },
  { original := ⟨84580, by norm_num⟩, p := 1084621, hp := Block84480.hp1084621, r := 135382, t := 402697, hrt := by decide, hc1 := Block84480.hc11084621, hpExp := Block84480.hpExp1084621, ht := by decide },
  { original := ⟨84581, by norm_num⟩, p := 1084621, hp := Block84480.hp1084621, r := 391979, t := 723461, hrt := by decide, hc1 := Block84480.hc11084621, hpExp := Block84480.hpExp1084621, ht := by decide },
  { original := ⟨84582, by norm_num⟩, p := 1084621, hp := Block84480.hp1084621, r := 513778, t := 1043084, hrt := by decide, hc1 := Block84480.hc11084621, hpExp := Block84480.hpExp1084621, ht := by decide },
  { original := ⟨84583, by norm_num⟩, p := 1084627, hp := Block84480.hp1084627, r := 668767, t := 314060, hrt := by decide, hc1 := Block84480.hc11084627, hpExp := Block84480.hpExp1084627, ht := by decide },
  { original := ⟨84584, by norm_num⟩, p := 1084649, hp := Block84480.hp1084649, r := 425188, t := 448204, hrt := by decide, hc1 := Block84480.hc11084649, hpExp := Block84480.hpExp1084649, ht := by decide },
  { original := ⟨84585, by norm_num⟩, p := 1084661, hp := Block84480.hp1084661, r := 61103, t := 671250, hrt := by decide, hc1 := Block84480.hc11084661, hpExp := Block84480.hpExp1084661, ht := by decide },
  { original := ⟨84586, by norm_num⟩, p := 1084673, hp := Block84480.hp1084673, r := 954400, t := 690453, hrt := by decide, hc1 := Block84480.hc11084673, hpExp := Block84480.hpExp1084673, ht := by decide },
  { original := ⟨84587, by norm_num⟩, p := 1084711, hp := Block84480.hp1084711, r := 5413, t := 286286, hrt := by decide, hc1 := Block84480.hc11084711, hpExp := Block84480.hpExp1084711, ht := by decide },
  { original := ⟨84588, by norm_num⟩, p := 1084711, hp := Block84480.hp1084711, r := 71981, t := 2331, hrt := by decide, hc1 := Block84480.hc11084711, hpExp := Block84480.hpExp1084711, ht := by decide },
  { original := ⟨84589, by norm_num⟩, p := 1084711, hp := Block84480.hp1084711, r := 701409, t := 796094, hrt := by decide, hc1 := Block84480.hc11084711, hpExp := Block84480.hpExp1084711, ht := by decide },
  { original := ⟨84590, by norm_num⟩, p := 1084757, hp := Block84480.hp1084757, r := 955490, t := 882190, hrt := by decide, hc1 := Block84480.hc11084757, hpExp := Block84480.hpExp1084757, ht := by decide },
  { original := ⟨84591, by norm_num⟩, p := 1084771, hp := Block84480.hp1084771, r := 167885, t := 124091, hrt := by decide, hc1 := Block84480.hc11084771, hpExp := Block84480.hpExp1084771, ht := by decide },
  { original := ⟨84592, by norm_num⟩, p := 1084771, hp := Block84480.hp1084771, r := 284552, t := 353225, hrt := by decide, hc1 := Block84480.hc11084771, hpExp := Block84480.hpExp1084771, ht := by decide },
  { original := ⟨84593, by norm_num⟩, p := 1084771, hp := Block84480.hp1084771, r := 395846, t := 607455, hrt := by decide, hc1 := Block84480.hc11084771, hpExp := Block84480.hpExp1084771, ht := by decide },
  { original := ⟨84594, by norm_num⟩, p := 1084777, hp := Block84480.hp1084777, r := 773677, t := 880059, hrt := by decide, hc1 := Block84480.hc11084777, hpExp := Block84480.hpExp1084777, ht := by decide },
  { original := ⟨84595, by norm_num⟩, p := 1084799, hp := Block84480.hp1084799, r := 45964, t := 399027, hrt := by decide, hc1 := Block84480.hc11084799, hpExp := Block84480.hpExp1084799, ht := by decide },
  { original := ⟨84596, by norm_num⟩, p := 1084823, hp := Block84480.hp1084823, r := 369025, t := 794174, hrt := by decide, hc1 := Block84480.hc11084823, hpExp := Block84480.hpExp1084823, ht := by decide },
  { original := ⟨84597, by norm_num⟩, p := 1084829, hp := Block84480.hp1084829, r := 79515, t := 192895, hrt := by decide, hc1 := Block84480.hc11084829, hpExp := Block84480.hpExp1084829, ht := by decide },
  { original := ⟨84598, by norm_num⟩, p := 1084829, hp := Block84480.hp1084829, r := 443972, t := 267760, hrt := by decide, hc1 := Block84480.hc11084829, hpExp := Block84480.hpExp1084829, ht := by decide },
  { original := ⟨84599, by norm_num⟩, p := 1084829, hp := Block84480.hp1084829, r := 520817, t := 624174, hrt := by decide, hc1 := Block84480.hc11084829, hpExp := Block84480.hpExp1084829, ht := by decide },
  { original := ⟨84600, by norm_num⟩, p := 1084859, hp := Block84480.hp1084859, r := 852278, t := 55020, hrt := by decide, hc1 := Block84480.hc11084859, hpExp := Block84480.hpExp1084859, ht := by decide },
  { original := ⟨84601, by norm_num⟩, p := 1084871, hp := Block84480.hp1084871, r := 869004, t := 264652, hrt := by decide, hc1 := Block84480.hc11084871, hpExp := Block84480.hpExp1084871, ht := by decide },
  { original := ⟨84602, by norm_num⟩, p := 1084927, hp := Block84480.hp1084927, r := 761462, t := 692126, hrt := by decide, hc1 := Block84480.hc11084927, hpExp := Block84480.hpExp1084927, ht := by decide },
  { original := ⟨84603, by norm_num⟩, p := 1084939, hp := Block84480.hp1084939, r := 358370, t := 649877, hrt := by decide, hc1 := Block84480.hc11084939, hpExp := Block84480.hpExp1084939, ht := by decide },
  { original := ⟨84604, by norm_num⟩, p := 1084943, hp := Block84480.hp1084943, r := 438042, t := 380461, hrt := by decide, hc1 := Block84480.hc11084943, hpExp := Block84480.hpExp1084943, ht := by decide },
  { original := ⟨84605, by norm_num⟩, p := 1084943, hp := Block84480.hp1084943, r := 790170, t := 811729, hrt := by decide, hc1 := Block84480.hc11084943, hpExp := Block84480.hpExp1084943, ht := by decide },
  { original := ⟨84606, by norm_num⟩, p := 1084943, hp := Block84480.hp1084943, r := 824097, t := 977696, hrt := by decide, hc1 := Block84480.hc11084943, hpExp := Block84480.hpExp1084943, ht := by decide },
  { original := ⟨84607, by norm_num⟩, p := 1084949, hp := Block84480.hp1084949, r := 496392, t := 246587, hrt := by decide, hc1 := Block84480.hc11084949, hpExp := Block84480.hpExp1084949, ht := by decide },
  { original := ⟨84608, by norm_num⟩, p := 1084981, hp := Block84480.hp1084981, r := 397702, t := 573736, hrt := by decide, hc1 := Block84480.hc11084981, hpExp := Block84480.hpExp1084981, ht := by decide },
  { original := ⟨84609, by norm_num⟩, p := 1084981, hp := Block84480.hp1084981, r := 852614, t := 3156, hrt := by decide, hc1 := Block84480.hc11084981, hpExp := Block84480.hpExp1084981, ht := by decide },
  { original := ⟨84610, by norm_num⟩, p := 1084981, hp := Block84480.hp1084981, r := 858066, t := 508089, hrt := by decide, hc1 := Block84480.hc11084981, hpExp := Block84480.hpExp1084981, ht := by decide },
  { original := ⟨84611, by norm_num⟩, p := 1084997, hp := Block84480.hp1084997, r := 980787, t := 943088, hrt := by decide, hc1 := Block84480.hc11084997, hpExp := Block84480.hpExp1084997, ht := by decide },
  { original := ⟨84612, by norm_num⟩, p := 1085011, hp := Block84480.hp1085011, r := 382366, t := 948213, hrt := by decide, hc1 := Block84480.hc11085011, hpExp := Block84480.hpExp1085011, ht := by decide },
  { original := ⟨84613, by norm_num⟩, p := 1085017, hp := Block84480.hp1085017, r := 54233, t := 1037648, hrt := by decide, hc1 := Block84480.hc11085017, hpExp := Block84480.hpExp1085017, ht := by decide },
  { original := ⟨84614, by norm_num⟩, p := 1085023, hp := Block84480.hp1085023, r := 517633, t := 215401, hrt := by decide, hc1 := Block84480.hc11085023, hpExp := Block84480.hpExp1085023, ht := by decide },
  { original := ⟨84615, by norm_num⟩, p := 1085047, hp := Block84480.hp1085047, r := 88260, t := 543873, hrt := by decide, hc1 := Block84480.hc11085047, hpExp := Block84480.hpExp1085047, ht := by decide },
  { original := ⟨84616, by norm_num⟩, p := 1085101, hp := Block84480.hp1085101, r := 752836, t := 535872, hrt := by decide, hc1 := Block84480.hc11085101, hpExp := Block84480.hpExp1085101, ht := by decide },
  { original := ⟨84617, by norm_num⟩, p := 1085111, hp := Block84480.hp1085111, r := 223486, t := 405221, hrt := by decide, hc1 := Block84480.hc11085111, hpExp := Block84480.hpExp1085111, ht := by decide },
  { original := ⟨84618, by norm_num⟩, p := 1085113, hp := Block84480.hp1085113, r := 786368, t := 995793, hrt := by decide, hc1 := Block84480.hc11085113, hpExp := Block84480.hpExp1085113, ht := by decide },
  { original := ⟨84619, by norm_num⟩, p := 1085131, hp := Block84480.hp1085131, r := 862977, t := 680835, hrt := by decide, hc1 := Block84480.hc11085131, hpExp := Block84480.hpExp1085131, ht := by decide },
  { original := ⟨84620, by norm_num⟩, p := 1085137, hp := Block84480.hp1085137, r := 721186, t := 882200, hrt := by decide, hc1 := Block84480.hc11085137, hpExp := Block84480.hpExp1085137, ht := by decide },
  { original := ⟨84621, by norm_num⟩, p := 1085141, hp := Block84480.hp1085141, r := 343930, t := 166289, hrt := by decide, hc1 := Block84480.hc11085141, hpExp := Block84480.hpExp1085141, ht := by decide },
  { original := ⟨84622, by norm_num⟩, p := 1085141, hp := Block84480.hp1085141, r := 871874, t := 54592, hrt := by decide, hc1 := Block84480.hc11085141, hpExp := Block84480.hpExp1085141, ht := by decide },
  { original := ⟨84623, by norm_num⟩, p := 1085141, hp := Block84480.hp1085141, r := 926671, t := 864260, hrt := by decide, hc1 := Block84480.hc11085141, hpExp := Block84480.hpExp1085141, ht := by decide },
  { original := ⟨84624, by norm_num⟩, p := 1085159, hp := Block84480.hp1085159, r := 221352, t := 539252, hrt := by decide, hc1 := Block84480.hc11085159, hpExp := Block84480.hpExp1085159, ht := by decide },
  { original := ⟨84625, by norm_num⟩, p := 1085197, hp := Block84480.hp1085197, r := 55940, t := 956331, hrt := by decide, hc1 := Block84480.hc11085197, hpExp := Block84480.hpExp1085197, ht := by decide },
  { original := ⟨84626, by norm_num⟩, p := 1085221, hp := Block84480.hp1085221, r := 747006, t := 228767, hrt := by decide, hc1 := Block84480.hc11085221, hpExp := Block84480.hpExp1085221, ht := by decide },
  { original := ⟨84627, by norm_num⟩, p := 1085269, hp := Block84480.hp1085269, r := 564386, t := 414529, hrt := by decide, hc1 := Block84480.hc11085269, hpExp := Block84480.hpExp1085269, ht := by decide },
  { original := ⟨84628, by norm_num⟩, p := 1085269, hp := Block84480.hp1085269, r := 627149, t := 509256, hrt := by decide, hc1 := Block84480.hc11085269, hpExp := Block84480.hpExp1085269, ht := by decide },
  { original := ⟨84629, by norm_num⟩, p := 1085269, hp := Block84480.hp1085269, r := 739480, t := 161484, hrt := by decide, hc1 := Block84480.hc11085269, hpExp := Block84480.hpExp1085269, ht := by decide },
  { original := ⟨84630, by norm_num⟩, p := 1085353, hp := Block84480.hp1085353, r := 125828, t := 4965, hrt := by decide, hc1 := Block84480.hc11085353, hpExp := Block84480.hpExp1085353, ht := by decide },
  { original := ⟨84631, by norm_num⟩, p := 1085353, hp := Block84480.hp1085353, r := 320582, t := 12114, hrt := by decide, hc1 := Block84480.hc11085353, hpExp := Block84480.hpExp1085353, ht := by decide },
  { original := ⟨84632, by norm_num⟩, p := 1085353, hp := Block84480.hp1085353, r := 919455, t := 1068274, hrt := by decide, hc1 := Block84480.hc11085353, hpExp := Block84480.hpExp1085353, ht := by decide },
  { original := ⟨84633, by norm_num⟩, p := 1085369, hp := Block84480.hp1085369, r := 973003, t := 308526, hrt := by decide, hc1 := Block84480.hc11085369, hpExp := Block84480.hpExp1085369, ht := by decide },
  { original := ⟨84634, by norm_num⟩, p := 1085389, hp := Block84480.hp1085389, r := 13775, t := 731746, hrt := by decide, hc1 := Block84480.hc11085389, hpExp := Block84480.hpExp1085389, ht := by decide },
  { original := ⟨84635, by norm_num⟩, p := 1085389, hp := Block84480.hp1085389, r := 628388, t := 103619, hrt := by decide, hc1 := Block84480.hc11085389, hpExp := Block84480.hpExp1085389, ht := by decide },
  { original := ⟨84636, by norm_num⟩, p := 1085389, hp := Block84480.hp1085389, r := 747324, t := 250024, hrt := by decide, hc1 := Block84480.hc11085389, hpExp := Block84480.hpExp1085389, ht := by decide },
  { original := ⟨84637, by norm_num⟩, p := 1085419, hp := Block84480.hp1085419, r := 10441, t := 425953, hrt := by decide, hc1 := Block84480.hc11085419, hpExp := Block84480.hpExp1085419, ht := by decide },
  { original := ⟨84638, by norm_num⟩, p := 1085429, hp := Block84480.hp1085429, r := 189158, t := 26081, hrt := by decide, hc1 := Block84480.hc11085429, hpExp := Block84480.hpExp1085429, ht := by decide },
  { original := ⟨84639, by norm_num⟩, p := 1085429, hp := Block84480.hp1085429, r := 646704, t := 836799, hrt := by decide, hc1 := Block84480.hc11085429, hpExp := Block84480.hpExp1085429, ht := by decide },
  { original := ⟨84640, by norm_num⟩, p := 1085429, hp := Block84480.hp1085429, r := 1023411, t := 222549, hrt := by decide, hc1 := Block84480.hc11085429, hpExp := Block84480.hpExp1085429, ht := by decide },
  { original := ⟨84641, by norm_num⟩, p := 1085443, hp := Block84480.hp1085443, r := 71423, t := 8009, hrt := by decide, hc1 := Block84480.hc11085443, hpExp := Block84480.hpExp1085443, ht := by decide },
  { original := ⟨84642, by norm_num⟩, p := 1085473, hp := Block84480.hp1085473, r := 794333, t := 628956, hrt := by decide, hc1 := Block84480.hc11085473, hpExp := Block84480.hpExp1085473, ht := by decide },
  { original := ⟨84643, by norm_num⟩, p := 1085509, hp := Block84480.hp1085509, r := 1059247, t := 57808, hrt := by decide, hc1 := Block84480.hc11085509, hpExp := Block84480.hpExp1085509, ht := by decide },
  { original := ⟨84644, by norm_num⟩, p := 1085521, hp := Block84480.hp1085521, r := 31429, t := 830796, hrt := by decide, hc1 := Block84480.hc11085521, hpExp := Block84480.hpExp1085521, ht := by decide },
  { original := ⟨84645, by norm_num⟩, p := 1085551, hp := Block84480.hp1085551, r := 643132, t := 32026, hrt := by decide, hc1 := Block84480.hc11085551, hpExp := Block84480.hpExp1085551, ht := by decide },
  { original := ⟨84646, by norm_num⟩, p := 1085587, hp := Block84480.hp1085587, r := 332731, t := 86876, hrt := by decide, hc1 := Block84480.hc11085587, hpExp := Block84480.hpExp1085587, ht := by decide },
  { original := ⟨84647, by norm_num⟩, p := 1085587, hp := Block84480.hp1085587, r := 782348, t := 310764, hrt := by decide, hc1 := Block84480.hc11085587, hpExp := Block84480.hpExp1085587, ht := by decide },
  { original := ⟨84648, by norm_num⟩, p := 1085587, hp := Block84480.hp1085587, r := 974383, t := 687947, hrt := by decide, hc1 := Block84480.hc11085587, hpExp := Block84480.hpExp1085587, ht := by decide },
  { original := ⟨84649, by norm_num⟩, p := 1085627, hp := Block84480.hp1085627, r := 20749, t := 231599, hrt := by decide, hc1 := Block84480.hc11085627, hpExp := Block84480.hpExp1085627, ht := by decide },
  { original := ⟨84650, by norm_num⟩, p := 1085633, hp := Block84480.hp1085633, r := 498123, t := 984487, hrt := by decide, hc1 := Block84480.hc11085633, hpExp := Block84480.hpExp1085633, ht := by decide },
  { original := ⟨84651, by norm_num⟩, p := 1085657, hp := Block84480.hp1085657, r := 1019439, t := 94174, hrt := by decide, hc1 := Block84480.hc11085657, hpExp := Block84480.hpExp1085657, ht := by decide },
  { original := ⟨84652, by norm_num⟩, p := 1085663, hp := Block84480.hp1085663, r := 220776, t := 880773, hrt := by decide, hc1 := Block84480.hc11085663, hpExp := Block84480.hpExp1085663, ht := by decide },
  { original := ⟨84653, by norm_num⟩, p := 1085663, hp := Block84480.hp1085663, r := 253359, t := 770433, hrt := by decide, hc1 := Block84480.hc11085663, hpExp := Block84480.hpExp1085663, ht := by decide },
  { original := ⟨84654, by norm_num⟩, p := 1085663, hp := Block84480.hp1085663, r := 910812, t := 520120, hrt := by decide, hc1 := Block84480.hc11085663, hpExp := Block84480.hpExp1085663, ht := by decide },
  { original := ⟨84655, by norm_num⟩, p := 1085677, hp := Block84480.hp1085677, r := 563207, t := 380420, hrt := by decide, hc1 := Block84480.hc11085677, hpExp := Block84480.hpExp1085677, ht := by decide },
  { original := ⟨84656, by norm_num⟩, p := 1085681, hp := Block84480.hp1085681, r := 432172, t := 995232, hrt := by decide, hc1 := Block84480.hc11085681, hpExp := Block84480.hpExp1085681, ht := by decide },
  { original := ⟨84657, by norm_num⟩, p := 1085687, hp := Block84480.hp1085687, r := 426432, t := 1026792, hrt := by decide, hc1 := Block84480.hc11085687, hpExp := Block84480.hpExp1085687, ht := by decide },
  { original := ⟨84658, by norm_num⟩, p := 1085719, hp := Block84480.hp1085719, r := 338188, t := 775564, hrt := by decide, hc1 := Block84480.hc11085719, hpExp := Block84480.hpExp1085719, ht := by decide },
  { original := ⟨84659, by norm_num⟩, p := 1085753, hp := Block84480.hp1085753, r := 77458, t := 358184, hrt := by decide, hc1 := Block84480.hc11085753, hpExp := Block84480.hpExp1085753, ht := by decide },
  { original := ⟨84660, by norm_num⟩, p := 1085767, hp := Block84480.hp1085767, r := 18280, t := 996855, hrt := by decide, hc1 := Block84480.hc11085767, hpExp := Block84480.hpExp1085767, ht := by decide },
  { original := ⟨84661, by norm_num⟩, p := 1085767, hp := Block84480.hp1085767, r := 536113, t := 781616, hrt := by decide, hc1 := Block84480.hc11085767, hpExp := Block84480.hpExp1085767, ht := by decide },
  { original := ⟨84662, by norm_num⟩, p := 1085767, hp := Block84480.hp1085767, r := 1064637, t := 393063, hrt := by decide, hc1 := Block84480.hc11085767, hpExp := Block84480.hpExp1085767, ht := by decide },
  { original := ⟨84663, by norm_num⟩, p := 1085771, hp := Block84480.hp1085771, r := 58827, t := 360667, hrt := by decide, hc1 := Block84480.hc11085771, hpExp := Block84480.hpExp1085771, ht := by decide },
  { original := ⟨84664, by norm_num⟩, p := 1085779, hp := Block84480.hp1085779, r := 655849, t := 1072015, hrt := by decide, hc1 := Block84480.hc11085779, hpExp := Block84480.hpExp1085779, ht := by decide },
  { original := ⟨84665, by norm_num⟩, p := 1085779, hp := Block84480.hp1085779, r := 948152, t := 557800, hrt := by decide, hc1 := Block84480.hc11085779, hpExp := Block84480.hpExp1085779, ht := by decide },
  { original := ⟨84666, by norm_num⟩, p := 1085779, hp := Block84480.hp1085779, r := 1000853, t := 541743, hrt := by decide, hc1 := Block84480.hc11085779, hpExp := Block84480.hpExp1085779, ht := by decide },
  { original := ⟨84667, by norm_num⟩, p := 1085801, hp := Block84480.hp1085801, r := 971432, t := 173914, hrt := by decide, hc1 := Block84480.hc11085801, hpExp := Block84480.hpExp1085801, ht := by decide },
  { original := ⟨84668, by norm_num⟩, p := 1085813, hp := Block84480.hp1085813, r := 1020501, t := 936257, hrt := by decide, hc1 := Block84480.hc11085813, hpExp := Block84480.hpExp1085813, ht := by decide },
  { original := ⟨84669, by norm_num⟩, p := 1085827, hp := Block84480.hp1085827, r := 1052987, t := 257527, hrt := by decide, hc1 := Block84480.hc11085827, hpExp := Block84480.hpExp1085827, ht := by decide },
  { original := ⟨84670, by norm_num⟩, p := 1085857, hp := Block84480.hp1085857, r := 1011299, t := 898322, hrt := by decide, hc1 := Block84480.hc11085857, hpExp := Block84480.hpExp1085857, ht := by decide },
  { original := ⟨84671, by norm_num⟩, p := 1085873, hp := Block84480.hp1085873, r := 129109, t := 528213, hrt := by decide, hc1 := Block84480.hc11085873, hpExp := Block84480.hpExp1085873, ht := by decide },
  { original := ⟨84672, by norm_num⟩, p := 1085881, hp := Block84480.hp1085881, r := 14338, t := 752092, hrt := by decide, hc1 := Block84480.hc11085881, hpExp := Block84480.hpExp1085881, ht := by decide },
  { original := ⟨84673, by norm_num⟩, p := 1085891, hp := Block84480.hp1085891, r := 228536, t := 202371, hrt := by decide, hc1 := Block84480.hc11085891, hpExp := Block84480.hpExp1085891, ht := by decide },
  { original := ⟨84674, by norm_num⟩, p := 1085911, hp := Block84480.hp1085911, r := 496777, t := 53930, hrt := by decide, hc1 := Block84480.hc11085911, hpExp := Block84480.hpExp1085911, ht := by decide },
  { original := ⟨84675, by norm_num⟩, p := 1085957, hp := Block84480.hp1085957, r := 729792, t := 786037, hrt := by decide, hc1 := Block84480.hc11085957, hpExp := Block84480.hpExp1085957, ht := by decide },
  { original := ⟨84676, by norm_num⟩, p := 1085971, hp := Block84480.hp1085971, r := 215226, t := 64893, hrt := by decide, hc1 := Block84480.hc11085971, hpExp := Block84480.hpExp1085971, ht := by decide },
  { original := ⟨84677, by norm_num⟩, p := 1085971, hp := Block84480.hp1085971, r := 886227, t := 1014760, hrt := by decide, hc1 := Block84480.hc11085971, hpExp := Block84480.hpExp1085971, ht := by decide },
  { original := ⟨84678, by norm_num⟩, p := 1085971, hp := Block84480.hp1085971, r := 983150, t := 6318, hrt := by decide, hc1 := Block84480.hc11085971, hpExp := Block84480.hpExp1085971, ht := by decide },
  { original := ⟨84679, by norm_num⟩, p := 1085989, hp := Block84480.hp1085989, r := 826714, t := 959768, hrt := by decide, hc1 := Block84480.hc11085989, hpExp := Block84480.hpExp1085989, ht := by decide },
  { original := ⟨84680, by norm_num⟩, p := 1086031, hp := Block84480.hp1086031, r := 29101, t := 440647, hrt := by decide, hc1 := Block84480.hc11086031, hpExp := Block84480.hpExp1086031, ht := by decide },
  { original := ⟨84681, by norm_num⟩, p := 1086031, hp := Block84480.hp1086031, r := 51523, t := 350806, hrt := by decide, hc1 := Block84480.hc11086031, hpExp := Block84480.hpExp1086031, ht := by decide },
  { original := ⟨84682, by norm_num⟩, p := 1086031, hp := Block84480.hp1086031, r := 413012, t := 294578, hrt := by decide, hc1 := Block84480.hc11086031, hpExp := Block84480.hpExp1086031, ht := by decide },
  { original := ⟨84683, by norm_num⟩, p := 1086047, hp := Block84480.hp1086047, r := 540182, t := 798806, hrt := by decide, hc1 := Block84480.hc11086047, hpExp := Block84480.hpExp1086047, ht := by decide },
  { original := ⟨84684, by norm_num⟩, p := 1086047, hp := Block84480.hp1086047, r := 813274, t := 916761, hrt := by decide, hc1 := Block84480.hc11086047, hpExp := Block84480.hpExp1086047, ht := by decide },
  { original := ⟨84685, by norm_num⟩, p := 1086047, hp := Block84480.hp1086047, r := 1019249, t := 456527, hrt := by decide, hc1 := Block84480.hc11086047, hpExp := Block84480.hpExp1086047, ht := by decide },
  { original := ⟨84686, by norm_num⟩, p := 1086073, hp := Block84480.hp1086073, r := 752582, t := 500704, hrt := by decide, hc1 := Block84480.hc11086073, hpExp := Block84480.hpExp1086073, ht := by decide },
  { original := ⟨84687, by norm_num⟩, p := 1086091, hp := Block84480.hp1086091, r := 826914, t := 795929, hrt := by decide, hc1 := Block84480.hc11086091, hpExp := Block84480.hpExp1086091, ht := by decide },
  { original := ⟨84688, by norm_num⟩, p := 1086101, hp := Block84480.hp1086101, r := 813107, t := 83329, hrt := by decide, hc1 := Block84480.hc11086101, hpExp := Block84480.hpExp1086101, ht := by decide },
  { original := ⟨84689, by norm_num⟩, p := 1086103, hp := Block84480.hp1086103, r := 1070217, t := 90342, hrt := by decide, hc1 := Block84480.hc11086103, hpExp := Block84480.hpExp1086103, ht := by decide },
  { original := ⟨84690, by norm_num⟩, p := 1086119, hp := Block84480.hp1086119, r := 40749, t := 1014878, hrt := by decide, hc1 := Block84480.hc11086119, hpExp := Block84480.hpExp1086119, ht := by decide },
  { original := ⟨84691, by norm_num⟩, p := 1086139, hp := Block84480.hp1086139, r := 947803, t := 910742, hrt := by decide, hc1 := Block84480.hc11086139, hpExp := Block84480.hpExp1086139, ht := by decide },
  { original := ⟨84692, by norm_num⟩, p := 1086149, hp := Block84480.hp1086149, r := 785258, t := 809673, hrt := by decide, hc1 := Block84480.hc11086149, hpExp := Block84480.hpExp1086149, ht := by decide },
  { original := ⟨84693, by norm_num⟩, p := 1086191, hp := Block84480.hp1086191, r := 740224, t := 296987, hrt := by decide, hc1 := Block84480.hc11086191, hpExp := Block84480.hpExp1086191, ht := by decide },
  { original := ⟨84694, by norm_num⟩, p := 1086193, hp := Block84480.hp1086193, r := 923121, t := 889922, hrt := by decide, hc1 := Block84480.hc11086193, hpExp := Block84480.hpExp1086193, ht := by decide },
  { original := ⟨84695, by norm_num⟩, p := 1086199, hp := Block84480.hp1086199, r := 620969, t := 127319, hrt := by decide, hc1 := Block84480.hc11086199, hpExp := Block84480.hpExp1086199, ht := by decide },
  { original := ⟨84696, by norm_num⟩, p := 1086203, hp := Block84480.hp1086203, r := 407672, t := 944968, hrt := by decide, hc1 := Block84480.hc11086203, hpExp := Block84480.hpExp1086203, ht := by decide },
  { original := ⟨84697, by norm_num⟩, p := 1086203, hp := Block84480.hp1086203, r := 572294, t := 386383, hrt := by decide, hc1 := Block84480.hc11086203, hpExp := Block84480.hpExp1086203, ht := by decide },
  { original := ⟨84698, by norm_num⟩, p := 1086203, hp := Block84480.hp1086203, r := 626847, t := 841055, hrt := by decide, hc1 := Block84480.hc11086203, hpExp := Block84480.hpExp1086203, ht := by decide },
  { original := ⟨84699, by norm_num⟩, p := 1086247, hp := Block84480.hp1086247, r := 537995, t := 312029, hrt := by decide, hc1 := Block84480.hc11086247, hpExp := Block84480.hpExp1086247, ht := by decide },
  { original := ⟨84700, by norm_num⟩, p := 1086257, hp := Block84480.hp1086257, r := 632880, t := 909066, hrt := by decide, hc1 := Block84480.hc11086257, hpExp := Block84480.hpExp1086257, ht := by decide },
  { original := ⟨84701, by norm_num⟩, p := 1086257, hp := Block84480.hp1086257, r := 746108, t := 114899, hrt := by decide, hc1 := Block84480.hc11086257, hpExp := Block84480.hpExp1086257, ht := by decide },
  { original := ⟨84702, by norm_num⟩, p := 1086257, hp := Block84480.hp1086257, r := 1052414, t := 62292, hrt := by decide, hc1 := Block84480.hc11086257, hpExp := Block84480.hpExp1086257, ht := by decide },
  { original := ⟨84703, by norm_num⟩, p := 1086259, hp := Block84480.hp1086259, r := 788869, t := 767140, hrt := by decide, hc1 := Block84480.hc11086259, hpExp := Block84480.hpExp1086259, ht := by decide },
  { original := ⟨84704, by norm_num⟩, p := 1086299, hp := Block84480.hp1086299, r := 905086, t := 303374, hrt := by decide, hc1 := Block84480.hc11086299, hpExp := Block84480.hpExp1086299, ht := by decide },
  { original := ⟨84705, by norm_num⟩, p := 1086307, hp := Block84480.hp1086307, r := 48981, t := 852555, hrt := by decide, hc1 := Block84480.hc11086307, hpExp := Block84480.hpExp1086307, ht := by decide },
  { original := ⟨84706, by norm_num⟩, p := 1086343, hp := Block84480.hp1086343, r := 1000953, t := 585606, hrt := by decide, hc1 := Block84480.hc11086343, hpExp := Block84480.hpExp1086343, ht := by decide },
  { original := ⟨84707, by norm_num⟩, p := 1086347, hp := Block84480.hp1086347, r := 336272, t := 570024, hrt := by decide, hc1 := Block84480.hc11086347, hpExp := Block84480.hpExp1086347, ht := by decide },
  { original := ⟨84708, by norm_num⟩, p := 1086353, hp := Block84480.hp1086353, r := 269848, t := 173735, hrt := by decide, hc1 := Block84480.hc11086353, hpExp := Block84480.hpExp1086353, ht := by decide },
  { original := ⟨84709, by norm_num⟩, p := 1086353, hp := Block84480.hp1086353, r := 463185, t := 574380, hrt := by decide, hc1 := Block84480.hc11086353, hpExp := Block84480.hpExp1086353, ht := by decide },
  { original := ⟨84710, by norm_num⟩, p := 1086353, hp := Block84480.hp1086353, r := 476233, t := 338238, hrt := by decide, hc1 := Block84480.hc11086353, hpExp := Block84480.hpExp1086353, ht := by decide },
  { original := ⟨84711, by norm_num⟩, p := 1086361, hp := Block84480.hp1086361, r := 359428, t := 607927, hrt := by decide, hc1 := Block84480.hc11086361, hpExp := Block84480.hpExp1086361, ht := by decide },
  { original := ⟨84712, by norm_num⟩, p := 1086361, hp := Block84480.hp1086361, r := 648617, t := 213579, hrt := by decide, hc1 := Block84480.hc11086361, hpExp := Block84480.hpExp1086361, ht := by decide },
  { original := ⟨84713, by norm_num⟩, p := 1086361, hp := Block84480.hp1086361, r := 915390, t := 264855, hrt := by decide, hc1 := Block84480.hc11086361, hpExp := Block84480.hpExp1086361, ht := by decide },
  { original := ⟨84714, by norm_num⟩, p := 1086373, hp := Block84480.hp1086373, r := 357103, t := 528274, hrt := by decide, hc1 := Block84480.hc11086373, hpExp := Block84480.hpExp1086373, ht := by decide },
  { original := ⟨84715, by norm_num⟩, p := 1086389, hp := Block84480.hp1086389, r := 595046, t := 912903, hrt := by decide, hc1 := Block84480.hc11086389, hpExp := Block84480.hpExp1086389, ht := by decide },
  { original := ⟨84716, by norm_num⟩, p := 1086433, hp := Block84480.hp1086433, r := 141331, t := 747755, hrt := by decide, hc1 := Block84480.hc11086433, hpExp := Block84480.hpExp1086433, ht := by decide },
  { original := ⟨84717, by norm_num⟩, p := 1086433, hp := Block84480.hp1086433, r := 250471, t := 334135, hrt := by decide, hc1 := Block84480.hc11086433, hpExp := Block84480.hpExp1086433, ht := by decide },
  { original := ⟨84718, by norm_num⟩, p := 1086433, hp := Block84480.hp1086433, r := 1046423, t := 4543, hrt := by decide, hc1 := Block84480.hc11086433, hpExp := Block84480.hpExp1086433, ht := by decide },
  { original := ⟨84719, by norm_num⟩, p := 1086443, hp := Block84480.hp1086443, r := 171426, t := 376258, hrt := by decide, hc1 := Block84480.hc11086443, hpExp := Block84480.hpExp1086443, ht := by decide },
  { original := ⟨84720, by norm_num⟩, p := 1086461, hp := Block84480.hp1086461, r := 223151, t := 950049, hrt := by decide, hc1 := Block84480.hc11086461, hpExp := Block84480.hpExp1086461, ht := by decide },
  { original := ⟨84721, by norm_num⟩, p := 1086493, hp := Block84480.hp1086493, r := 1011829, t := 861324, hrt := by decide, hc1 := Block84480.hc11086493, hpExp := Block84480.hpExp1086493, ht := by decide },
  { original := ⟨84722, by norm_num⟩, p := 1086509, hp := Block84480.hp1086509, r := 35411, t := 713184, hrt := by decide, hc1 := Block84480.hc11086509, hpExp := Block84480.hpExp1086509, ht := by decide },
  { original := ⟨84723, by norm_num⟩, p := 1086509, hp := Block84480.hp1086509, r := 225217, t := 54703, hrt := by decide, hc1 := Block84480.hc11086509, hpExp := Block84480.hpExp1086509, ht := by decide },
  { original := ⟨84724, by norm_num⟩, p := 1086509, hp := Block84480.hp1086509, r := 619246, t := 318622, hrt := by decide, hc1 := Block84480.hc11086509, hpExp := Block84480.hpExp1086509, ht := by decide },
  { original := ⟨84725, by norm_num⟩, p := 1086511, hp := Block84480.hp1086511, r := 185287, t := 492057, hrt := by decide, hc1 := Block84480.hc11086511, hpExp := Block84480.hpExp1086511, ht := by decide },
  { original := ⟨84726, by norm_num⟩, p := 1086511, hp := Block84480.hp1086511, r := 274064, t := 197061, hrt := by decide, hc1 := Block84480.hc11086511, hpExp := Block84480.hpExp1086511, ht := by decide },
  { original := ⟨84727, by norm_num⟩, p := 1086511, hp := Block84480.hp1086511, r := 647767, t := 397393, hrt := by decide, hc1 := Block84480.hc11086511, hpExp := Block84480.hpExp1086511, ht := by decide },
  { original := ⟨84728, by norm_num⟩, p := 1086523, hp := Block84480.hp1086523, r := 282536, t := 394017, hrt := by decide, hc1 := Block84480.hc11086523, hpExp := Block84480.hpExp1086523, ht := by decide },
  { original := ⟨84729, by norm_num⟩, p := 1086523, hp := Block84480.hp1086523, r := 449319, t := 695752, hrt := by decide, hc1 := Block84480.hc11086523, hpExp := Block84480.hpExp1086523, ht := by decide },
  { original := ⟨84730, by norm_num⟩, p := 1086523, hp := Block84480.hp1086523, r := 529640, t := 1083277, hrt := by decide, hc1 := Block84480.hc11086523, hpExp := Block84480.hpExp1086523, ht := by decide },
  { original := ⟨84731, by norm_num⟩, p := 1086529, hp := Block84480.hp1086529, r := 258060, t := 1060129, hrt := by decide, hc1 := Block84480.hc11086529, hpExp := Block84480.hpExp1086529, ht := by decide },
  { original := ⟨84732, by norm_num⟩, p := 1086529, hp := Block84480.hp1086529, r := 266991, t := 820233, hrt := by decide, hc1 := Block84480.hc11086529, hpExp := Block84480.hpExp1086529, ht := by decide },
  { original := ⟨84733, by norm_num⟩, p := 1086529, hp := Block84480.hp1086529, r := 496734, t := 292696, hrt := by decide, hc1 := Block84480.hc11086529, hpExp := Block84480.hpExp1086529, ht := by decide },
  { original := ⟨84734, by norm_num⟩, p := 1086557, hp := Block84480.hp1086557, r := 288701, t := 982119, hrt := by decide, hc1 := Block84480.hc11086557, hpExp := Block84480.hpExp1086557, ht := by decide },
  { original := ⟨84735, by norm_num⟩, p := 1086559, hp := Block84480.hp1086559, r := 979696, t := 725158, hrt := by decide, hc1 := Block84480.hc11086559, hpExp := Block84480.hpExp1086559, ht := by decide },
  { original := ⟨84736, by norm_num⟩, p := 1086587, hp := Block84480.hp1086587, r := 740673, t := 464400, hrt := by decide, hc1 := Block84480.hc11086587, hpExp := Block84480.hpExp1086587, ht := by decide },
  { original := ⟨84737, by norm_num⟩, p := 1086607, hp := Block84480.hp1086607, r := 362393, t := 509998, hrt := by decide, hc1 := Block84480.hc11086607, hpExp := Block84480.hpExp1086607, ht := by decide },
  { original := ⟨84738, by norm_num⟩, p := 1086607, hp := Block84480.hp1086607, r := 493624, t := 1038128, hrt := by decide, hc1 := Block84480.hc11086607, hpExp := Block84480.hpExp1086607, ht := by decide },
  { original := ⟨84739, by norm_num⟩, p := 1086607, hp := Block84480.hp1086607, r := 836102, t := 625088, hrt := by decide, hc1 := Block84480.hc11086607, hpExp := Block84480.hpExp1086607, ht := by decide },
  { original := ⟨84740, by norm_num⟩, p := 1086637, hp := Block84480.hp1086637, r := 328120, t := 225425, hrt := by decide, hc1 := Block84480.hc11086637, hpExp := Block84480.hpExp1086637, ht := by decide },
  { original := ⟨84741, by norm_num⟩, p := 1086641, hp := Block84480.hp1086641, r := 508255, t := 357128, hrt := by decide, hc1 := Block84480.hc11086641, hpExp := Block84480.hpExp1086641, ht := by decide },
  { original := ⟨84742, by norm_num⟩, p := 1086641, hp := Block84480.hp1086641, r := 675363, t := 907839, hrt := by decide, hc1 := Block84480.hc11086641, hpExp := Block84480.hpExp1086641, ht := by decide },
  { original := ⟨84743, by norm_num⟩, p := 1086641, hp := Block84480.hp1086641, r := 791695, t := 908315, hrt := by decide, hc1 := Block84480.hc11086641, hpExp := Block84480.hpExp1086641, ht := by decide },
  { original := ⟨84744, by norm_num⟩, p := 1086647, hp := Block84480.hp1086647, r := 875149, t := 32287, hrt := by decide, hc1 := Block84480.hc11086647, hpExp := Block84480.hpExp1086647, ht := by decide },
  { original := ⟨84745, by norm_num⟩, p := 1086677, hp := Block84480.hp1086677, r := 580678, t := 927851, hrt := by decide, hc1 := Block84480.hc11086677, hpExp := Block84480.hpExp1086677, ht := by decide },
  { original := ⟨84746, by norm_num⟩, p := 1086749, hp := Block84480.hp1086749, r := 245814, t := 464867, hrt := by decide, hc1 := Block84480.hc11086749, hpExp := Block84480.hpExp1086749, ht := by decide },
  { original := ⟨84747, by norm_num⟩, p := 1086763, hp := Block84480.hp1086763, r := 327692, t := 432825, hrt := by decide, hc1 := Block84480.hc11086763, hpExp := Block84480.hpExp1086763, ht := by decide },
  { original := ⟨84748, by norm_num⟩, p := 1086763, hp := Block84480.hp1086763, r := 745119, t := 313426, hrt := by decide, hc1 := Block84480.hc11086763, hpExp := Block84480.hpExp1086763, ht := by decide },
  { original := ⟨84749, by norm_num⟩, p := 1086763, hp := Block84480.hp1086763, r := 947248, t := 340512, hrt := by decide, hc1 := Block84480.hc11086763, hpExp := Block84480.hpExp1086763, ht := by decide },
  { original := ⟨84750, by norm_num⟩, p := 1086769, hp := Block84480.hp1086769, r := 997547, t := 937245, hrt := by decide, hc1 := Block84480.hc11086769, hpExp := Block84480.hpExp1086769, ht := by decide },
  { original := ⟨84751, by norm_num⟩, p := 1086791, hp := Block84480.hp1086791, r := 944517, t := 17422, hrt := by decide, hc1 := Block84480.hc11086791, hpExp := Block84480.hpExp1086791, ht := by decide },
  { original := ⟨84752, by norm_num⟩, p := 1086809, hp := Block84480.hp1086809, r := 66523, t := 1054532, hrt := by decide, hc1 := Block84480.hc11086809, hpExp := Block84480.hpExp1086809, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime84480 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert84480 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert84480_original : CertSeq 84480 cert84480 := by intro i; fin_cases i <;> rfl

theorem cert84480_rawRoot (i : Fin 256) : rawEval (cert84480 i).p (cert84480 i).r = 0 := by
  exact cert_rawRoot (cert84480 i)

@[simp] theorem prime84480_absNorm (i : Fin 256) :
    (prime84480 i).asIdeal.absNorm = (cert84480 i).p := by
  simp [prime84480]

@[simp] theorem prime84480_inertiaDeg (i : Fin 256) :
    (prime84480 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime84480]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert84480_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert84480_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84480_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime84480_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
