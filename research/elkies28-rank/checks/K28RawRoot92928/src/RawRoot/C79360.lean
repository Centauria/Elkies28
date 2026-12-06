import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block79360
theorem hp1012733 : Nat.Prime 1012733 := by norm_num
theorem hc11012733 : (K28Cubic.c1 : ZMod 1012733) ≠ 0 := by decide
theorem hpExp1012733 : ¬ 1012733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012771 : Nat.Prime 1012771 := by norm_num
theorem hc11012771 : (K28Cubic.c1 : ZMod 1012771) ≠ 0 := by decide
theorem hpExp1012771 : ¬ 1012771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012789 : Nat.Prime 1012789 := by norm_num
theorem hc11012789 : (K28Cubic.c1 : ZMod 1012789) ≠ 0 := by decide
theorem hpExp1012789 : ¬ 1012789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012811 : Nat.Prime 1012811 := by norm_num
theorem hc11012811 : (K28Cubic.c1 : ZMod 1012811) ≠ 0 := by decide
theorem hpExp1012811 : ¬ 1012811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012831 : Nat.Prime 1012831 := by norm_num
theorem hc11012831 : (K28Cubic.c1 : ZMod 1012831) ≠ 0 := by decide
theorem hpExp1012831 : ¬ 1012831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012903 : Nat.Prime 1012903 := by norm_num
theorem hc11012903 : (K28Cubic.c1 : ZMod 1012903) ≠ 0 := by decide
theorem hpExp1012903 : ¬ 1012903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012919 : Nat.Prime 1012919 := by norm_num
theorem hc11012919 : (K28Cubic.c1 : ZMod 1012919) ≠ 0 := by decide
theorem hpExp1012919 : ¬ 1012919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012931 : Nat.Prime 1012931 := by norm_num
theorem hc11012931 : (K28Cubic.c1 : ZMod 1012931) ≠ 0 := by decide
theorem hpExp1012931 : ¬ 1012931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012981 : Nat.Prime 1012981 := by norm_num
theorem hc11012981 : (K28Cubic.c1 : ZMod 1012981) ≠ 0 := by decide
theorem hpExp1012981 : ¬ 1012981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013003 : Nat.Prime 1013003 := by norm_num
theorem hc11013003 : (K28Cubic.c1 : ZMod 1013003) ≠ 0 := by decide
theorem hpExp1013003 : ¬ 1013003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013009 : Nat.Prime 1013009 := by norm_num
theorem hc11013009 : (K28Cubic.c1 : ZMod 1013009) ≠ 0 := by decide
theorem hpExp1013009 : ¬ 1013009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013029 : Nat.Prime 1013029 := by norm_num
theorem hc11013029 : (K28Cubic.c1 : ZMod 1013029) ≠ 0 := by decide
theorem hpExp1013029 : ¬ 1013029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013053 : Nat.Prime 1013053 := by norm_num
theorem hc11013053 : (K28Cubic.c1 : ZMod 1013053) ≠ 0 := by decide
theorem hpExp1013053 : ¬ 1013053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013063 : Nat.Prime 1013063 := by norm_num
theorem hc11013063 : (K28Cubic.c1 : ZMod 1013063) ≠ 0 := by decide
theorem hpExp1013063 : ¬ 1013063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013153 : Nat.Prime 1013153 := by norm_num
theorem hc11013153 : (K28Cubic.c1 : ZMod 1013153) ≠ 0 := by decide
theorem hpExp1013153 : ¬ 1013153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013249 : Nat.Prime 1013249 := by norm_num
theorem hc11013249 : (K28Cubic.c1 : ZMod 1013249) ≠ 0 := by decide
theorem hpExp1013249 : ¬ 1013249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013267 : Nat.Prime 1013267 := by norm_num
theorem hc11013267 : (K28Cubic.c1 : ZMod 1013267) ≠ 0 := by decide
theorem hpExp1013267 : ¬ 1013267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013291 : Nat.Prime 1013291 := by norm_num
theorem hc11013291 : (K28Cubic.c1 : ZMod 1013291) ≠ 0 := by decide
theorem hpExp1013291 : ¬ 1013291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013377 : Nat.Prime 1013377 := by norm_num
theorem hc11013377 : (K28Cubic.c1 : ZMod 1013377) ≠ 0 := by decide
theorem hpExp1013377 : ¬ 1013377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013399 : Nat.Prime 1013399 := by norm_num
theorem hc11013399 : (K28Cubic.c1 : ZMod 1013399) ≠ 0 := by decide
theorem hpExp1013399 : ¬ 1013399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013401 : Nat.Prime 1013401 := by norm_num
theorem hc11013401 : (K28Cubic.c1 : ZMod 1013401) ≠ 0 := by decide
theorem hpExp1013401 : ¬ 1013401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013431 : Nat.Prime 1013431 := by norm_num
theorem hc11013431 : (K28Cubic.c1 : ZMod 1013431) ≠ 0 := by decide
theorem hpExp1013431 : ¬ 1013431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013471 : Nat.Prime 1013471 := by norm_num
theorem hc11013471 : (K28Cubic.c1 : ZMod 1013471) ≠ 0 := by decide
theorem hpExp1013471 : ¬ 1013471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013527 : Nat.Prime 1013527 := by norm_num
theorem hc11013527 : (K28Cubic.c1 : ZMod 1013527) ≠ 0 := by decide
theorem hpExp1013527 : ¬ 1013527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013531 : Nat.Prime 1013531 := by norm_num
theorem hc11013531 : (K28Cubic.c1 : ZMod 1013531) ≠ 0 := by decide
theorem hpExp1013531 : ¬ 1013531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013533 : Nat.Prime 1013533 := by norm_num
theorem hc11013533 : (K28Cubic.c1 : ZMod 1013533) ≠ 0 := by decide
theorem hpExp1013533 : ¬ 1013533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013563 : Nat.Prime 1013563 := by norm_num
theorem hc11013563 : (K28Cubic.c1 : ZMod 1013563) ≠ 0 := by decide
theorem hpExp1013563 : ¬ 1013563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013569 : Nat.Prime 1013569 := by norm_num
theorem hc11013569 : (K28Cubic.c1 : ZMod 1013569) ≠ 0 := by decide
theorem hpExp1013569 : ¬ 1013569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013581 : Nat.Prime 1013581 := by norm_num
theorem hc11013581 : (K28Cubic.c1 : ZMod 1013581) ≠ 0 := by decide
theorem hpExp1013581 : ¬ 1013581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013603 : Nat.Prime 1013603 := by norm_num
theorem hc11013603 : (K28Cubic.c1 : ZMod 1013603) ≠ 0 := by decide
theorem hpExp1013603 : ¬ 1013603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013609 : Nat.Prime 1013609 := by norm_num
theorem hc11013609 : (K28Cubic.c1 : ZMod 1013609) ≠ 0 := by decide
theorem hpExp1013609 : ¬ 1013609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013627 : Nat.Prime 1013627 := by norm_num
theorem hc11013627 : (K28Cubic.c1 : ZMod 1013627) ≠ 0 := by decide
theorem hpExp1013627 : ¬ 1013627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013629 : Nat.Prime 1013629 := by norm_num
theorem hc11013629 : (K28Cubic.c1 : ZMod 1013629) ≠ 0 := by decide
theorem hpExp1013629 : ¬ 1013629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013671 : Nat.Prime 1013671 := by norm_num
theorem hc11013671 : (K28Cubic.c1 : ZMod 1013671) ≠ 0 := by decide
theorem hpExp1013671 : ¬ 1013671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013699 : Nat.Prime 1013699 := by norm_num
theorem hc11013699 : (K28Cubic.c1 : ZMod 1013699) ≠ 0 := by decide
theorem hpExp1013699 : ¬ 1013699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013711 : Nat.Prime 1013711 := by norm_num
theorem hc11013711 : (K28Cubic.c1 : ZMod 1013711) ≠ 0 := by decide
theorem hpExp1013711 : ¬ 1013711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013713 : Nat.Prime 1013713 := by norm_num
theorem hc11013713 : (K28Cubic.c1 : ZMod 1013713) ≠ 0 := by decide
theorem hpExp1013713 : ¬ 1013713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013717 : Nat.Prime 1013717 := by norm_num
theorem hc11013717 : (K28Cubic.c1 : ZMod 1013717) ≠ 0 := by decide
theorem hpExp1013717 : ¬ 1013717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013729 : Nat.Prime 1013729 := by norm_num
theorem hc11013729 : (K28Cubic.c1 : ZMod 1013729) ≠ 0 := by decide
theorem hpExp1013729 : ¬ 1013729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013813 : Nat.Prime 1013813 := by norm_num
theorem hc11013813 : (K28Cubic.c1 : ZMod 1013813) ≠ 0 := by decide
theorem hpExp1013813 : ¬ 1013813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013819 : Nat.Prime 1013819 := by norm_num
theorem hc11013819 : (K28Cubic.c1 : ZMod 1013819) ≠ 0 := by decide
theorem hpExp1013819 : ¬ 1013819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013839 : Nat.Prime 1013839 := by norm_num
theorem hc11013839 : (K28Cubic.c1 : ZMod 1013839) ≠ 0 := by decide
theorem hpExp1013839 : ¬ 1013839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013843 : Nat.Prime 1013843 := by norm_num
theorem hc11013843 : (K28Cubic.c1 : ZMod 1013843) ≠ 0 := by decide
theorem hpExp1013843 : ¬ 1013843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013851 : Nat.Prime 1013851 := by norm_num
theorem hc11013851 : (K28Cubic.c1 : ZMod 1013851) ≠ 0 := by decide
theorem hpExp1013851 : ¬ 1013851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013879 : Nat.Prime 1013879 := by norm_num
theorem hc11013879 : (K28Cubic.c1 : ZMod 1013879) ≠ 0 := by decide
theorem hpExp1013879 : ¬ 1013879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013893 : Nat.Prime 1013893 := by norm_num
theorem hc11013893 : (K28Cubic.c1 : ZMod 1013893) ≠ 0 := by decide
theorem hpExp1013893 : ¬ 1013893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013899 : Nat.Prime 1013899 := by norm_num
theorem hc11013899 : (K28Cubic.c1 : ZMod 1013899) ≠ 0 := by decide
theorem hpExp1013899 : ¬ 1013899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013921 : Nat.Prime 1013921 := by norm_num
theorem hc11013921 : (K28Cubic.c1 : ZMod 1013921) ≠ 0 := by decide
theorem hpExp1013921 : ¬ 1013921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013923 : Nat.Prime 1013923 := by norm_num
theorem hc11013923 : (K28Cubic.c1 : ZMod 1013923) ≠ 0 := by decide
theorem hpExp1013923 : ¬ 1013923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1013993 : Nat.Prime 1013993 := by norm_num
theorem hc11013993 : (K28Cubic.c1 : ZMod 1013993) ≠ 0 := by decide
theorem hpExp1013993 : ¬ 1013993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014007 : Nat.Prime 1014007 := by norm_num
theorem hc11014007 : (K28Cubic.c1 : ZMod 1014007) ≠ 0 := by decide
theorem hpExp1014007 : ¬ 1014007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014029 : Nat.Prime 1014029 := by norm_num
theorem hc11014029 : (K28Cubic.c1 : ZMod 1014029) ≠ 0 := by decide
theorem hpExp1014029 : ¬ 1014029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014037 : Nat.Prime 1014037 := by norm_num
theorem hc11014037 : (K28Cubic.c1 : ZMod 1014037) ≠ 0 := by decide
theorem hpExp1014037 : ¬ 1014037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014061 : Nat.Prime 1014061 := by norm_num
theorem hc11014061 : (K28Cubic.c1 : ZMod 1014061) ≠ 0 := by decide
theorem hpExp1014061 : ¬ 1014061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014113 : Nat.Prime 1014113 := by norm_num
theorem hc11014113 : (K28Cubic.c1 : ZMod 1014113) ≠ 0 := by decide
theorem hpExp1014113 : ¬ 1014113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014127 : Nat.Prime 1014127 := by norm_num
theorem hc11014127 : (K28Cubic.c1 : ZMod 1014127) ≠ 0 := by decide
theorem hpExp1014127 : ¬ 1014127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014137 : Nat.Prime 1014137 := by norm_num
theorem hc11014137 : (K28Cubic.c1 : ZMod 1014137) ≠ 0 := by decide
theorem hpExp1014137 : ¬ 1014137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014149 : Nat.Prime 1014149 := by norm_num
theorem hc11014149 : (K28Cubic.c1 : ZMod 1014149) ≠ 0 := by decide
theorem hpExp1014149 : ¬ 1014149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014161 : Nat.Prime 1014161 := by norm_num
theorem hc11014161 : (K28Cubic.c1 : ZMod 1014161) ≠ 0 := by decide
theorem hpExp1014161 : ¬ 1014161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014193 : Nat.Prime 1014193 := by norm_num
theorem hc11014193 : (K28Cubic.c1 : ZMod 1014193) ≠ 0 := by decide
theorem hpExp1014193 : ¬ 1014193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014199 : Nat.Prime 1014199 := by norm_num
theorem hc11014199 : (K28Cubic.c1 : ZMod 1014199) ≠ 0 := by decide
theorem hpExp1014199 : ¬ 1014199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014229 : Nat.Prime 1014229 := by norm_num
theorem hc11014229 : (K28Cubic.c1 : ZMod 1014229) ≠ 0 := by decide
theorem hpExp1014229 : ¬ 1014229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014263 : Nat.Prime 1014263 := by norm_num
theorem hc11014263 : (K28Cubic.c1 : ZMod 1014263) ≠ 0 := by decide
theorem hpExp1014263 : ¬ 1014263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014287 : Nat.Prime 1014287 := by norm_num
theorem hc11014287 : (K28Cubic.c1 : ZMod 1014287) ≠ 0 := by decide
theorem hpExp1014287 : ¬ 1014287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014317 : Nat.Prime 1014317 := by norm_num
theorem hc11014317 : (K28Cubic.c1 : ZMod 1014317) ≠ 0 := by decide
theorem hpExp1014317 : ¬ 1014317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014319 : Nat.Prime 1014319 := by norm_num
theorem hc11014319 : (K28Cubic.c1 : ZMod 1014319) ≠ 0 := by decide
theorem hpExp1014319 : ¬ 1014319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014331 : Nat.Prime 1014331 := by norm_num
theorem hc11014331 : (K28Cubic.c1 : ZMod 1014331) ≠ 0 := by decide
theorem hpExp1014331 : ¬ 1014331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014337 : Nat.Prime 1014337 := by norm_num
theorem hc11014337 : (K28Cubic.c1 : ZMod 1014337) ≠ 0 := by decide
theorem hpExp1014337 : ¬ 1014337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014341 : Nat.Prime 1014341 := by norm_num
theorem hc11014341 : (K28Cubic.c1 : ZMod 1014341) ≠ 0 := by decide
theorem hpExp1014341 : ¬ 1014341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014361 : Nat.Prime 1014361 := by norm_num
theorem hc11014361 : (K28Cubic.c1 : ZMod 1014361) ≠ 0 := by decide
theorem hpExp1014361 : ¬ 1014361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014389 : Nat.Prime 1014389 := by norm_num
theorem hc11014389 : (K28Cubic.c1 : ZMod 1014389) ≠ 0 := by decide
theorem hpExp1014389 : ¬ 1014389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014451 : Nat.Prime 1014451 := by norm_num
theorem hc11014451 : (K28Cubic.c1 : ZMod 1014451) ≠ 0 := by decide
theorem hpExp1014451 : ¬ 1014451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014469 : Nat.Prime 1014469 := by norm_num
theorem hc11014469 : (K28Cubic.c1 : ZMod 1014469) ≠ 0 := by decide
theorem hpExp1014469 : ¬ 1014469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014493 : Nat.Prime 1014493 := by norm_num
theorem hc11014493 : (K28Cubic.c1 : ZMod 1014493) ≠ 0 := by decide
theorem hpExp1014493 : ¬ 1014493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014521 : Nat.Prime 1014521 := by norm_num
theorem hc11014521 : (K28Cubic.c1 : ZMod 1014521) ≠ 0 := by decide
theorem hpExp1014521 : ¬ 1014521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014539 : Nat.Prime 1014539 := by norm_num
theorem hc11014539 : (K28Cubic.c1 : ZMod 1014539) ≠ 0 := by decide
theorem hpExp1014539 : ¬ 1014539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014547 : Nat.Prime 1014547 := by norm_num
theorem hc11014547 : (K28Cubic.c1 : ZMod 1014547) ≠ 0 := by decide
theorem hpExp1014547 : ¬ 1014547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014571 : Nat.Prime 1014571 := by norm_num
theorem hc11014571 : (K28Cubic.c1 : ZMod 1014571) ≠ 0 := by decide
theorem hpExp1014571 : ¬ 1014571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014593 : Nat.Prime 1014593 := by norm_num
theorem hc11014593 : (K28Cubic.c1 : ZMod 1014593) ≠ 0 := by decide
theorem hpExp1014593 : ¬ 1014593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014631 : Nat.Prime 1014631 := by norm_num
theorem hc11014631 : (K28Cubic.c1 : ZMod 1014631) ≠ 0 := by decide
theorem hpExp1014631 : ¬ 1014631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014649 : Nat.Prime 1014649 := by norm_num
theorem hc11014649 : (K28Cubic.c1 : ZMod 1014649) ≠ 0 := by decide
theorem hpExp1014649 : ¬ 1014649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014677 : Nat.Prime 1014677 := by norm_num
theorem hc11014677 : (K28Cubic.c1 : ZMod 1014677) ≠ 0 := by decide
theorem hpExp1014677 : ¬ 1014677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014697 : Nat.Prime 1014697 := by norm_num
theorem hc11014697 : (K28Cubic.c1 : ZMod 1014697) ≠ 0 := by decide
theorem hpExp1014697 : ¬ 1014697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014719 : Nat.Prime 1014719 := by norm_num
theorem hc11014719 : (K28Cubic.c1 : ZMod 1014719) ≠ 0 := by decide
theorem hpExp1014719 : ¬ 1014719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014743 : Nat.Prime 1014743 := by norm_num
theorem hc11014743 : (K28Cubic.c1 : ZMod 1014743) ≠ 0 := by decide
theorem hpExp1014743 : ¬ 1014743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014749 : Nat.Prime 1014749 := by norm_num
theorem hc11014749 : (K28Cubic.c1 : ZMod 1014749) ≠ 0 := by decide
theorem hpExp1014749 : ¬ 1014749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014763 : Nat.Prime 1014763 := by norm_num
theorem hc11014763 : (K28Cubic.c1 : ZMod 1014763) ≠ 0 := by decide
theorem hpExp1014763 : ¬ 1014763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014779 : Nat.Prime 1014779 := by norm_num
theorem hc11014779 : (K28Cubic.c1 : ZMod 1014779) ≠ 0 := by decide
theorem hpExp1014779 : ¬ 1014779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014821 : Nat.Prime 1014821 := by norm_num
theorem hc11014821 : (K28Cubic.c1 : ZMod 1014821) ≠ 0 := by decide
theorem hpExp1014821 : ¬ 1014821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014833 : Nat.Prime 1014833 := by norm_num
theorem hc11014833 : (K28Cubic.c1 : ZMod 1014833) ≠ 0 := by decide
theorem hpExp1014833 : ¬ 1014833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014877 : Nat.Prime 1014877 := by norm_num
theorem hc11014877 : (K28Cubic.c1 : ZMod 1014877) ≠ 0 := by decide
theorem hpExp1014877 : ¬ 1014877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014887 : Nat.Prime 1014887 := by norm_num
theorem hc11014887 : (K28Cubic.c1 : ZMod 1014887) ≠ 0 := by decide
theorem hpExp1014887 : ¬ 1014887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014941 : Nat.Prime 1014941 := by norm_num
theorem hc11014941 : (K28Cubic.c1 : ZMod 1014941) ≠ 0 := by decide
theorem hpExp1014941 : ¬ 1014941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014953 : Nat.Prime 1014953 := by norm_num
theorem hc11014953 : (K28Cubic.c1 : ZMod 1014953) ≠ 0 := by decide
theorem hpExp1014953 : ¬ 1014953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014973 : Nat.Prime 1014973 := by norm_num
theorem hc11014973 : (K28Cubic.c1 : ZMod 1014973) ≠ 0 := by decide
theorem hpExp1014973 : ¬ 1014973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1014989 : Nat.Prime 1014989 := by norm_num
theorem hc11014989 : (K28Cubic.c1 : ZMod 1014989) ≠ 0 := by decide
theorem hpExp1014989 : ¬ 1014989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1014989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015039 : Nat.Prime 1015039 := by norm_num
theorem hc11015039 : (K28Cubic.c1 : ZMod 1015039) ≠ 0 := by decide
theorem hpExp1015039 : ¬ 1015039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015043 : Nat.Prime 1015043 := by norm_num
theorem hc11015043 : (K28Cubic.c1 : ZMod 1015043) ≠ 0 := by decide
theorem hpExp1015043 : ¬ 1015043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015057 : Nat.Prime 1015057 := by norm_num
theorem hc11015057 : (K28Cubic.c1 : ZMod 1015057) ≠ 0 := by decide
theorem hpExp1015057 : ¬ 1015057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015067 : Nat.Prime 1015067 := by norm_num
theorem hc11015067 : (K28Cubic.c1 : ZMod 1015067) ≠ 0 := by decide
theorem hpExp1015067 : ¬ 1015067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015073 : Nat.Prime 1015073 := by norm_num
theorem hc11015073 : (K28Cubic.c1 : ZMod 1015073) ≠ 0 := by decide
theorem hpExp1015073 : ¬ 1015073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015093 : Nat.Prime 1015093 := by norm_num
theorem hc11015093 : (K28Cubic.c1 : ZMod 1015093) ≠ 0 := by decide
theorem hpExp1015093 : ¬ 1015093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015123 : Nat.Prime 1015123 := by norm_num
theorem hc11015123 : (K28Cubic.c1 : ZMod 1015123) ≠ 0 := by decide
theorem hpExp1015123 : ¬ 1015123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015127 : Nat.Prime 1015127 := by norm_num
theorem hc11015127 : (K28Cubic.c1 : ZMod 1015127) ≠ 0 := by decide
theorem hpExp1015127 : ¬ 1015127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015139 : Nat.Prime 1015139 := by norm_num
theorem hc11015139 : (K28Cubic.c1 : ZMod 1015139) ≠ 0 := by decide
theorem hpExp1015139 : ¬ 1015139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015159 : Nat.Prime 1015159 := by norm_num
theorem hc11015159 : (K28Cubic.c1 : ZMod 1015159) ≠ 0 := by decide
theorem hpExp1015159 : ¬ 1015159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015163 : Nat.Prime 1015163 := by norm_num
theorem hc11015163 : (K28Cubic.c1 : ZMod 1015163) ≠ 0 := by decide
theorem hpExp1015163 : ¬ 1015163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015171 : Nat.Prime 1015171 := by norm_num
theorem hc11015171 : (K28Cubic.c1 : ZMod 1015171) ≠ 0 := by decide
theorem hpExp1015171 : ¬ 1015171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015207 : Nat.Prime 1015207 := by norm_num
theorem hc11015207 : (K28Cubic.c1 : ZMod 1015207) ≠ 0 := by decide
theorem hpExp1015207 : ¬ 1015207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015309 : Nat.Prime 1015309 := by norm_num
theorem hc11015309 : (K28Cubic.c1 : ZMod 1015309) ≠ 0 := by decide
theorem hpExp1015309 : ¬ 1015309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015349 : Nat.Prime 1015349 := by norm_num
theorem hc11015349 : (K28Cubic.c1 : ZMod 1015349) ≠ 0 := by decide
theorem hpExp1015349 : ¬ 1015349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015363 : Nat.Prime 1015363 := by norm_num
theorem hc11015363 : (K28Cubic.c1 : ZMod 1015363) ≠ 0 := by decide
theorem hpExp1015363 : ¬ 1015363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015367 : Nat.Prime 1015367 := by norm_num
theorem hc11015367 : (K28Cubic.c1 : ZMod 1015367) ≠ 0 := by decide
theorem hpExp1015367 : ¬ 1015367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015369 : Nat.Prime 1015369 := by norm_num
theorem hc11015369 : (K28Cubic.c1 : ZMod 1015369) ≠ 0 := by decide
theorem hpExp1015369 : ¬ 1015369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015403 : Nat.Prime 1015403 := by norm_num
theorem hc11015403 : (K28Cubic.c1 : ZMod 1015403) ≠ 0 := by decide
theorem hpExp1015403 : ¬ 1015403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015409 : Nat.Prime 1015409 := by norm_num
theorem hc11015409 : (K28Cubic.c1 : ZMod 1015409) ≠ 0 := by decide
theorem hpExp1015409 : ¬ 1015409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015423 : Nat.Prime 1015423 := by norm_num
theorem hc11015423 : (K28Cubic.c1 : ZMod 1015423) ≠ 0 := by decide
theorem hpExp1015423 : ¬ 1015423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015433 : Nat.Prime 1015433 := by norm_num
theorem hc11015433 : (K28Cubic.c1 : ZMod 1015433) ≠ 0 := by decide
theorem hpExp1015433 : ¬ 1015433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015459 : Nat.Prime 1015459 := by norm_num
theorem hc11015459 : (K28Cubic.c1 : ZMod 1015459) ≠ 0 := by decide
theorem hpExp1015459 : ¬ 1015459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015471 : Nat.Prime 1015471 := by norm_num
theorem hc11015471 : (K28Cubic.c1 : ZMod 1015471) ≠ 0 := by decide
theorem hpExp1015471 : ¬ 1015471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015499 : Nat.Prime 1015499 := by norm_num
theorem hc11015499 : (K28Cubic.c1 : ZMod 1015499) ≠ 0 := by decide
theorem hpExp1015499 : ¬ 1015499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015501 : Nat.Prime 1015501 := by norm_num
theorem hc11015501 : (K28Cubic.c1 : ZMod 1015501) ≠ 0 := by decide
theorem hpExp1015501 : ¬ 1015501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015507 : Nat.Prime 1015507 := by norm_num
theorem hc11015507 : (K28Cubic.c1 : ZMod 1015507) ≠ 0 := by decide
theorem hpExp1015507 : ¬ 1015507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015523 : Nat.Prime 1015523 := by norm_num
theorem hc11015523 : (K28Cubic.c1 : ZMod 1015523) ≠ 0 := by decide
theorem hpExp1015523 : ¬ 1015523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015541 : Nat.Prime 1015541 := by norm_num
theorem hc11015541 : (K28Cubic.c1 : ZMod 1015541) ≠ 0 := by decide
theorem hpExp1015541 : ¬ 1015541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015549 : Nat.Prime 1015549 := by norm_num
theorem hc11015549 : (K28Cubic.c1 : ZMod 1015549) ≠ 0 := by decide
theorem hpExp1015549 : ¬ 1015549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015559 : Nat.Prime 1015559 := by norm_num
theorem hc11015559 : (K28Cubic.c1 : ZMod 1015559) ≠ 0 := by decide
theorem hpExp1015559 : ¬ 1015559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015571 : Nat.Prime 1015571 := by norm_num
theorem hc11015571 : (K28Cubic.c1 : ZMod 1015571) ≠ 0 := by decide
theorem hpExp1015571 : ¬ 1015571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015601 : Nat.Prime 1015601 := by norm_num
theorem hc11015601 : (K28Cubic.c1 : ZMod 1015601) ≠ 0 := by decide
theorem hpExp1015601 : ¬ 1015601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015627 : Nat.Prime 1015627 := by norm_num
theorem hc11015627 : (K28Cubic.c1 : ZMod 1015627) ≠ 0 := by decide
theorem hpExp1015627 : ¬ 1015627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015661 : Nat.Prime 1015661 := by norm_num
theorem hc11015661 : (K28Cubic.c1 : ZMod 1015661) ≠ 0 := by decide
theorem hpExp1015661 : ¬ 1015661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015691 : Nat.Prime 1015691 := by norm_num
theorem hc11015691 : (K28Cubic.c1 : ZMod 1015691) ≠ 0 := by decide
theorem hpExp1015691 : ¬ 1015691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015697 : Nat.Prime 1015697 := by norm_num
theorem hc11015697 : (K28Cubic.c1 : ZMod 1015697) ≠ 0 := by decide
theorem hpExp1015697 : ¬ 1015697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015709 : Nat.Prime 1015709 := by norm_num
theorem hc11015709 : (K28Cubic.c1 : ZMod 1015709) ≠ 0 := by decide
theorem hpExp1015709 : ¬ 1015709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015723 : Nat.Prime 1015723 := by norm_num
theorem hc11015723 : (K28Cubic.c1 : ZMod 1015723) ≠ 0 := by decide
theorem hpExp1015723 : ¬ 1015723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015739 : Nat.Prime 1015739 := by norm_num
theorem hc11015739 : (K28Cubic.c1 : ZMod 1015739) ≠ 0 := by decide
theorem hpExp1015739 : ¬ 1015739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015747 : Nat.Prime 1015747 := by norm_num
theorem hc11015747 : (K28Cubic.c1 : ZMod 1015747) ≠ 0 := by decide
theorem hpExp1015747 : ¬ 1015747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015813 : Nat.Prime 1015813 := by norm_num
theorem hc11015813 : (K28Cubic.c1 : ZMod 1015813) ≠ 0 := by decide
theorem hpExp1015813 : ¬ 1015813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015829 : Nat.Prime 1015829 := by norm_num
theorem hc11015829 : (K28Cubic.c1 : ZMod 1015829) ≠ 0 := by decide
theorem hpExp1015829 : ¬ 1015829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015843 : Nat.Prime 1015843 := by norm_num
theorem hc11015843 : (K28Cubic.c1 : ZMod 1015843) ≠ 0 := by decide
theorem hpExp1015843 : ¬ 1015843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015871 : Nat.Prime 1015871 := by norm_num
theorem hc11015871 : (K28Cubic.c1 : ZMod 1015871) ≠ 0 := by decide
theorem hpExp1015871 : ¬ 1015871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015877 : Nat.Prime 1015877 := by norm_num
theorem hc11015877 : (K28Cubic.c1 : ZMod 1015877) ≠ 0 := by decide
theorem hpExp1015877 : ¬ 1015877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015891 : Nat.Prime 1015891 := by norm_num
theorem hc11015891 : (K28Cubic.c1 : ZMod 1015891) ≠ 0 := by decide
theorem hpExp1015891 : ¬ 1015891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015907 : Nat.Prime 1015907 := by norm_num
theorem hc11015907 : (K28Cubic.c1 : ZMod 1015907) ≠ 0 := by decide
theorem hpExp1015907 : ¬ 1015907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015913 : Nat.Prime 1015913 := by norm_num
theorem hc11015913 : (K28Cubic.c1 : ZMod 1015913) ≠ 0 := by decide
theorem hpExp1015913 : ¬ 1015913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015919 : Nat.Prime 1015919 := by norm_num
theorem hc11015919 : (K28Cubic.c1 : ZMod 1015919) ≠ 0 := by decide
theorem hpExp1015919 : ¬ 1015919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015967 : Nat.Prime 1015967 := by norm_num
theorem hc11015967 : (K28Cubic.c1 : ZMod 1015967) ≠ 0 := by decide
theorem hpExp1015967 : ¬ 1015967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1015981 : Nat.Prime 1015981 := by norm_num
theorem hc11015981 : (K28Cubic.c1 : ZMod 1015981) ≠ 0 := by decide
theorem hpExp1015981 : ¬ 1015981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1015981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016009 : Nat.Prime 1016009 := by norm_num
theorem hc11016009 : (K28Cubic.c1 : ZMod 1016009) ≠ 0 := by decide
theorem hpExp1016009 : ¬ 1016009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016023 : Nat.Prime 1016023 := by norm_num
theorem hc11016023 : (K28Cubic.c1 : ZMod 1016023) ≠ 0 := by decide
theorem hpExp1016023 : ¬ 1016023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016027 : Nat.Prime 1016027 := by norm_num
theorem hc11016027 : (K28Cubic.c1 : ZMod 1016027) ≠ 0 := by decide
theorem hpExp1016027 : ¬ 1016027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016053 : Nat.Prime 1016053 := by norm_num
theorem hc11016053 : (K28Cubic.c1 : ZMod 1016053) ≠ 0 := by decide
theorem hpExp1016053 : ¬ 1016053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016083 : Nat.Prime 1016083 := by norm_num
theorem hc11016083 : (K28Cubic.c1 : ZMod 1016083) ≠ 0 := by decide
theorem hpExp1016083 : ¬ 1016083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016089 : Nat.Prime 1016089 := by norm_num
theorem hc11016089 : (K28Cubic.c1 : ZMod 1016089) ≠ 0 := by decide
theorem hpExp1016089 : ¬ 1016089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016123 : Nat.Prime 1016123 := by norm_num
theorem hc11016123 : (K28Cubic.c1 : ZMod 1016123) ≠ 0 := by decide
theorem hpExp1016123 : ¬ 1016123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016137 : Nat.Prime 1016137 := by norm_num
theorem hc11016137 : (K28Cubic.c1 : ZMod 1016137) ≠ 0 := by decide
theorem hpExp1016137 : ¬ 1016137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016143 : Nat.Prime 1016143 := by norm_num
theorem hc11016143 : (K28Cubic.c1 : ZMod 1016143) ≠ 0 := by decide
theorem hpExp1016143 : ¬ 1016143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016153 : Nat.Prime 1016153 := by norm_num
theorem hc11016153 : (K28Cubic.c1 : ZMod 1016153) ≠ 0 := by decide
theorem hpExp1016153 : ¬ 1016153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016159 : Nat.Prime 1016159 := by norm_num
theorem hc11016159 : (K28Cubic.c1 : ZMod 1016159) ≠ 0 := by decide
theorem hpExp1016159 : ¬ 1016159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016201 : Nat.Prime 1016201 := by norm_num
theorem hc11016201 : (K28Cubic.c1 : ZMod 1016201) ≠ 0 := by decide
theorem hpExp1016201 : ¬ 1016201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016203 : Nat.Prime 1016203 := by norm_num
theorem hc11016203 : (K28Cubic.c1 : ZMod 1016203) ≠ 0 := by decide
theorem hpExp1016203 : ¬ 1016203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016221 : Nat.Prime 1016221 := by norm_num
theorem hc11016221 : (K28Cubic.c1 : ZMod 1016221) ≠ 0 := by decide
theorem hpExp1016221 : ¬ 1016221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016263 : Nat.Prime 1016263 := by norm_num
theorem hc11016263 : (K28Cubic.c1 : ZMod 1016263) ≠ 0 := by decide
theorem hpExp1016263 : ¬ 1016263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016303 : Nat.Prime 1016303 := by norm_num
theorem hc11016303 : (K28Cubic.c1 : ZMod 1016303) ≠ 0 := by decide
theorem hpExp1016303 : ¬ 1016303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016339 : Nat.Prime 1016339 := by norm_num
theorem hc11016339 : (K28Cubic.c1 : ZMod 1016339) ≠ 0 := by decide
theorem hpExp1016339 : ¬ 1016339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016341 : Nat.Prime 1016341 := by norm_num
theorem hc11016341 : (K28Cubic.c1 : ZMod 1016341) ≠ 0 := by decide
theorem hpExp1016341 : ¬ 1016341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016357 : Nat.Prime 1016357 := by norm_num
theorem hc11016357 : (K28Cubic.c1 : ZMod 1016357) ≠ 0 := by decide
theorem hpExp1016357 : ¬ 1016357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016359 : Nat.Prime 1016359 := by norm_num
theorem hc11016359 : (K28Cubic.c1 : ZMod 1016359) ≠ 0 := by decide
theorem hpExp1016359 : ¬ 1016359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016371 : Nat.Prime 1016371 := by norm_num
theorem hc11016371 : (K28Cubic.c1 : ZMod 1016371) ≠ 0 := by decide
theorem hpExp1016371 : ¬ 1016371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1016399 : Nat.Prime 1016399 := by norm_num
theorem hc11016399 : (K28Cubic.c1 : ZMod 1016399) ≠ 0 := by decide
theorem hpExp1016399 : ¬ 1016399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1016399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block79360

/-- Raw-root certificates 79360 through 79615; original columns are stored explicitly. -/
def cert79360 : Fin 256 → RootCert := ![
  { original := ⟨79377, by norm_num⟩, p := 1012733, hp := Block79360.hp1012733, r := 754976, t := 298697, hrt := by decide, hc1 := Block79360.hc11012733, hpExp := Block79360.hpExp1012733, ht := by decide },
  { original := ⟨79378, by norm_num⟩, p := 1012771, hp := Block79360.hp1012771, r := 208592, t := 437649, hrt := by decide, hc1 := Block79360.hc11012771, hpExp := Block79360.hpExp1012771, ht := by decide },
  { original := ⟨79379, by norm_num⟩, p := 1012789, hp := Block79360.hp1012789, r := 777253, t := 775233, hrt := by decide, hc1 := Block79360.hc11012789, hpExp := Block79360.hpExp1012789, ht := by decide },
  { original := ⟨79380, by norm_num⟩, p := 1012811, hp := Block79360.hp1012811, r := 30574, t := 1009539, hrt := by decide, hc1 := Block79360.hc11012811, hpExp := Block79360.hpExp1012811, ht := by decide },
  { original := ⟨79381, by norm_num⟩, p := 1012811, hp := Block79360.hp1012811, r := 850319, t := 857129, hrt := by decide, hc1 := Block79360.hc11012811, hpExp := Block79360.hpExp1012811, ht := by decide },
  { original := ⟨79382, by norm_num⟩, p := 1012811, hp := Block79360.hp1012811, r := 890132, t := 158954, hrt := by decide, hc1 := Block79360.hc11012811, hpExp := Block79360.hpExp1012811, ht := by decide },
  { original := ⟨79383, by norm_num⟩, p := 1012831, hp := Block79360.hp1012831, r := 844432, t := 683232, hrt := by decide, hc1 := Block79360.hc11012831, hpExp := Block79360.hpExp1012831, ht := by decide },
  { original := ⟨79384, by norm_num⟩, p := 1012903, hp := Block79360.hp1012903, r := 867741, t := 102339, hrt := by decide, hc1 := Block79360.hc11012903, hpExp := Block79360.hpExp1012903, ht := by decide },
  { original := ⟨79385, by norm_num⟩, p := 1012919, hp := Block79360.hp1012919, r := 322161, t := 688075, hrt := by decide, hc1 := Block79360.hc11012919, hpExp := Block79360.hpExp1012919, ht := by decide },
  { original := ⟨79386, by norm_num⟩, p := 1012919, hp := Block79360.hp1012919, r := 395299, t := 503389, hrt := by decide, hc1 := Block79360.hc11012919, hpExp := Block79360.hpExp1012919, ht := by decide },
  { original := ⟨79387, by norm_num⟩, p := 1012919, hp := Block79360.hp1012919, r := 515055, t := 834374, hrt := by decide, hc1 := Block79360.hc11012919, hpExp := Block79360.hpExp1012919, ht := by decide },
  { original := ⟨79388, by norm_num⟩, p := 1012931, hp := Block79360.hp1012931, r := 769650, t := 163969, hrt := by decide, hc1 := Block79360.hc11012931, hpExp := Block79360.hpExp1012931, ht := by decide },
  { original := ⟨79389, by norm_num⟩, p := 1012981, hp := Block79360.hp1012981, r := 172536, t := 158437, hrt := by decide, hc1 := Block79360.hc11012981, hpExp := Block79360.hpExp1012981, ht := by decide },
  { original := ⟨79390, by norm_num⟩, p := 1012981, hp := Block79360.hp1012981, r := 651210, t := 853584, hrt := by decide, hc1 := Block79360.hc11012981, hpExp := Block79360.hpExp1012981, ht := by decide },
  { original := ⟨79391, by norm_num⟩, p := 1012981, hp := Block79360.hp1012981, r := 871884, t := 960, hrt := by decide, hc1 := Block79360.hc11012981, hpExp := Block79360.hpExp1012981, ht := by decide },
  { original := ⟨79392, by norm_num⟩, p := 1013003, hp := Block79360.hp1013003, r := 341619, t := 629986, hrt := by decide, hc1 := Block79360.hc11013003, hpExp := Block79360.hpExp1013003, ht := by decide },
  { original := ⟨79393, by norm_num⟩, p := 1013009, hp := Block79360.hp1013009, r := 624216, t := 889021, hrt := by decide, hc1 := Block79360.hc11013009, hpExp := Block79360.hpExp1013009, ht := by decide },
  { original := ⟨79394, by norm_num⟩, p := 1013029, hp := Block79360.hp1013029, r := 589948, t := 388415, hrt := by decide, hc1 := Block79360.hc11013029, hpExp := Block79360.hpExp1013029, ht := by decide },
  { original := ⟨79395, by norm_num⟩, p := 1013053, hp := Block79360.hp1013053, r := 570278, t := 511604, hrt := by decide, hc1 := Block79360.hc11013053, hpExp := Block79360.hpExp1013053, ht := by decide },
  { original := ⟨79396, by norm_num⟩, p := 1013063, hp := Block79360.hp1013063, r := 259016, t := 545330, hrt := by decide, hc1 := Block79360.hc11013063, hpExp := Block79360.hpExp1013063, ht := by decide },
  { original := ⟨79397, by norm_num⟩, p := 1013063, hp := Block79360.hp1013063, r := 520636, t := 959562, hrt := by decide, hc1 := Block79360.hc11013063, hpExp := Block79360.hpExp1013063, ht := by decide },
  { original := ⟨79398, by norm_num⟩, p := 1013063, hp := Block79360.hp1013063, r := 556507, t := 521234, hrt := by decide, hc1 := Block79360.hc11013063, hpExp := Block79360.hpExp1013063, ht := by decide },
  { original := ⟨79399, by norm_num⟩, p := 1013153, hp := Block79360.hp1013153, r := 480182, t := 727582, hrt := by decide, hc1 := Block79360.hc11013153, hpExp := Block79360.hpExp1013153, ht := by decide },
  { original := ⟨79400, by norm_num⟩, p := 1013249, hp := Block79360.hp1013249, r := 637130, t := 793777, hrt := by decide, hc1 := Block79360.hc11013249, hpExp := Block79360.hpExp1013249, ht := by decide },
  { original := ⟨79401, by norm_num⟩, p := 1013267, hp := Block79360.hp1013267, r := 784933, t := 481145, hrt := by decide, hc1 := Block79360.hc11013267, hpExp := Block79360.hpExp1013267, ht := by decide },
  { original := ⟨79402, by norm_num⟩, p := 1013291, hp := Block79360.hp1013291, r := 3627, t := 356391, hrt := by decide, hc1 := Block79360.hc11013291, hpExp := Block79360.hpExp1013291, ht := by decide },
  { original := ⟨79403, by norm_num⟩, p := 1013291, hp := Block79360.hp1013291, r := 65688, t := 452427, hrt := by decide, hc1 := Block79360.hc11013291, hpExp := Block79360.hpExp1013291, ht := by decide },
  { original := ⟨79404, by norm_num⟩, p := 1013291, hp := Block79360.hp1013291, r := 163556, t := 204473, hrt := by decide, hc1 := Block79360.hc11013291, hpExp := Block79360.hpExp1013291, ht := by decide },
  { original := ⟨79405, by norm_num⟩, p := 1013377, hp := Block79360.hp1013377, r := 192459, t := 255001, hrt := by decide, hc1 := Block79360.hc11013377, hpExp := Block79360.hpExp1013377, ht := by decide },
  { original := ⟨79406, by norm_num⟩, p := 1013377, hp := Block79360.hp1013377, r := 439438, t := 564910, hrt := by decide, hc1 := Block79360.hc11013377, hpExp := Block79360.hpExp1013377, ht := by decide },
  { original := ⟨79407, by norm_num⟩, p := 1013377, hp := Block79360.hp1013377, r := 979982, t := 193466, hrt := by decide, hc1 := Block79360.hc11013377, hpExp := Block79360.hpExp1013377, ht := by decide },
  { original := ⟨79408, by norm_num⟩, p := 1013399, hp := Block79360.hp1013399, r := 903884, t := 888239, hrt := by decide, hc1 := Block79360.hc11013399, hpExp := Block79360.hpExp1013399, ht := by decide },
  { original := ⟨79409, by norm_num⟩, p := 1013401, hp := Block79360.hp1013401, r := 202307, t := 18934, hrt := by decide, hc1 := Block79360.hc11013401, hpExp := Block79360.hpExp1013401, ht := by decide },
  { original := ⟨79410, by norm_num⟩, p := 1013431, hp := Block79360.hp1013431, r := 639558, t := 969884, hrt := by decide, hc1 := Block79360.hc11013431, hpExp := Block79360.hpExp1013431, ht := by decide },
  { original := ⟨79411, by norm_num⟩, p := 1013471, hp := Block79360.hp1013471, r := 838272, t := 271660, hrt := by decide, hc1 := Block79360.hc11013471, hpExp := Block79360.hpExp1013471, ht := by decide },
  { original := ⟨79412, by norm_num⟩, p := 1013527, hp := Block79360.hp1013527, r := 418835, t := 620342, hrt := by decide, hc1 := Block79360.hc11013527, hpExp := Block79360.hpExp1013527, ht := by decide },
  { original := ⟨79413, by norm_num⟩, p := 1013531, hp := Block79360.hp1013531, r := 784029, t := 32167, hrt := by decide, hc1 := Block79360.hc11013531, hpExp := Block79360.hpExp1013531, ht := by decide },
  { original := ⟨79414, by norm_num⟩, p := 1013533, hp := Block79360.hp1013533, r := 179873, t := 92967, hrt := by decide, hc1 := Block79360.hc11013533, hpExp := Block79360.hpExp1013533, ht := by decide },
  { original := ⟨79415, by norm_num⟩, p := 1013563, hp := Block79360.hp1013563, r := 41017, t := 180798, hrt := by decide, hc1 := Block79360.hc11013563, hpExp := Block79360.hpExp1013563, ht := by decide },
  { original := ⟨79416, by norm_num⟩, p := 1013563, hp := Block79360.hp1013563, r := 279938, t := 143052, hrt := by decide, hc1 := Block79360.hc11013563, hpExp := Block79360.hpExp1013563, ht := by decide },
  { original := ⟨79417, by norm_num⟩, p := 1013563, hp := Block79360.hp1013563, r := 347819, t := 689713, hrt := by decide, hc1 := Block79360.hc11013563, hpExp := Block79360.hpExp1013563, ht := by decide },
  { original := ⟨79418, by norm_num⟩, p := 1013569, hp := Block79360.hp1013569, r := 812484, t := 365009, hrt := by decide, hc1 := Block79360.hc11013569, hpExp := Block79360.hpExp1013569, ht := by decide },
  { original := ⟨79419, by norm_num⟩, p := 1013581, hp := Block79360.hp1013581, r := 50739, t := 658800, hrt := by decide, hc1 := Block79360.hc11013581, hpExp := Block79360.hpExp1013581, ht := by decide },
  { original := ⟨79420, by norm_num⟩, p := 1013603, hp := Block79360.hp1013603, r := 177636, t := 928479, hrt := by decide, hc1 := Block79360.hc11013603, hpExp := Block79360.hpExp1013603, ht := by decide },
  { original := ⟨79421, by norm_num⟩, p := 1013609, hp := Block79360.hp1013609, r := 729257, t := 621820, hrt := by decide, hc1 := Block79360.hc11013609, hpExp := Block79360.hpExp1013609, ht := by decide },
  { original := ⟨79422, by norm_num⟩, p := 1013627, hp := Block79360.hp1013627, r := 542876, t := 953188, hrt := by decide, hc1 := Block79360.hc11013627, hpExp := Block79360.hpExp1013627, ht := by decide },
  { original := ⟨79423, by norm_num⟩, p := 1013629, hp := Block79360.hp1013629, r := 267647, t := 742251, hrt := by decide, hc1 := Block79360.hc11013629, hpExp := Block79360.hpExp1013629, ht := by decide },
  { original := ⟨79424, by norm_num⟩, p := 1013671, hp := Block79360.hp1013671, r := 14403, t := 583399, hrt := by decide, hc1 := Block79360.hc11013671, hpExp := Block79360.hpExp1013671, ht := by decide },
  { original := ⟨79425, by norm_num⟩, p := 1013699, hp := Block79360.hp1013699, r := 268395, t := 869735, hrt := by decide, hc1 := Block79360.hc11013699, hpExp := Block79360.hpExp1013699, ht := by decide },
  { original := ⟨79426, by norm_num⟩, p := 1013699, hp := Block79360.hp1013699, r := 355390, t := 46283, hrt := by decide, hc1 := Block79360.hc11013699, hpExp := Block79360.hpExp1013699, ht := by decide },
  { original := ⟨79427, by norm_num⟩, p := 1013699, hp := Block79360.hp1013699, r := 896892, t := 97681, hrt := by decide, hc1 := Block79360.hc11013699, hpExp := Block79360.hpExp1013699, ht := by decide },
  { original := ⟨79428, by norm_num⟩, p := 1013711, hp := Block79360.hp1013711, r := 154118, t := 822405, hrt := by decide, hc1 := Block79360.hc11013711, hpExp := Block79360.hpExp1013711, ht := by decide },
  { original := ⟨79429, by norm_num⟩, p := 1013711, hp := Block79360.hp1013711, r := 239487, t := 828810, hrt := by decide, hc1 := Block79360.hc11013711, hpExp := Block79360.hpExp1013711, ht := by decide },
  { original := ⟨79430, by norm_num⟩, p := 1013711, hp := Block79360.hp1013711, r := 617961, t := 376207, hrt := by decide, hc1 := Block79360.hc11013711, hpExp := Block79360.hpExp1013711, ht := by decide },
  { original := ⟨79431, by norm_num⟩, p := 1013713, hp := Block79360.hp1013713, r := 268374, t := 731342, hrt := by decide, hc1 := Block79360.hc11013713, hpExp := Block79360.hpExp1013713, ht := by decide },
  { original := ⟨79432, by norm_num⟩, p := 1013717, hp := Block79360.hp1013717, r := 442970, t := 986544, hrt := by decide, hc1 := Block79360.hc11013717, hpExp := Block79360.hpExp1013717, ht := by decide },
  { original := ⟨79433, by norm_num⟩, p := 1013717, hp := Block79360.hp1013717, r := 557078, t := 276181, hrt := by decide, hc1 := Block79360.hc11013717, hpExp := Block79360.hpExp1013717, ht := by decide },
  { original := ⟨79434, by norm_num⟩, p := 1013717, hp := Block79360.hp1013717, r := 757602, t := 764709, hrt := by decide, hc1 := Block79360.hc11013717, hpExp := Block79360.hpExp1013717, ht := by decide },
  { original := ⟨79435, by norm_num⟩, p := 1013729, hp := Block79360.hp1013729, r := 14297, t := 682479, hrt := by decide, hc1 := Block79360.hc11013729, hpExp := Block79360.hpExp1013729, ht := by decide },
  { original := ⟨79436, by norm_num⟩, p := 1013729, hp := Block79360.hp1013729, r := 30277, t := 911702, hrt := by decide, hc1 := Block79360.hc11013729, hpExp := Block79360.hpExp1013729, ht := by decide },
  { original := ⟨79437, by norm_num⟩, p := 1013729, hp := Block79360.hp1013729, r := 454737, t := 433277, hrt := by decide, hc1 := Block79360.hc11013729, hpExp := Block79360.hpExp1013729, ht := by decide },
  { original := ⟨79438, by norm_num⟩, p := 1013813, hp := Block79360.hp1013813, r := 369958, t := 118409, hrt := by decide, hc1 := Block79360.hc11013813, hpExp := Block79360.hpExp1013813, ht := by decide },
  { original := ⟨79439, by norm_num⟩, p := 1013819, hp := Block79360.hp1013819, r := 783815, t := 662274, hrt := by decide, hc1 := Block79360.hc11013819, hpExp := Block79360.hpExp1013819, ht := by decide },
  { original := ⟨79440, by norm_num⟩, p := 1013839, hp := Block79360.hp1013839, r := 263354, t := 749334, hrt := by decide, hc1 := Block79360.hc11013839, hpExp := Block79360.hpExp1013839, ht := by decide },
  { original := ⟨79441, by norm_num⟩, p := 1013839, hp := Block79360.hp1013839, r := 447695, t := 929844, hrt := by decide, hc1 := Block79360.hc11013839, hpExp := Block79360.hpExp1013839, ht := by decide },
  { original := ⟨79442, by norm_num⟩, p := 1013839, hp := Block79360.hp1013839, r := 459115, t := 348500, hrt := by decide, hc1 := Block79360.hc11013839, hpExp := Block79360.hpExp1013839, ht := by decide },
  { original := ⟨79443, by norm_num⟩, p := 1013843, hp := Block79360.hp1013843, r := 248580, t := 280680, hrt := by decide, hc1 := Block79360.hc11013843, hpExp := Block79360.hpExp1013843, ht := by decide },
  { original := ⟨79444, by norm_num⟩, p := 1013851, hp := Block79360.hp1013851, r := 267289, t := 30041, hrt := by decide, hc1 := Block79360.hc11013851, hpExp := Block79360.hpExp1013851, ht := by decide },
  { original := ⟨79445, by norm_num⟩, p := 1013879, hp := Block79360.hp1013879, r := 55419, t := 274380, hrt := by decide, hc1 := Block79360.hc11013879, hpExp := Block79360.hpExp1013879, ht := by decide },
  { original := ⟨79446, by norm_num⟩, p := 1013893, hp := Block79360.hp1013893, r := 200240, t := 108986, hrt := by decide, hc1 := Block79360.hc11013893, hpExp := Block79360.hpExp1013893, ht := by decide },
  { original := ⟨79447, by norm_num⟩, p := 1013893, hp := Block79360.hp1013893, r := 862219, t := 361284, hrt := by decide, hc1 := Block79360.hc11013893, hpExp := Block79360.hpExp1013893, ht := by decide },
  { original := ⟨79448, by norm_num⟩, p := 1013893, hp := Block79360.hp1013893, r := 993032, t := 543623, hrt := by decide, hc1 := Block79360.hc11013893, hpExp := Block79360.hpExp1013893, ht := by decide },
  { original := ⟨79449, by norm_num⟩, p := 1013899, hp := Block79360.hp1013899, r := 711939, t := 986630, hrt := by decide, hc1 := Block79360.hc11013899, hpExp := Block79360.hpExp1013899, ht := by decide },
  { original := ⟨79450, by norm_num⟩, p := 1013921, hp := Block79360.hp1013921, r := 61848, t := 674695, hrt := by decide, hc1 := Block79360.hc11013921, hpExp := Block79360.hpExp1013921, ht := by decide },
  { original := ⟨79451, by norm_num⟩, p := 1013923, hp := Block79360.hp1013923, r := 851505, t := 279281, hrt := by decide, hc1 := Block79360.hc11013923, hpExp := Block79360.hpExp1013923, ht := by decide },
  { original := ⟨79452, by norm_num⟩, p := 1013993, hp := Block79360.hp1013993, r := 818183, t := 764774, hrt := by decide, hc1 := Block79360.hc11013993, hpExp := Block79360.hpExp1013993, ht := by decide },
  { original := ⟨79453, by norm_num⟩, p := 1014007, hp := Block79360.hp1014007, r := 533669, t := 513474, hrt := by decide, hc1 := Block79360.hc11014007, hpExp := Block79360.hpExp1014007, ht := by decide },
  { original := ⟨79454, by norm_num⟩, p := 1014007, hp := Block79360.hp1014007, r := 980681, t := 749666, hrt := by decide, hc1 := Block79360.hc11014007, hpExp := Block79360.hpExp1014007, ht := by decide },
  { original := ⟨79455, by norm_num⟩, p := 1014007, hp := Block79360.hp1014007, r := 1013310, t := 764874, hrt := by decide, hc1 := Block79360.hc11014007, hpExp := Block79360.hpExp1014007, ht := by decide },
  { original := ⟨79456, by norm_num⟩, p := 1014029, hp := Block79360.hp1014029, r := 391885, t := 375439, hrt := by decide, hc1 := Block79360.hc11014029, hpExp := Block79360.hpExp1014029, ht := by decide },
  { original := ⟨79457, by norm_num⟩, p := 1014037, hp := Block79360.hp1014037, r := 99774, t := 461255, hrt := by decide, hc1 := Block79360.hc11014037, hpExp := Block79360.hpExp1014037, ht := by decide },
  { original := ⟨79458, by norm_num⟩, p := 1014037, hp := Block79360.hp1014037, r := 495492, t := 876028, hrt := by decide, hc1 := Block79360.hc11014037, hpExp := Block79360.hpExp1014037, ht := by decide },
  { original := ⟨79459, by norm_num⟩, p := 1014037, hp := Block79360.hp1014037, r := 960344, t := 690791, hrt := by decide, hc1 := Block79360.hc11014037, hpExp := Block79360.hpExp1014037, ht := by decide },
  { original := ⟨79460, by norm_num⟩, p := 1014061, hp := Block79360.hp1014061, r := 280109, t := 247046, hrt := by decide, hc1 := Block79360.hc11014061, hpExp := Block79360.hpExp1014061, ht := by decide },
  { original := ⟨79461, by norm_num⟩, p := 1014113, hp := Block79360.hp1014113, r := 287217, t := 643234, hrt := by decide, hc1 := Block79360.hc11014113, hpExp := Block79360.hpExp1014113, ht := by decide },
  { original := ⟨79462, by norm_num⟩, p := 1014113, hp := Block79360.hp1014113, r := 853468, t := 677553, hrt := by decide, hc1 := Block79360.hc11014113, hpExp := Block79360.hpExp1014113, ht := by decide },
  { original := ⟨79463, by norm_num⟩, p := 1014113, hp := Block79360.hp1014113, r := 883977, t := 707439, hrt := by decide, hc1 := Block79360.hc11014113, hpExp := Block79360.hpExp1014113, ht := by decide },
  { original := ⟨79464, by norm_num⟩, p := 1014127, hp := Block79360.hp1014127, r := 315300, t := 731122, hrt := by decide, hc1 := Block79360.hc11014127, hpExp := Block79360.hpExp1014127, ht := by decide },
  { original := ⟨79465, by norm_num⟩, p := 1014137, hp := Block79360.hp1014137, r := 808655, t := 550105, hrt := by decide, hc1 := Block79360.hc11014137, hpExp := Block79360.hpExp1014137, ht := by decide },
  { original := ⟨79466, by norm_num⟩, p := 1014149, hp := Block79360.hp1014149, r := 90349, t := 851434, hrt := by decide, hc1 := Block79360.hc11014149, hpExp := Block79360.hpExp1014149, ht := by decide },
  { original := ⟨79467, by norm_num⟩, p := 1014149, hp := Block79360.hp1014149, r := 267329, t := 799509, hrt := by decide, hc1 := Block79360.hc11014149, hpExp := Block79360.hpExp1014149, ht := by decide },
  { original := ⟨79468, by norm_num⟩, p := 1014149, hp := Block79360.hp1014149, r := 427297, t := 377355, hrt := by decide, hc1 := Block79360.hc11014149, hpExp := Block79360.hpExp1014149, ht := by decide },
  { original := ⟨79469, by norm_num⟩, p := 1014161, hp := Block79360.hp1014161, r := 397326, t := 637917, hrt := by decide, hc1 := Block79360.hc11014161, hpExp := Block79360.hpExp1014161, ht := by decide },
  { original := ⟨79470, by norm_num⟩, p := 1014193, hp := Block79360.hp1014193, r := 175635, t := 885249, hrt := by decide, hc1 := Block79360.hc11014193, hpExp := Block79360.hpExp1014193, ht := by decide },
  { original := ⟨79471, by norm_num⟩, p := 1014199, hp := Block79360.hp1014199, r := 361461, t := 818378, hrt := by decide, hc1 := Block79360.hc11014199, hpExp := Block79360.hpExp1014199, ht := by decide },
  { original := ⟨79472, by norm_num⟩, p := 1014229, hp := Block79360.hp1014229, r := 274549, t := 993249, hrt := by decide, hc1 := Block79360.hc11014229, hpExp := Block79360.hpExp1014229, ht := by decide },
  { original := ⟨79473, by norm_num⟩, p := 1014263, hp := Block79360.hp1014263, r := 164445, t := 986931, hrt := by decide, hc1 := Block79360.hc11014263, hpExp := Block79360.hpExp1014263, ht := by decide },
  { original := ⟨79474, by norm_num⟩, p := 1014287, hp := Block79360.hp1014287, r := 434381, t := 322149, hrt := by decide, hc1 := Block79360.hc11014287, hpExp := Block79360.hpExp1014287, ht := by decide },
  { original := ⟨79475, by norm_num⟩, p := 1014287, hp := Block79360.hp1014287, r := 756321, t := 241707, hrt := by decide, hc1 := Block79360.hc11014287, hpExp := Block79360.hpExp1014287, ht := by decide },
  { original := ⟨79476, by norm_num⟩, p := 1014287, hp := Block79360.hp1014287, r := 847785, t := 450431, hrt := by decide, hc1 := Block79360.hc11014287, hpExp := Block79360.hpExp1014287, ht := by decide },
  { original := ⟨79477, by norm_num⟩, p := 1014317, hp := Block79360.hp1014317, r := 34910, t := 863990, hrt := by decide, hc1 := Block79360.hc11014317, hpExp := Block79360.hpExp1014317, ht := by decide },
  { original := ⟨79478, by norm_num⟩, p := 1014317, hp := Block79360.hp1014317, r := 192497, t := 446278, hrt := by decide, hc1 := Block79360.hc11014317, hpExp := Block79360.hpExp1014317, ht := by decide },
  { original := ⟨79479, by norm_num⟩, p := 1014317, hp := Block79360.hp1014317, r := 412070, t := 718366, hrt := by decide, hc1 := Block79360.hc11014317, hpExp := Block79360.hpExp1014317, ht := by decide },
  { original := ⟨79480, by norm_num⟩, p := 1014319, hp := Block79360.hp1014319, r := 16247, t := 451924, hrt := by decide, hc1 := Block79360.hc11014319, hpExp := Block79360.hpExp1014319, ht := by decide },
  { original := ⟨79481, by norm_num⟩, p := 1014319, hp := Block79360.hp1014319, r := 280343, t := 619167, hrt := by decide, hc1 := Block79360.hc11014319, hpExp := Block79360.hpExp1014319, ht := by decide },
  { original := ⟨79482, by norm_num⟩, p := 1014319, hp := Block79360.hp1014319, r := 532543, t := 957547, hrt := by decide, hc1 := Block79360.hc11014319, hpExp := Block79360.hpExp1014319, ht := by decide },
  { original := ⟨79483, by norm_num⟩, p := 1014331, hp := Block79360.hp1014331, r := 960889, t := 58238, hrt := by decide, hc1 := Block79360.hc11014331, hpExp := Block79360.hpExp1014331, ht := by decide },
  { original := ⟨79484, by norm_num⟩, p := 1014337, hp := Block79360.hp1014337, r := 296335, t := 107025, hrt := by decide, hc1 := Block79360.hc11014337, hpExp := Block79360.hpExp1014337, ht := by decide },
  { original := ⟨79485, by norm_num⟩, p := 1014341, hp := Block79360.hp1014341, r := 825694, t := 711811, hrt := by decide, hc1 := Block79360.hc11014341, hpExp := Block79360.hpExp1014341, ht := by decide },
  { original := ⟨79486, by norm_num⟩, p := 1014361, hp := Block79360.hp1014361, r := 769957, t := 915511, hrt := by decide, hc1 := Block79360.hc11014361, hpExp := Block79360.hpExp1014361, ht := by decide },
  { original := ⟨79487, by norm_num⟩, p := 1014389, hp := Block79360.hp1014389, r := 540770, t := 272032, hrt := by decide, hc1 := Block79360.hc11014389, hpExp := Block79360.hpExp1014389, ht := by decide },
  { original := ⟨79488, by norm_num⟩, p := 1014451, hp := Block79360.hp1014451, r := 311101, t := 895928, hrt := by decide, hc1 := Block79360.hc11014451, hpExp := Block79360.hpExp1014451, ht := by decide },
  { original := ⟨79489, by norm_num⟩, p := 1014469, hp := Block79360.hp1014469, r := 606304, t := 785709, hrt := by decide, hc1 := Block79360.hc11014469, hpExp := Block79360.hpExp1014469, ht := by decide },
  { original := ⟨79490, by norm_num⟩, p := 1014493, hp := Block79360.hp1014493, r := 749978, t := 103278, hrt := by decide, hc1 := Block79360.hc11014493, hpExp := Block79360.hpExp1014493, ht := by decide },
  { original := ⟨79491, by norm_num⟩, p := 1014521, hp := Block79360.hp1014521, r := 22943, t := 378776, hrt := by decide, hc1 := Block79360.hc11014521, hpExp := Block79360.hpExp1014521, ht := by decide },
  { original := ⟨79492, by norm_num⟩, p := 1014539, hp := Block79360.hp1014539, r := 474863, t := 292641, hrt := by decide, hc1 := Block79360.hc11014539, hpExp := Block79360.hpExp1014539, ht := by decide },
  { original := ⟨79493, by norm_num⟩, p := 1014539, hp := Block79360.hp1014539, r := 683747, t := 737197, hrt := by decide, hc1 := Block79360.hc11014539, hpExp := Block79360.hpExp1014539, ht := by decide },
  { original := ⟨79494, by norm_num⟩, p := 1014539, hp := Block79360.hp1014539, r := 869258, t := 999240, hrt := by decide, hc1 := Block79360.hc11014539, hpExp := Block79360.hpExp1014539, ht := by decide },
  { original := ⟨79495, by norm_num⟩, p := 1014547, hp := Block79360.hp1014547, r := 34289, t := 547634, hrt := by decide, hc1 := Block79360.hc11014547, hpExp := Block79360.hpExp1014547, ht := by decide },
  { original := ⟨79496, by norm_num⟩, p := 1014547, hp := Block79360.hp1014547, r := 496509, t := 809192, hrt := by decide, hc1 := Block79360.hc11014547, hpExp := Block79360.hpExp1014547, ht := by decide },
  { original := ⟨79497, by norm_num⟩, p := 1014547, hp := Block79360.hp1014547, r := 734378, t := 672268, hrt := by decide, hc1 := Block79360.hc11014547, hpExp := Block79360.hpExp1014547, ht := by decide },
  { original := ⟨79498, by norm_num⟩, p := 1014571, hp := Block79360.hp1014571, r := 100350, t := 463797, hrt := by decide, hc1 := Block79360.hc11014571, hpExp := Block79360.hpExp1014571, ht := by decide },
  { original := ⟨79499, by norm_num⟩, p := 1014571, hp := Block79360.hp1014571, r := 251884, t := 616823, hrt := by decide, hc1 := Block79360.hc11014571, hpExp := Block79360.hpExp1014571, ht := by decide },
  { original := ⟨79500, by norm_num⟩, p := 1014571, hp := Block79360.hp1014571, r := 893155, t := 948522, hrt := by decide, hc1 := Block79360.hc11014571, hpExp := Block79360.hpExp1014571, ht := by decide },
  { original := ⟨79501, by norm_num⟩, p := 1014593, hp := Block79360.hp1014593, r := 271099, t := 919268, hrt := by decide, hc1 := Block79360.hc11014593, hpExp := Block79360.hpExp1014593, ht := by decide },
  { original := ⟨79502, by norm_num⟩, p := 1014631, hp := Block79360.hp1014631, r := 634648, t := 628649, hrt := by decide, hc1 := Block79360.hc11014631, hpExp := Block79360.hpExp1014631, ht := by decide },
  { original := ⟨79503, by norm_num⟩, p := 1014649, hp := Block79360.hp1014649, r := 319345, t := 227165, hrt := by decide, hc1 := Block79360.hc11014649, hpExp := Block79360.hpExp1014649, ht := by decide },
  { original := ⟨79504, by norm_num⟩, p := 1014677, hp := Block79360.hp1014677, r := 546492, t := 69470, hrt := by decide, hc1 := Block79360.hc11014677, hpExp := Block79360.hpExp1014677, ht := by decide },
  { original := ⟨79505, by norm_num⟩, p := 1014697, hp := Block79360.hp1014697, r := 621154, t := 120459, hrt := by decide, hc1 := Block79360.hc11014697, hpExp := Block79360.hpExp1014697, ht := by decide },
  { original := ⟨79506, by norm_num⟩, p := 1014719, hp := Block79360.hp1014719, r := 971221, t := 567786, hrt := by decide, hc1 := Block79360.hc11014719, hpExp := Block79360.hpExp1014719, ht := by decide },
  { original := ⟨79507, by norm_num⟩, p := 1014743, hp := Block79360.hp1014743, r := 152091, t := 114779, hrt := by decide, hc1 := Block79360.hc11014743, hpExp := Block79360.hpExp1014743, ht := by decide },
  { original := ⟨79508, by norm_num⟩, p := 1014749, hp := Block79360.hp1014749, r := 592395, t := 515686, hrt := by decide, hc1 := Block79360.hc11014749, hpExp := Block79360.hpExp1014749, ht := by decide },
  { original := ⟨79509, by norm_num⟩, p := 1014763, hp := Block79360.hp1014763, r := 787851, t := 147624, hrt := by decide, hc1 := Block79360.hc11014763, hpExp := Block79360.hpExp1014763, ht := by decide },
  { original := ⟨79510, by norm_num⟩, p := 1014779, hp := Block79360.hp1014779, r := 304850, t := 199361, hrt := by decide, hc1 := Block79360.hc11014779, hpExp := Block79360.hpExp1014779, ht := by decide },
  { original := ⟨79511, by norm_num⟩, p := 1014821, hp := Block79360.hp1014821, r := 890906, t := 805201, hrt := by decide, hc1 := Block79360.hc11014821, hpExp := Block79360.hpExp1014821, ht := by decide },
  { original := ⟨79512, by norm_num⟩, p := 1014833, hp := Block79360.hp1014833, r := 431286, t := 343176, hrt := by decide, hc1 := Block79360.hc11014833, hpExp := Block79360.hpExp1014833, ht := by decide },
  { original := ⟨79513, by norm_num⟩, p := 1014833, hp := Block79360.hp1014833, r := 833574, t := 727349, hrt := by decide, hc1 := Block79360.hc11014833, hpExp := Block79360.hpExp1014833, ht := by decide },
  { original := ⟨79514, by norm_num⟩, p := 1014833, hp := Block79360.hp1014833, r := 979827, t := 959141, hrt := by decide, hc1 := Block79360.hc11014833, hpExp := Block79360.hpExp1014833, ht := by decide },
  { original := ⟨79515, by norm_num⟩, p := 1014877, hp := Block79360.hp1014877, r := 505750, t := 440391, hrt := by decide, hc1 := Block79360.hc11014877, hpExp := Block79360.hpExp1014877, ht := by decide },
  { original := ⟨79516, by norm_num⟩, p := 1014887, hp := Block79360.hp1014887, r := 495708, t := 309889, hrt := by decide, hc1 := Block79360.hc11014887, hpExp := Block79360.hpExp1014887, ht := by decide },
  { original := ⟨79517, by norm_num⟩, p := 1014887, hp := Block79360.hp1014887, r := 750028, t := 633943, hrt := by decide, hc1 := Block79360.hc11014887, hpExp := Block79360.hpExp1014887, ht := by decide },
  { original := ⟨79518, by norm_num⟩, p := 1014887, hp := Block79360.hp1014887, r := 812891, t := 71055, hrt := by decide, hc1 := Block79360.hc11014887, hpExp := Block79360.hpExp1014887, ht := by decide },
  { original := ⟨79519, by norm_num⟩, p := 1014941, hp := Block79360.hp1014941, r := 18076, t := 899614, hrt := by decide, hc1 := Block79360.hc11014941, hpExp := Block79360.hpExp1014941, ht := by decide },
  { original := ⟨79520, by norm_num⟩, p := 1014953, hp := Block79360.hp1014953, r := 698695, t := 410946, hrt := by decide, hc1 := Block79360.hc11014953, hpExp := Block79360.hpExp1014953, ht := by decide },
  { original := ⟨79521, by norm_num⟩, p := 1014953, hp := Block79360.hp1014953, r := 818035, t := 634046, hrt := by decide, hc1 := Block79360.hc11014953, hpExp := Block79360.hpExp1014953, ht := by decide },
  { original := ⟨79522, by norm_num⟩, p := 1014953, hp := Block79360.hp1014953, r := 854046, t := 984914, hrt := by decide, hc1 := Block79360.hc11014953, hpExp := Block79360.hpExp1014953, ht := by decide },
  { original := ⟨79523, by norm_num⟩, p := 1014973, hp := Block79360.hp1014973, r := 844670, t := 481169, hrt := by decide, hc1 := Block79360.hc11014973, hpExp := Block79360.hpExp1014973, ht := by decide },
  { original := ⟨79524, by norm_num⟩, p := 1014989, hp := Block79360.hp1014989, r := 832717, t := 804318, hrt := by decide, hc1 := Block79360.hc11014989, hpExp := Block79360.hpExp1014989, ht := by decide },
  { original := ⟨79525, by norm_num⟩, p := 1015039, hp := Block79360.hp1015039, r := 783272, t := 285719, hrt := by decide, hc1 := Block79360.hc11015039, hpExp := Block79360.hpExp1015039, ht := by decide },
  { original := ⟨79526, by norm_num⟩, p := 1015043, hp := Block79360.hp1015043, r := 412693, t := 325425, hrt := by decide, hc1 := Block79360.hc11015043, hpExp := Block79360.hpExp1015043, ht := by decide },
  { original := ⟨79527, by norm_num⟩, p := 1015057, hp := Block79360.hp1015057, r := 61661, t := 872511, hrt := by decide, hc1 := Block79360.hc11015057, hpExp := Block79360.hpExp1015057, ht := by decide },
  { original := ⟨79528, by norm_num⟩, p := 1015057, hp := Block79360.hp1015057, r := 639643, t := 579959, hrt := by decide, hc1 := Block79360.hc11015057, hpExp := Block79360.hpExp1015057, ht := by decide },
  { original := ⟨79529, by norm_num⟩, p := 1015057, hp := Block79360.hp1015057, r := 933996, t := 577644, hrt := by decide, hc1 := Block79360.hc11015057, hpExp := Block79360.hpExp1015057, ht := by decide },
  { original := ⟨79530, by norm_num⟩, p := 1015067, hp := Block79360.hp1015067, r := 306427, t := 105446, hrt := by decide, hc1 := Block79360.hc11015067, hpExp := Block79360.hpExp1015067, ht := by decide },
  { original := ⟨79531, by norm_num⟩, p := 1015067, hp := Block79360.hp1015067, r := 382937, t := 388732, hrt := by decide, hc1 := Block79360.hc11015067, hpExp := Block79360.hpExp1015067, ht := by decide },
  { original := ⟨79532, by norm_num⟩, p := 1015067, hp := Block79360.hp1015067, r := 390287, t := 520889, hrt := by decide, hc1 := Block79360.hc11015067, hpExp := Block79360.hpExp1015067, ht := by decide },
  { original := ⟨79533, by norm_num⟩, p := 1015073, hp := Block79360.hp1015073, r := 300553, t := 341202, hrt := by decide, hc1 := Block79360.hc11015073, hpExp := Block79360.hpExp1015073, ht := by decide },
  { original := ⟨79534, by norm_num⟩, p := 1015093, hp := Block79360.hp1015093, r := 704234, t := 111313, hrt := by decide, hc1 := Block79360.hc11015093, hpExp := Block79360.hpExp1015093, ht := by decide },
  { original := ⟨79535, by norm_num⟩, p := 1015123, hp := Block79360.hp1015123, r := 690902, t := 920850, hrt := by decide, hc1 := Block79360.hc11015123, hpExp := Block79360.hpExp1015123, ht := by decide },
  { original := ⟨79536, by norm_num⟩, p := 1015127, hp := Block79360.hp1015127, r := 372761, t := 173711, hrt := by decide, hc1 := Block79360.hc11015127, hpExp := Block79360.hpExp1015127, ht := by decide },
  { original := ⟨79537, by norm_num⟩, p := 1015139, hp := Block79360.hp1015139, r := 7796, t := 586461, hrt := by decide, hc1 := Block79360.hc11015139, hpExp := Block79360.hpExp1015139, ht := by decide },
  { original := ⟨79538, by norm_num⟩, p := 1015139, hp := Block79360.hp1015139, r := 115678, t := 459345, hrt := by decide, hc1 := Block79360.hc11015139, hpExp := Block79360.hpExp1015139, ht := by decide },
  { original := ⟨79539, by norm_num⟩, p := 1015139, hp := Block79360.hp1015139, r := 763617, t := 984472, hrt := by decide, hc1 := Block79360.hc11015139, hpExp := Block79360.hpExp1015139, ht := by decide },
  { original := ⟨79540, by norm_num⟩, p := 1015159, hp := Block79360.hp1015159, r := 71671, t := 1014772, hrt := by decide, hc1 := Block79360.hc11015159, hpExp := Block79360.hpExp1015159, ht := by decide },
  { original := ⟨79541, by norm_num⟩, p := 1015163, hp := Block79360.hp1015163, r := 385292, t := 469220, hrt := by decide, hc1 := Block79360.hc11015163, hpExp := Block79360.hpExp1015163, ht := by decide },
  { original := ⟨79542, by norm_num⟩, p := 1015171, hp := Block79360.hp1015171, r := 566952, t := 109455, hrt := by decide, hc1 := Block79360.hc11015171, hpExp := Block79360.hpExp1015171, ht := by decide },
  { original := ⟨79543, by norm_num⟩, p := 1015207, hp := Block79360.hp1015207, r := 158181, t := 492166, hrt := by decide, hc1 := Block79360.hc11015207, hpExp := Block79360.hpExp1015207, ht := by decide },
  { original := ⟨79544, by norm_num⟩, p := 1015207, hp := Block79360.hp1015207, r := 430384, t := 178174, hrt := by decide, hc1 := Block79360.hc11015207, hpExp := Block79360.hpExp1015207, ht := by decide },
  { original := ⟨79545, by norm_num⟩, p := 1015207, hp := Block79360.hp1015207, r := 853582, t := 344867, hrt := by decide, hc1 := Block79360.hc11015207, hpExp := Block79360.hpExp1015207, ht := by decide },
  { original := ⟨79546, by norm_num⟩, p := 1015309, hp := Block79360.hp1015309, r := 73277, t := 267601, hrt := by decide, hc1 := Block79360.hc11015309, hpExp := Block79360.hpExp1015309, ht := by decide },
  { original := ⟨79547, by norm_num⟩, p := 1015309, hp := Block79360.hp1015309, r := 733199, t := 644549, hrt := by decide, hc1 := Block79360.hc11015309, hpExp := Block79360.hpExp1015309, ht := by decide },
  { original := ⟨79548, by norm_num⟩, p := 1015309, hp := Block79360.hp1015309, r := 868714, t := 103159, hrt := by decide, hc1 := Block79360.hc11015309, hpExp := Block79360.hpExp1015309, ht := by decide },
  { original := ⟨79549, by norm_num⟩, p := 1015349, hp := Block79360.hp1015349, r := 290164, t := 188436, hrt := by decide, hc1 := Block79360.hc11015349, hpExp := Block79360.hpExp1015349, ht := by decide },
  { original := ⟨79550, by norm_num⟩, p := 1015349, hp := Block79360.hp1015349, r := 799060, t := 425970, hrt := by decide, hc1 := Block79360.hc11015349, hpExp := Block79360.hpExp1015349, ht := by decide },
  { original := ⟨79551, by norm_num⟩, p := 1015349, hp := Block79360.hp1015349, r := 800686, t := 400943, hrt := by decide, hc1 := Block79360.hc11015349, hpExp := Block79360.hpExp1015349, ht := by decide },
  { original := ⟨79552, by norm_num⟩, p := 1015363, hp := Block79360.hp1015363, r := 595866, t := 393783, hrt := by decide, hc1 := Block79360.hc11015363, hpExp := Block79360.hpExp1015363, ht := by decide },
  { original := ⟨79553, by norm_num⟩, p := 1015367, hp := Block79360.hp1015367, r := 974588, t := 674246, hrt := by decide, hc1 := Block79360.hc11015367, hpExp := Block79360.hpExp1015367, ht := by decide },
  { original := ⟨79554, by norm_num⟩, p := 1015369, hp := Block79360.hp1015369, r := 683237, t := 44654, hrt := by decide, hc1 := Block79360.hc11015369, hpExp := Block79360.hpExp1015369, ht := by decide },
  { original := ⟨79555, by norm_num⟩, p := 1015369, hp := Block79360.hp1015369, r := 721456, t := 900469, hrt := by decide, hc1 := Block79360.hc11015369, hpExp := Block79360.hpExp1015369, ht := by decide },
  { original := ⟨79556, by norm_num⟩, p := 1015369, hp := Block79360.hp1015369, r := 962383, t := 70246, hrt := by decide, hc1 := Block79360.hc11015369, hpExp := Block79360.hpExp1015369, ht := by decide },
  { original := ⟨79557, by norm_num⟩, p := 1015403, hp := Block79360.hp1015403, r := 345186, t := 41250, hrt := by decide, hc1 := Block79360.hc11015403, hpExp := Block79360.hpExp1015403, ht := by decide },
  { original := ⟨79558, by norm_num⟩, p := 1015409, hp := Block79360.hp1015409, r := 717103, t := 907387, hrt := by decide, hc1 := Block79360.hc11015409, hpExp := Block79360.hpExp1015409, ht := by decide },
  { original := ⟨79559, by norm_num⟩, p := 1015423, hp := Block79360.hp1015423, r := 427707, t := 942448, hrt := by decide, hc1 := Block79360.hc11015423, hpExp := Block79360.hpExp1015423, ht := by decide },
  { original := ⟨79560, by norm_num⟩, p := 1015433, hp := Block79360.hp1015433, r := 743966, t := 925000, hrt := by decide, hc1 := Block79360.hc11015433, hpExp := Block79360.hpExp1015433, ht := by decide },
  { original := ⟨79561, by norm_num⟩, p := 1015459, hp := Block79360.hp1015459, r := 9913, t := 746140, hrt := by decide, hc1 := Block79360.hc11015459, hpExp := Block79360.hpExp1015459, ht := by decide },
  { original := ⟨79562, by norm_num⟩, p := 1015459, hp := Block79360.hp1015459, r := 153731, t := 289051, hrt := by decide, hc1 := Block79360.hc11015459, hpExp := Block79360.hpExp1015459, ht := by decide },
  { original := ⟨79563, by norm_num⟩, p := 1015459, hp := Block79360.hp1015459, r := 477596, t := 995727, hrt := by decide, hc1 := Block79360.hc11015459, hpExp := Block79360.hpExp1015459, ht := by decide },
  { original := ⟨79564, by norm_num⟩, p := 1015471, hp := Block79360.hp1015471, r := 411939, t := 309537, hrt := by decide, hc1 := Block79360.hc11015471, hpExp := Block79360.hpExp1015471, ht := by decide },
  { original := ⟨79565, by norm_num⟩, p := 1015499, hp := Block79360.hp1015499, r := 345673, t := 686345, hrt := by decide, hc1 := Block79360.hc11015499, hpExp := Block79360.hpExp1015499, ht := by decide },
  { original := ⟨79566, by norm_num⟩, p := 1015501, hp := Block79360.hp1015501, r := 643532, t := 311242, hrt := by decide, hc1 := Block79360.hc11015501, hpExp := Block79360.hpExp1015501, ht := by decide },
  { original := ⟨79567, by norm_num⟩, p := 1015507, hp := Block79360.hp1015507, r := 203261, t := 557132, hrt := by decide, hc1 := Block79360.hc11015507, hpExp := Block79360.hpExp1015507, ht := by decide },
  { original := ⟨79568, by norm_num⟩, p := 1015523, hp := Block79360.hp1015523, r := 543795, t := 121004, hrt := by decide, hc1 := Block79360.hc11015523, hpExp := Block79360.hpExp1015523, ht := by decide },
  { original := ⟨79569, by norm_num⟩, p := 1015523, hp := Block79360.hp1015523, r := 618069, t := 613677, hrt := by decide, hc1 := Block79360.hc11015523, hpExp := Block79360.hpExp1015523, ht := by decide },
  { original := ⟨79570, by norm_num⟩, p := 1015523, hp := Block79360.hp1015523, r := 968968, t := 280842, hrt := by decide, hc1 := Block79360.hc11015523, hpExp := Block79360.hpExp1015523, ht := by decide },
  { original := ⟨79571, by norm_num⟩, p := 1015541, hp := Block79360.hp1015541, r := 288310, t := 775681, hrt := by decide, hc1 := Block79360.hc11015541, hpExp := Block79360.hpExp1015541, ht := by decide },
  { original := ⟨79572, by norm_num⟩, p := 1015541, hp := Block79360.hp1015541, r := 491389, t := 219012, hrt := by decide, hc1 := Block79360.hc11015541, hpExp := Block79360.hpExp1015541, ht := by decide },
  { original := ⟨79573, by norm_num⟩, p := 1015541, hp := Block79360.hp1015541, r := 566531, t := 20848, hrt := by decide, hc1 := Block79360.hc11015541, hpExp := Block79360.hpExp1015541, ht := by decide },
  { original := ⟨79574, by norm_num⟩, p := 1015549, hp := Block79360.hp1015549, r := 567661, t := 373815, hrt := by decide, hc1 := Block79360.hc11015549, hpExp := Block79360.hpExp1015549, ht := by decide },
  { original := ⟨79575, by norm_num⟩, p := 1015559, hp := Block79360.hp1015559, r := 290174, t := 938881, hrt := by decide, hc1 := Block79360.hc11015559, hpExp := Block79360.hpExp1015559, ht := by decide },
  { original := ⟨79576, by norm_num⟩, p := 1015571, hp := Block79360.hp1015571, r := 645236, t := 387697, hrt := by decide, hc1 := Block79360.hc11015571, hpExp := Block79360.hpExp1015571, ht := by decide },
  { original := ⟨79577, by norm_num⟩, p := 1015601, hp := Block79360.hp1015601, r := 605630, t := 729758, hrt := by decide, hc1 := Block79360.hc11015601, hpExp := Block79360.hpExp1015601, ht := by decide },
  { original := ⟨79578, by norm_num⟩, p := 1015627, hp := Block79360.hp1015627, r := 374729, t := 803556, hrt := by decide, hc1 := Block79360.hc11015627, hpExp := Block79360.hpExp1015627, ht := by decide },
  { original := ⟨79579, by norm_num⟩, p := 1015661, hp := Block79360.hp1015661, r := 475358, t := 884054, hrt := by decide, hc1 := Block79360.hc11015661, hpExp := Block79360.hpExp1015661, ht := by decide },
  { original := ⟨79580, by norm_num⟩, p := 1015691, hp := Block79360.hp1015691, r := 102543, t := 875333, hrt := by decide, hc1 := Block79360.hc11015691, hpExp := Block79360.hpExp1015691, ht := by decide },
  { original := ⟨79581, by norm_num⟩, p := 1015697, hp := Block79360.hp1015697, r := 995022, t := 156075, hrt := by decide, hc1 := Block79360.hc11015697, hpExp := Block79360.hpExp1015697, ht := by decide },
  { original := ⟨79582, by norm_num⟩, p := 1015709, hp := Block79360.hp1015709, r := 24047, t := 655082, hrt := by decide, hc1 := Block79360.hc11015709, hpExp := Block79360.hpExp1015709, ht := by decide },
  { original := ⟨79583, by norm_num⟩, p := 1015723, hp := Block79360.hp1015723, r := 540420, t := 89997, hrt := by decide, hc1 := Block79360.hc11015723, hpExp := Block79360.hpExp1015723, ht := by decide },
  { original := ⟨79584, by norm_num⟩, p := 1015739, hp := Block79360.hp1015739, r := 59990, t := 470726, hrt := by decide, hc1 := Block79360.hc11015739, hpExp := Block79360.hpExp1015739, ht := by decide },
  { original := ⟨79585, by norm_num⟩, p := 1015747, hp := Block79360.hp1015747, r := 455238, t := 26022, hrt := by decide, hc1 := Block79360.hc11015747, hpExp := Block79360.hpExp1015747, ht := by decide },
  { original := ⟨79586, by norm_num⟩, p := 1015813, hp := Block79360.hp1015813, r := 464912, t := 642425, hrt := by decide, hc1 := Block79360.hc11015813, hpExp := Block79360.hpExp1015813, ht := by decide },
  { original := ⟨79587, by norm_num⟩, p := 1015813, hp := Block79360.hp1015813, r := 582467, t := 29833, hrt := by decide, hc1 := Block79360.hc11015813, hpExp := Block79360.hpExp1015813, ht := by decide },
  { original := ⟨79588, by norm_num⟩, p := 1015813, hp := Block79360.hp1015813, r := 584597, t := 343555, hrt := by decide, hc1 := Block79360.hc11015813, hpExp := Block79360.hpExp1015813, ht := by decide },
  { original := ⟨79589, by norm_num⟩, p := 1015829, hp := Block79360.hp1015829, r := 288981, t := 979393, hrt := by decide, hc1 := Block79360.hc11015829, hpExp := Block79360.hpExp1015829, ht := by decide },
  { original := ⟨79590, by norm_num⟩, p := 1015843, hp := Block79360.hp1015843, r := 721649, t := 82626, hrt := by decide, hc1 := Block79360.hc11015843, hpExp := Block79360.hpExp1015843, ht := by decide },
  { original := ⟨79591, by norm_num⟩, p := 1015871, hp := Block79360.hp1015871, r := 803788, t := 301378, hrt := by decide, hc1 := Block79360.hc11015871, hpExp := Block79360.hpExp1015871, ht := by decide },
  { original := ⟨79592, by norm_num⟩, p := 1015877, hp := Block79360.hp1015877, r := 657972, t := 814972, hrt := by decide, hc1 := Block79360.hc11015877, hpExp := Block79360.hpExp1015877, ht := by decide },
  { original := ⟨79593, by norm_num⟩, p := 1015891, hp := Block79360.hp1015891, r := 336216, t := 200157, hrt := by decide, hc1 := Block79360.hc11015891, hpExp := Block79360.hpExp1015891, ht := by decide },
  { original := ⟨79594, by norm_num⟩, p := 1015907, hp := Block79360.hp1015907, r := 974809, t := 353909, hrt := by decide, hc1 := Block79360.hc11015907, hpExp := Block79360.hpExp1015907, ht := by decide },
  { original := ⟨79595, by norm_num⟩, p := 1015913, hp := Block79360.hp1015913, r := 562940, t := 379503, hrt := by decide, hc1 := Block79360.hc11015913, hpExp := Block79360.hpExp1015913, ht := by decide },
  { original := ⟨79596, by norm_num⟩, p := 1015919, hp := Block79360.hp1015919, r := 264272, t := 407563, hrt := by decide, hc1 := Block79360.hc11015919, hpExp := Block79360.hpExp1015919, ht := by decide },
  { original := ⟨79597, by norm_num⟩, p := 1015919, hp := Block79360.hp1015919, r := 518274, t := 369055, hrt := by decide, hc1 := Block79360.hc11015919, hpExp := Block79360.hpExp1015919, ht := by decide },
  { original := ⟨79598, by norm_num⟩, p := 1015919, hp := Block79360.hp1015919, r := 588169, t := 239301, hrt := by decide, hc1 := Block79360.hc11015919, hpExp := Block79360.hpExp1015919, ht := by decide },
  { original := ⟨79599, by norm_num⟩, p := 1015967, hp := Block79360.hp1015967, r := 123333, t := 292908, hrt := by decide, hc1 := Block79360.hc11015967, hpExp := Block79360.hpExp1015967, ht := by decide },
  { original := ⟨79600, by norm_num⟩, p := 1015981, hp := Block79360.hp1015981, r := 172253, t := 1010451, hrt := by decide, hc1 := Block79360.hc11015981, hpExp := Block79360.hpExp1015981, ht := by decide },
  { original := ⟨79601, by norm_num⟩, p := 1015981, hp := Block79360.hp1015981, r := 225974, t := 292495, hrt := by decide, hc1 := Block79360.hc11015981, hpExp := Block79360.hpExp1015981, ht := by decide },
  { original := ⟨79602, by norm_num⟩, p := 1015981, hp := Block79360.hp1015981, r := 995636, t := 729016, hrt := by decide, hc1 := Block79360.hc11015981, hpExp := Block79360.hpExp1015981, ht := by decide },
  { original := ⟨79603, by norm_num⟩, p := 1016009, hp := Block79360.hp1016009, r := 582468, t := 8616, hrt := by decide, hc1 := Block79360.hc11016009, hpExp := Block79360.hpExp1016009, ht := by decide },
  { original := ⟨79604, by norm_num⟩, p := 1016023, hp := Block79360.hp1016023, r := 112954, t := 539346, hrt := by decide, hc1 := Block79360.hc11016023, hpExp := Block79360.hpExp1016023, ht := by decide },
  { original := ⟨79605, by norm_num⟩, p := 1016023, hp := Block79360.hp1016023, r := 391861, t := 894680, hrt := by decide, hc1 := Block79360.hc11016023, hpExp := Block79360.hpExp1016023, ht := by decide },
  { original := ⟨79606, by norm_num⟩, p := 1016023, hp := Block79360.hp1016023, r := 916672, t := 598020, hrt := by decide, hc1 := Block79360.hc11016023, hpExp := Block79360.hpExp1016023, ht := by decide },
  { original := ⟨79607, by norm_num⟩, p := 1016027, hp := Block79360.hp1016027, r := 605464, t := 423033, hrt := by decide, hc1 := Block79360.hc11016027, hpExp := Block79360.hpExp1016027, ht := by decide },
  { original := ⟨79608, by norm_num⟩, p := 1016053, hp := Block79360.hp1016053, r := 1009819, t := 760672, hrt := by decide, hc1 := Block79360.hc11016053, hpExp := Block79360.hpExp1016053, ht := by decide },
  { original := ⟨79609, by norm_num⟩, p := 1016083, hp := Block79360.hp1016083, r := 431314, t := 969092, hrt := by decide, hc1 := Block79360.hc11016083, hpExp := Block79360.hpExp1016083, ht := by decide },
  { original := ⟨79610, by norm_num⟩, p := 1016089, hp := Block79360.hp1016089, r := 2763, t := 552628, hrt := by decide, hc1 := Block79360.hc11016089, hpExp := Block79360.hpExp1016089, ht := by decide },
  { original := ⟨79611, by norm_num⟩, p := 1016123, hp := Block79360.hp1016123, r := 980780, t := 565742, hrt := by decide, hc1 := Block79360.hc11016123, hpExp := Block79360.hpExp1016123, ht := by decide },
  { original := ⟨79612, by norm_num⟩, p := 1016137, hp := Block79360.hp1016137, r := 24982, t := 767001, hrt := by decide, hc1 := Block79360.hc11016137, hpExp := Block79360.hpExp1016137, ht := by decide },
  { original := ⟨79613, by norm_num⟩, p := 1016137, hp := Block79360.hp1016137, r := 598868, t := 880940, hrt := by decide, hc1 := Block79360.hc11016137, hpExp := Block79360.hpExp1016137, ht := by decide },
  { original := ⟨79614, by norm_num⟩, p := 1016137, hp := Block79360.hp1016137, r := 682790, t := 384333, hrt := by decide, hc1 := Block79360.hc11016137, hpExp := Block79360.hpExp1016137, ht := by decide },
  { original := ⟨79615, by norm_num⟩, p := 1016143, hp := Block79360.hp1016143, r := 312190, t := 28189, hrt := by decide, hc1 := Block79360.hc11016143, hpExp := Block79360.hpExp1016143, ht := by decide },
  { original := ⟨79616, by norm_num⟩, p := 1016143, hp := Block79360.hp1016143, r := 674271, t := 641670, hrt := by decide, hc1 := Block79360.hc11016143, hpExp := Block79360.hpExp1016143, ht := by decide },
  { original := ⟨79617, by norm_num⟩, p := 1016143, hp := Block79360.hp1016143, r := 960293, t := 346284, hrt := by decide, hc1 := Block79360.hc11016143, hpExp := Block79360.hpExp1016143, ht := by decide },
  { original := ⟨79618, by norm_num⟩, p := 1016153, hp := Block79360.hp1016153, r := 320227, t := 910544, hrt := by decide, hc1 := Block79360.hc11016153, hpExp := Block79360.hpExp1016153, ht := by decide },
  { original := ⟨79619, by norm_num⟩, p := 1016159, hp := Block79360.hp1016159, r := 792356, t := 903556, hrt := by decide, hc1 := Block79360.hc11016159, hpExp := Block79360.hpExp1016159, ht := by decide },
  { original := ⟨79620, by norm_num⟩, p := 1016201, hp := Block79360.hp1016201, r := 332518, t := 742368, hrt := by decide, hc1 := Block79360.hc11016201, hpExp := Block79360.hpExp1016201, ht := by decide },
  { original := ⟨79621, by norm_num⟩, p := 1016203, hp := Block79360.hp1016203, r := 369193, t := 561532, hrt := by decide, hc1 := Block79360.hc11016203, hpExp := Block79360.hpExp1016203, ht := by decide },
  { original := ⟨79622, by norm_num⟩, p := 1016221, hp := Block79360.hp1016221, r := 90379, t := 738847, hrt := by decide, hc1 := Block79360.hc11016221, hpExp := Block79360.hpExp1016221, ht := by decide },
  { original := ⟨79623, by norm_num⟩, p := 1016263, hp := Block79360.hp1016263, r := 159283, t := 754207, hrt := by decide, hc1 := Block79360.hc11016263, hpExp := Block79360.hpExp1016263, ht := by decide },
  { original := ⟨79624, by norm_num⟩, p := 1016303, hp := Block79360.hp1016303, r := 47604, t := 265747, hrt := by decide, hc1 := Block79360.hc11016303, hpExp := Block79360.hpExp1016303, ht := by decide },
  { original := ⟨79625, by norm_num⟩, p := 1016339, hp := Block79360.hp1016339, r := 15639, t := 936045, hrt := by decide, hc1 := Block79360.hc11016339, hpExp := Block79360.hpExp1016339, ht := by decide },
  { original := ⟨79626, by norm_num⟩, p := 1016339, hp := Block79360.hp1016339, r := 321019, t := 476631, hrt := by decide, hc1 := Block79360.hc11016339, hpExp := Block79360.hpExp1016339, ht := by decide },
  { original := ⟨79627, by norm_num⟩, p := 1016339, hp := Block79360.hp1016339, r := 908246, t := 620002, hrt := by decide, hc1 := Block79360.hc11016339, hpExp := Block79360.hpExp1016339, ht := by decide },
  { original := ⟨79628, by norm_num⟩, p := 1016341, hp := Block79360.hp1016341, r := 968756, t := 813607, hrt := by decide, hc1 := Block79360.hc11016341, hpExp := Block79360.hpExp1016341, ht := by decide },
  { original := ⟨79629, by norm_num⟩, p := 1016357, hp := Block79360.hp1016357, r := 561827, t := 615347, hrt := by decide, hc1 := Block79360.hc11016357, hpExp := Block79360.hpExp1016357, ht := by decide },
  { original := ⟨79630, by norm_num⟩, p := 1016359, hp := Block79360.hp1016359, r := 136419, t := 502792, hrt := by decide, hc1 := Block79360.hc11016359, hpExp := Block79360.hpExp1016359, ht := by decide },
  { original := ⟨79631, by norm_num⟩, p := 1016371, hp := Block79360.hp1016371, r := 305624, t := 245835, hrt := by decide, hc1 := Block79360.hc11016371, hpExp := Block79360.hpExp1016371, ht := by decide },
  { original := ⟨79632, by norm_num⟩, p := 1016399, hp := Block79360.hp1016399, r := 726548, t := 30515, hrt := by decide, hc1 := Block79360.hc11016399, hpExp := Block79360.hpExp1016399, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime79360 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert79360 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert79360_original : CertSeq 79360 cert79360 := by intro i; fin_cases i <;> rfl

theorem cert79360_rawRoot (i : Fin 256) : rawEval (cert79360 i).p (cert79360 i).r = 0 := by
  exact cert_rawRoot (cert79360 i)

@[simp] theorem prime79360_absNorm (i : Fin 256) :
    (prime79360 i).asIdeal.absNorm = (cert79360 i).p := by
  simp [prime79360]

@[simp] theorem prime79360_inertiaDeg (i : Fin 256) :
    (prime79360 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime79360]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert79360_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert79360_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79360_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79360_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
