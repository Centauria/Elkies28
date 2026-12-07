import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block40704
theorem hp490627 : Nat.Prime 490627 := by norm_num
theorem hc1490627 : (K28Cubic.c1 : ZMod 490627) ≠ 0 := by decide
theorem hpExp490627 : ¬ 490627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490643 : Nat.Prime 490643 := by norm_num
theorem hc1490643 : (K28Cubic.c1 : ZMod 490643) ≠ 0 := by decide
theorem hpExp490643 : ¬ 490643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490661 : Nat.Prime 490661 := by norm_num
theorem hc1490661 : (K28Cubic.c1 : ZMod 490661) ≠ 0 := by decide
theorem hpExp490661 : ¬ 490661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490663 : Nat.Prime 490663 := by norm_num
theorem hc1490663 : (K28Cubic.c1 : ZMod 490663) ≠ 0 := by decide
theorem hpExp490663 : ¬ 490663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490697 : Nat.Prime 490697 := by norm_num
theorem hc1490697 : (K28Cubic.c1 : ZMod 490697) ≠ 0 := by decide
theorem hpExp490697 : ¬ 490697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490733 : Nat.Prime 490733 := by norm_num
theorem hc1490733 : (K28Cubic.c1 : ZMod 490733) ≠ 0 := by decide
theorem hpExp490733 : ¬ 490733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490769 : Nat.Prime 490769 := by norm_num
theorem hc1490769 : (K28Cubic.c1 : ZMod 490769) ≠ 0 := by decide
theorem hpExp490769 : ¬ 490769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490783 : Nat.Prime 490783 := by norm_num
theorem hc1490783 : (K28Cubic.c1 : ZMod 490783) ≠ 0 := by decide
theorem hpExp490783 : ¬ 490783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490829 : Nat.Prime 490829 := by norm_num
theorem hc1490829 : (K28Cubic.c1 : ZMod 490829) ≠ 0 := by decide
theorem hpExp490829 : ¬ 490829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490837 : Nat.Prime 490837 := by norm_num
theorem hc1490837 : (K28Cubic.c1 : ZMod 490837) ≠ 0 := by decide
theorem hpExp490837 : ¬ 490837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490859 : Nat.Prime 490859 := by norm_num
theorem hc1490859 : (K28Cubic.c1 : ZMod 490859) ≠ 0 := by decide
theorem hpExp490859 : ¬ 490859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490891 : Nat.Prime 490891 := by norm_num
theorem hc1490891 : (K28Cubic.c1 : ZMod 490891) ≠ 0 := by decide
theorem hpExp490891 : ¬ 490891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490913 : Nat.Prime 490913 := by norm_num
theorem hc1490913 : (K28Cubic.c1 : ZMod 490913) ≠ 0 := by decide
theorem hpExp490913 : ¬ 490913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490921 : Nat.Prime 490921 := by norm_num
theorem hc1490921 : (K28Cubic.c1 : ZMod 490921) ≠ 0 := by decide
theorem hpExp490921 : ¬ 490921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490927 : Nat.Prime 490927 := by norm_num
theorem hc1490927 : (K28Cubic.c1 : ZMod 490927) ≠ 0 := by decide
theorem hpExp490927 : ¬ 490927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490949 : Nat.Prime 490949 := by norm_num
theorem hc1490949 : (K28Cubic.c1 : ZMod 490949) ≠ 0 := by decide
theorem hpExp490949 : ¬ 490949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490951 : Nat.Prime 490951 := by norm_num
theorem hc1490951 : (K28Cubic.c1 : ZMod 490951) ≠ 0 := by decide
theorem hpExp490951 : ¬ 490951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490957 : Nat.Prime 490957 := by norm_num
theorem hc1490957 : (K28Cubic.c1 : ZMod 490957) ≠ 0 := by decide
theorem hpExp490957 : ¬ 490957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490967 : Nat.Prime 490967 := by norm_num
theorem hc1490967 : (K28Cubic.c1 : ZMod 490967) ≠ 0 := by decide
theorem hpExp490967 : ¬ 490967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp490993 : Nat.Prime 490993 := by norm_num
theorem hc1490993 : (K28Cubic.c1 : ZMod 490993) ≠ 0 := by decide
theorem hpExp490993 : ¬ 490993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 490993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491039 : Nat.Prime 491039 := by norm_num
theorem hc1491039 : (K28Cubic.c1 : ZMod 491039) ≠ 0 := by decide
theorem hpExp491039 : ¬ 491039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491041 : Nat.Prime 491041 := by norm_num
theorem hc1491041 : (K28Cubic.c1 : ZMod 491041) ≠ 0 := by decide
theorem hpExp491041 : ¬ 491041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491081 : Nat.Prime 491081 := by norm_num
theorem hc1491081 : (K28Cubic.c1 : ZMod 491081) ≠ 0 := by decide
theorem hpExp491081 : ¬ 491081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491083 : Nat.Prime 491083 := by norm_num
theorem hc1491083 : (K28Cubic.c1 : ZMod 491083) ≠ 0 := by decide
theorem hpExp491083 : ¬ 491083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491129 : Nat.Prime 491129 := by norm_num
theorem hc1491129 : (K28Cubic.c1 : ZMod 491129) ≠ 0 := by decide
theorem hpExp491129 : ¬ 491129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491167 : Nat.Prime 491167 := by norm_num
theorem hc1491167 : (K28Cubic.c1 : ZMod 491167) ≠ 0 := by decide
theorem hpExp491167 : ¬ 491167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491171 : Nat.Prime 491171 := by norm_num
theorem hc1491171 : (K28Cubic.c1 : ZMod 491171) ≠ 0 := by decide
theorem hpExp491171 : ¬ 491171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491201 : Nat.Prime 491201 := by norm_num
theorem hc1491201 : (K28Cubic.c1 : ZMod 491201) ≠ 0 := by decide
theorem hpExp491201 : ¬ 491201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491219 : Nat.Prime 491219 := by norm_num
theorem hc1491219 : (K28Cubic.c1 : ZMod 491219) ≠ 0 := by decide
theorem hpExp491219 : ¬ 491219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491279 : Nat.Prime 491279 := by norm_num
theorem hc1491279 : (K28Cubic.c1 : ZMod 491279) ≠ 0 := by decide
theorem hpExp491279 : ¬ 491279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491297 : Nat.Prime 491297 := by norm_num
theorem hc1491297 : (K28Cubic.c1 : ZMod 491297) ≠ 0 := by decide
theorem hpExp491297 : ¬ 491297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491327 : Nat.Prime 491327 := by norm_num
theorem hc1491327 : (K28Cubic.c1 : ZMod 491327) ≠ 0 := by decide
theorem hpExp491327 : ¬ 491327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491341 : Nat.Prime 491341 := by norm_num
theorem hc1491341 : (K28Cubic.c1 : ZMod 491341) ≠ 0 := by decide
theorem hpExp491341 : ¬ 491341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491357 : Nat.Prime 491357 := by norm_num
theorem hc1491357 : (K28Cubic.c1 : ZMod 491357) ≠ 0 := by decide
theorem hpExp491357 : ¬ 491357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491371 : Nat.Prime 491371 := by norm_num
theorem hc1491371 : (K28Cubic.c1 : ZMod 491371) ≠ 0 := by decide
theorem hpExp491371 : ¬ 491371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491377 : Nat.Prime 491377 := by norm_num
theorem hc1491377 : (K28Cubic.c1 : ZMod 491377) ≠ 0 := by decide
theorem hpExp491377 : ¬ 491377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491423 : Nat.Prime 491423 := by norm_num
theorem hc1491423 : (K28Cubic.c1 : ZMod 491423) ≠ 0 := by decide
theorem hpExp491423 : ¬ 491423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491461 : Nat.Prime 491461 := by norm_num
theorem hc1491461 : (K28Cubic.c1 : ZMod 491461) ≠ 0 := by decide
theorem hpExp491461 : ¬ 491461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491483 : Nat.Prime 491483 := by norm_num
theorem hc1491483 : (K28Cubic.c1 : ZMod 491483) ≠ 0 := by decide
theorem hpExp491483 : ¬ 491483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491489 : Nat.Prime 491489 := by norm_num
theorem hc1491489 : (K28Cubic.c1 : ZMod 491489) ≠ 0 := by decide
theorem hpExp491489 : ¬ 491489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491497 : Nat.Prime 491497 := by norm_num
theorem hc1491497 : (K28Cubic.c1 : ZMod 491497) ≠ 0 := by decide
theorem hpExp491497 : ¬ 491497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491501 : Nat.Prime 491501 := by norm_num
theorem hc1491501 : (K28Cubic.c1 : ZMod 491501) ≠ 0 := by decide
theorem hpExp491501 : ¬ 491501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491503 : Nat.Prime 491503 := by norm_num
theorem hc1491503 : (K28Cubic.c1 : ZMod 491503) ≠ 0 := by decide
theorem hpExp491503 : ¬ 491503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491527 : Nat.Prime 491527 := by norm_num
theorem hc1491527 : (K28Cubic.c1 : ZMod 491527) ≠ 0 := by decide
theorem hpExp491527 : ¬ 491527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491531 : Nat.Prime 491531 := by norm_num
theorem hc1491531 : (K28Cubic.c1 : ZMod 491531) ≠ 0 := by decide
theorem hpExp491531 : ¬ 491531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491537 : Nat.Prime 491537 := by norm_num
theorem hc1491537 : (K28Cubic.c1 : ZMod 491537) ≠ 0 := by decide
theorem hpExp491537 : ¬ 491537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491539 : Nat.Prime 491539 := by norm_num
theorem hc1491539 : (K28Cubic.c1 : ZMod 491539) ≠ 0 := by decide
theorem hpExp491539 : ¬ 491539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491591 : Nat.Prime 491591 := by norm_num
theorem hc1491591 : (K28Cubic.c1 : ZMod 491591) ≠ 0 := by decide
theorem hpExp491591 : ¬ 491591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491593 : Nat.Prime 491593 := by norm_num
theorem hc1491593 : (K28Cubic.c1 : ZMod 491593) ≠ 0 := by decide
theorem hpExp491593 : ¬ 491593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491611 : Nat.Prime 491611 := by norm_num
theorem hc1491611 : (K28Cubic.c1 : ZMod 491611) ≠ 0 := by decide
theorem hpExp491611 : ¬ 491611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491627 : Nat.Prime 491627 := by norm_num
theorem hc1491627 : (K28Cubic.c1 : ZMod 491627) ≠ 0 := by decide
theorem hpExp491627 : ¬ 491627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491633 : Nat.Prime 491633 := by norm_num
theorem hc1491633 : (K28Cubic.c1 : ZMod 491633) ≠ 0 := by decide
theorem hpExp491633 : ¬ 491633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491653 : Nat.Prime 491653 := by norm_num
theorem hc1491653 : (K28Cubic.c1 : ZMod 491653) ≠ 0 := by decide
theorem hpExp491653 : ¬ 491653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491707 : Nat.Prime 491707 := by norm_num
theorem hc1491707 : (K28Cubic.c1 : ZMod 491707) ≠ 0 := by decide
theorem hpExp491707 : ¬ 491707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491719 : Nat.Prime 491719 := by norm_num
theorem hc1491719 : (K28Cubic.c1 : ZMod 491719) ≠ 0 := by decide
theorem hpExp491719 : ¬ 491719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491737 : Nat.Prime 491737 := by norm_num
theorem hc1491737 : (K28Cubic.c1 : ZMod 491737) ≠ 0 := by decide
theorem hpExp491737 : ¬ 491737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491773 : Nat.Prime 491773 := by norm_num
theorem hc1491773 : (K28Cubic.c1 : ZMod 491773) ≠ 0 := by decide
theorem hpExp491773 : ¬ 491773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491797 : Nat.Prime 491797 := by norm_num
theorem hc1491797 : (K28Cubic.c1 : ZMod 491797) ≠ 0 := by decide
theorem hpExp491797 : ¬ 491797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491819 : Nat.Prime 491819 := by norm_num
theorem hc1491819 : (K28Cubic.c1 : ZMod 491819) ≠ 0 := by decide
theorem hpExp491819 : ¬ 491819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491833 : Nat.Prime 491833 := by norm_num
theorem hc1491833 : (K28Cubic.c1 : ZMod 491833) ≠ 0 := by decide
theorem hpExp491833 : ¬ 491833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491837 : Nat.Prime 491837 := by norm_num
theorem hc1491837 : (K28Cubic.c1 : ZMod 491837) ≠ 0 := by decide
theorem hpExp491837 : ¬ 491837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491857 : Nat.Prime 491857 := by norm_num
theorem hc1491857 : (K28Cubic.c1 : ZMod 491857) ≠ 0 := by decide
theorem hpExp491857 : ¬ 491857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491867 : Nat.Prime 491867 := by norm_num
theorem hc1491867 : (K28Cubic.c1 : ZMod 491867) ≠ 0 := by decide
theorem hpExp491867 : ¬ 491867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491923 : Nat.Prime 491923 := by norm_num
theorem hc1491923 : (K28Cubic.c1 : ZMod 491923) ≠ 0 := by decide
theorem hpExp491923 : ¬ 491923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491951 : Nat.Prime 491951 := by norm_num
theorem hc1491951 : (K28Cubic.c1 : ZMod 491951) ≠ 0 := by decide
theorem hpExp491951 : ¬ 491951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp491983 : Nat.Prime 491983 := by norm_num
theorem hc1491983 : (K28Cubic.c1 : ZMod 491983) ≠ 0 := by decide
theorem hpExp491983 : ¬ 491983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492007 : Nat.Prime 492007 := by norm_num
theorem hc1492007 : (K28Cubic.c1 : ZMod 492007) ≠ 0 := by decide
theorem hpExp492007 : ¬ 492007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492017 : Nat.Prime 492017 := by norm_num
theorem hc1492017 : (K28Cubic.c1 : ZMod 492017) ≠ 0 := by decide
theorem hpExp492017 : ¬ 492017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492029 : Nat.Prime 492029 := by norm_num
theorem hc1492029 : (K28Cubic.c1 : ZMod 492029) ≠ 0 := by decide
theorem hpExp492029 : ¬ 492029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492047 : Nat.Prime 492047 := by norm_num
theorem hc1492047 : (K28Cubic.c1 : ZMod 492047) ≠ 0 := by decide
theorem hpExp492047 : ¬ 492047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492059 : Nat.Prime 492059 := by norm_num
theorem hc1492059 : (K28Cubic.c1 : ZMod 492059) ≠ 0 := by decide
theorem hpExp492059 : ¬ 492059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492061 : Nat.Prime 492061 := by norm_num
theorem hc1492061 : (K28Cubic.c1 : ZMod 492061) ≠ 0 := by decide
theorem hpExp492061 : ¬ 492061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492077 : Nat.Prime 492077 := by norm_num
theorem hc1492077 : (K28Cubic.c1 : ZMod 492077) ≠ 0 := by decide
theorem hpExp492077 : ¬ 492077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492113 : Nat.Prime 492113 := by norm_num
theorem hc1492113 : (K28Cubic.c1 : ZMod 492113) ≠ 0 := by decide
theorem hpExp492113 : ¬ 492113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492227 : Nat.Prime 492227 := by norm_num
theorem hc1492227 : (K28Cubic.c1 : ZMod 492227) ≠ 0 := by decide
theorem hpExp492227 : ¬ 492227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492257 : Nat.Prime 492257 := by norm_num
theorem hc1492257 : (K28Cubic.c1 : ZMod 492257) ≠ 0 := by decide
theorem hpExp492257 : ¬ 492257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492281 : Nat.Prime 492281 := by norm_num
theorem hc1492281 : (K28Cubic.c1 : ZMod 492281) ≠ 0 := by decide
theorem hpExp492281 : ¬ 492281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492293 : Nat.Prime 492293 := by norm_num
theorem hc1492293 : (K28Cubic.c1 : ZMod 492293) ≠ 0 := by decide
theorem hpExp492293 : ¬ 492293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492377 : Nat.Prime 492377 := by norm_num
theorem hc1492377 : (K28Cubic.c1 : ZMod 492377) ≠ 0 := by decide
theorem hpExp492377 : ¬ 492377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492389 : Nat.Prime 492389 := by norm_num
theorem hc1492389 : (K28Cubic.c1 : ZMod 492389) ≠ 0 := by decide
theorem hpExp492389 : ¬ 492389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492397 : Nat.Prime 492397 := by norm_num
theorem hc1492397 : (K28Cubic.c1 : ZMod 492397) ≠ 0 := by decide
theorem hpExp492397 : ¬ 492397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492403 : Nat.Prime 492403 := by norm_num
theorem hc1492403 : (K28Cubic.c1 : ZMod 492403) ≠ 0 := by decide
theorem hpExp492403 : ¬ 492403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492409 : Nat.Prime 492409 := by norm_num
theorem hc1492409 : (K28Cubic.c1 : ZMod 492409) ≠ 0 := by decide
theorem hpExp492409 : ¬ 492409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492413 : Nat.Prime 492413 := by norm_num
theorem hc1492413 : (K28Cubic.c1 : ZMod 492413) ≠ 0 := by decide
theorem hpExp492413 : ¬ 492413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492431 : Nat.Prime 492431 := by norm_num
theorem hc1492431 : (K28Cubic.c1 : ZMod 492431) ≠ 0 := by decide
theorem hpExp492431 : ¬ 492431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492463 : Nat.Prime 492463 := by norm_num
theorem hc1492463 : (K28Cubic.c1 : ZMod 492463) ≠ 0 := by decide
theorem hpExp492463 : ¬ 492463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492467 : Nat.Prime 492467 := by norm_num
theorem hc1492467 : (K28Cubic.c1 : ZMod 492467) ≠ 0 := by decide
theorem hpExp492467 : ¬ 492467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492491 : Nat.Prime 492491 := by norm_num
theorem hc1492491 : (K28Cubic.c1 : ZMod 492491) ≠ 0 := by decide
theorem hpExp492491 : ¬ 492491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492511 : Nat.Prime 492511 := by norm_num
theorem hc1492511 : (K28Cubic.c1 : ZMod 492511) ≠ 0 := by decide
theorem hpExp492511 : ¬ 492511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492601 : Nat.Prime 492601 := by norm_num
theorem hc1492601 : (K28Cubic.c1 : ZMod 492601) ≠ 0 := by decide
theorem hpExp492601 : ¬ 492601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492617 : Nat.Prime 492617 := by norm_num
theorem hc1492617 : (K28Cubic.c1 : ZMod 492617) ≠ 0 := by decide
theorem hpExp492617 : ¬ 492617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492619 : Nat.Prime 492619 := by norm_num
theorem hc1492619 : (K28Cubic.c1 : ZMod 492619) ≠ 0 := by decide
theorem hpExp492619 : ¬ 492619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492629 : Nat.Prime 492629 := by norm_num
theorem hc1492629 : (K28Cubic.c1 : ZMod 492629) ≠ 0 := by decide
theorem hpExp492629 : ¬ 492629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492641 : Nat.Prime 492641 := by norm_num
theorem hc1492641 : (K28Cubic.c1 : ZMod 492641) ≠ 0 := by decide
theorem hpExp492641 : ¬ 492641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492671 : Nat.Prime 492671 := by norm_num
theorem hc1492671 : (K28Cubic.c1 : ZMod 492671) ≠ 0 := by decide
theorem hpExp492671 : ¬ 492671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492673 : Nat.Prime 492673 := by norm_num
theorem hc1492673 : (K28Cubic.c1 : ZMod 492673) ≠ 0 := by decide
theorem hpExp492673 : ¬ 492673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492707 : Nat.Prime 492707 := by norm_num
theorem hc1492707 : (K28Cubic.c1 : ZMod 492707) ≠ 0 := by decide
theorem hpExp492707 : ¬ 492707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492721 : Nat.Prime 492721 := by norm_num
theorem hc1492721 : (K28Cubic.c1 : ZMod 492721) ≠ 0 := by decide
theorem hpExp492721 : ¬ 492721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492731 : Nat.Prime 492731 := by norm_num
theorem hc1492731 : (K28Cubic.c1 : ZMod 492731) ≠ 0 := by decide
theorem hpExp492731 : ¬ 492731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492763 : Nat.Prime 492763 := by norm_num
theorem hc1492763 : (K28Cubic.c1 : ZMod 492763) ≠ 0 := by decide
theorem hpExp492763 : ¬ 492763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492769 : Nat.Prime 492769 := by norm_num
theorem hc1492769 : (K28Cubic.c1 : ZMod 492769) ≠ 0 := by decide
theorem hpExp492769 : ¬ 492769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492781 : Nat.Prime 492781 := by norm_num
theorem hc1492781 : (K28Cubic.c1 : ZMod 492781) ≠ 0 := by decide
theorem hpExp492781 : ¬ 492781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492799 : Nat.Prime 492799 := by norm_num
theorem hc1492799 : (K28Cubic.c1 : ZMod 492799) ≠ 0 := by decide
theorem hpExp492799 : ¬ 492799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492853 : Nat.Prime 492853 := by norm_num
theorem hc1492853 : (K28Cubic.c1 : ZMod 492853) ≠ 0 := by decide
theorem hpExp492853 : ¬ 492853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492871 : Nat.Prime 492871 := by norm_num
theorem hc1492871 : (K28Cubic.c1 : ZMod 492871) ≠ 0 := by decide
theorem hpExp492871 : ¬ 492871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492883 : Nat.Prime 492883 := by norm_num
theorem hc1492883 : (K28Cubic.c1 : ZMod 492883) ≠ 0 := by decide
theorem hpExp492883 : ¬ 492883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp492911 : Nat.Prime 492911 := by norm_num
theorem hc1492911 : (K28Cubic.c1 : ZMod 492911) ≠ 0 := by decide
theorem hpExp492911 : ¬ 492911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 492911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493001 : Nat.Prime 493001 := by norm_num
theorem hc1493001 : (K28Cubic.c1 : ZMod 493001) ≠ 0 := by decide
theorem hpExp493001 : ¬ 493001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493013 : Nat.Prime 493013 := by norm_num
theorem hc1493013 : (K28Cubic.c1 : ZMod 493013) ≠ 0 := by decide
theorem hpExp493013 : ¬ 493013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493027 : Nat.Prime 493027 := by norm_num
theorem hc1493027 : (K28Cubic.c1 : ZMod 493027) ≠ 0 := by decide
theorem hpExp493027 : ¬ 493027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493049 : Nat.Prime 493049 := by norm_num
theorem hc1493049 : (K28Cubic.c1 : ZMod 493049) ≠ 0 := by decide
theorem hpExp493049 : ¬ 493049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493067 : Nat.Prime 493067 := by norm_num
theorem hc1493067 : (K28Cubic.c1 : ZMod 493067) ≠ 0 := by decide
theorem hpExp493067 : ¬ 493067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493093 : Nat.Prime 493093 := by norm_num
theorem hc1493093 : (K28Cubic.c1 : ZMod 493093) ≠ 0 := by decide
theorem hpExp493093 : ¬ 493093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493109 : Nat.Prime 493109 := by norm_num
theorem hc1493109 : (K28Cubic.c1 : ZMod 493109) ≠ 0 := by decide
theorem hpExp493109 : ¬ 493109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493111 : Nat.Prime 493111 := by norm_num
theorem hc1493111 : (K28Cubic.c1 : ZMod 493111) ≠ 0 := by decide
theorem hpExp493111 : ¬ 493111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493127 : Nat.Prime 493127 := by norm_num
theorem hc1493127 : (K28Cubic.c1 : ZMod 493127) ≠ 0 := by decide
theorem hpExp493127 : ¬ 493127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493147 : Nat.Prime 493147 := by norm_num
theorem hc1493147 : (K28Cubic.c1 : ZMod 493147) ≠ 0 := by decide
theorem hpExp493147 : ¬ 493147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493159 : Nat.Prime 493159 := by norm_num
theorem hc1493159 : (K28Cubic.c1 : ZMod 493159) ≠ 0 := by decide
theorem hpExp493159 : ¬ 493159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493169 : Nat.Prime 493169 := by norm_num
theorem hc1493169 : (K28Cubic.c1 : ZMod 493169) ≠ 0 := by decide
theorem hpExp493169 : ¬ 493169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493177 : Nat.Prime 493177 := by norm_num
theorem hc1493177 : (K28Cubic.c1 : ZMod 493177) ≠ 0 := by decide
theorem hpExp493177 : ¬ 493177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493193 : Nat.Prime 493193 := by norm_num
theorem hc1493193 : (K28Cubic.c1 : ZMod 493193) ≠ 0 := by decide
theorem hpExp493193 : ¬ 493193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493211 : Nat.Prime 493211 := by norm_num
theorem hc1493211 : (K28Cubic.c1 : ZMod 493211) ≠ 0 := by decide
theorem hpExp493211 : ¬ 493211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493217 : Nat.Prime 493217 := by norm_num
theorem hc1493217 : (K28Cubic.c1 : ZMod 493217) ≠ 0 := by decide
theorem hpExp493217 : ¬ 493217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493219 : Nat.Prime 493219 := by norm_num
theorem hc1493219 : (K28Cubic.c1 : ZMod 493219) ≠ 0 := by decide
theorem hpExp493219 : ¬ 493219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493231 : Nat.Prime 493231 := by norm_num
theorem hc1493231 : (K28Cubic.c1 : ZMod 493231) ≠ 0 := by decide
theorem hpExp493231 : ¬ 493231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493243 : Nat.Prime 493243 := by norm_num
theorem hc1493243 : (K28Cubic.c1 : ZMod 493243) ≠ 0 := by decide
theorem hpExp493243 : ¬ 493243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493249 : Nat.Prime 493249 := by norm_num
theorem hc1493249 : (K28Cubic.c1 : ZMod 493249) ≠ 0 := by decide
theorem hpExp493249 : ¬ 493249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493291 : Nat.Prime 493291 := by norm_num
theorem hc1493291 : (K28Cubic.c1 : ZMod 493291) ≠ 0 := by decide
theorem hpExp493291 : ¬ 493291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493301 : Nat.Prime 493301 := by norm_num
theorem hc1493301 : (K28Cubic.c1 : ZMod 493301) ≠ 0 := by decide
theorem hpExp493301 : ¬ 493301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493333 : Nat.Prime 493333 := by norm_num
theorem hc1493333 : (K28Cubic.c1 : ZMod 493333) ≠ 0 := by decide
theorem hpExp493333 : ¬ 493333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493351 : Nat.Prime 493351 := by norm_num
theorem hc1493351 : (K28Cubic.c1 : ZMod 493351) ≠ 0 := by decide
theorem hpExp493351 : ¬ 493351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493393 : Nat.Prime 493393 := by norm_num
theorem hc1493393 : (K28Cubic.c1 : ZMod 493393) ≠ 0 := by decide
theorem hpExp493393 : ¬ 493393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493397 : Nat.Prime 493397 := by norm_num
theorem hc1493397 : (K28Cubic.c1 : ZMod 493397) ≠ 0 := by decide
theorem hpExp493397 : ¬ 493397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493403 : Nat.Prime 493403 := by norm_num
theorem hc1493403 : (K28Cubic.c1 : ZMod 493403) ≠ 0 := by decide
theorem hpExp493403 : ¬ 493403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493447 : Nat.Prime 493447 := by norm_num
theorem hc1493447 : (K28Cubic.c1 : ZMod 493447) ≠ 0 := by decide
theorem hpExp493447 : ¬ 493447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493463 : Nat.Prime 493463 := by norm_num
theorem hc1493463 : (K28Cubic.c1 : ZMod 493463) ≠ 0 := by decide
theorem hpExp493463 : ¬ 493463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493481 : Nat.Prime 493481 := by norm_num
theorem hc1493481 : (K28Cubic.c1 : ZMod 493481) ≠ 0 := by decide
theorem hpExp493481 : ¬ 493481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493523 : Nat.Prime 493523 := by norm_num
theorem hc1493523 : (K28Cubic.c1 : ZMod 493523) ≠ 0 := by decide
theorem hpExp493523 : ¬ 493523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493531 : Nat.Prime 493531 := by norm_num
theorem hc1493531 : (K28Cubic.c1 : ZMod 493531) ≠ 0 := by decide
theorem hpExp493531 : ¬ 493531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493541 : Nat.Prime 493541 := by norm_num
theorem hc1493541 : (K28Cubic.c1 : ZMod 493541) ≠ 0 := by decide
theorem hpExp493541 : ¬ 493541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493573 : Nat.Prime 493573 := by norm_num
theorem hc1493573 : (K28Cubic.c1 : ZMod 493573) ≠ 0 := by decide
theorem hpExp493573 : ¬ 493573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493579 : Nat.Prime 493579 := by norm_num
theorem hc1493579 : (K28Cubic.c1 : ZMod 493579) ≠ 0 := by decide
theorem hpExp493579 : ¬ 493579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493583 : Nat.Prime 493583 := by norm_num
theorem hc1493583 : (K28Cubic.c1 : ZMod 493583) ≠ 0 := by decide
theorem hpExp493583 : ¬ 493583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493627 : Nat.Prime 493627 := by norm_num
theorem hc1493627 : (K28Cubic.c1 : ZMod 493627) ≠ 0 := by decide
theorem hpExp493627 : ¬ 493627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493657 : Nat.Prime 493657 := by norm_num
theorem hc1493657 : (K28Cubic.c1 : ZMod 493657) ≠ 0 := by decide
theorem hpExp493657 : ¬ 493657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493693 : Nat.Prime 493693 := by norm_num
theorem hc1493693 : (K28Cubic.c1 : ZMod 493693) ≠ 0 := by decide
theorem hpExp493693 : ¬ 493693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493709 : Nat.Prime 493709 := by norm_num
theorem hc1493709 : (K28Cubic.c1 : ZMod 493709) ≠ 0 := by decide
theorem hpExp493709 : ¬ 493709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493711 : Nat.Prime 493711 := by norm_num
theorem hc1493711 : (K28Cubic.c1 : ZMod 493711) ≠ 0 := by decide
theorem hpExp493711 : ¬ 493711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493721 : Nat.Prime 493721 := by norm_num
theorem hc1493721 : (K28Cubic.c1 : ZMod 493721) ≠ 0 := by decide
theorem hpExp493721 : ¬ 493721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493729 : Nat.Prime 493729 := by norm_num
theorem hc1493729 : (K28Cubic.c1 : ZMod 493729) ≠ 0 := by decide
theorem hpExp493729 : ¬ 493729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493733 : Nat.Prime 493733 := by norm_num
theorem hc1493733 : (K28Cubic.c1 : ZMod 493733) ≠ 0 := by decide
theorem hpExp493733 : ¬ 493733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493747 : Nat.Prime 493747 := by norm_num
theorem hc1493747 : (K28Cubic.c1 : ZMod 493747) ≠ 0 := by decide
theorem hpExp493747 : ¬ 493747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493777 : Nat.Prime 493777 := by norm_num
theorem hc1493777 : (K28Cubic.c1 : ZMod 493777) ≠ 0 := by decide
theorem hpExp493777 : ¬ 493777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493793 : Nat.Prime 493793 := by norm_num
theorem hc1493793 : (K28Cubic.c1 : ZMod 493793) ≠ 0 := by decide
theorem hpExp493793 : ¬ 493793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493811 : Nat.Prime 493811 := by norm_num
theorem hc1493811 : (K28Cubic.c1 : ZMod 493811) ≠ 0 := by decide
theorem hpExp493811 : ¬ 493811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493817 : Nat.Prime 493817 := by norm_num
theorem hc1493817 : (K28Cubic.c1 : ZMod 493817) ≠ 0 := by decide
theorem hpExp493817 : ¬ 493817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493853 : Nat.Prime 493853 := by norm_num
theorem hc1493853 : (K28Cubic.c1 : ZMod 493853) ≠ 0 := by decide
theorem hpExp493853 : ¬ 493853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493873 : Nat.Prime 493873 := by norm_num
theorem hc1493873 : (K28Cubic.c1 : ZMod 493873) ≠ 0 := by decide
theorem hpExp493873 : ¬ 493873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493877 : Nat.Prime 493877 := by norm_num
theorem hc1493877 : (K28Cubic.c1 : ZMod 493877) ≠ 0 := by decide
theorem hpExp493877 : ¬ 493877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493897 : Nat.Prime 493897 := by norm_num
theorem hc1493897 : (K28Cubic.c1 : ZMod 493897) ≠ 0 := by decide
theorem hpExp493897 : ¬ 493897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493919 : Nat.Prime 493919 := by norm_num
theorem hc1493919 : (K28Cubic.c1 : ZMod 493919) ≠ 0 := by decide
theorem hpExp493919 : ¬ 493919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493931 : Nat.Prime 493931 := by norm_num
theorem hc1493931 : (K28Cubic.c1 : ZMod 493931) ≠ 0 := by decide
theorem hpExp493931 : ¬ 493931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493937 : Nat.Prime 493937 := by norm_num
theorem hc1493937 : (K28Cubic.c1 : ZMod 493937) ≠ 0 := by decide
theorem hpExp493937 : ¬ 493937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493967 : Nat.Prime 493967 := by norm_num
theorem hc1493967 : (K28Cubic.c1 : ZMod 493967) ≠ 0 := by decide
theorem hpExp493967 : ¬ 493967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493973 : Nat.Prime 493973 := by norm_num
theorem hc1493973 : (K28Cubic.c1 : ZMod 493973) ≠ 0 := by decide
theorem hpExp493973 : ¬ 493973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493979 : Nat.Prime 493979 := by norm_num
theorem hc1493979 : (K28Cubic.c1 : ZMod 493979) ≠ 0 := by decide
theorem hpExp493979 : ¬ 493979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp493993 : Nat.Prime 493993 := by norm_num
theorem hc1493993 : (K28Cubic.c1 : ZMod 493993) ≠ 0 := by decide
theorem hpExp493993 : ¬ 493993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 493993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494023 : Nat.Prime 494023 := by norm_num
theorem hc1494023 : (K28Cubic.c1 : ZMod 494023) ≠ 0 := by decide
theorem hpExp494023 : ¬ 494023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494041 : Nat.Prime 494041 := by norm_num
theorem hc1494041 : (K28Cubic.c1 : ZMod 494041) ≠ 0 := by decide
theorem hpExp494041 : ¬ 494041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494093 : Nat.Prime 494093 := by norm_num
theorem hc1494093 : (K28Cubic.c1 : ZMod 494093) ≠ 0 := by decide
theorem hpExp494093 : ¬ 494093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block40704

/-- Raw-root certificates 40704 through 40959; original columns are stored explicitly. -/
def cert40704 : Fin 256 → RootCert := ![
  { original := ⟨40721, by norm_num⟩, p := 490627, hp := Block40704.hp490627, r := 239485, t := 284107, hrt := by decide, hc1 := Block40704.hc1490627, hpExp := Block40704.hpExp490627, ht := by decide },
  { original := ⟨40722, by norm_num⟩, p := 490643, hp := Block40704.hp490643, r := 154567, t := 189002, hrt := by decide, hc1 := Block40704.hc1490643, hpExp := Block40704.hpExp490643, ht := by decide },
  { original := ⟨40723, by norm_num⟩, p := 490661, hp := Block40704.hp490661, r := 68034, t := 275084, hrt := by decide, hc1 := Block40704.hc1490661, hpExp := Block40704.hpExp490661, ht := by decide },
  { original := ⟨40724, by norm_num⟩, p := 490661, hp := Block40704.hp490661, r := 129004, t := 291076, hrt := by decide, hc1 := Block40704.hc1490661, hpExp := Block40704.hpExp490661, ht := by decide },
  { original := ⟨40725, by norm_num⟩, p := 490661, hp := Block40704.hp490661, r := 421064, t := 415162, hrt := by decide, hc1 := Block40704.hc1490661, hpExp := Block40704.hpExp490661, ht := by decide },
  { original := ⟨40726, by norm_num⟩, p := 490663, hp := Block40704.hp490663, r := 63136, t := 321715, hrt := by decide, hc1 := Block40704.hc1490663, hpExp := Block40704.hpExp490663, ht := by decide },
  { original := ⟨40727, by norm_num⟩, p := 490697, hp := Block40704.hp490697, r := 67440, t := 84275, hrt := by decide, hc1 := Block40704.hc1490697, hpExp := Block40704.hpExp490697, ht := by decide },
  { original := ⟨40728, by norm_num⟩, p := 490697, hp := Block40704.hp490697, r := 385419, t := 425300, hrt := by decide, hc1 := Block40704.hc1490697, hpExp := Block40704.hpExp490697, ht := by decide },
  { original := ⟨40729, by norm_num⟩, p := 490697, hp := Block40704.hp490697, r := 389681, t := 471819, hrt := by decide, hc1 := Block40704.hc1490697, hpExp := Block40704.hpExp490697, ht := by decide },
  { original := ⟨40730, by norm_num⟩, p := 490733, hp := Block40704.hp490733, r := 39866, t := 79408, hrt := by decide, hc1 := Block40704.hc1490733, hpExp := Block40704.hpExp490733, ht := by decide },
  { original := ⟨40731, by norm_num⟩, p := 490769, hp := Block40704.hp490769, r := 100544, t := 382669, hrt := by decide, hc1 := Block40704.hc1490769, hpExp := Block40704.hpExp490769, ht := by decide },
  { original := ⟨40732, by norm_num⟩, p := 490769, hp := Block40704.hp490769, r := 244796, t := 383244, hrt := by decide, hc1 := Block40704.hc1490769, hpExp := Block40704.hpExp490769, ht := by decide },
  { original := ⟨40733, by norm_num⟩, p := 490769, hp := Block40704.hp490769, r := 337535, t := 215625, hrt := by decide, hc1 := Block40704.hc1490769, hpExp := Block40704.hpExp490769, ht := by decide },
  { original := ⟨40734, by norm_num⟩, p := 490783, hp := Block40704.hp490783, r := 364806, t := 262418, hrt := by decide, hc1 := Block40704.hc1490783, hpExp := Block40704.hpExp490783, ht := by decide },
  { original := ⟨40735, by norm_num⟩, p := 490829, hp := Block40704.hp490829, r := 161378, t := 305045, hrt := by decide, hc1 := Block40704.hc1490829, hpExp := Block40704.hpExp490829, ht := by decide },
  { original := ⟨40736, by norm_num⟩, p := 490829, hp := Block40704.hp490829, r := 383976, t := 434232, hrt := by decide, hc1 := Block40704.hc1490829, hpExp := Block40704.hpExp490829, ht := by decide },
  { original := ⟨40737, by norm_num⟩, p := 490829, hp := Block40704.hp490829, r := 438728, t := 242381, hrt := by decide, hc1 := Block40704.hc1490829, hpExp := Block40704.hpExp490829, ht := by decide },
  { original := ⟨40738, by norm_num⟩, p := 490837, hp := Block40704.hp490837, r := 162577, t := 338268, hrt := by decide, hc1 := Block40704.hc1490837, hpExp := Block40704.hpExp490837, ht := by decide },
  { original := ⟨40739, by norm_num⟩, p := 490859, hp := Block40704.hp490859, r := 305367, t := 372305, hrt := by decide, hc1 := Block40704.hc1490859, hpExp := Block40704.hpExp490859, ht := by decide },
  { original := ⟨40740, by norm_num⟩, p := 490891, hp := Block40704.hp490891, r := 404050, t := 185503, hrt := by decide, hc1 := Block40704.hc1490891, hpExp := Block40704.hpExp490891, ht := by decide },
  { original := ⟨40741, by norm_num⟩, p := 490913, hp := Block40704.hp490913, r := 208873, t := 213601, hrt := by decide, hc1 := Block40704.hc1490913, hpExp := Block40704.hpExp490913, ht := by decide },
  { original := ⟨40742, by norm_num⟩, p := 490913, hp := Block40704.hp490913, r := 356923, t := 42704, hrt := by decide, hc1 := Block40704.hc1490913, hpExp := Block40704.hpExp490913, ht := by decide },
  { original := ⟨40743, by norm_num⟩, p := 490913, hp := Block40704.hp490913, r := 459989, t := 234608, hrt := by decide, hc1 := Block40704.hc1490913, hpExp := Block40704.hpExp490913, ht := by decide },
  { original := ⟨40744, by norm_num⟩, p := 490921, hp := Block40704.hp490921, r := 200753, t := 282924, hrt := by decide, hc1 := Block40704.hc1490921, hpExp := Block40704.hpExp490921, ht := by decide },
  { original := ⟨40745, by norm_num⟩, p := 490921, hp := Block40704.hp490921, r := 297253, t := 323448, hrt := by decide, hc1 := Block40704.hc1490921, hpExp := Block40704.hpExp490921, ht := by decide },
  { original := ⟨40746, by norm_num⟩, p := 490921, hp := Block40704.hp490921, r := 458300, t := 375470, hrt := by decide, hc1 := Block40704.hc1490921, hpExp := Block40704.hpExp490921, ht := by decide },
  { original := ⟨40747, by norm_num⟩, p := 490927, hp := Block40704.hp490927, r := 445963, t := 4292, hrt := by decide, hc1 := Block40704.hc1490927, hpExp := Block40704.hpExp490927, ht := by decide },
  { original := ⟨40748, by norm_num⟩, p := 490949, hp := Block40704.hp490949, r := 438807, t := 182805, hrt := by decide, hc1 := Block40704.hc1490949, hpExp := Block40704.hpExp490949, ht := by decide },
  { original := ⟨40749, by norm_num⟩, p := 490949, hp := Block40704.hp490949, r := 452371, t := 400486, hrt := by decide, hc1 := Block40704.hc1490949, hpExp := Block40704.hpExp490949, ht := by decide },
  { original := ⟨40750, by norm_num⟩, p := 490949, hp := Block40704.hp490949, r := 479219, t := 398607, hrt := by decide, hc1 := Block40704.hc1490949, hpExp := Block40704.hpExp490949, ht := by decide },
  { original := ⟨40751, by norm_num⟩, p := 490951, hp := Block40704.hp490951, r := 187623, t := 427371, hrt := by decide, hc1 := Block40704.hc1490951, hpExp := Block40704.hpExp490951, ht := by decide },
  { original := ⟨40752, by norm_num⟩, p := 490957, hp := Block40704.hp490957, r := 262857, t := 430690, hrt := by decide, hc1 := Block40704.hc1490957, hpExp := Block40704.hpExp490957, ht := by decide },
  { original := ⟨40753, by norm_num⟩, p := 490967, hp := Block40704.hp490967, r := 292542, t := 39853, hrt := by decide, hc1 := Block40704.hc1490967, hpExp := Block40704.hpExp490967, ht := by decide },
  { original := ⟨40754, by norm_num⟩, p := 490967, hp := Block40704.hp490967, r := 314444, t := 37832, hrt := by decide, hc1 := Block40704.hc1490967, hpExp := Block40704.hpExp490967, ht := by decide },
  { original := ⟨40755, by norm_num⟩, p := 490967, hp := Block40704.hp490967, r := 367453, t := 413282, hrt := by decide, hc1 := Block40704.hc1490967, hpExp := Block40704.hpExp490967, ht := by decide },
  { original := ⟨40756, by norm_num⟩, p := 490993, hp := Block40704.hp490993, r := 473504, t := 475819, hrt := by decide, hc1 := Block40704.hc1490993, hpExp := Block40704.hpExp490993, ht := by decide },
  { original := ⟨40757, by norm_num⟩, p := 491039, hp := Block40704.hp491039, r := 149400, t := 189732, hrt := by decide, hc1 := Block40704.hc1491039, hpExp := Block40704.hpExp491039, ht := by decide },
  { original := ⟨40758, by norm_num⟩, p := 491039, hp := Block40704.hp491039, r := 297209, t := 342098, hrt := by decide, hc1 := Block40704.hc1491039, hpExp := Block40704.hpExp491039, ht := by decide },
  { original := ⟨40759, by norm_num⟩, p := 491039, hp := Block40704.hp491039, r := 348285, t := 450248, hrt := by decide, hc1 := Block40704.hc1491039, hpExp := Block40704.hpExp491039, ht := by decide },
  { original := ⟨40760, by norm_num⟩, p := 491041, hp := Block40704.hp491041, r := 419970, t := 171863, hrt := by decide, hc1 := Block40704.hc1491041, hpExp := Block40704.hpExp491041, ht := by decide },
  { original := ⟨40761, by norm_num⟩, p := 491081, hp := Block40704.hp491081, r := 399453, t := 486849, hrt := by decide, hc1 := Block40704.hc1491081, hpExp := Block40704.hpExp491081, ht := by decide },
  { original := ⟨40762, by norm_num⟩, p := 491083, hp := Block40704.hp491083, r := 221832, t := 317697, hrt := by decide, hc1 := Block40704.hc1491083, hpExp := Block40704.hpExp491083, ht := by decide },
  { original := ⟨40763, by norm_num⟩, p := 491083, hp := Block40704.hp491083, r := 223462, t := 365521, hrt := by decide, hc1 := Block40704.hc1491083, hpExp := Block40704.hpExp491083, ht := by decide },
  { original := ⟨40764, by norm_num⟩, p := 491083, hp := Block40704.hp491083, r := 490003, t := 298948, hrt := by decide, hc1 := Block40704.hc1491083, hpExp := Block40704.hpExp491083, ht := by decide },
  { original := ⟨40765, by norm_num⟩, p := 491129, hp := Block40704.hp491129, r := 252776, t := 57044, hrt := by decide, hc1 := Block40704.hc1491129, hpExp := Block40704.hpExp491129, ht := by decide },
  { original := ⟨40766, by norm_num⟩, p := 491129, hp := Block40704.hp491129, r := 265699, t := 230677, hrt := by decide, hc1 := Block40704.hc1491129, hpExp := Block40704.hpExp491129, ht := by decide },
  { original := ⟨40767, by norm_num⟩, p := 491129, hp := Block40704.hp491129, r := 453216, t := 203408, hrt := by decide, hc1 := Block40704.hc1491129, hpExp := Block40704.hpExp491129, ht := by decide },
  { original := ⟨40768, by norm_num⟩, p := 491167, hp := Block40704.hp491167, r := 115384, t := 356568, hrt := by decide, hc1 := Block40704.hc1491167, hpExp := Block40704.hpExp491167, ht := by decide },
  { original := ⟨40769, by norm_num⟩, p := 491171, hp := Block40704.hp491171, r := 147348, t := 263988, hrt := by decide, hc1 := Block40704.hc1491171, hpExp := Block40704.hpExp491171, ht := by decide },
  { original := ⟨40770, by norm_num⟩, p := 491201, hp := Block40704.hp491201, r := 96792, t := 467474, hrt := by decide, hc1 := Block40704.hc1491201, hpExp := Block40704.hpExp491201, ht := by decide },
  { original := ⟨40771, by norm_num⟩, p := 491219, hp := Block40704.hp491219, r := 51711, t := 442772, hrt := by decide, hc1 := Block40704.hc1491219, hpExp := Block40704.hpExp491219, ht := by decide },
  { original := ⟨40772, by norm_num⟩, p := 491279, hp := Block40704.hp491279, r := 25192, t := 83017, hrt := by decide, hc1 := Block40704.hc1491279, hpExp := Block40704.hpExp491279, ht := by decide },
  { original := ⟨40773, by norm_num⟩, p := 491279, hp := Block40704.hp491279, r := 272763, t := 362251, hrt := by decide, hc1 := Block40704.hc1491279, hpExp := Block40704.hpExp491279, ht := by decide },
  { original := ⟨40774, by norm_num⟩, p := 491279, hp := Block40704.hp491279, r := 489907, t := 46011, hrt := by decide, hc1 := Block40704.hc1491279, hpExp := Block40704.hpExp491279, ht := by decide },
  { original := ⟨40775, by norm_num⟩, p := 491297, hp := Block40704.hp491297, r := 43833, t := 460469, hrt := by decide, hc1 := Block40704.hc1491297, hpExp := Block40704.hpExp491297, ht := by decide },
  { original := ⟨40776, by norm_num⟩, p := 491327, hp := Block40704.hp491327, r := 304529, t := 120008, hrt := by decide, hc1 := Block40704.hc1491327, hpExp := Block40704.hpExp491327, ht := by decide },
  { original := ⟨40777, by norm_num⟩, p := 491341, hp := Block40704.hp491341, r := 46742, t := 491287, hrt := by decide, hc1 := Block40704.hc1491341, hpExp := Block40704.hpExp491341, ht := by decide },
  { original := ⟨40778, by norm_num⟩, p := 491357, hp := Block40704.hp491357, r := 205386, t := 196284, hrt := by decide, hc1 := Block40704.hc1491357, hpExp := Block40704.hpExp491357, ht := by decide },
  { original := ⟨40779, by norm_num⟩, p := 491357, hp := Block40704.hp491357, r := 247140, t := 234754, hrt := by decide, hc1 := Block40704.hc1491357, hpExp := Block40704.hpExp491357, ht := by decide },
  { original := ⟨40780, by norm_num⟩, p := 491357, hp := Block40704.hp491357, r := 260258, t := 60319, hrt := by decide, hc1 := Block40704.hc1491357, hpExp := Block40704.hpExp491357, ht := by decide },
  { original := ⟨40781, by norm_num⟩, p := 491371, hp := Block40704.hp491371, r := 425036, t := 98243, hrt := by decide, hc1 := Block40704.hc1491371, hpExp := Block40704.hpExp491371, ht := by decide },
  { original := ⟨40782, by norm_num⟩, p := 491377, hp := Block40704.hp491377, r := 270680, t := 18330, hrt := by decide, hc1 := Block40704.hc1491377, hpExp := Block40704.hpExp491377, ht := by decide },
  { original := ⟨40783, by norm_num⟩, p := 491377, hp := Block40704.hp491377, r := 384925, t := 67371, hrt := by decide, hc1 := Block40704.hc1491377, hpExp := Block40704.hpExp491377, ht := by decide },
  { original := ⟨40784, by norm_num⟩, p := 491377, hp := Block40704.hp491377, r := 458568, t := 405676, hrt := by decide, hc1 := Block40704.hc1491377, hpExp := Block40704.hpExp491377, ht := by decide },
  { original := ⟨40785, by norm_num⟩, p := 491423, hp := Block40704.hp491423, r := 128097, t := 387907, hrt := by decide, hc1 := Block40704.hc1491423, hpExp := Block40704.hpExp491423, ht := by decide },
  { original := ⟨40786, by norm_num⟩, p := 491423, hp := Block40704.hp491423, r := 287248, t := 41055, hrt := by decide, hc1 := Block40704.hc1491423, hpExp := Block40704.hpExp491423, ht := by decide },
  { original := ⟨40787, by norm_num⟩, p := 491423, hp := Block40704.hp491423, r := 431997, t := 62461, hrt := by decide, hc1 := Block40704.hc1491423, hpExp := Block40704.hpExp491423, ht := by decide },
  { original := ⟨40788, by norm_num⟩, p := 491461, hp := Block40704.hp491461, r := 407477, t := 15354, hrt := by decide, hc1 := Block40704.hc1491461, hpExp := Block40704.hpExp491461, ht := by decide },
  { original := ⟨40789, by norm_num⟩, p := 491483, hp := Block40704.hp491483, r := 296313, t := 92869, hrt := by decide, hc1 := Block40704.hc1491483, hpExp := Block40704.hpExp491483, ht := by decide },
  { original := ⟨40790, by norm_num⟩, p := 491483, hp := Block40704.hp491483, r := 297984, t := 36809, hrt := by decide, hc1 := Block40704.hc1491483, hpExp := Block40704.hpExp491483, ht := by decide },
  { original := ⟨40791, by norm_num⟩, p := 491483, hp := Block40704.hp491483, r := 324347, t := 361805, hrt := by decide, hc1 := Block40704.hc1491483, hpExp := Block40704.hpExp491483, ht := by decide },
  { original := ⟨40792, by norm_num⟩, p := 491489, hp := Block40704.hp491489, r := 6412, t := 171618, hrt := by decide, hc1 := Block40704.hc1491489, hpExp := Block40704.hpExp491489, ht := by decide },
  { original := ⟨40793, by norm_num⟩, p := 491489, hp := Block40704.hp491489, r := 14638, t := 392104, hrt := by decide, hc1 := Block40704.hc1491489, hpExp := Block40704.hpExp491489, ht := by decide },
  { original := ⟨40794, by norm_num⟩, p := 491489, hp := Block40704.hp491489, r := 254911, t := 419256, hrt := by decide, hc1 := Block40704.hc1491489, hpExp := Block40704.hpExp491489, ht := by decide },
  { original := ⟨40795, by norm_num⟩, p := 491497, hp := Block40704.hp491497, r := 253868, t := 459975, hrt := by decide, hc1 := Block40704.hc1491497, hpExp := Block40704.hpExp491497, ht := by decide },
  { original := ⟨40796, by norm_num⟩, p := 491501, hp := Block40704.hp491501, r := 5833, t := 411958, hrt := by decide, hc1 := Block40704.hc1491501, hpExp := Block40704.hpExp491501, ht := by decide },
  { original := ⟨40797, by norm_num⟩, p := 491501, hp := Block40704.hp491501, r := 346668, t := 225339, hrt := by decide, hc1 := Block40704.hc1491501, hpExp := Block40704.hpExp491501, ht := by decide },
  { original := ⟨40798, by norm_num⟩, p := 491501, hp := Block40704.hp491501, r := 351902, t := 345705, hrt := by decide, hc1 := Block40704.hc1491501, hpExp := Block40704.hpExp491501, ht := by decide },
  { original := ⟨40799, by norm_num⟩, p := 491503, hp := Block40704.hp491503, r := 490565, t := 376690, hrt := by decide, hc1 := Block40704.hc1491503, hpExp := Block40704.hpExp491503, ht := by decide },
  { original := ⟨40800, by norm_num⟩, p := 491527, hp := Block40704.hp491527, r := 320639, t := 15676, hrt := by decide, hc1 := Block40704.hc1491527, hpExp := Block40704.hpExp491527, ht := by decide },
  { original := ⟨40801, by norm_num⟩, p := 491531, hp := Block40704.hp491531, r := 101715, t := 358305, hrt := by decide, hc1 := Block40704.hc1491531, hpExp := Block40704.hpExp491531, ht := by decide },
  { original := ⟨40802, by norm_num⟩, p := 491537, hp := Block40704.hp491537, r := 121513, t := 41549, hrt := by decide, hc1 := Block40704.hc1491537, hpExp := Block40704.hpExp491537, ht := by decide },
  { original := ⟨40803, by norm_num⟩, p := 491539, hp := Block40704.hp491539, r := 214140, t := 278430, hrt := by decide, hc1 := Block40704.hc1491539, hpExp := Block40704.hpExp491539, ht := by decide },
  { original := ⟨40804, by norm_num⟩, p := 491591, hp := Block40704.hp491591, r := 73097, t := 487441, hrt := by decide, hc1 := Block40704.hc1491591, hpExp := Block40704.hpExp491591, ht := by decide },
  { original := ⟨40805, by norm_num⟩, p := 491593, hp := Block40704.hp491593, r := 482467, t := 125633, hrt := by decide, hc1 := Block40704.hc1491593, hpExp := Block40704.hpExp491593, ht := by decide },
  { original := ⟨40806, by norm_num⟩, p := 491611, hp := Block40704.hp491611, r := 27829, t := 415846, hrt := by decide, hc1 := Block40704.hc1491611, hpExp := Block40704.hpExp491611, ht := by decide },
  { original := ⟨40807, by norm_num⟩, p := 491627, hp := Block40704.hp491627, r := 108803, t := 112912, hrt := by decide, hc1 := Block40704.hc1491627, hpExp := Block40704.hpExp491627, ht := by decide },
  { original := ⟨40808, by norm_num⟩, p := 491633, hp := Block40704.hp491633, r := 232756, t := 160678, hrt := by decide, hc1 := Block40704.hc1491633, hpExp := Block40704.hpExp491633, ht := by decide },
  { original := ⟨40809, by norm_num⟩, p := 491633, hp := Block40704.hp491633, r := 329004, t := 422232, hrt := by decide, hc1 := Block40704.hc1491633, hpExp := Block40704.hpExp491633, ht := by decide },
  { original := ⟨40810, by norm_num⟩, p := 491633, hp := Block40704.hp491633, r := 450004, t := 400356, hrt := by decide, hc1 := Block40704.hc1491633, hpExp := Block40704.hpExp491633, ht := by decide },
  { original := ⟨40811, by norm_num⟩, p := 491653, hp := Block40704.hp491653, r := 374554, t := 488749, hrt := by decide, hc1 := Block40704.hc1491653, hpExp := Block40704.hpExp491653, ht := by decide },
  { original := ⟨40812, by norm_num⟩, p := 491707, hp := Block40704.hp491707, r := 52704, t := 378817, hrt := by decide, hc1 := Block40704.hc1491707, hpExp := Block40704.hpExp491707, ht := by decide },
  { original := ⟨40813, by norm_num⟩, p := 491707, hp := Block40704.hp491707, r := 228341, t := 211110, hrt := by decide, hc1 := Block40704.hc1491707, hpExp := Block40704.hpExp491707, ht := by decide },
  { original := ⟨40814, by norm_num⟩, p := 491707, hp := Block40704.hp491707, r := 233710, t := 393487, hrt := by decide, hc1 := Block40704.hc1491707, hpExp := Block40704.hpExp491707, ht := by decide },
  { original := ⟨40815, by norm_num⟩, p := 491719, hp := Block40704.hp491719, r := 462684, t := 218296, hrt := by decide, hc1 := Block40704.hc1491719, hpExp := Block40704.hpExp491719, ht := by decide },
  { original := ⟨40816, by norm_num⟩, p := 491737, hp := Block40704.hp491737, r := 345890, t := 29196, hrt := by decide, hc1 := Block40704.hc1491737, hpExp := Block40704.hpExp491737, ht := by decide },
  { original := ⟨40817, by norm_num⟩, p := 491773, hp := Block40704.hp491773, r := 278274, t := 225087, hrt := by decide, hc1 := Block40704.hc1491773, hpExp := Block40704.hpExp491773, ht := by decide },
  { original := ⟨40818, by norm_num⟩, p := 491797, hp := Block40704.hp491797, r := 128029, t := 272409, hrt := by decide, hc1 := Block40704.hc1491797, hpExp := Block40704.hpExp491797, ht := by decide },
  { original := ⟨40819, by norm_num⟩, p := 491797, hp := Block40704.hp491797, r := 252109, t := 114347, hrt := by decide, hc1 := Block40704.hc1491797, hpExp := Block40704.hpExp491797, ht := by decide },
  { original := ⟨40820, by norm_num⟩, p := 491797, hp := Block40704.hp491797, r := 358905, t := 105041, hrt := by decide, hc1 := Block40704.hc1491797, hpExp := Block40704.hpExp491797, ht := by decide },
  { original := ⟨40821, by norm_num⟩, p := 491819, hp := Block40704.hp491819, r := 235360, t := 445708, hrt := by decide, hc1 := Block40704.hc1491819, hpExp := Block40704.hpExp491819, ht := by decide },
  { original := ⟨40822, by norm_num⟩, p := 491833, hp := Block40704.hp491833, r := 427003, t := 36115, hrt := by decide, hc1 := Block40704.hc1491833, hpExp := Block40704.hpExp491833, ht := by decide },
  { original := ⟨40823, by norm_num⟩, p := 491837, hp := Block40704.hp491837, r := 69094, t := 346153, hrt := by decide, hc1 := Block40704.hc1491837, hpExp := Block40704.hpExp491837, ht := by decide },
  { original := ⟨40824, by norm_num⟩, p := 491837, hp := Block40704.hp491837, r := 168195, t := 85510, hrt := by decide, hc1 := Block40704.hc1491837, hpExp := Block40704.hpExp491837, ht := by decide },
  { original := ⟨40825, by norm_num⟩, p := 491837, hp := Block40704.hp491837, r := 335141, t := 60174, hrt := by decide, hc1 := Block40704.hc1491837, hpExp := Block40704.hpExp491837, ht := by decide },
  { original := ⟨40826, by norm_num⟩, p := 491857, hp := Block40704.hp491857, r := 299419, t := 367764, hrt := by decide, hc1 := Block40704.hc1491857, hpExp := Block40704.hpExp491857, ht := by decide },
  { original := ⟨40827, by norm_num⟩, p := 491867, hp := Block40704.hp491867, r := 340054, t := 188407, hrt := by decide, hc1 := Block40704.hc1491867, hpExp := Block40704.hpExp491867, ht := by decide },
  { original := ⟨40828, by norm_num⟩, p := 491923, hp := Block40704.hp491923, r := 192856, t := 262569, hrt := by decide, hc1 := Block40704.hc1491923, hpExp := Block40704.hpExp491923, ht := by decide },
  { original := ⟨40829, by norm_num⟩, p := 491923, hp := Block40704.hp491923, r := 216143, t := 463942, hrt := by decide, hc1 := Block40704.hc1491923, hpExp := Block40704.hpExp491923, ht := by decide },
  { original := ⟨40830, by norm_num⟩, p := 491923, hp := Block40704.hp491923, r := 418038, t := 257335, hrt := by decide, hc1 := Block40704.hc1491923, hpExp := Block40704.hpExp491923, ht := by decide },
  { original := ⟨40831, by norm_num⟩, p := 491951, hp := Block40704.hp491951, r := 252342, t := 379136, hrt := by decide, hc1 := Block40704.hc1491951, hpExp := Block40704.hpExp491951, ht := by decide },
  { original := ⟨40832, by norm_num⟩, p := 491983, hp := Block40704.hp491983, r := 2984, t := 359140, hrt := by decide, hc1 := Block40704.hc1491983, hpExp := Block40704.hpExp491983, ht := by decide },
  { original := ⟨40833, by norm_num⟩, p := 492007, hp := Block40704.hp492007, r := 270319, t := 42847, hrt := by decide, hc1 := Block40704.hc1492007, hpExp := Block40704.hpExp492007, ht := by decide },
  { original := ⟨40834, by norm_num⟩, p := 492017, hp := Block40704.hp492017, r := 217347, t := 334816, hrt := by decide, hc1 := Block40704.hc1492017, hpExp := Block40704.hpExp492017, ht := by decide },
  { original := ⟨40835, by norm_num⟩, p := 492029, hp := Block40704.hp492029, r := 422074, t := 9811, hrt := by decide, hc1 := Block40704.hc1492029, hpExp := Block40704.hpExp492029, ht := by decide },
  { original := ⟨40836, by norm_num⟩, p := 492047, hp := Block40704.hp492047, r := 11830, t := 187217, hrt := by decide, hc1 := Block40704.hc1492047, hpExp := Block40704.hpExp492047, ht := by decide },
  { original := ⟨40837, by norm_num⟩, p := 492059, hp := Block40704.hp492059, r := 385891, t := 48914, hrt := by decide, hc1 := Block40704.hc1492059, hpExp := Block40704.hpExp492059, ht := by decide },
  { original := ⟨40838, by norm_num⟩, p := 492061, hp := Block40704.hp492061, r := 420406, t := 17817, hrt := by decide, hc1 := Block40704.hc1492061, hpExp := Block40704.hpExp492061, ht := by decide },
  { original := ⟨40839, by norm_num⟩, p := 492077, hp := Block40704.hp492077, r := 47469, t := 40456, hrt := by decide, hc1 := Block40704.hc1492077, hpExp := Block40704.hpExp492077, ht := by decide },
  { original := ⟨40840, by norm_num⟩, p := 492113, hp := Block40704.hp492113, r := 276015, t := 9737, hrt := by decide, hc1 := Block40704.hc1492113, hpExp := Block40704.hpExp492113, ht := by decide },
  { original := ⟨40841, by norm_num⟩, p := 492113, hp := Block40704.hp492113, r := 321994, t := 432717, hrt := by decide, hc1 := Block40704.hc1492113, hpExp := Block40704.hpExp492113, ht := by decide },
  { original := ⟨40842, by norm_num⟩, p := 492113, hp := Block40704.hp492113, r := 450792, t := 49659, hrt := by decide, hc1 := Block40704.hc1492113, hpExp := Block40704.hpExp492113, ht := by decide },
  { original := ⟨40843, by norm_num⟩, p := 492227, hp := Block40704.hp492227, r := 174279, t := 450677, hrt := by decide, hc1 := Block40704.hc1492227, hpExp := Block40704.hpExp492227, ht := by decide },
  { original := ⟨40844, by norm_num⟩, p := 492227, hp := Block40704.hp492227, r := 313137, t := 358298, hrt := by decide, hc1 := Block40704.hc1492227, hpExp := Block40704.hpExp492227, ht := by decide },
  { original := ⟨40845, by norm_num⟩, p := 492227, hp := Block40704.hp492227, r := 448517, t := 175479, hrt := by decide, hc1 := Block40704.hc1492227, hpExp := Block40704.hpExp492227, ht := by decide },
  { original := ⟨40846, by norm_num⟩, p := 492257, hp := Block40704.hp492257, r := 177898, t := 251270, hrt := by decide, hc1 := Block40704.hc1492257, hpExp := Block40704.hpExp492257, ht := by decide },
  { original := ⟨40847, by norm_num⟩, p := 492281, hp := Block40704.hp492281, r := 273524, t := 269582, hrt := by decide, hc1 := Block40704.hc1492281, hpExp := Block40704.hpExp492281, ht := by decide },
  { original := ⟨40848, by norm_num⟩, p := 492293, hp := Block40704.hp492293, r := 466140, t := 216168, hrt := by decide, hc1 := Block40704.hc1492293, hpExp := Block40704.hpExp492293, ht := by decide },
  { original := ⟨40849, by norm_num⟩, p := 492377, hp := Block40704.hp492377, r := 167310, t := 417323, hrt := by decide, hc1 := Block40704.hc1492377, hpExp := Block40704.hpExp492377, ht := by decide },
  { original := ⟨40850, by norm_num⟩, p := 492389, hp := Block40704.hp492389, r := 455898, t := 461840, hrt := by decide, hc1 := Block40704.hc1492389, hpExp := Block40704.hpExp492389, ht := by decide },
  { original := ⟨40851, by norm_num⟩, p := 492397, hp := Block40704.hp492397, r := 188853, t := 254285, hrt := by decide, hc1 := Block40704.hc1492397, hpExp := Block40704.hpExp492397, ht := by decide },
  { original := ⟨40852, by norm_num⟩, p := 492403, hp := Block40704.hp492403, r := 297540, t := 446814, hrt := by decide, hc1 := Block40704.hc1492403, hpExp := Block40704.hpExp492403, ht := by decide },
  { original := ⟨40853, by norm_num⟩, p := 492409, hp := Block40704.hp492409, r := 3384, t := 375276, hrt := by decide, hc1 := Block40704.hc1492409, hpExp := Block40704.hpExp492409, ht := by decide },
  { original := ⟨40854, by norm_num⟩, p := 492409, hp := Block40704.hp492409, r := 250505, t := 8562, hrt := by decide, hc1 := Block40704.hc1492409, hpExp := Block40704.hpExp492409, ht := by decide },
  { original := ⟨40855, by norm_num⟩, p := 492409, hp := Block40704.hp492409, r := 297964, t := 108571, hrt := by decide, hc1 := Block40704.hc1492409, hpExp := Block40704.hpExp492409, ht := by decide },
  { original := ⟨40856, by norm_num⟩, p := 492413, hp := Block40704.hp492413, r := 269860, t := 309453, hrt := by decide, hc1 := Block40704.hc1492413, hpExp := Block40704.hpExp492413, ht := by decide },
  { original := ⟨40857, by norm_num⟩, p := 492431, hp := Block40704.hp492431, r := 372263, t := 10991, hrt := by decide, hc1 := Block40704.hc1492431, hpExp := Block40704.hpExp492431, ht := by decide },
  { original := ⟨40858, by norm_num⟩, p := 492463, hp := Block40704.hp492463, r := 82668, t := 280425, hrt := by decide, hc1 := Block40704.hc1492463, hpExp := Block40704.hpExp492463, ht := by decide },
  { original := ⟨40859, by norm_num⟩, p := 492467, hp := Block40704.hp492467, r := 221176, t := 342008, hrt := by decide, hc1 := Block40704.hc1492467, hpExp := Block40704.hpExp492467, ht := by decide },
  { original := ⟨40860, by norm_num⟩, p := 492467, hp := Block40704.hp492467, r := 232606, t := 86304, hrt := by decide, hc1 := Block40704.hc1492467, hpExp := Block40704.hpExp492467, ht := by decide },
  { original := ⟨40861, by norm_num⟩, p := 492467, hp := Block40704.hp492467, r := 380810, t := 64155, hrt := by decide, hc1 := Block40704.hc1492467, hpExp := Block40704.hpExp492467, ht := by decide },
  { original := ⟨40862, by norm_num⟩, p := 492491, hp := Block40704.hp492491, r := 258141, t := 252251, hrt := by decide, hc1 := Block40704.hc1492491, hpExp := Block40704.hpExp492491, ht := by decide },
  { original := ⟨40863, by norm_num⟩, p := 492511, hp := Block40704.hp492511, r := 146883, t := 399560, hrt := by decide, hc1 := Block40704.hc1492511, hpExp := Block40704.hpExp492511, ht := by decide },
  { original := ⟨40864, by norm_num⟩, p := 492601, hp := Block40704.hp492601, r := 22085, t := 94261, hrt := by decide, hc1 := Block40704.hc1492601, hpExp := Block40704.hpExp492601, ht := by decide },
  { original := ⟨40865, by norm_num⟩, p := 492617, hp := Block40704.hp492617, r := 423929, t := 238305, hrt := by decide, hc1 := Block40704.hc1492617, hpExp := Block40704.hpExp492617, ht := by decide },
  { original := ⟨40866, by norm_num⟩, p := 492619, hp := Block40704.hp492619, r := 31844, t := 63202, hrt := by decide, hc1 := Block40704.hc1492619, hpExp := Block40704.hpExp492619, ht := by decide },
  { original := ⟨40867, by norm_num⟩, p := 492619, hp := Block40704.hp492619, r := 39833, t := 474567, hrt := by decide, hc1 := Block40704.hc1492619, hpExp := Block40704.hpExp492619, ht := by decide },
  { original := ⟨40868, by norm_num⟩, p := 492619, hp := Block40704.hp492619, r := 429601, t := 447469, hrt := by decide, hc1 := Block40704.hc1492619, hpExp := Block40704.hpExp492619, ht := by decide },
  { original := ⟨40869, by norm_num⟩, p := 492629, hp := Block40704.hp492629, r := 354560, t := 408241, hrt := by decide, hc1 := Block40704.hc1492629, hpExp := Block40704.hpExp492629, ht := by decide },
  { original := ⟨40870, by norm_num⟩, p := 492641, hp := Block40704.hp492641, r := 165528, t := 303797, hrt := by decide, hc1 := Block40704.hc1492641, hpExp := Block40704.hpExp492641, ht := by decide },
  { original := ⟨40871, by norm_num⟩, p := 492671, hp := Block40704.hp492671, r := 335084, t := 262771, hrt := by decide, hc1 := Block40704.hc1492671, hpExp := Block40704.hpExp492671, ht := by decide },
  { original := ⟨40872, by norm_num⟩, p := 492671, hp := Block40704.hp492671, r := 361071, t := 16212, hrt := by decide, hc1 := Block40704.hc1492671, hpExp := Block40704.hpExp492671, ht := by decide },
  { original := ⟨40873, by norm_num⟩, p := 492671, hp := Block40704.hp492671, r := 473934, t := 213688, hrt := by decide, hc1 := Block40704.hc1492671, hpExp := Block40704.hpExp492671, ht := by decide },
  { original := ⟨40874, by norm_num⟩, p := 492673, hp := Block40704.hp492673, r := 152041, t := 241803, hrt := by decide, hc1 := Block40704.hc1492673, hpExp := Block40704.hpExp492673, ht := by decide },
  { original := ⟨40875, by norm_num⟩, p := 492707, hp := Block40704.hp492707, r := 113404, t := 449255, hrt := by decide, hc1 := Block40704.hc1492707, hpExp := Block40704.hpExp492707, ht := by decide },
  { original := ⟨40876, by norm_num⟩, p := 492721, hp := Block40704.hp492721, r := 238474, t := 407409, hrt := by decide, hc1 := Block40704.hc1492721, hpExp := Block40704.hpExp492721, ht := by decide },
  { original := ⟨40877, by norm_num⟩, p := 492731, hp := Block40704.hp492731, r := 25418, t := 209114, hrt := by decide, hc1 := Block40704.hc1492731, hpExp := Block40704.hpExp492731, ht := by decide },
  { original := ⟨40878, by norm_num⟩, p := 492763, hp := Block40704.hp492763, r := 209536, t := 195766, hrt := by decide, hc1 := Block40704.hc1492763, hpExp := Block40704.hpExp492763, ht := by decide },
  { original := ⟨40879, by norm_num⟩, p := 492769, hp := Block40704.hp492769, r := 36026, t := 80709, hrt := by decide, hc1 := Block40704.hc1492769, hpExp := Block40704.hpExp492769, ht := by decide },
  { original := ⟨40880, by norm_num⟩, p := 492781, hp := Block40704.hp492781, r := 320220, t := 134476, hrt := by decide, hc1 := Block40704.hc1492781, hpExp := Block40704.hpExp492781, ht := by decide },
  { original := ⟨40881, by norm_num⟩, p := 492799, hp := Block40704.hp492799, r := 481950, t := 361404, hrt := by decide, hc1 := Block40704.hc1492799, hpExp := Block40704.hpExp492799, ht := by decide },
  { original := ⟨40882, by norm_num⟩, p := 492853, hp := Block40704.hp492853, r := 72190, t := 469476, hrt := by decide, hc1 := Block40704.hc1492853, hpExp := Block40704.hpExp492853, ht := by decide },
  { original := ⟨40883, by norm_num⟩, p := 492871, hp := Block40704.hp492871, r := 185357, t := 331772, hrt := by decide, hc1 := Block40704.hc1492871, hpExp := Block40704.hpExp492871, ht := by decide },
  { original := ⟨40884, by norm_num⟩, p := 492883, hp := Block40704.hp492883, r := 232539, t := 86636, hrt := by decide, hc1 := Block40704.hc1492883, hpExp := Block40704.hpExp492883, ht := by decide },
  { original := ⟨40885, by norm_num⟩, p := 492911, hp := Block40704.hp492911, r := 43246, t := 357385, hrt := by decide, hc1 := Block40704.hc1492911, hpExp := Block40704.hpExp492911, ht := by decide },
  { original := ⟨40886, by norm_num⟩, p := 492911, hp := Block40704.hp492911, r := 47026, t := 256022, hrt := by decide, hc1 := Block40704.hc1492911, hpExp := Block40704.hpExp492911, ht := by decide },
  { original := ⟨40887, by norm_num⟩, p := 492911, hp := Block40704.hp492911, r := 335068, t := 372415, hrt := by decide, hc1 := Block40704.hc1492911, hpExp := Block40704.hpExp492911, ht := by decide },
  { original := ⟨40888, by norm_num⟩, p := 493001, hp := Block40704.hp493001, r := 237365, t := 262446, hrt := by decide, hc1 := Block40704.hc1493001, hpExp := Block40704.hpExp493001, ht := by decide },
  { original := ⟨40889, by norm_num⟩, p := 493013, hp := Block40704.hp493013, r := 319834, t := 450064, hrt := by decide, hc1 := Block40704.hc1493013, hpExp := Block40704.hpExp493013, ht := by decide },
  { original := ⟨40890, by norm_num⟩, p := 493027, hp := Block40704.hp493027, r := 191321, t := 222033, hrt := by decide, hc1 := Block40704.hc1493027, hpExp := Block40704.hpExp493027, ht := by decide },
  { original := ⟨40891, by norm_num⟩, p := 493027, hp := Block40704.hp493027, r := 394720, t := 181732, hrt := by decide, hc1 := Block40704.hc1493027, hpExp := Block40704.hpExp493027, ht := by decide },
  { original := ⟨40892, by norm_num⟩, p := 493027, hp := Block40704.hp493027, r := 432236, t := 89262, hrt := by decide, hc1 := Block40704.hc1493027, hpExp := Block40704.hpExp493027, ht := by decide },
  { original := ⟨40893, by norm_num⟩, p := 493049, hp := Block40704.hp493049, r := 287388, t := 334008, hrt := by decide, hc1 := Block40704.hc1493049, hpExp := Block40704.hpExp493049, ht := by decide },
  { original := ⟨40894, by norm_num⟩, p := 493049, hp := Block40704.hp493049, r := 374271, t := 214982, hrt := by decide, hc1 := Block40704.hc1493049, hpExp := Block40704.hpExp493049, ht := by decide },
  { original := ⟨40895, by norm_num⟩, p := 493049, hp := Block40704.hp493049, r := 443970, t := 437108, hrt := by decide, hc1 := Block40704.hc1493049, hpExp := Block40704.hpExp493049, ht := by decide },
  { original := ⟨40896, by norm_num⟩, p := 493067, hp := Block40704.hp493067, r := 62753, t := 151253, hrt := by decide, hc1 := Block40704.hc1493067, hpExp := Block40704.hpExp493067, ht := by decide },
  { original := ⟨40897, by norm_num⟩, p := 493093, hp := Block40704.hp493093, r := 440859, t := 324330, hrt := by decide, hc1 := Block40704.hc1493093, hpExp := Block40704.hpExp493093, ht := by decide },
  { original := ⟨40898, by norm_num⟩, p := 493109, hp := Block40704.hp493109, r := 332383, t := 369327, hrt := by decide, hc1 := Block40704.hc1493109, hpExp := Block40704.hpExp493109, ht := by decide },
  { original := ⟨40899, by norm_num⟩, p := 493111, hp := Block40704.hp493111, r := 174057, t := 472710, hrt := by decide, hc1 := Block40704.hc1493111, hpExp := Block40704.hpExp493111, ht := by decide },
  { original := ⟨40900, by norm_num⟩, p := 493127, hp := Block40704.hp493127, r := 421232, t := 200076, hrt := by decide, hc1 := Block40704.hc1493127, hpExp := Block40704.hpExp493127, ht := by decide },
  { original := ⟨40901, by norm_num⟩, p := 493147, hp := Block40704.hp493147, r := 425170, t := 88188, hrt := by decide, hc1 := Block40704.hc1493147, hpExp := Block40704.hpExp493147, ht := by decide },
  { original := ⟨40902, by norm_num⟩, p := 493159, hp := Block40704.hp493159, r := 64751, t := 302099, hrt := by decide, hc1 := Block40704.hc1493159, hpExp := Block40704.hpExp493159, ht := by decide },
  { original := ⟨40903, by norm_num⟩, p := 493169, hp := Block40704.hp493169, r := 317620, t := 438319, hrt := by decide, hc1 := Block40704.hc1493169, hpExp := Block40704.hpExp493169, ht := by decide },
  { original := ⟨40904, by norm_num⟩, p := 493177, hp := Block40704.hp493177, r := 420001, t := 275476, hrt := by decide, hc1 := Block40704.hc1493177, hpExp := Block40704.hpExp493177, ht := by decide },
  { original := ⟨40905, by norm_num⟩, p := 493193, hp := Block40704.hp493193, r := 439097, t := 455975, hrt := by decide, hc1 := Block40704.hc1493193, hpExp := Block40704.hpExp493193, ht := by decide },
  { original := ⟨40906, by norm_num⟩, p := 493211, hp := Block40704.hp493211, r := 120123, t := 457684, hrt := by decide, hc1 := Block40704.hc1493211, hpExp := Block40704.hpExp493211, ht := by decide },
  { original := ⟨40907, by norm_num⟩, p := 493217, hp := Block40704.hp493217, r := 59503, t := 199557, hrt := by decide, hc1 := Block40704.hc1493217, hpExp := Block40704.hpExp493217, ht := by decide },
  { original := ⟨40908, by norm_num⟩, p := 493219, hp := Block40704.hp493219, r := 126229, t := 451173, hrt := by decide, hc1 := Block40704.hc1493219, hpExp := Block40704.hpExp493219, ht := by decide },
  { original := ⟨40909, by norm_num⟩, p := 493231, hp := Block40704.hp493231, r := 260973, t := 408905, hrt := by decide, hc1 := Block40704.hc1493231, hpExp := Block40704.hpExp493231, ht := by decide },
  { original := ⟨40910, by norm_num⟩, p := 493243, hp := Block40704.hp493243, r := 96927, t := 127975, hrt := by decide, hc1 := Block40704.hc1493243, hpExp := Block40704.hpExp493243, ht := by decide },
  { original := ⟨40911, by norm_num⟩, p := 493243, hp := Block40704.hp493243, r := 227365, t := 294333, hrt := by decide, hc1 := Block40704.hc1493243, hpExp := Block40704.hpExp493243, ht := by decide },
  { original := ⟨40912, by norm_num⟩, p := 493243, hp := Block40704.hp493243, r := 409770, t := 70935, hrt := by decide, hc1 := Block40704.hc1493243, hpExp := Block40704.hpExp493243, ht := by decide },
  { original := ⟨40913, by norm_num⟩, p := 493249, hp := Block40704.hp493249, r := 96173, t := 114719, hrt := by decide, hc1 := Block40704.hc1493249, hpExp := Block40704.hpExp493249, ht := by decide },
  { original := ⟨40914, by norm_num⟩, p := 493249, hp := Block40704.hp493249, r := 376046, t := 490054, hrt := by decide, hc1 := Block40704.hc1493249, hpExp := Block40704.hpExp493249, ht := by decide },
  { original := ⟨40915, by norm_num⟩, p := 493249, hp := Block40704.hp493249, r := 391246, t := 381725, hrt := by decide, hc1 := Block40704.hc1493249, hpExp := Block40704.hpExp493249, ht := by decide },
  { original := ⟨40916, by norm_num⟩, p := 493291, hp := Block40704.hp493291, r := 183030, t := 482848, hrt := by decide, hc1 := Block40704.hc1493291, hpExp := Block40704.hpExp493291, ht := by decide },
  { original := ⟨40917, by norm_num⟩, p := 493301, hp := Block40704.hp493301, r := 215646, t := 46252, hrt := by decide, hc1 := Block40704.hc1493301, hpExp := Block40704.hpExp493301, ht := by decide },
  { original := ⟨40918, by norm_num⟩, p := 493333, hp := Block40704.hp493333, r := 31797, t := 318161, hrt := by decide, hc1 := Block40704.hc1493333, hpExp := Block40704.hpExp493333, ht := by decide },
  { original := ⟨40919, by norm_num⟩, p := 493333, hp := Block40704.hp493333, r := 113922, t := 69619, hrt := by decide, hc1 := Block40704.hc1493333, hpExp := Block40704.hpExp493333, ht := by decide },
  { original := ⟨40920, by norm_num⟩, p := 493333, hp := Block40704.hp493333, r := 408022, t := 105553, hrt := by decide, hc1 := Block40704.hc1493333, hpExp := Block40704.hpExp493333, ht := by decide },
  { original := ⟨40921, by norm_num⟩, p := 493351, hp := Block40704.hp493351, r := 77349, t := 326821, hrt := by decide, hc1 := Block40704.hc1493351, hpExp := Block40704.hpExp493351, ht := by decide },
  { original := ⟨40922, by norm_num⟩, p := 493351, hp := Block40704.hp493351, r := 284200, t := 378476, hrt := by decide, hc1 := Block40704.hc1493351, hpExp := Block40704.hpExp493351, ht := by decide },
  { original := ⟨40923, by norm_num⟩, p := 493351, hp := Block40704.hp493351, r := 472938, t := 281405, hrt := by decide, hc1 := Block40704.hc1493351, hpExp := Block40704.hpExp493351, ht := by decide },
  { original := ⟨40924, by norm_num⟩, p := 493393, hp := Block40704.hp493393, r := 415499, t := 457063, hrt := by decide, hc1 := Block40704.hc1493393, hpExp := Block40704.hpExp493393, ht := by decide },
  { original := ⟨40925, by norm_num⟩, p := 493397, hp := Block40704.hp493397, r := 279903, t := 17450, hrt := by decide, hc1 := Block40704.hc1493397, hpExp := Block40704.hpExp493397, ht := by decide },
  { original := ⟨40926, by norm_num⟩, p := 493403, hp := Block40704.hp493403, r := 238207, t := 316454, hrt := by decide, hc1 := Block40704.hc1493403, hpExp := Block40704.hpExp493403, ht := by decide },
  { original := ⟨40927, by norm_num⟩, p := 493403, hp := Block40704.hp493403, r := 367271, t := 417359, hrt := by decide, hc1 := Block40704.hc1493403, hpExp := Block40704.hpExp493403, ht := by decide },
  { original := ⟨40928, by norm_num⟩, p := 493403, hp := Block40704.hp493403, r := 471537, t := 252993, hrt := by decide, hc1 := Block40704.hc1493403, hpExp := Block40704.hpExp493403, ht := by decide },
  { original := ⟨40929, by norm_num⟩, p := 493447, hp := Block40704.hp493447, r := 138181, t := 441796, hrt := by decide, hc1 := Block40704.hc1493447, hpExp := Block40704.hpExp493447, ht := by decide },
  { original := ⟨40930, by norm_num⟩, p := 493463, hp := Block40704.hp493463, r := 293851, t := 333912, hrt := by decide, hc1 := Block40704.hc1493463, hpExp := Block40704.hpExp493463, ht := by decide },
  { original := ⟨40931, by norm_num⟩, p := 493481, hp := Block40704.hp493481, r := 194397, t := 110707, hrt := by decide, hc1 := Block40704.hc1493481, hpExp := Block40704.hpExp493481, ht := by decide },
  { original := ⟨40932, by norm_num⟩, p := 493523, hp := Block40704.hp493523, r := 153053, t := 466784, hrt := by decide, hc1 := Block40704.hc1493523, hpExp := Block40704.hpExp493523, ht := by decide },
  { original := ⟨40933, by norm_num⟩, p := 493531, hp := Block40704.hp493531, r := 61283, t := 313835, hrt := by decide, hc1 := Block40704.hc1493531, hpExp := Block40704.hpExp493531, ht := by decide },
  { original := ⟨40934, by norm_num⟩, p := 493541, hp := Block40704.hp493541, r := 423049, t := 88503, hrt := by decide, hc1 := Block40704.hc1493541, hpExp := Block40704.hpExp493541, ht := by decide },
  { original := ⟨40935, by norm_num⟩, p := 493573, hp := Block40704.hp493573, r := 78809, t := 90266, hrt := by decide, hc1 := Block40704.hc1493573, hpExp := Block40704.hpExp493573, ht := by decide },
  { original := ⟨40936, by norm_num⟩, p := 493579, hp := Block40704.hp493579, r := 333093, t := 374420, hrt := by decide, hc1 := Block40704.hc1493579, hpExp := Block40704.hpExp493579, ht := by decide },
  { original := ⟨40937, by norm_num⟩, p := 493583, hp := Block40704.hp493583, r := 297458, t := 378575, hrt := by decide, hc1 := Block40704.hc1493583, hpExp := Block40704.hpExp493583, ht := by decide },
  { original := ⟨40938, by norm_num⟩, p := 493583, hp := Block40704.hp493583, r := 339077, t := 14253, hrt := by decide, hc1 := Block40704.hc1493583, hpExp := Block40704.hpExp493583, ht := by decide },
  { original := ⟨40939, by norm_num⟩, p := 493583, hp := Block40704.hp493583, r := 396816, t := 100755, hrt := by decide, hc1 := Block40704.hc1493583, hpExp := Block40704.hpExp493583, ht := by decide },
  { original := ⟨40940, by norm_num⟩, p := 493627, hp := Block40704.hp493627, r := 142465, t := 343999, hrt := by decide, hc1 := Block40704.hc1493627, hpExp := Block40704.hpExp493627, ht := by decide },
  { original := ⟨40941, by norm_num⟩, p := 493657, hp := Block40704.hp493657, r := 40491, t := 70938, hrt := by decide, hc1 := Block40704.hc1493657, hpExp := Block40704.hpExp493657, ht := by decide },
  { original := ⟨40942, by norm_num⟩, p := 493693, hp := Block40704.hp493693, r := 361207, t := 351154, hrt := by decide, hc1 := Block40704.hc1493693, hpExp := Block40704.hpExp493693, ht := by decide },
  { original := ⟨40943, by norm_num⟩, p := 493709, hp := Block40704.hp493709, r := 40303, t := 426562, hrt := by decide, hc1 := Block40704.hc1493709, hpExp := Block40704.hpExp493709, ht := by decide },
  { original := ⟨40944, by norm_num⟩, p := 493709, hp := Block40704.hp493709, r := 188215, t := 385502, hrt := by decide, hc1 := Block40704.hc1493709, hpExp := Block40704.hpExp493709, ht := by decide },
  { original := ⟨40945, by norm_num⟩, p := 493709, hp := Block40704.hp493709, r := 379578, t := 175354, hrt := by decide, hc1 := Block40704.hc1493709, hpExp := Block40704.hpExp493709, ht := by decide },
  { original := ⟨40946, by norm_num⟩, p := 493711, hp := Block40704.hp493711, r := 277025, t := 180907, hrt := by decide, hc1 := Block40704.hc1493711, hpExp := Block40704.hpExp493711, ht := by decide },
  { original := ⟨40947, by norm_num⟩, p := 493721, hp := Block40704.hp493721, r := 228032, t := 86984, hrt := by decide, hc1 := Block40704.hc1493721, hpExp := Block40704.hpExp493721, ht := by decide },
  { original := ⟨40948, by norm_num⟩, p := 493729, hp := Block40704.hp493729, r := 90525, t := 158722, hrt := by decide, hc1 := Block40704.hc1493729, hpExp := Block40704.hpExp493729, ht := by decide },
  { original := ⟨40949, by norm_num⟩, p := 493733, hp := Block40704.hp493733, r := 188519, t := 418714, hrt := by decide, hc1 := Block40704.hc1493733, hpExp := Block40704.hpExp493733, ht := by decide },
  { original := ⟨40950, by norm_num⟩, p := 493733, hp := Block40704.hp493733, r := 348708, t := 260212, hrt := by decide, hc1 := Block40704.hc1493733, hpExp := Block40704.hpExp493733, ht := by decide },
  { original := ⟨40951, by norm_num⟩, p := 493733, hp := Block40704.hp493733, r := 432309, t := 308540, hrt := by decide, hc1 := Block40704.hc1493733, hpExp := Block40704.hpExp493733, ht := by decide },
  { original := ⟨40952, by norm_num⟩, p := 493747, hp := Block40704.hp493747, r := 320389, t := 472726, hrt := by decide, hc1 := Block40704.hc1493747, hpExp := Block40704.hpExp493747, ht := by decide },
  { original := ⟨40953, by norm_num⟩, p := 493777, hp := Block40704.hp493777, r := 239679, t := 199943, hrt := by decide, hc1 := Block40704.hc1493777, hpExp := Block40704.hpExp493777, ht := by decide },
  { original := ⟨40954, by norm_num⟩, p := 493793, hp := Block40704.hp493793, r := 428876, t := 209490, hrt := by decide, hc1 := Block40704.hc1493793, hpExp := Block40704.hpExp493793, ht := by decide },
  { original := ⟨40955, by norm_num⟩, p := 493811, hp := Block40704.hp493811, r := 341564, t := 447369, hrt := by decide, hc1 := Block40704.hc1493811, hpExp := Block40704.hpExp493811, ht := by decide },
  { original := ⟨40956, by norm_num⟩, p := 493817, hp := Block40704.hp493817, r := 451087, t := 459400, hrt := by decide, hc1 := Block40704.hc1493817, hpExp := Block40704.hpExp493817, ht := by decide },
  { original := ⟨40957, by norm_num⟩, p := 493853, hp := Block40704.hp493853, r := 114145, t := 28265, hrt := by decide, hc1 := Block40704.hc1493853, hpExp := Block40704.hpExp493853, ht := by decide },
  { original := ⟨40958, by norm_num⟩, p := 493853, hp := Block40704.hp493853, r := 222674, t := 108367, hrt := by decide, hc1 := Block40704.hc1493853, hpExp := Block40704.hpExp493853, ht := by decide },
  { original := ⟨40959, by norm_num⟩, p := 493853, hp := Block40704.hp493853, r := 292848, t := 357221, hrt := by decide, hc1 := Block40704.hc1493853, hpExp := Block40704.hpExp493853, ht := by decide },
  { original := ⟨40960, by norm_num⟩, p := 493873, hp := Block40704.hp493873, r := 162636, t := 265140, hrt := by decide, hc1 := Block40704.hc1493873, hpExp := Block40704.hpExp493873, ht := by decide },
  { original := ⟨40961, by norm_num⟩, p := 493877, hp := Block40704.hp493877, r := 69321, t := 75123, hrt := by decide, hc1 := Block40704.hc1493877, hpExp := Block40704.hpExp493877, ht := by decide },
  { original := ⟨40962, by norm_num⟩, p := 493877, hp := Block40704.hp493877, r := 346695, t := 61820, hrt := by decide, hc1 := Block40704.hc1493877, hpExp := Block40704.hpExp493877, ht := by decide },
  { original := ⟨40963, by norm_num⟩, p := 493877, hp := Block40704.hp493877, r := 394453, t := 356934, hrt := by decide, hc1 := Block40704.hc1493877, hpExp := Block40704.hpExp493877, ht := by decide },
  { original := ⟨40964, by norm_num⟩, p := 493897, hp := Block40704.hp493897, r := 157658, t := 209523, hrt := by decide, hc1 := Block40704.hc1493897, hpExp := Block40704.hpExp493897, ht := by decide },
  { original := ⟨40965, by norm_num⟩, p := 493919, hp := Block40704.hp493919, r := 225217, t := 155892, hrt := by decide, hc1 := Block40704.hc1493919, hpExp := Block40704.hpExp493919, ht := by decide },
  { original := ⟨40966, by norm_num⟩, p := 493931, hp := Block40704.hp493931, r := 21354, t := 447463, hrt := by decide, hc1 := Block40704.hc1493931, hpExp := Block40704.hpExp493931, ht := by decide },
  { original := ⟨40967, by norm_num⟩, p := 493937, hp := Block40704.hp493937, r := 111952, t := 486755, hrt := by decide, hc1 := Block40704.hc1493937, hpExp := Block40704.hpExp493937, ht := by decide },
  { original := ⟨40968, by norm_num⟩, p := 493967, hp := Block40704.hp493967, r := 226873, t := 80038, hrt := by decide, hc1 := Block40704.hc1493967, hpExp := Block40704.hpExp493967, ht := by decide },
  { original := ⟨40969, by norm_num⟩, p := 493973, hp := Block40704.hp493973, r := 402406, t := 162483, hrt := by decide, hc1 := Block40704.hc1493973, hpExp := Block40704.hpExp493973, ht := by decide },
  { original := ⟨40970, by norm_num⟩, p := 493979, hp := Block40704.hp493979, r := 220124, t := 149588, hrt := by decide, hc1 := Block40704.hc1493979, hpExp := Block40704.hpExp493979, ht := by decide },
  { original := ⟨40971, by norm_num⟩, p := 493993, hp := Block40704.hp493993, r := 412082, t := 133166, hrt := by decide, hc1 := Block40704.hc1493993, hpExp := Block40704.hpExp493993, ht := by decide },
  { original := ⟨40972, by norm_num⟩, p := 494023, hp := Block40704.hp494023, r := 199347, t := 315390, hrt := by decide, hc1 := Block40704.hc1494023, hpExp := Block40704.hpExp494023, ht := by decide },
  { original := ⟨40973, by norm_num⟩, p := 494023, hp := Block40704.hp494023, r := 352035, t := 185741, hrt := by decide, hc1 := Block40704.hc1494023, hpExp := Block40704.hpExp494023, ht := by decide },
  { original := ⟨40974, by norm_num⟩, p := 494023, hp := Block40704.hp494023, r := 463068, t := 486915, hrt := by decide, hc1 := Block40704.hc1494023, hpExp := Block40704.hpExp494023, ht := by decide },
  { original := ⟨40975, by norm_num⟩, p := 494041, hp := Block40704.hp494041, r := 215023, t := 393820, hrt := by decide, hc1 := Block40704.hc1494041, hpExp := Block40704.hpExp494041, ht := by decide },
  { original := ⟨40976, by norm_num⟩, p := 494093, hp := Block40704.hp494093, r := 117158, t := 303521, hrt := by decide, hc1 := Block40704.hc1494093, hpExp := Block40704.hpExp494093, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime40704 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert40704 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert40704_original : CertSeq 40704 cert40704 := by intro i; fin_cases i <;> rfl

theorem cert40704_rawRoot (i : Fin 256) : rawEval (cert40704 i).p (cert40704 i).r = 0 := by
  exact cert_rawRoot (cert40704 i)

@[simp] theorem prime40704_absNorm (i : Fin 256) :
    (prime40704 i).asIdeal.absNorm = (cert40704 i).p := by
  simp [prime40704]

@[simp] theorem prime40704_inertiaDeg (i : Fin 256) :
    (prime40704 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime40704]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert40704_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert40704_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40704_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40704_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
