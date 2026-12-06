import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block62976
theorem hp789587 : Nat.Prime 789587 := by norm_num
theorem hc1789587 : (K28Cubic.c1 : ZMod 789587) ≠ 0 := by decide
theorem hpExp789587 : ¬ 789587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789611 : Nat.Prime 789611 := by norm_num
theorem hc1789611 : (K28Cubic.c1 : ZMod 789611) ≠ 0 := by decide
theorem hpExp789611 : ¬ 789611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789623 : Nat.Prime 789623 := by norm_num
theorem hc1789623 : (K28Cubic.c1 : ZMod 789623) ≠ 0 := by decide
theorem hpExp789623 : ¬ 789623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789673 : Nat.Prime 789673 := by norm_num
theorem hc1789673 : (K28Cubic.c1 : ZMod 789673) ≠ 0 := by decide
theorem hpExp789673 : ¬ 789673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789683 : Nat.Prime 789683 := by norm_num
theorem hc1789683 : (K28Cubic.c1 : ZMod 789683) ≠ 0 := by decide
theorem hpExp789683 : ¬ 789683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789713 : Nat.Prime 789713 := by norm_num
theorem hc1789713 : (K28Cubic.c1 : ZMod 789713) ≠ 0 := by decide
theorem hpExp789713 : ¬ 789713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789721 : Nat.Prime 789721 := by norm_num
theorem hc1789721 : (K28Cubic.c1 : ZMod 789721) ≠ 0 := by decide
theorem hpExp789721 : ¬ 789721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789731 : Nat.Prime 789731 := by norm_num
theorem hc1789731 : (K28Cubic.c1 : ZMod 789731) ≠ 0 := by decide
theorem hpExp789731 : ¬ 789731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789749 : Nat.Prime 789749 := by norm_num
theorem hc1789749 : (K28Cubic.c1 : ZMod 789749) ≠ 0 := by decide
theorem hpExp789749 : ¬ 789749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789823 : Nat.Prime 789823 := by norm_num
theorem hc1789823 : (K28Cubic.c1 : ZMod 789823) ≠ 0 := by decide
theorem hpExp789823 : ¬ 789823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789829 : Nat.Prime 789829 := by norm_num
theorem hc1789829 : (K28Cubic.c1 : ZMod 789829) ≠ 0 := by decide
theorem hpExp789829 : ¬ 789829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789851 : Nat.Prime 789851 := by norm_num
theorem hc1789851 : (K28Cubic.c1 : ZMod 789851) ≠ 0 := by decide
theorem hpExp789851 : ¬ 789851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789857 : Nat.Prime 789857 := by norm_num
theorem hc1789857 : (K28Cubic.c1 : ZMod 789857) ≠ 0 := by decide
theorem hpExp789857 : ¬ 789857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789883 : Nat.Prime 789883 := by norm_num
theorem hc1789883 : (K28Cubic.c1 : ZMod 789883) ≠ 0 := by decide
theorem hpExp789883 : ¬ 789883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789941 : Nat.Prime 789941 := by norm_num
theorem hc1789941 : (K28Cubic.c1 : ZMod 789941) ≠ 0 := by decide
theorem hpExp789941 : ¬ 789941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789959 : Nat.Prime 789959 := by norm_num
theorem hc1789959 : (K28Cubic.c1 : ZMod 789959) ≠ 0 := by decide
theorem hpExp789959 : ¬ 789959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789961 : Nat.Prime 789961 := by norm_num
theorem hc1789961 : (K28Cubic.c1 : ZMod 789961) ≠ 0 := by decide
theorem hpExp789961 : ¬ 789961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789967 : Nat.Prime 789967 := by norm_num
theorem hc1789967 : (K28Cubic.c1 : ZMod 789967) ≠ 0 := by decide
theorem hpExp789967 : ¬ 789967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789977 : Nat.Prime 789977 := by norm_num
theorem hc1789977 : (K28Cubic.c1 : ZMod 789977) ≠ 0 := by decide
theorem hpExp789977 : ¬ 789977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790003 : Nat.Prime 790003 := by norm_num
theorem hc1790003 : (K28Cubic.c1 : ZMod 790003) ≠ 0 := by decide
theorem hpExp790003 : ¬ 790003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790021 : Nat.Prime 790021 := by norm_num
theorem hc1790021 : (K28Cubic.c1 : ZMod 790021) ≠ 0 := by decide
theorem hpExp790021 : ¬ 790021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790033 : Nat.Prime 790033 := by norm_num
theorem hc1790033 : (K28Cubic.c1 : ZMod 790033) ≠ 0 := by decide
theorem hpExp790033 : ¬ 790033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790043 : Nat.Prime 790043 := by norm_num
theorem hc1790043 : (K28Cubic.c1 : ZMod 790043) ≠ 0 := by decide
theorem hpExp790043 : ¬ 790043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790051 : Nat.Prime 790051 := by norm_num
theorem hc1790051 : (K28Cubic.c1 : ZMod 790051) ≠ 0 := by decide
theorem hpExp790051 : ¬ 790051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790057 : Nat.Prime 790057 := by norm_num
theorem hc1790057 : (K28Cubic.c1 : ZMod 790057) ≠ 0 := by decide
theorem hpExp790057 : ¬ 790057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790087 : Nat.Prime 790087 := by norm_num
theorem hc1790087 : (K28Cubic.c1 : ZMod 790087) ≠ 0 := by decide
theorem hpExp790087 : ¬ 790087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790121 : Nat.Prime 790121 := by norm_num
theorem hc1790121 : (K28Cubic.c1 : ZMod 790121) ≠ 0 := by decide
theorem hpExp790121 : ¬ 790121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790169 : Nat.Prime 790169 := by norm_num
theorem hc1790169 : (K28Cubic.c1 : ZMod 790169) ≠ 0 := by decide
theorem hpExp790169 : ¬ 790169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790189 : Nat.Prime 790189 := by norm_num
theorem hc1790189 : (K28Cubic.c1 : ZMod 790189) ≠ 0 := by decide
theorem hpExp790189 : ¬ 790189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790199 : Nat.Prime 790199 := by norm_num
theorem hc1790199 : (K28Cubic.c1 : ZMod 790199) ≠ 0 := by decide
theorem hpExp790199 : ¬ 790199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790219 : Nat.Prime 790219 := by norm_num
theorem hc1790219 : (K28Cubic.c1 : ZMod 790219) ≠ 0 := by decide
theorem hpExp790219 : ¬ 790219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790241 : Nat.Prime 790241 := by norm_num
theorem hc1790241 : (K28Cubic.c1 : ZMod 790241) ≠ 0 := by decide
theorem hpExp790241 : ¬ 790241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790261 : Nat.Prime 790261 := by norm_num
theorem hc1790261 : (K28Cubic.c1 : ZMod 790261) ≠ 0 := by decide
theorem hpExp790261 : ¬ 790261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790271 : Nat.Prime 790271 := by norm_num
theorem hc1790271 : (K28Cubic.c1 : ZMod 790271) ≠ 0 := by decide
theorem hpExp790271 : ¬ 790271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790277 : Nat.Prime 790277 := by norm_num
theorem hc1790277 : (K28Cubic.c1 : ZMod 790277) ≠ 0 := by decide
theorem hpExp790277 : ¬ 790277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790289 : Nat.Prime 790289 := by norm_num
theorem hc1790289 : (K28Cubic.c1 : ZMod 790289) ≠ 0 := by decide
theorem hpExp790289 : ¬ 790289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790291 : Nat.Prime 790291 := by norm_num
theorem hc1790291 : (K28Cubic.c1 : ZMod 790291) ≠ 0 := by decide
theorem hpExp790291 : ¬ 790291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790327 : Nat.Prime 790327 := by norm_num
theorem hc1790327 : (K28Cubic.c1 : ZMod 790327) ≠ 0 := by decide
theorem hpExp790327 : ¬ 790327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790331 : Nat.Prime 790331 := by norm_num
theorem hc1790331 : (K28Cubic.c1 : ZMod 790331) ≠ 0 := by decide
theorem hpExp790331 : ¬ 790331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790333 : Nat.Prime 790333 := by norm_num
theorem hc1790333 : (K28Cubic.c1 : ZMod 790333) ≠ 0 := by decide
theorem hpExp790333 : ¬ 790333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790369 : Nat.Prime 790369 := by norm_num
theorem hc1790369 : (K28Cubic.c1 : ZMod 790369) ≠ 0 := by decide
theorem hpExp790369 : ¬ 790369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790417 : Nat.Prime 790417 := by norm_num
theorem hc1790417 : (K28Cubic.c1 : ZMod 790417) ≠ 0 := by decide
theorem hpExp790417 : ¬ 790417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790421 : Nat.Prime 790421 := by norm_num
theorem hc1790421 : (K28Cubic.c1 : ZMod 790421) ≠ 0 := by decide
theorem hpExp790421 : ¬ 790421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790429 : Nat.Prime 790429 := by norm_num
theorem hc1790429 : (K28Cubic.c1 : ZMod 790429) ≠ 0 := by decide
theorem hpExp790429 : ¬ 790429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790451 : Nat.Prime 790451 := by norm_num
theorem hc1790451 : (K28Cubic.c1 : ZMod 790451) ≠ 0 := by decide
theorem hpExp790451 : ¬ 790451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790459 : Nat.Prime 790459 := by norm_num
theorem hc1790459 : (K28Cubic.c1 : ZMod 790459) ≠ 0 := by decide
theorem hpExp790459 : ¬ 790459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790481 : Nat.Prime 790481 := by norm_num
theorem hc1790481 : (K28Cubic.c1 : ZMod 790481) ≠ 0 := by decide
theorem hpExp790481 : ¬ 790481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790501 : Nat.Prime 790501 := by norm_num
theorem hc1790501 : (K28Cubic.c1 : ZMod 790501) ≠ 0 := by decide
theorem hpExp790501 : ¬ 790501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790513 : Nat.Prime 790513 := by norm_num
theorem hc1790513 : (K28Cubic.c1 : ZMod 790513) ≠ 0 := by decide
theorem hpExp790513 : ¬ 790513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790519 : Nat.Prime 790519 := by norm_num
theorem hc1790519 : (K28Cubic.c1 : ZMod 790519) ≠ 0 := by decide
theorem hpExp790519 : ¬ 790519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790547 : Nat.Prime 790547 := by norm_num
theorem hc1790547 : (K28Cubic.c1 : ZMod 790547) ≠ 0 := by decide
theorem hpExp790547 : ¬ 790547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790583 : Nat.Prime 790583 := by norm_num
theorem hc1790583 : (K28Cubic.c1 : ZMod 790583) ≠ 0 := by decide
theorem hpExp790583 : ¬ 790583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790613 : Nat.Prime 790613 := by norm_num
theorem hc1790613 : (K28Cubic.c1 : ZMod 790613) ≠ 0 := by decide
theorem hpExp790613 : ¬ 790613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790633 : Nat.Prime 790633 := by norm_num
theorem hc1790633 : (K28Cubic.c1 : ZMod 790633) ≠ 0 := by decide
theorem hpExp790633 : ¬ 790633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790649 : Nat.Prime 790649 := by norm_num
theorem hc1790649 : (K28Cubic.c1 : ZMod 790649) ≠ 0 := by decide
theorem hpExp790649 : ¬ 790649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790651 : Nat.Prime 790651 := by norm_num
theorem hc1790651 : (K28Cubic.c1 : ZMod 790651) ≠ 0 := by decide
theorem hpExp790651 : ¬ 790651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790693 : Nat.Prime 790693 := by norm_num
theorem hc1790693 : (K28Cubic.c1 : ZMod 790693) ≠ 0 := by decide
theorem hpExp790693 : ¬ 790693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790733 : Nat.Prime 790733 := by norm_num
theorem hc1790733 : (K28Cubic.c1 : ZMod 790733) ≠ 0 := by decide
theorem hpExp790733 : ¬ 790733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790739 : Nat.Prime 790739 := by norm_num
theorem hc1790739 : (K28Cubic.c1 : ZMod 790739) ≠ 0 := by decide
theorem hpExp790739 : ¬ 790739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790747 : Nat.Prime 790747 := by norm_num
theorem hc1790747 : (K28Cubic.c1 : ZMod 790747) ≠ 0 := by decide
theorem hpExp790747 : ¬ 790747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790793 : Nat.Prime 790793 := by norm_num
theorem hc1790793 : (K28Cubic.c1 : ZMod 790793) ≠ 0 := by decide
theorem hpExp790793 : ¬ 790793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790817 : Nat.Prime 790817 := by norm_num
theorem hc1790817 : (K28Cubic.c1 : ZMod 790817) ≠ 0 := by decide
theorem hpExp790817 : ¬ 790817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790819 : Nat.Prime 790819 := by norm_num
theorem hc1790819 : (K28Cubic.c1 : ZMod 790819) ≠ 0 := by decide
theorem hpExp790819 : ¬ 790819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790831 : Nat.Prime 790831 := by norm_num
theorem hc1790831 : (K28Cubic.c1 : ZMod 790831) ≠ 0 := by decide
theorem hpExp790831 : ¬ 790831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790843 : Nat.Prime 790843 := by norm_num
theorem hc1790843 : (K28Cubic.c1 : ZMod 790843) ≠ 0 := by decide
theorem hpExp790843 : ¬ 790843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790861 : Nat.Prime 790861 := by norm_num
theorem hc1790861 : (K28Cubic.c1 : ZMod 790861) ≠ 0 := by decide
theorem hpExp790861 : ¬ 790861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790883 : Nat.Prime 790883 := by norm_num
theorem hc1790883 : (K28Cubic.c1 : ZMod 790883) ≠ 0 := by decide
theorem hpExp790883 : ¬ 790883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790927 : Nat.Prime 790927 := by norm_num
theorem hc1790927 : (K28Cubic.c1 : ZMod 790927) ≠ 0 := by decide
theorem hpExp790927 : ¬ 790927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790957 : Nat.Prime 790957 := by norm_num
theorem hc1790957 : (K28Cubic.c1 : ZMod 790957) ≠ 0 := by decide
theorem hpExp790957 : ¬ 790957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790961 : Nat.Prime 790961 := by norm_num
theorem hc1790961 : (K28Cubic.c1 : ZMod 790961) ≠ 0 := by decide
theorem hpExp790961 : ¬ 790961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790967 : Nat.Prime 790967 := by norm_num
theorem hc1790967 : (K28Cubic.c1 : ZMod 790967) ≠ 0 := by decide
theorem hpExp790967 : ¬ 790967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790969 : Nat.Prime 790969 := by norm_num
theorem hc1790969 : (K28Cubic.c1 : ZMod 790969) ≠ 0 := by decide
theorem hpExp790969 : ¬ 790969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790991 : Nat.Prime 790991 := by norm_num
theorem hc1790991 : (K28Cubic.c1 : ZMod 790991) ≠ 0 := by decide
theorem hpExp790991 : ¬ 790991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp790997 : Nat.Prime 790997 := by norm_num
theorem hc1790997 : (K28Cubic.c1 : ZMod 790997) ≠ 0 := by decide
theorem hpExp790997 : ¬ 790997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 790997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791047 : Nat.Prime 791047 := by norm_num
theorem hc1791047 : (K28Cubic.c1 : ZMod 791047) ≠ 0 := by decide
theorem hpExp791047 : ¬ 791047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791099 : Nat.Prime 791099 := by norm_num
theorem hc1791099 : (K28Cubic.c1 : ZMod 791099) ≠ 0 := by decide
theorem hpExp791099 : ¬ 791099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791117 : Nat.Prime 791117 := by norm_num
theorem hc1791117 : (K28Cubic.c1 : ZMod 791117) ≠ 0 := by decide
theorem hpExp791117 : ¬ 791117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791159 : Nat.Prime 791159 := by norm_num
theorem hc1791159 : (K28Cubic.c1 : ZMod 791159) ≠ 0 := by decide
theorem hpExp791159 : ¬ 791159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791209 : Nat.Prime 791209 := by norm_num
theorem hc1791209 : (K28Cubic.c1 : ZMod 791209) ≠ 0 := by decide
theorem hpExp791209 : ¬ 791209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791233 : Nat.Prime 791233 := by norm_num
theorem hc1791233 : (K28Cubic.c1 : ZMod 791233) ≠ 0 := by decide
theorem hpExp791233 : ¬ 791233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791257 : Nat.Prime 791257 := by norm_num
theorem hc1791257 : (K28Cubic.c1 : ZMod 791257) ≠ 0 := by decide
theorem hpExp791257 : ¬ 791257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791261 : Nat.Prime 791261 := by norm_num
theorem hc1791261 : (K28Cubic.c1 : ZMod 791261) ≠ 0 := by decide
theorem hpExp791261 : ¬ 791261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791291 : Nat.Prime 791291 := by norm_num
theorem hc1791291 : (K28Cubic.c1 : ZMod 791291) ≠ 0 := by decide
theorem hpExp791291 : ¬ 791291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791309 : Nat.Prime 791309 := by norm_num
theorem hc1791309 : (K28Cubic.c1 : ZMod 791309) ≠ 0 := by decide
theorem hpExp791309 : ¬ 791309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791317 : Nat.Prime 791317 := by norm_num
theorem hc1791317 : (K28Cubic.c1 : ZMod 791317) ≠ 0 := by decide
theorem hpExp791317 : ¬ 791317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791321 : Nat.Prime 791321 := by norm_num
theorem hc1791321 : (K28Cubic.c1 : ZMod 791321) ≠ 0 := by decide
theorem hpExp791321 : ¬ 791321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791363 : Nat.Prime 791363 := by norm_num
theorem hc1791363 : (K28Cubic.c1 : ZMod 791363) ≠ 0 := by decide
theorem hpExp791363 : ¬ 791363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791377 : Nat.Prime 791377 := by norm_num
theorem hc1791377 : (K28Cubic.c1 : ZMod 791377) ≠ 0 := by decide
theorem hpExp791377 : ¬ 791377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791387 : Nat.Prime 791387 := by norm_num
theorem hc1791387 : (K28Cubic.c1 : ZMod 791387) ≠ 0 := by decide
theorem hpExp791387 : ¬ 791387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791411 : Nat.Prime 791411 := by norm_num
theorem hc1791411 : (K28Cubic.c1 : ZMod 791411) ≠ 0 := by decide
theorem hpExp791411 : ¬ 791411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791419 : Nat.Prime 791419 := by norm_num
theorem hc1791419 : (K28Cubic.c1 : ZMod 791419) ≠ 0 := by decide
theorem hpExp791419 : ¬ 791419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791443 : Nat.Prime 791443 := by norm_num
theorem hc1791443 : (K28Cubic.c1 : ZMod 791443) ≠ 0 := by decide
theorem hpExp791443 : ¬ 791443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791473 : Nat.Prime 791473 := by norm_num
theorem hc1791473 : (K28Cubic.c1 : ZMod 791473) ≠ 0 := by decide
theorem hpExp791473 : ¬ 791473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791543 : Nat.Prime 791543 := by norm_num
theorem hc1791543 : (K28Cubic.c1 : ZMod 791543) ≠ 0 := by decide
theorem hpExp791543 : ¬ 791543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791563 : Nat.Prime 791563 := by norm_num
theorem hc1791563 : (K28Cubic.c1 : ZMod 791563) ≠ 0 := by decide
theorem hpExp791563 : ¬ 791563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791657 : Nat.Prime 791657 := by norm_num
theorem hc1791657 : (K28Cubic.c1 : ZMod 791657) ≠ 0 := by decide
theorem hpExp791657 : ¬ 791657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791663 : Nat.Prime 791663 := by norm_num
theorem hc1791663 : (K28Cubic.c1 : ZMod 791663) ≠ 0 := by decide
theorem hpExp791663 : ¬ 791663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791677 : Nat.Prime 791677 := by norm_num
theorem hc1791677 : (K28Cubic.c1 : ZMod 791677) ≠ 0 := by decide
theorem hpExp791677 : ¬ 791677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791699 : Nat.Prime 791699 := by norm_num
theorem hc1791699 : (K28Cubic.c1 : ZMod 791699) ≠ 0 := by decide
theorem hpExp791699 : ¬ 791699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791773 : Nat.Prime 791773 := by norm_num
theorem hc1791773 : (K28Cubic.c1 : ZMod 791773) ≠ 0 := by decide
theorem hpExp791773 : ¬ 791773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791783 : Nat.Prime 791783 := by norm_num
theorem hc1791783 : (K28Cubic.c1 : ZMod 791783) ≠ 0 := by decide
theorem hpExp791783 : ¬ 791783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791789 : Nat.Prime 791789 := by norm_num
theorem hc1791789 : (K28Cubic.c1 : ZMod 791789) ≠ 0 := by decide
theorem hpExp791789 : ¬ 791789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791801 : Nat.Prime 791801 := by norm_num
theorem hc1791801 : (K28Cubic.c1 : ZMod 791801) ≠ 0 := by decide
theorem hpExp791801 : ¬ 791801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791803 : Nat.Prime 791803 := by norm_num
theorem hc1791803 : (K28Cubic.c1 : ZMod 791803) ≠ 0 := by decide
theorem hpExp791803 : ¬ 791803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791827 : Nat.Prime 791827 := by norm_num
theorem hc1791827 : (K28Cubic.c1 : ZMod 791827) ≠ 0 := by decide
theorem hpExp791827 : ¬ 791827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791849 : Nat.Prime 791849 := by norm_num
theorem hc1791849 : (K28Cubic.c1 : ZMod 791849) ≠ 0 := by decide
theorem hpExp791849 : ¬ 791849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791851 : Nat.Prime 791851 := by norm_num
theorem hc1791851 : (K28Cubic.c1 : ZMod 791851) ≠ 0 := by decide
theorem hpExp791851 : ¬ 791851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791897 : Nat.Prime 791897 := by norm_num
theorem hc1791897 : (K28Cubic.c1 : ZMod 791897) ≠ 0 := by decide
theorem hpExp791897 : ¬ 791897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791899 : Nat.Prime 791899 := by norm_num
theorem hc1791899 : (K28Cubic.c1 : ZMod 791899) ≠ 0 := by decide
theorem hpExp791899 : ¬ 791899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791927 : Nat.Prime 791927 := by norm_num
theorem hc1791927 : (K28Cubic.c1 : ZMod 791927) ≠ 0 := by decide
theorem hpExp791927 : ¬ 791927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791933 : Nat.Prime 791933 := by norm_num
theorem hc1791933 : (K28Cubic.c1 : ZMod 791933) ≠ 0 := by decide
theorem hpExp791933 : ¬ 791933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791951 : Nat.Prime 791951 := by norm_num
theorem hc1791951 : (K28Cubic.c1 : ZMod 791951) ≠ 0 := by decide
theorem hpExp791951 : ¬ 791951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791969 : Nat.Prime 791969 := by norm_num
theorem hc1791969 : (K28Cubic.c1 : ZMod 791969) ≠ 0 := by decide
theorem hpExp791969 : ¬ 791969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791971 : Nat.Prime 791971 := by norm_num
theorem hc1791971 : (K28Cubic.c1 : ZMod 791971) ≠ 0 := by decide
theorem hpExp791971 : ¬ 791971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp791993 : Nat.Prime 791993 := by norm_num
theorem hc1791993 : (K28Cubic.c1 : ZMod 791993) ≠ 0 := by decide
theorem hpExp791993 : ¬ 791993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 791993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792031 : Nat.Prime 792031 := by norm_num
theorem hc1792031 : (K28Cubic.c1 : ZMod 792031) ≠ 0 := by decide
theorem hpExp792031 : ¬ 792031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792037 : Nat.Prime 792037 := by norm_num
theorem hc1792037 : (K28Cubic.c1 : ZMod 792037) ≠ 0 := by decide
theorem hpExp792037 : ¬ 792037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792041 : Nat.Prime 792041 := by norm_num
theorem hc1792041 : (K28Cubic.c1 : ZMod 792041) ≠ 0 := by decide
theorem hpExp792041 : ¬ 792041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792049 : Nat.Prime 792049 := by norm_num
theorem hc1792049 : (K28Cubic.c1 : ZMod 792049) ≠ 0 := by decide
theorem hpExp792049 : ¬ 792049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792061 : Nat.Prime 792061 := by norm_num
theorem hc1792061 : (K28Cubic.c1 : ZMod 792061) ≠ 0 := by decide
theorem hpExp792061 : ¬ 792061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792067 : Nat.Prime 792067 := by norm_num
theorem hc1792067 : (K28Cubic.c1 : ZMod 792067) ≠ 0 := by decide
theorem hpExp792067 : ¬ 792067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792073 : Nat.Prime 792073 := by norm_num
theorem hc1792073 : (K28Cubic.c1 : ZMod 792073) ≠ 0 := by decide
theorem hpExp792073 : ¬ 792073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792101 : Nat.Prime 792101 := by norm_num
theorem hc1792101 : (K28Cubic.c1 : ZMod 792101) ≠ 0 := by decide
theorem hpExp792101 : ¬ 792101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792131 : Nat.Prime 792131 := by norm_num
theorem hc1792131 : (K28Cubic.c1 : ZMod 792131) ≠ 0 := by decide
theorem hpExp792131 : ¬ 792131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792151 : Nat.Prime 792151 := by norm_num
theorem hc1792151 : (K28Cubic.c1 : ZMod 792151) ≠ 0 := by decide
theorem hpExp792151 : ¬ 792151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792163 : Nat.Prime 792163 := by norm_num
theorem hc1792163 : (K28Cubic.c1 : ZMod 792163) ≠ 0 := by decide
theorem hpExp792163 : ¬ 792163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792179 : Nat.Prime 792179 := by norm_num
theorem hc1792179 : (K28Cubic.c1 : ZMod 792179) ≠ 0 := by decide
theorem hpExp792179 : ¬ 792179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792223 : Nat.Prime 792223 := by norm_num
theorem hc1792223 : (K28Cubic.c1 : ZMod 792223) ≠ 0 := by decide
theorem hpExp792223 : ¬ 792223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792227 : Nat.Prime 792227 := by norm_num
theorem hc1792227 : (K28Cubic.c1 : ZMod 792227) ≠ 0 := by decide
theorem hpExp792227 : ¬ 792227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792229 : Nat.Prime 792229 := by norm_num
theorem hc1792229 : (K28Cubic.c1 : ZMod 792229) ≠ 0 := by decide
theorem hpExp792229 : ¬ 792229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792257 : Nat.Prime 792257 := by norm_num
theorem hc1792257 : (K28Cubic.c1 : ZMod 792257) ≠ 0 := by decide
theorem hpExp792257 : ¬ 792257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792263 : Nat.Prime 792263 := by norm_num
theorem hc1792263 : (K28Cubic.c1 : ZMod 792263) ≠ 0 := by decide
theorem hpExp792263 : ¬ 792263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792283 : Nat.Prime 792283 := by norm_num
theorem hc1792283 : (K28Cubic.c1 : ZMod 792283) ≠ 0 := by decide
theorem hpExp792283 : ¬ 792283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792293 : Nat.Prime 792293 := by norm_num
theorem hc1792293 : (K28Cubic.c1 : ZMod 792293) ≠ 0 := by decide
theorem hpExp792293 : ¬ 792293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792299 : Nat.Prime 792299 := by norm_num
theorem hc1792299 : (K28Cubic.c1 : ZMod 792299) ≠ 0 := by decide
theorem hpExp792299 : ¬ 792299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792301 : Nat.Prime 792301 := by norm_num
theorem hc1792301 : (K28Cubic.c1 : ZMod 792301) ≠ 0 := by decide
theorem hpExp792301 : ¬ 792301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792307 : Nat.Prime 792307 := by norm_num
theorem hc1792307 : (K28Cubic.c1 : ZMod 792307) ≠ 0 := by decide
theorem hpExp792307 : ¬ 792307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792317 : Nat.Prime 792317 := by norm_num
theorem hc1792317 : (K28Cubic.c1 : ZMod 792317) ≠ 0 := by decide
theorem hpExp792317 : ¬ 792317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792413 : Nat.Prime 792413 := by norm_num
theorem hc1792413 : (K28Cubic.c1 : ZMod 792413) ≠ 0 := by decide
theorem hpExp792413 : ¬ 792413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792443 : Nat.Prime 792443 := by norm_num
theorem hc1792443 : (K28Cubic.c1 : ZMod 792443) ≠ 0 := by decide
theorem hpExp792443 : ¬ 792443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792461 : Nat.Prime 792461 := by norm_num
theorem hc1792461 : (K28Cubic.c1 : ZMod 792461) ≠ 0 := by decide
theorem hpExp792461 : ¬ 792461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792479 : Nat.Prime 792479 := by norm_num
theorem hc1792479 : (K28Cubic.c1 : ZMod 792479) ≠ 0 := by decide
theorem hpExp792479 : ¬ 792479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792481 : Nat.Prime 792481 := by norm_num
theorem hc1792481 : (K28Cubic.c1 : ZMod 792481) ≠ 0 := by decide
theorem hpExp792481 : ¬ 792481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792487 : Nat.Prime 792487 := by norm_num
theorem hc1792487 : (K28Cubic.c1 : ZMod 792487) ≠ 0 := by decide
theorem hpExp792487 : ¬ 792487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792521 : Nat.Prime 792521 := by norm_num
theorem hc1792521 : (K28Cubic.c1 : ZMod 792521) ≠ 0 := by decide
theorem hpExp792521 : ¬ 792521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792529 : Nat.Prime 792529 := by norm_num
theorem hc1792529 : (K28Cubic.c1 : ZMod 792529) ≠ 0 := by decide
theorem hpExp792529 : ¬ 792529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792551 : Nat.Prime 792551 := by norm_num
theorem hc1792551 : (K28Cubic.c1 : ZMod 792551) ≠ 0 := by decide
theorem hpExp792551 : ¬ 792551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792559 : Nat.Prime 792559 := by norm_num
theorem hc1792559 : (K28Cubic.c1 : ZMod 792559) ≠ 0 := by decide
theorem hpExp792559 : ¬ 792559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792563 : Nat.Prime 792563 := by norm_num
theorem hc1792563 : (K28Cubic.c1 : ZMod 792563) ≠ 0 := by decide
theorem hpExp792563 : ¬ 792563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792581 : Nat.Prime 792581 := by norm_num
theorem hc1792581 : (K28Cubic.c1 : ZMod 792581) ≠ 0 := by decide
theorem hpExp792581 : ¬ 792581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792601 : Nat.Prime 792601 := by norm_num
theorem hc1792601 : (K28Cubic.c1 : ZMod 792601) ≠ 0 := by decide
theorem hpExp792601 : ¬ 792601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792643 : Nat.Prime 792643 := by norm_num
theorem hc1792643 : (K28Cubic.c1 : ZMod 792643) ≠ 0 := by decide
theorem hpExp792643 : ¬ 792643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792679 : Nat.Prime 792679 := by norm_num
theorem hc1792679 : (K28Cubic.c1 : ZMod 792679) ≠ 0 := by decide
theorem hpExp792679 : ¬ 792679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792697 : Nat.Prime 792697 := by norm_num
theorem hc1792697 : (K28Cubic.c1 : ZMod 792697) ≠ 0 := by decide
theorem hpExp792697 : ¬ 792697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792703 : Nat.Prime 792703 := by norm_num
theorem hc1792703 : (K28Cubic.c1 : ZMod 792703) ≠ 0 := by decide
theorem hpExp792703 : ¬ 792703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792713 : Nat.Prime 792713 := by norm_num
theorem hc1792713 : (K28Cubic.c1 : ZMod 792713) ≠ 0 := by decide
theorem hpExp792713 : ¬ 792713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792731 : Nat.Prime 792731 := by norm_num
theorem hc1792731 : (K28Cubic.c1 : ZMod 792731) ≠ 0 := by decide
theorem hpExp792731 : ¬ 792731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792793 : Nat.Prime 792793 := by norm_num
theorem hc1792793 : (K28Cubic.c1 : ZMod 792793) ≠ 0 := by decide
theorem hpExp792793 : ¬ 792793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792797 : Nat.Prime 792797 := by norm_num
theorem hc1792797 : (K28Cubic.c1 : ZMod 792797) ≠ 0 := by decide
theorem hpExp792797 : ¬ 792797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792907 : Nat.Prime 792907 := by norm_num
theorem hc1792907 : (K28Cubic.c1 : ZMod 792907) ≠ 0 := by decide
theorem hpExp792907 : ¬ 792907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792919 : Nat.Prime 792919 := by norm_num
theorem hc1792919 : (K28Cubic.c1 : ZMod 792919) ≠ 0 := by decide
theorem hpExp792919 : ¬ 792919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792959 : Nat.Prime 792959 := by norm_num
theorem hc1792959 : (K28Cubic.c1 : ZMod 792959) ≠ 0 := by decide
theorem hpExp792959 : ¬ 792959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block62976

/-- Raw-root certificates 62976 through 63231; original columns are stored explicitly. -/
def cert62976 : Fin 256 → RootCert := ![
  { original := ⟨62993, by norm_num⟩, p := 789587, hp := Block62976.hp789587, r := 575223, t := 221709, hrt := by decide, hc1 := Block62976.hc1789587, hpExp := Block62976.hpExp789587, ht := by decide },
  { original := ⟨62994, by norm_num⟩, p := 789611, hp := Block62976.hp789611, r := 533560, t := 115368, hrt := by decide, hc1 := Block62976.hc1789611, hpExp := Block62976.hpExp789611, ht := by decide },
  { original := ⟨62995, by norm_num⟩, p := 789623, hp := Block62976.hp789623, r := 282471, t := 416539, hrt := by decide, hc1 := Block62976.hc1789623, hpExp := Block62976.hpExp789623, ht := by decide },
  { original := ⟨62996, by norm_num⟩, p := 789623, hp := Block62976.hp789623, r := 376308, t := 145661, hrt := by decide, hc1 := Block62976.hc1789623, hpExp := Block62976.hpExp789623, ht := by decide },
  { original := ⟨62997, by norm_num⟩, p := 789623, hp := Block62976.hp789623, r := 553297, t := 227423, hrt := by decide, hc1 := Block62976.hc1789623, hpExp := Block62976.hpExp789623, ht := by decide },
  { original := ⟨62998, by norm_num⟩, p := 789673, hp := Block62976.hp789673, r := 258726, t := 115789, hrt := by decide, hc1 := Block62976.hc1789673, hpExp := Block62976.hpExp789673, ht := by decide },
  { original := ⟨62999, by norm_num⟩, p := 789683, hp := Block62976.hp789683, r := 212018, t := 586261, hrt := by decide, hc1 := Block62976.hc1789683, hpExp := Block62976.hpExp789683, ht := by decide },
  { original := ⟨63000, by norm_num⟩, p := 789713, hp := Block62976.hp789713, r := 588708, t := 371894, hrt := by decide, hc1 := Block62976.hc1789713, hpExp := Block62976.hpExp789713, ht := by decide },
  { original := ⟨63001, by norm_num⟩, p := 789721, hp := Block62976.hp789721, r := 263972, t := 287245, hrt := by decide, hc1 := Block62976.hc1789721, hpExp := Block62976.hpExp789721, ht := by decide },
  { original := ⟨63002, by norm_num⟩, p := 789731, hp := Block62976.hp789731, r := 551073, t := 222291, hrt := by decide, hc1 := Block62976.hc1789731, hpExp := Block62976.hpExp789731, ht := by decide },
  { original := ⟨63003, by norm_num⟩, p := 789749, hp := Block62976.hp789749, r := 66632, t := 278116, hrt := by decide, hc1 := Block62976.hc1789749, hpExp := Block62976.hpExp789749, ht := by decide },
  { original := ⟨63004, by norm_num⟩, p := 789823, hp := Block62976.hp789823, r := 218641, t := 296539, hrt := by decide, hc1 := Block62976.hc1789823, hpExp := Block62976.hpExp789823, ht := by decide },
  { original := ⟨63005, by norm_num⟩, p := 789829, hp := Block62976.hp789829, r := 258393, t := 115315, hrt := by decide, hc1 := Block62976.hc1789829, hpExp := Block62976.hpExp789829, ht := by decide },
  { original := ⟨63006, by norm_num⟩, p := 789829, hp := Block62976.hp789829, r := 314291, t := 330334, hrt := by decide, hc1 := Block62976.hc1789829, hpExp := Block62976.hpExp789829, ht := by decide },
  { original := ⟨63007, by norm_num⟩, p := 789829, hp := Block62976.hp789829, r := 574790, t := 344180, hrt := by decide, hc1 := Block62976.hc1789829, hpExp := Block62976.hpExp789829, ht := by decide },
  { original := ⟨63008, by norm_num⟩, p := 789851, hp := Block62976.hp789851, r := 674822, t := 535779, hrt := by decide, hc1 := Block62976.hc1789851, hpExp := Block62976.hpExp789851, ht := by decide },
  { original := ⟨63009, by norm_num⟩, p := 789857, hp := Block62976.hp789857, r := 161351, t := 133857, hrt := by decide, hc1 := Block62976.hc1789857, hpExp := Block62976.hpExp789857, ht := by decide },
  { original := ⟨63010, by norm_num⟩, p := 789883, hp := Block62976.hp789883, r := 683508, t := 743, hrt := by decide, hc1 := Block62976.hc1789883, hpExp := Block62976.hpExp789883, ht := by decide },
  { original := ⟨63011, by norm_num⟩, p := 789941, hp := Block62976.hp789941, r := 44673, t := 499593, hrt := by decide, hc1 := Block62976.hc1789941, hpExp := Block62976.hpExp789941, ht := by decide },
  { original := ⟨63012, by norm_num⟩, p := 789941, hp := Block62976.hp789941, r := 644471, t := 101871, hrt := by decide, hc1 := Block62976.hc1789941, hpExp := Block62976.hpExp789941, ht := by decide },
  { original := ⟨63013, by norm_num⟩, p := 789941, hp := Block62976.hp789941, r := 732042, t := 188477, hrt := by decide, hc1 := Block62976.hc1789941, hpExp := Block62976.hpExp789941, ht := by decide },
  { original := ⟨63014, by norm_num⟩, p := 789959, hp := Block62976.hp789959, r := 91956, t := 764299, hrt := by decide, hc1 := Block62976.hc1789959, hpExp := Block62976.hpExp789959, ht := by decide },
  { original := ⟨63015, by norm_num⟩, p := 789959, hp := Block62976.hp789959, r := 329360, t := 536222, hrt := by decide, hc1 := Block62976.hc1789959, hpExp := Block62976.hpExp789959, ht := by decide },
  { original := ⟨63016, by norm_num⟩, p := 789959, hp := Block62976.hp789959, r := 458346, t := 279397, hrt := by decide, hc1 := Block62976.hc1789959, hpExp := Block62976.hpExp789959, ht := by decide },
  { original := ⟨63017, by norm_num⟩, p := 789961, hp := Block62976.hp789961, r := 286144, t := 153024, hrt := by decide, hc1 := Block62976.hc1789961, hpExp := Block62976.hpExp789961, ht := by decide },
  { original := ⟨63018, by norm_num⟩, p := 789961, hp := Block62976.hp789961, r := 382089, t := 294490, hrt := by decide, hc1 := Block62976.hc1789961, hpExp := Block62976.hpExp789961, ht := by decide },
  { original := ⟨63019, by norm_num⟩, p := 789961, hp := Block62976.hp789961, r := 644082, t := 342447, hrt := by decide, hc1 := Block62976.hc1789961, hpExp := Block62976.hpExp789961, ht := by decide },
  { original := ⟨63020, by norm_num⟩, p := 789967, hp := Block62976.hp789967, r := 437613, t := 353185, hrt := by decide, hc1 := Block62976.hc1789967, hpExp := Block62976.hpExp789967, ht := by decide },
  { original := ⟨63021, by norm_num⟩, p := 789967, hp := Block62976.hp789967, r := 628289, t := 288690, hrt := by decide, hc1 := Block62976.hc1789967, hpExp := Block62976.hpExp789967, ht := by decide },
  { original := ⟨63022, by norm_num⟩, p := 789967, hp := Block62976.hp789967, r := 665738, t := 148092, hrt := by decide, hc1 := Block62976.hc1789967, hpExp := Block62976.hpExp789967, ht := by decide },
  { original := ⟨63023, by norm_num⟩, p := 789977, hp := Block62976.hp789977, r := 479865, t := 756068, hrt := by decide, hc1 := Block62976.hc1789977, hpExp := Block62976.hpExp789977, ht := by decide },
  { original := ⟨63024, by norm_num⟩, p := 790003, hp := Block62976.hp790003, r := 495953, t := 604390, hrt := by decide, hc1 := Block62976.hc1790003, hpExp := Block62976.hpExp790003, ht := by decide },
  { original := ⟨63025, by norm_num⟩, p := 790021, hp := Block62976.hp790021, r := 445992, t := 358301, hrt := by decide, hc1 := Block62976.hc1790021, hpExp := Block62976.hpExp790021, ht := by decide },
  { original := ⟨63026, by norm_num⟩, p := 790021, hp := Block62976.hp790021, r := 609664, t := 193982, hrt := by decide, hc1 := Block62976.hc1790021, hpExp := Block62976.hpExp790021, ht := by decide },
  { original := ⟨63027, by norm_num⟩, p := 790021, hp := Block62976.hp790021, r := 646756, t := 237738, hrt := by decide, hc1 := Block62976.hc1790021, hpExp := Block62976.hpExp790021, ht := by decide },
  { original := ⟨63028, by norm_num⟩, p := 790033, hp := Block62976.hp790033, r := 632965, t := 407052, hrt := by decide, hc1 := Block62976.hc1790033, hpExp := Block62976.hpExp790033, ht := by decide },
  { original := ⟨63029, by norm_num⟩, p := 790043, hp := Block62976.hp790043, r := 203003, t := 253247, hrt := by decide, hc1 := Block62976.hc1790043, hpExp := Block62976.hpExp790043, ht := by decide },
  { original := ⟨63030, by norm_num⟩, p := 790043, hp := Block62976.hp790043, r := 412821, t := 495469, hrt := by decide, hc1 := Block62976.hc1790043, hpExp := Block62976.hpExp790043, ht := by decide },
  { original := ⟨63031, by norm_num⟩, p := 790043, hp := Block62976.hp790043, r := 685501, t := 41327, hrt := by decide, hc1 := Block62976.hc1790043, hpExp := Block62976.hpExp790043, ht := by decide },
  { original := ⟨63032, by norm_num⟩, p := 790051, hp := Block62976.hp790051, r := 188819, t := 350838, hrt := by decide, hc1 := Block62976.hc1790051, hpExp := Block62976.hpExp790051, ht := by decide },
  { original := ⟨63033, by norm_num⟩, p := 790057, hp := Block62976.hp790057, r := 223018, t := 343074, hrt := by decide, hc1 := Block62976.hc1790057, hpExp := Block62976.hpExp790057, ht := by decide },
  { original := ⟨63034, by norm_num⟩, p := 790087, hp := Block62976.hp790087, r := 749257, t := 527039, hrt := by decide, hc1 := Block62976.hc1790087, hpExp := Block62976.hpExp790087, ht := by decide },
  { original := ⟨63035, by norm_num⟩, p := 790121, hp := Block62976.hp790121, r := 578075, t := 625168, hrt := by decide, hc1 := Block62976.hc1790121, hpExp := Block62976.hpExp790121, ht := by decide },
  { original := ⟨63036, by norm_num⟩, p := 790169, hp := Block62976.hp790169, r := 179050, t := 735057, hrt := by decide, hc1 := Block62976.hc1790169, hpExp := Block62976.hpExp790169, ht := by decide },
  { original := ⟨63037, by norm_num⟩, p := 790169, hp := Block62976.hp790169, r := 188021, t := 462737, hrt := by decide, hc1 := Block62976.hc1790169, hpExp := Block62976.hpExp790169, ht := by decide },
  { original := ⟨63038, by norm_num⟩, p := 790169, hp := Block62976.hp790169, r := 553519, t := 382544, hrt := by decide, hc1 := Block62976.hc1790169, hpExp := Block62976.hpExp790169, ht := by decide },
  { original := ⟨63039, by norm_num⟩, p := 790189, hp := Block62976.hp790189, r := 451040, t := 653470, hrt := by decide, hc1 := Block62976.hc1790189, hpExp := Block62976.hpExp790189, ht := by decide },
  { original := ⟨63040, by norm_num⟩, p := 790189, hp := Block62976.hp790189, r := 724076, t := 687389, hrt := by decide, hc1 := Block62976.hc1790189, hpExp := Block62976.hpExp790189, ht := by decide },
  { original := ⟨63041, by norm_num⟩, p := 790189, hp := Block62976.hp790189, r := 768883, t := 239519, hrt := by decide, hc1 := Block62976.hc1790189, hpExp := Block62976.hpExp790189, ht := by decide },
  { original := ⟨63042, by norm_num⟩, p := 790199, hp := Block62976.hp790199, r := 529517, t := 234663, hrt := by decide, hc1 := Block62976.hc1790199, hpExp := Block62976.hpExp790199, ht := by decide },
  { original := ⟨63043, by norm_num⟩, p := 790219, hp := Block62976.hp790219, r := 349918, t := 559461, hrt := by decide, hc1 := Block62976.hc1790219, hpExp := Block62976.hpExp790219, ht := by decide },
  { original := ⟨63044, by norm_num⟩, p := 790241, hp := Block62976.hp790241, r := 126473, t := 31767, hrt := by decide, hc1 := Block62976.hc1790241, hpExp := Block62976.hpExp790241, ht := by decide },
  { original := ⟨63045, by norm_num⟩, p := 790241, hp := Block62976.hp790241, r := 197866, t := 516314, hrt := by decide, hc1 := Block62976.hc1790241, hpExp := Block62976.hpExp790241, ht := by decide },
  { original := ⟨63046, by norm_num⟩, p := 790241, hp := Block62976.hp790241, r := 653883, t := 242160, hrt := by decide, hc1 := Block62976.hc1790241, hpExp := Block62976.hpExp790241, ht := by decide },
  { original := ⟨63047, by norm_num⟩, p := 790261, hp := Block62976.hp790261, r := 679861, t := 658142, hrt := by decide, hc1 := Block62976.hc1790261, hpExp := Block62976.hpExp790261, ht := by decide },
  { original := ⟨63048, by norm_num⟩, p := 790271, hp := Block62976.hp790271, r := 98122, t := 497695, hrt := by decide, hc1 := Block62976.hc1790271, hpExp := Block62976.hpExp790271, ht := by decide },
  { original := ⟨63049, by norm_num⟩, p := 790271, hp := Block62976.hp790271, r := 169345, t := 477517, hrt := by decide, hc1 := Block62976.hc1790271, hpExp := Block62976.hpExp790271, ht := by decide },
  { original := ⟨63050, by norm_num⟩, p := 790271, hp := Block62976.hp790271, r := 658041, t := 605330, hrt := by decide, hc1 := Block62976.hc1790271, hpExp := Block62976.hpExp790271, ht := by decide },
  { original := ⟨63051, by norm_num⟩, p := 790277, hp := Block62976.hp790277, r := 60466, t := 439942, hrt := by decide, hc1 := Block62976.hc1790277, hpExp := Block62976.hpExp790277, ht := by decide },
  { original := ⟨63052, by norm_num⟩, p := 790277, hp := Block62976.hp790277, r := 513602, t := 104716, hrt := by decide, hc1 := Block62976.hc1790277, hpExp := Block62976.hpExp790277, ht := by decide },
  { original := ⟨63053, by norm_num⟩, p := 790277, hp := Block62976.hp790277, r := 775608, t := 245619, hrt := by decide, hc1 := Block62976.hc1790277, hpExp := Block62976.hpExp790277, ht := by decide },
  { original := ⟨63054, by norm_num⟩, p := 790289, hp := Block62976.hp790289, r := 764309, t := 176042, hrt := by decide, hc1 := Block62976.hc1790289, hpExp := Block62976.hpExp790289, ht := by decide },
  { original := ⟨63055, by norm_num⟩, p := 790291, hp := Block62976.hp790291, r := 647224, t := 125653, hrt := by decide, hc1 := Block62976.hc1790291, hpExp := Block62976.hpExp790291, ht := by decide },
  { original := ⟨63056, by norm_num⟩, p := 790327, hp := Block62976.hp790327, r := 771597, t := 382831, hrt := by decide, hc1 := Block62976.hc1790327, hpExp := Block62976.hpExp790327, ht := by decide },
  { original := ⟨63057, by norm_num⟩, p := 790331, hp := Block62976.hp790331, r := 714806, t := 769593, hrt := by decide, hc1 := Block62976.hc1790331, hpExp := Block62976.hpExp790331, ht := by decide },
  { original := ⟨63058, by norm_num⟩, p := 790333, hp := Block62976.hp790333, r := 161868, t := 214474, hrt := by decide, hc1 := Block62976.hc1790333, hpExp := Block62976.hpExp790333, ht := by decide },
  { original := ⟨63059, by norm_num⟩, p := 790369, hp := Block62976.hp790369, r := 758868, t := 522407, hrt := by decide, hc1 := Block62976.hc1790369, hpExp := Block62976.hpExp790369, ht := by decide },
  { original := ⟨63060, by norm_num⟩, p := 790417, hp := Block62976.hp790417, r := 105001, t := 98031, hrt := by decide, hc1 := Block62976.hc1790417, hpExp := Block62976.hpExp790417, ht := by decide },
  { original := ⟨63061, by norm_num⟩, p := 790421, hp := Block62976.hp790421, r := 402163, t := 52843, hrt := by decide, hc1 := Block62976.hc1790421, hpExp := Block62976.hpExp790421, ht := by decide },
  { original := ⟨63062, by norm_num⟩, p := 790429, hp := Block62976.hp790429, r := 240835, t := 251127, hrt := by decide, hc1 := Block62976.hc1790429, hpExp := Block62976.hpExp790429, ht := by decide },
  { original := ⟨63063, by norm_num⟩, p := 790451, hp := Block62976.hp790451, r := 243246, t := 587963, hrt := by decide, hc1 := Block62976.hc1790451, hpExp := Block62976.hpExp790451, ht := by decide },
  { original := ⟨63064, by norm_num⟩, p := 790459, hp := Block62976.hp790459, r := 107506, t := 311472, hrt := by decide, hc1 := Block62976.hc1790459, hpExp := Block62976.hpExp790459, ht := by decide },
  { original := ⟨63065, by norm_num⟩, p := 790481, hp := Block62976.hp790481, r := 170328, t := 136009, hrt := by decide, hc1 := Block62976.hc1790481, hpExp := Block62976.hpExp790481, ht := by decide },
  { original := ⟨63066, by norm_num⟩, p := 790481, hp := Block62976.hp790481, r := 433796, t := 133645, hrt := by decide, hc1 := Block62976.hc1790481, hpExp := Block62976.hpExp790481, ht := by decide },
  { original := ⟨63067, by norm_num⟩, p := 790481, hp := Block62976.hp790481, r := 765472, t := 520827, hrt := by decide, hc1 := Block62976.hc1790481, hpExp := Block62976.hpExp790481, ht := by decide },
  { original := ⟨63068, by norm_num⟩, p := 790501, hp := Block62976.hp790501, r := 134583, t := 105967, hrt := by decide, hc1 := Block62976.hc1790501, hpExp := Block62976.hpExp790501, ht := by decide },
  { original := ⟨63069, by norm_num⟩, p := 790513, hp := Block62976.hp790513, r := 204491, t := 73779, hrt := by decide, hc1 := Block62976.hc1790513, hpExp := Block62976.hpExp790513, ht := by decide },
  { original := ⟨63070, by norm_num⟩, p := 790513, hp := Block62976.hp790513, r := 255066, t := 281413, hrt := by decide, hc1 := Block62976.hc1790513, hpExp := Block62976.hpExp790513, ht := by decide },
  { original := ⟨63071, by norm_num⟩, p := 790513, hp := Block62976.hp790513, r := 462586, t := 435321, hrt := by decide, hc1 := Block62976.hc1790513, hpExp := Block62976.hpExp790513, ht := by decide },
  { original := ⟨63072, by norm_num⟩, p := 790519, hp := Block62976.hp790519, r := 66973, t := 378130, hrt := by decide, hc1 := Block62976.hc1790519, hpExp := Block62976.hpExp790519, ht := by decide },
  { original := ⟨63073, by norm_num⟩, p := 790547, hp := Block62976.hp790547, r := 752218, t := 503870, hrt := by decide, hc1 := Block62976.hc1790547, hpExp := Block62976.hpExp790547, ht := by decide },
  { original := ⟨63074, by norm_num⟩, p := 790583, hp := Block62976.hp790583, r := 192177, t := 139096, hrt := by decide, hc1 := Block62976.hc1790583, hpExp := Block62976.hpExp790583, ht := by decide },
  { original := ⟨63075, by norm_num⟩, p := 790613, hp := Block62976.hp790613, r := 164275, t := 176469, hrt := by decide, hc1 := Block62976.hc1790613, hpExp := Block62976.hpExp790613, ht := by decide },
  { original := ⟨63076, by norm_num⟩, p := 790633, hp := Block62976.hp790633, r := 689891, t := 717407, hrt := by decide, hc1 := Block62976.hc1790633, hpExp := Block62976.hpExp790633, ht := by decide },
  { original := ⟨63077, by norm_num⟩, p := 790649, hp := Block62976.hp790649, r := 55088, t := 274320, hrt := by decide, hc1 := Block62976.hc1790649, hpExp := Block62976.hpExp790649, ht := by decide },
  { original := ⟨63078, by norm_num⟩, p := 790649, hp := Block62976.hp790649, r := 55789, t := 130859, hrt := by decide, hc1 := Block62976.hc1790649, hpExp := Block62976.hpExp790649, ht := by decide },
  { original := ⟨63079, by norm_num⟩, p := 790649, hp := Block62976.hp790649, r := 557854, t := 385470, hrt := by decide, hc1 := Block62976.hc1790649, hpExp := Block62976.hpExp790649, ht := by decide },
  { original := ⟨63080, by norm_num⟩, p := 790651, hp := Block62976.hp790651, r := 123934, t := 483828, hrt := by decide, hc1 := Block62976.hc1790651, hpExp := Block62976.hpExp790651, ht := by decide },
  { original := ⟨63081, by norm_num⟩, p := 790651, hp := Block62976.hp790651, r := 344783, t := 410053, hrt := by decide, hc1 := Block62976.hc1790651, hpExp := Block62976.hpExp790651, ht := by decide },
  { original := ⟨63082, by norm_num⟩, p := 790651, hp := Block62976.hp790651, r := 773798, t := 687421, hrt := by decide, hc1 := Block62976.hc1790651, hpExp := Block62976.hpExp790651, ht := by decide },
  { original := ⟨63083, by norm_num⟩, p := 790693, hp := Block62976.hp790693, r := 204244, t := 84937, hrt := by decide, hc1 := Block62976.hc1790693, hpExp := Block62976.hpExp790693, ht := by decide },
  { original := ⟨63084, by norm_num⟩, p := 790733, hp := Block62976.hp790733, r := 449151, t := 144949, hrt := by decide, hc1 := Block62976.hc1790733, hpExp := Block62976.hpExp790733, ht := by decide },
  { original := ⟨63085, by norm_num⟩, p := 790739, hp := Block62976.hp790739, r := 758956, t := 405940, hrt := by decide, hc1 := Block62976.hc1790739, hpExp := Block62976.hpExp790739, ht := by decide },
  { original := ⟨63086, by norm_num⟩, p := 790747, hp := Block62976.hp790747, r := 356916, t := 722418, hrt := by decide, hc1 := Block62976.hc1790747, hpExp := Block62976.hpExp790747, ht := by decide },
  { original := ⟨63087, by norm_num⟩, p := 790747, hp := Block62976.hp790747, r := 470085, t := 78518, hrt := by decide, hc1 := Block62976.hc1790747, hpExp := Block62976.hpExp790747, ht := by decide },
  { original := ⟨63088, by norm_num⟩, p := 790747, hp := Block62976.hp790747, r := 764827, t := 780558, hrt := by decide, hc1 := Block62976.hc1790747, hpExp := Block62976.hpExp790747, ht := by decide },
  { original := ⟨63089, by norm_num⟩, p := 790793, hp := Block62976.hp790793, r := 773567, t := 272675, hrt := by decide, hc1 := Block62976.hc1790793, hpExp := Block62976.hpExp790793, ht := by decide },
  { original := ⟨63090, by norm_num⟩, p := 790817, hp := Block62976.hp790817, r := 376141, t := 414450, hrt := by decide, hc1 := Block62976.hc1790817, hpExp := Block62976.hpExp790817, ht := by decide },
  { original := ⟨63091, by norm_num⟩, p := 790817, hp := Block62976.hp790817, r := 507908, t := 657288, hrt := by decide, hc1 := Block62976.hc1790817, hpExp := Block62976.hpExp790817, ht := by decide },
  { original := ⟨63092, by norm_num⟩, p := 790817, hp := Block62976.hp790817, r := 629063, t := 509896, hrt := by decide, hc1 := Block62976.hc1790817, hpExp := Block62976.hpExp790817, ht := by decide },
  { original := ⟨63093, by norm_num⟩, p := 790819, hp := Block62976.hp790819, r := 516712, t := 35853, hrt := by decide, hc1 := Block62976.hc1790819, hpExp := Block62976.hpExp790819, ht := by decide },
  { original := ⟨63094, by norm_num⟩, p := 790831, hp := Block62976.hp790831, r := 372647, t := 267791, hrt := by decide, hc1 := Block62976.hc1790831, hpExp := Block62976.hpExp790831, ht := by decide },
  { original := ⟨63095, by norm_num⟩, p := 790843, hp := Block62976.hp790843, r := 518751, t := 714760, hrt := by decide, hc1 := Block62976.hc1790843, hpExp := Block62976.hpExp790843, ht := by decide },
  { original := ⟨63096, by norm_num⟩, p := 790861, hp := Block62976.hp790861, r := 205157, t := 209311, hrt := by decide, hc1 := Block62976.hc1790861, hpExp := Block62976.hpExp790861, ht := by decide },
  { original := ⟨63097, by norm_num⟩, p := 790861, hp := Block62976.hp790861, r := 214044, t := 747786, hrt := by decide, hc1 := Block62976.hc1790861, hpExp := Block62976.hpExp790861, ht := by decide },
  { original := ⟨63098, by norm_num⟩, p := 790861, hp := Block62976.hp790861, r := 717594, t := 624625, hrt := by decide, hc1 := Block62976.hc1790861, hpExp := Block62976.hpExp790861, ht := by decide },
  { original := ⟨63099, by norm_num⟩, p := 790883, hp := Block62976.hp790883, r := 690035, t := 701988, hrt := by decide, hc1 := Block62976.hc1790883, hpExp := Block62976.hpExp790883, ht := by decide },
  { original := ⟨63100, by norm_num⟩, p := 790927, hp := Block62976.hp790927, r := 89961, t := 527154, hrt := by decide, hc1 := Block62976.hc1790927, hpExp := Block62976.hpExp790927, ht := by decide },
  { original := ⟨63101, by norm_num⟩, p := 790927, hp := Block62976.hp790927, r := 732159, t := 612179, hrt := by decide, hc1 := Block62976.hc1790927, hpExp := Block62976.hpExp790927, ht := by decide },
  { original := ⟨63102, by norm_num⟩, p := 790927, hp := Block62976.hp790927, r := 789016, t := 442521, hrt := by decide, hc1 := Block62976.hc1790927, hpExp := Block62976.hpExp790927, ht := by decide },
  { original := ⟨63103, by norm_num⟩, p := 790957, hp := Block62976.hp790957, r := 496512, t := 492921, hrt := by decide, hc1 := Block62976.hc1790957, hpExp := Block62976.hpExp790957, ht := by decide },
  { original := ⟨63104, by norm_num⟩, p := 790957, hp := Block62976.hp790957, r := 629313, t := 670280, hrt := by decide, hc1 := Block62976.hc1790957, hpExp := Block62976.hpExp790957, ht := by decide },
  { original := ⟨63105, by norm_num⟩, p := 790957, hp := Block62976.hp790957, r := 722074, t := 418713, hrt := by decide, hc1 := Block62976.hc1790957, hpExp := Block62976.hpExp790957, ht := by decide },
  { original := ⟨63106, by norm_num⟩, p := 790961, hp := Block62976.hp790961, r := 163601, t := 661763, hrt := by decide, hc1 := Block62976.hc1790961, hpExp := Block62976.hpExp790961, ht := by decide },
  { original := ⟨63107, by norm_num⟩, p := 790961, hp := Block62976.hp790961, r := 667563, t := 672172, hrt := by decide, hc1 := Block62976.hc1790961, hpExp := Block62976.hpExp790961, ht := by decide },
  { original := ⟨63108, by norm_num⟩, p := 790961, hp := Block62976.hp790961, r := 784652, t := 247987, hrt := by decide, hc1 := Block62976.hc1790961, hpExp := Block62976.hpExp790961, ht := by decide },
  { original := ⟨63109, by norm_num⟩, p := 790967, hp := Block62976.hp790967, r := 670725, t := 716646, hrt := by decide, hc1 := Block62976.hc1790967, hpExp := Block62976.hpExp790967, ht := by decide },
  { original := ⟨63110, by norm_num⟩, p := 790967, hp := Block62976.hp790967, r := 706119, t := 382596, hrt := by decide, hc1 := Block62976.hc1790967, hpExp := Block62976.hpExp790967, ht := by decide },
  { original := ⟨63111, by norm_num⟩, p := 790967, hp := Block62976.hp790967, r := 776663, t := 482692, hrt := by decide, hc1 := Block62976.hc1790967, hpExp := Block62976.hpExp790967, ht := by decide },
  { original := ⟨63112, by norm_num⟩, p := 790969, hp := Block62976.hp790969, r := 329293, t := 115539, hrt := by decide, hc1 := Block62976.hc1790969, hpExp := Block62976.hpExp790969, ht := by decide },
  { original := ⟨63113, by norm_num⟩, p := 790969, hp := Block62976.hp790969, r := 335739, t := 34972, hrt := by decide, hc1 := Block62976.hc1790969, hpExp := Block62976.hpExp790969, ht := by decide },
  { original := ⟨63114, by norm_num⟩, p := 790969, hp := Block62976.hp790969, r := 742976, t := 640458, hrt := by decide, hc1 := Block62976.hc1790969, hpExp := Block62976.hpExp790969, ht := by decide },
  { original := ⟨63115, by norm_num⟩, p := 790991, hp := Block62976.hp790991, r := 141295, t := 413627, hrt := by decide, hc1 := Block62976.hc1790991, hpExp := Block62976.hpExp790991, ht := by decide },
  { original := ⟨63116, by norm_num⟩, p := 790991, hp := Block62976.hp790991, r := 434312, t := 670259, hrt := by decide, hc1 := Block62976.hc1790991, hpExp := Block62976.hpExp790991, ht := by decide },
  { original := ⟨63117, by norm_num⟩, p := 790991, hp := Block62976.hp790991, r := 629170, t := 498096, hrt := by decide, hc1 := Block62976.hc1790991, hpExp := Block62976.hpExp790991, ht := by decide },
  { original := ⟨63118, by norm_num⟩, p := 790997, hp := Block62976.hp790997, r := 478025, t := 531509, hrt := by decide, hc1 := Block62976.hc1790997, hpExp := Block62976.hpExp790997, ht := by decide },
  { original := ⟨63119, by norm_num⟩, p := 791047, hp := Block62976.hp791047, r := 333693, t := 473837, hrt := by decide, hc1 := Block62976.hc1791047, hpExp := Block62976.hpExp791047, ht := by decide },
  { original := ⟨63120, by norm_num⟩, p := 791099, hp := Block62976.hp791099, r := 181569, t := 742634, hrt := by decide, hc1 := Block62976.hc1791099, hpExp := Block62976.hpExp791099, ht := by decide },
  { original := ⟨63121, by norm_num⟩, p := 791117, hp := Block62976.hp791117, r := 216274, t := 513055, hrt := by decide, hc1 := Block62976.hc1791117, hpExp := Block62976.hpExp791117, ht := by decide },
  { original := ⟨63122, by norm_num⟩, p := 791159, hp := Block62976.hp791159, r := 150482, t := 314937, hrt := by decide, hc1 := Block62976.hc1791159, hpExp := Block62976.hpExp791159, ht := by decide },
  { original := ⟨63123, by norm_num⟩, p := 791159, hp := Block62976.hp791159, r := 455580, t := 457763, hrt := by decide, hc1 := Block62976.hc1791159, hpExp := Block62976.hpExp791159, ht := by decide },
  { original := ⟨63124, by norm_num⟩, p := 791159, hp := Block62976.hp791159, r := 555694, t := 18459, hrt := by decide, hc1 := Block62976.hc1791159, hpExp := Block62976.hpExp791159, ht := by decide },
  { original := ⟨63125, by norm_num⟩, p := 791209, hp := Block62976.hp791209, r := 364333, t := 476971, hrt := by decide, hc1 := Block62976.hc1791209, hpExp := Block62976.hpExp791209, ht := by decide },
  { original := ⟨63126, by norm_num⟩, p := 791233, hp := Block62976.hp791233, r := 134005, t := 11582, hrt := by decide, hc1 := Block62976.hc1791233, hpExp := Block62976.hpExp791233, ht := by decide },
  { original := ⟨63127, by norm_num⟩, p := 791257, hp := Block62976.hp791257, r := 718362, t := 481211, hrt := by decide, hc1 := Block62976.hc1791257, hpExp := Block62976.hpExp791257, ht := by decide },
  { original := ⟨63128, by norm_num⟩, p := 791261, hp := Block62976.hp791261, r := 49993, t := 604714, hrt := by decide, hc1 := Block62976.hc1791261, hpExp := Block62976.hpExp791261, ht := by decide },
  { original := ⟨63129, by norm_num⟩, p := 791291, hp := Block62976.hp791291, r := 737070, t := 754020, hrt := by decide, hc1 := Block62976.hc1791291, hpExp := Block62976.hpExp791291, ht := by decide },
  { original := ⟨63130, by norm_num⟩, p := 791309, hp := Block62976.hp791309, r := 37690, t := 788978, hrt := by decide, hc1 := Block62976.hc1791309, hpExp := Block62976.hpExp791309, ht := by decide },
  { original := ⟨63131, by norm_num⟩, p := 791317, hp := Block62976.hp791317, r := 300248, t := 237533, hrt := by decide, hc1 := Block62976.hc1791317, hpExp := Block62976.hpExp791317, ht := by decide },
  { original := ⟨63132, by norm_num⟩, p := 791321, hp := Block62976.hp791321, r := 352288, t := 677436, hrt := by decide, hc1 := Block62976.hc1791321, hpExp := Block62976.hpExp791321, ht := by decide },
  { original := ⟨63133, by norm_num⟩, p := 791363, hp := Block62976.hp791363, r := 31420, t := 284225, hrt := by decide, hc1 := Block62976.hc1791363, hpExp := Block62976.hpExp791363, ht := by decide },
  { original := ⟨63134, by norm_num⟩, p := 791377, hp := Block62976.hp791377, r := 72199, t := 256578, hrt := by decide, hc1 := Block62976.hc1791377, hpExp := Block62976.hpExp791377, ht := by decide },
  { original := ⟨63135, by norm_num⟩, p := 791387, hp := Block62976.hp791387, r := 712728, t := 210336, hrt := by decide, hc1 := Block62976.hc1791387, hpExp := Block62976.hpExp791387, ht := by decide },
  { original := ⟨63136, by norm_num⟩, p := 791411, hp := Block62976.hp791411, r := 204795, t := 186007, hrt := by decide, hc1 := Block62976.hc1791411, hpExp := Block62976.hpExp791411, ht := by decide },
  { original := ⟨63137, by norm_num⟩, p := 791419, hp := Block62976.hp791419, r := 91668, t := 217205, hrt := by decide, hc1 := Block62976.hc1791419, hpExp := Block62976.hpExp791419, ht := by decide },
  { original := ⟨63138, by norm_num⟩, p := 791443, hp := Block62976.hp791443, r := 786810, t := 390328, hrt := by decide, hc1 := Block62976.hc1791443, hpExp := Block62976.hpExp791443, ht := by decide },
  { original := ⟨63139, by norm_num⟩, p := 791473, hp := Block62976.hp791473, r := 296557, t := 428832, hrt := by decide, hc1 := Block62976.hc1791473, hpExp := Block62976.hpExp791473, ht := by decide },
  { original := ⟨63140, by norm_num⟩, p := 791543, hp := Block62976.hp791543, r := 621680, t := 412398, hrt := by decide, hc1 := Block62976.hc1791543, hpExp := Block62976.hpExp791543, ht := by decide },
  { original := ⟨63141, by norm_num⟩, p := 791563, hp := Block62976.hp791563, r := 730710, t := 648078, hrt := by decide, hc1 := Block62976.hc1791563, hpExp := Block62976.hpExp791563, ht := by decide },
  { original := ⟨63142, by norm_num⟩, p := 791657, hp := Block62976.hp791657, r := 440220, t := 512523, hrt := by decide, hc1 := Block62976.hc1791657, hpExp := Block62976.hpExp791657, ht := by decide },
  { original := ⟨63143, by norm_num⟩, p := 791663, hp := Block62976.hp791663, r := 744371, t := 733520, hrt := by decide, hc1 := Block62976.hc1791663, hpExp := Block62976.hpExp791663, ht := by decide },
  { original := ⟨63144, by norm_num⟩, p := 791677, hp := Block62976.hp791677, r := 115056, t := 89858, hrt := by decide, hc1 := Block62976.hc1791677, hpExp := Block62976.hpExp791677, ht := by decide },
  { original := ⟨63145, by norm_num⟩, p := 791677, hp := Block62976.hp791677, r := 256045, t := 106475, hrt := by decide, hc1 := Block62976.hc1791677, hpExp := Block62976.hpExp791677, ht := by decide },
  { original := ⟨63146, by norm_num⟩, p := 791677, hp := Block62976.hp791677, r := 307128, t := 595344, hrt := by decide, hc1 := Block62976.hc1791677, hpExp := Block62976.hpExp791677, ht := by decide },
  { original := ⟨63147, by norm_num⟩, p := 791699, hp := Block62976.hp791699, r := 516151, t := 463339, hrt := by decide, hc1 := Block62976.hc1791699, hpExp := Block62976.hpExp791699, ht := by decide },
  { original := ⟨63148, by norm_num⟩, p := 791773, hp := Block62976.hp791773, r := 455451, t := 455921, hrt := by decide, hc1 := Block62976.hc1791773, hpExp := Block62976.hpExp791773, ht := by decide },
  { original := ⟨63149, by norm_num⟩, p := 791783, hp := Block62976.hp791783, r := 581704, t := 483008, hrt := by decide, hc1 := Block62976.hc1791783, hpExp := Block62976.hpExp791783, ht := by decide },
  { original := ⟨63150, by norm_num⟩, p := 791789, hp := Block62976.hp791789, r := 41583, t := 701098, hrt := by decide, hc1 := Block62976.hc1791789, hpExp := Block62976.hpExp791789, ht := by decide },
  { original := ⟨63151, by norm_num⟩, p := 791789, hp := Block62976.hp791789, r := 294628, t := 39228, hrt := by decide, hc1 := Block62976.hc1791789, hpExp := Block62976.hpExp791789, ht := by decide },
  { original := ⟨63152, by norm_num⟩, p := 791789, hp := Block62976.hp791789, r := 787386, t := 51463, hrt := by decide, hc1 := Block62976.hc1791789, hpExp := Block62976.hpExp791789, ht := by decide },
  { original := ⟨63153, by norm_num⟩, p := 791801, hp := Block62976.hp791801, r := 455390, t := 607698, hrt := by decide, hc1 := Block62976.hc1791801, hpExp := Block62976.hpExp791801, ht := by decide },
  { original := ⟨63154, by norm_num⟩, p := 791801, hp := Block62976.hp791801, r := 505435, t := 777934, hrt := by decide, hc1 := Block62976.hc1791801, hpExp := Block62976.hpExp791801, ht := by decide },
  { original := ⟨63155, by norm_num⟩, p := 791801, hp := Block62976.hp791801, r := 692264, t := 197970, hrt := by decide, hc1 := Block62976.hc1791801, hpExp := Block62976.hpExp791801, ht := by decide },
  { original := ⟨63156, by norm_num⟩, p := 791803, hp := Block62976.hp791803, r := 259472, t := 102211, hrt := by decide, hc1 := Block62976.hc1791803, hpExp := Block62976.hpExp791803, ht := by decide },
  { original := ⟨63157, by norm_num⟩, p := 791803, hp := Block62976.hp791803, r := 260407, t := 552077, hrt := by decide, hc1 := Block62976.hc1791803, hpExp := Block62976.hpExp791803, ht := by decide },
  { original := ⟨63158, by norm_num⟩, p := 791803, hp := Block62976.hp791803, r := 275534, t := 137515, hrt := by decide, hc1 := Block62976.hc1791803, hpExp := Block62976.hpExp791803, ht := by decide },
  { original := ⟨63159, by norm_num⟩, p := 791827, hp := Block62976.hp791827, r := 242344, t := 772562, hrt := by decide, hc1 := Block62976.hc1791827, hpExp := Block62976.hpExp791827, ht := by decide },
  { original := ⟨63160, by norm_num⟩, p := 791849, hp := Block62976.hp791849, r := 449669, t := 534562, hrt := by decide, hc1 := Block62976.hc1791849, hpExp := Block62976.hpExp791849, ht := by decide },
  { original := ⟨63161, by norm_num⟩, p := 791851, hp := Block62976.hp791851, r := 635291, t := 740737, hrt := by decide, hc1 := Block62976.hc1791851, hpExp := Block62976.hpExp791851, ht := by decide },
  { original := ⟨63162, by norm_num⟩, p := 791897, hp := Block62976.hp791897, r := 680263, t := 686408, hrt := by decide, hc1 := Block62976.hc1791897, hpExp := Block62976.hpExp791897, ht := by decide },
  { original := ⟨63163, by norm_num⟩, p := 791899, hp := Block62976.hp791899, r := 395501, t := 269519, hrt := by decide, hc1 := Block62976.hc1791899, hpExp := Block62976.hpExp791899, ht := by decide },
  { original := ⟨63164, by norm_num⟩, p := 791899, hp := Block62976.hp791899, r := 508400, t := 392029, hrt := by decide, hc1 := Block62976.hc1791899, hpExp := Block62976.hpExp791899, ht := by decide },
  { original := ⟨63165, by norm_num⟩, p := 791899, hp := Block62976.hp791899, r := 776145, t := 130351, hrt := by decide, hc1 := Block62976.hc1791899, hpExp := Block62976.hpExp791899, ht := by decide },
  { original := ⟨63166, by norm_num⟩, p := 791927, hp := Block62976.hp791927, r := 142304, t := 597982, hrt := by decide, hc1 := Block62976.hc1791927, hpExp := Block62976.hpExp791927, ht := by decide },
  { original := ⟨63167, by norm_num⟩, p := 791933, hp := Block62976.hp791933, r := 677984, t := 440137, hrt := by decide, hc1 := Block62976.hc1791933, hpExp := Block62976.hpExp791933, ht := by decide },
  { original := ⟨63168, by norm_num⟩, p := 791951, hp := Block62976.hp791951, r := 468729, t := 500995, hrt := by decide, hc1 := Block62976.hc1791951, hpExp := Block62976.hpExp791951, ht := by decide },
  { original := ⟨63169, by norm_num⟩, p := 791969, hp := Block62976.hp791969, r := 327434, t := 728160, hrt := by decide, hc1 := Block62976.hc1791969, hpExp := Block62976.hpExp791969, ht := by decide },
  { original := ⟨63170, by norm_num⟩, p := 791971, hp := Block62976.hp791971, r := 56092, t := 77973, hrt := by decide, hc1 := Block62976.hc1791971, hpExp := Block62976.hpExp791971, ht := by decide },
  { original := ⟨63171, by norm_num⟩, p := 791993, hp := Block62976.hp791993, r := 773568, t := 441304, hrt := by decide, hc1 := Block62976.hc1791993, hpExp := Block62976.hpExp791993, ht := by decide },
  { original := ⟨63172, by norm_num⟩, p := 792031, hp := Block62976.hp792031, r := 203113, t := 279138, hrt := by decide, hc1 := Block62976.hc1792031, hpExp := Block62976.hpExp792031, ht := by decide },
  { original := ⟨63173, by norm_num⟩, p := 792037, hp := Block62976.hp792037, r := 602924, t := 348672, hrt := by decide, hc1 := Block62976.hc1792037, hpExp := Block62976.hpExp792037, ht := by decide },
  { original := ⟨63174, by norm_num⟩, p := 792041, hp := Block62976.hp792041, r := 340086, t := 249087, hrt := by decide, hc1 := Block62976.hc1792041, hpExp := Block62976.hpExp792041, ht := by decide },
  { original := ⟨63175, by norm_num⟩, p := 792049, hp := Block62976.hp792049, r := 716694, t := 328082, hrt := by decide, hc1 := Block62976.hc1792049, hpExp := Block62976.hpExp792049, ht := by decide },
  { original := ⟨63176, by norm_num⟩, p := 792061, hp := Block62976.hp792061, r := 262789, t := 69291, hrt := by decide, hc1 := Block62976.hc1792061, hpExp := Block62976.hpExp792061, ht := by decide },
  { original := ⟨63177, by norm_num⟩, p := 792061, hp := Block62976.hp792061, r := 465092, t := 715694, hrt := by decide, hc1 := Block62976.hc1792061, hpExp := Block62976.hpExp792061, ht := by decide },
  { original := ⟨63178, by norm_num⟩, p := 792061, hp := Block62976.hp792061, r := 618202, t := 7076, hrt := by decide, hc1 := Block62976.hc1792061, hpExp := Block62976.hpExp792061, ht := by decide },
  { original := ⟨63179, by norm_num⟩, p := 792067, hp := Block62976.hp792067, r := 353933, t := 523894, hrt := by decide, hc1 := Block62976.hc1792067, hpExp := Block62976.hpExp792067, ht := by decide },
  { original := ⟨63180, by norm_num⟩, p := 792073, hp := Block62976.hp792073, r := 152150, t := 466613, hrt := by decide, hc1 := Block62976.hc1792073, hpExp := Block62976.hpExp792073, ht := by decide },
  { original := ⟨63181, by norm_num⟩, p := 792073, hp := Block62976.hp792073, r := 275038, t := 617868, hrt := by decide, hc1 := Block62976.hc1792073, hpExp := Block62976.hpExp792073, ht := by decide },
  { original := ⟨63182, by norm_num⟩, p := 792073, hp := Block62976.hp792073, r := 609683, t := 499665, hrt := by decide, hc1 := Block62976.hc1792073, hpExp := Block62976.hpExp792073, ht := by decide },
  { original := ⟨63183, by norm_num⟩, p := 792101, hp := Block62976.hp792101, r := 648914, t := 758811, hrt := by decide, hc1 := Block62976.hc1792101, hpExp := Block62976.hpExp792101, ht := by decide },
  { original := ⟨63184, by norm_num⟩, p := 792131, hp := Block62976.hp792131, r := 127100, t := 133443, hrt := by decide, hc1 := Block62976.hc1792131, hpExp := Block62976.hpExp792131, ht := by decide },
  { original := ⟨63185, by norm_num⟩, p := 792131, hp := Block62976.hp792131, r := 152975, t := 600642, hrt := by decide, hc1 := Block62976.hc1792131, hpExp := Block62976.hpExp792131, ht := by decide },
  { original := ⟨63186, by norm_num⟩, p := 792131, hp := Block62976.hp792131, r := 469679, t := 58046, hrt := by decide, hc1 := Block62976.hc1792131, hpExp := Block62976.hpExp792131, ht := by decide },
  { original := ⟨63187, by norm_num⟩, p := 792151, hp := Block62976.hp792151, r := 336503, t := 677075, hrt := by decide, hc1 := Block62976.hc1792151, hpExp := Block62976.hpExp792151, ht := by decide },
  { original := ⟨63188, by norm_num⟩, p := 792163, hp := Block62976.hp792163, r := 748258, t := 683537, hrt := by decide, hc1 := Block62976.hc1792163, hpExp := Block62976.hpExp792163, ht := by decide },
  { original := ⟨63189, by norm_num⟩, p := 792179, hp := Block62976.hp792179, r := 48483, t := 59594, hrt := by decide, hc1 := Block62976.hc1792179, hpExp := Block62976.hpExp792179, ht := by decide },
  { original := ⟨63190, by norm_num⟩, p := 792179, hp := Block62976.hp792179, r := 118200, t := 651014, hrt := by decide, hc1 := Block62976.hc1792179, hpExp := Block62976.hpExp792179, ht := by decide },
  { original := ⟨63191, by norm_num⟩, p := 792179, hp := Block62976.hp792179, r := 169788, t := 81571, hrt := by decide, hc1 := Block62976.hc1792179, hpExp := Block62976.hpExp792179, ht := by decide },
  { original := ⟨63192, by norm_num⟩, p := 792223, hp := Block62976.hp792223, r := 103084, t := 251797, hrt := by decide, hc1 := Block62976.hc1792223, hpExp := Block62976.hpExp792223, ht := by decide },
  { original := ⟨63193, by norm_num⟩, p := 792227, hp := Block62976.hp792227, r := 310020, t := 31194, hrt := by decide, hc1 := Block62976.hc1792227, hpExp := Block62976.hpExp792227, ht := by decide },
  { original := ⟨63194, by norm_num⟩, p := 792229, hp := Block62976.hp792229, r := 532246, t := 749198, hrt := by decide, hc1 := Block62976.hc1792229, hpExp := Block62976.hpExp792229, ht := by decide },
  { original := ⟨63195, by norm_num⟩, p := 792229, hp := Block62976.hp792229, r := 573503, t := 745729, hrt := by decide, hc1 := Block62976.hc1792229, hpExp := Block62976.hpExp792229, ht := by decide },
  { original := ⟨63196, by norm_num⟩, p := 792229, hp := Block62976.hp792229, r := 620068, t := 89531, hrt := by decide, hc1 := Block62976.hc1792229, hpExp := Block62976.hpExp792229, ht := by decide },
  { original := ⟨63197, by norm_num⟩, p := 792257, hp := Block62976.hp792257, r := 74903, t := 763243, hrt := by decide, hc1 := Block62976.hc1792257, hpExp := Block62976.hpExp792257, ht := by decide },
  { original := ⟨63198, by norm_num⟩, p := 792257, hp := Block62976.hp792257, r := 150211, t := 449505, hrt := by decide, hc1 := Block62976.hc1792257, hpExp := Block62976.hpExp792257, ht := by decide },
  { original := ⟨63199, by norm_num⟩, p := 792257, hp := Block62976.hp792257, r := 247971, t := 371766, hrt := by decide, hc1 := Block62976.hc1792257, hpExp := Block62976.hpExp792257, ht := by decide },
  { original := ⟨63200, by norm_num⟩, p := 792263, hp := Block62976.hp792263, r := 580627, t := 281235, hrt := by decide, hc1 := Block62976.hc1792263, hpExp := Block62976.hpExp792263, ht := by decide },
  { original := ⟨63201, by norm_num⟩, p := 792283, hp := Block62976.hp792283, r := 741070, t := 570495, hrt := by decide, hc1 := Block62976.hc1792283, hpExp := Block62976.hpExp792283, ht := by decide },
  { original := ⟨63202, by norm_num⟩, p := 792293, hp := Block62976.hp792293, r := 471395, t := 283943, hrt := by decide, hc1 := Block62976.hc1792293, hpExp := Block62976.hpExp792293, ht := by decide },
  { original := ⟨63203, by norm_num⟩, p := 792299, hp := Block62976.hp792299, r := 501894, t := 596675, hrt := by decide, hc1 := Block62976.hc1792299, hpExp := Block62976.hpExp792299, ht := by decide },
  { original := ⟨63204, by norm_num⟩, p := 792299, hp := Block62976.hp792299, r := 568494, t := 185416, hrt := by decide, hc1 := Block62976.hc1792299, hpExp := Block62976.hpExp792299, ht := by decide },
  { original := ⟨63205, by norm_num⟩, p := 792299, hp := Block62976.hp792299, r := 592764, t := 10208, hrt := by decide, hc1 := Block62976.hc1792299, hpExp := Block62976.hpExp792299, ht := by decide },
  { original := ⟨63206, by norm_num⟩, p := 792301, hp := Block62976.hp792301, r := 124101, t := 428459, hrt := by decide, hc1 := Block62976.hc1792301, hpExp := Block62976.hpExp792301, ht := by decide },
  { original := ⟨63207, by norm_num⟩, p := 792301, hp := Block62976.hp792301, r := 542573, t := 56790, hrt := by decide, hc1 := Block62976.hc1792301, hpExp := Block62976.hpExp792301, ht := by decide },
  { original := ⟨63208, by norm_num⟩, p := 792301, hp := Block62976.hp792301, r := 590216, t := 307052, hrt := by decide, hc1 := Block62976.hc1792301, hpExp := Block62976.hpExp792301, ht := by decide },
  { original := ⟨63209, by norm_num⟩, p := 792307, hp := Block62976.hp792307, r := 745907, t := 445524, hrt := by decide, hc1 := Block62976.hc1792307, hpExp := Block62976.hpExp792307, ht := by decide },
  { original := ⟨63210, by norm_num⟩, p := 792317, hp := Block62976.hp792317, r := 220531, t := 709048, hrt := by decide, hc1 := Block62976.hc1792317, hpExp := Block62976.hpExp792317, ht := by decide },
  { original := ⟨63211, by norm_num⟩, p := 792317, hp := Block62976.hp792317, r := 340725, t := 131498, hrt := by decide, hc1 := Block62976.hc1792317, hpExp := Block62976.hpExp792317, ht := by decide },
  { original := ⟨63212, by norm_num⟩, p := 792317, hp := Block62976.hp792317, r := 632520, t := 744088, hrt := by decide, hc1 := Block62976.hc1792317, hpExp := Block62976.hpExp792317, ht := by decide },
  { original := ⟨63213, by norm_num⟩, p := 792413, hp := Block62976.hp792413, r := 478279, t := 659989, hrt := by decide, hc1 := Block62976.hc1792413, hpExp := Block62976.hpExp792413, ht := by decide },
  { original := ⟨63214, by norm_num⟩, p := 792443, hp := Block62976.hp792443, r := 743101, t := 551883, hrt := by decide, hc1 := Block62976.hc1792443, hpExp := Block62976.hpExp792443, ht := by decide },
  { original := ⟨63215, by norm_num⟩, p := 792461, hp := Block62976.hp792461, r := 178723, t := 273187, hrt := by decide, hc1 := Block62976.hc1792461, hpExp := Block62976.hpExp792461, ht := by decide },
  { original := ⟨63216, by norm_num⟩, p := 792461, hp := Block62976.hp792461, r := 753445, t := 283493, hrt := by decide, hc1 := Block62976.hc1792461, hpExp := Block62976.hpExp792461, ht := by decide },
  { original := ⟨63217, by norm_num⟩, p := 792461, hp := Block62976.hp792461, r := 772937, t := 235781, hrt := by decide, hc1 := Block62976.hc1792461, hpExp := Block62976.hpExp792461, ht := by decide },
  { original := ⟨63218, by norm_num⟩, p := 792479, hp := Block62976.hp792479, r := 137359, t := 448960, hrt := by decide, hc1 := Block62976.hc1792479, hpExp := Block62976.hpExp792479, ht := by decide },
  { original := ⟨63219, by norm_num⟩, p := 792481, hp := Block62976.hp792481, r := 319404, t := 75591, hrt := by decide, hc1 := Block62976.hc1792481, hpExp := Block62976.hpExp792481, ht := by decide },
  { original := ⟨63220, by norm_num⟩, p := 792487, hp := Block62976.hp792487, r := 101839, t := 506395, hrt := by decide, hc1 := Block62976.hc1792487, hpExp := Block62976.hpExp792487, ht := by decide },
  { original := ⟨63221, by norm_num⟩, p := 792487, hp := Block62976.hp792487, r := 167694, t := 224282, hrt := by decide, hc1 := Block62976.hc1792487, hpExp := Block62976.hpExp792487, ht := by decide },
  { original := ⟨63222, by norm_num⟩, p := 792487, hp := Block62976.hp792487, r := 198831, t := 61810, hrt := by decide, hc1 := Block62976.hc1792487, hpExp := Block62976.hpExp792487, ht := by decide },
  { original := ⟨63223, by norm_num⟩, p := 792521, hp := Block62976.hp792521, r := 521096, t := 234341, hrt := by decide, hc1 := Block62976.hc1792521, hpExp := Block62976.hpExp792521, ht := by decide },
  { original := ⟨63224, by norm_num⟩, p := 792521, hp := Block62976.hp792521, r := 541943, t := 459013, hrt := by decide, hc1 := Block62976.hc1792521, hpExp := Block62976.hpExp792521, ht := by decide },
  { original := ⟨63225, by norm_num⟩, p := 792521, hp := Block62976.hp792521, r := 708271, t := 99167, hrt := by decide, hc1 := Block62976.hc1792521, hpExp := Block62976.hpExp792521, ht := by decide },
  { original := ⟨63226, by norm_num⟩, p := 792529, hp := Block62976.hp792529, r := 618656, t := 294029, hrt := by decide, hc1 := Block62976.hc1792529, hpExp := Block62976.hpExp792529, ht := by decide },
  { original := ⟨63227, by norm_num⟩, p := 792551, hp := Block62976.hp792551, r := 56985, t := 484904, hrt := by decide, hc1 := Block62976.hc1792551, hpExp := Block62976.hpExp792551, ht := by decide },
  { original := ⟨63228, by norm_num⟩, p := 792559, hp := Block62976.hp792559, r := 233182, t := 314771, hrt := by decide, hc1 := Block62976.hc1792559, hpExp := Block62976.hpExp792559, ht := by decide },
  { original := ⟨63229, by norm_num⟩, p := 792563, hp := Block62976.hp792563, r := 359169, t := 497478, hrt := by decide, hc1 := Block62976.hc1792563, hpExp := Block62976.hpExp792563, ht := by decide },
  { original := ⟨63230, by norm_num⟩, p := 792563, hp := Block62976.hp792563, r := 689174, t := 373383, hrt := by decide, hc1 := Block62976.hc1792563, hpExp := Block62976.hpExp792563, ht := by decide },
  { original := ⟨63231, by norm_num⟩, p := 792563, hp := Block62976.hp792563, r := 752432, t := 714265, hrt := by decide, hc1 := Block62976.hc1792563, hpExp := Block62976.hpExp792563, ht := by decide },
  { original := ⟨63232, by norm_num⟩, p := 792581, hp := Block62976.hp792581, r := 668736, t := 614660, hrt := by decide, hc1 := Block62976.hc1792581, hpExp := Block62976.hpExp792581, ht := by decide },
  { original := ⟨63233, by norm_num⟩, p := 792601, hp := Block62976.hp792601, r := 24517, t := 258503, hrt := by decide, hc1 := Block62976.hc1792601, hpExp := Block62976.hpExp792601, ht := by decide },
  { original := ⟨63234, by norm_num⟩, p := 792601, hp := Block62976.hp792601, r := 89284, t := 413047, hrt := by decide, hc1 := Block62976.hc1792601, hpExp := Block62976.hpExp792601, ht := by decide },
  { original := ⟨63235, by norm_num⟩, p := 792601, hp := Block62976.hp792601, r := 413905, t := 121051, hrt := by decide, hc1 := Block62976.hc1792601, hpExp := Block62976.hpExp792601, ht := by decide },
  { original := ⟨63236, by norm_num⟩, p := 792643, hp := Block62976.hp792643, r := 433006, t := 558655, hrt := by decide, hc1 := Block62976.hc1792643, hpExp := Block62976.hpExp792643, ht := by decide },
  { original := ⟨63237, by norm_num⟩, p := 792679, hp := Block62976.hp792679, r := 24860, t := 139923, hrt := by decide, hc1 := Block62976.hc1792679, hpExp := Block62976.hpExp792679, ht := by decide },
  { original := ⟨63238, by norm_num⟩, p := 792679, hp := Block62976.hp792679, r := 274890, t := 282851, hrt := by decide, hc1 := Block62976.hc1792679, hpExp := Block62976.hpExp792679, ht := by decide },
  { original := ⟨63239, by norm_num⟩, p := 792679, hp := Block62976.hp792679, r := 734936, t := 369905, hrt := by decide, hc1 := Block62976.hc1792679, hpExp := Block62976.hpExp792679, ht := by decide },
  { original := ⟨63240, by norm_num⟩, p := 792697, hp := Block62976.hp792697, r := 269464, t := 162841, hrt := by decide, hc1 := Block62976.hc1792697, hpExp := Block62976.hpExp792697, ht := by decide },
  { original := ⟨63241, by norm_num⟩, p := 792703, hp := Block62976.hp792703, r := 109566, t := 220175, hrt := by decide, hc1 := Block62976.hc1792703, hpExp := Block62976.hpExp792703, ht := by decide },
  { original := ⟨63242, by norm_num⟩, p := 792713, hp := Block62976.hp792713, r := 785983, t := 255959, hrt := by decide, hc1 := Block62976.hc1792713, hpExp := Block62976.hpExp792713, ht := by decide },
  { original := ⟨63243, by norm_num⟩, p := 792731, hp := Block62976.hp792731, r := 271914, t := 79879, hrt := by decide, hc1 := Block62976.hc1792731, hpExp := Block62976.hpExp792731, ht := by decide },
  { original := ⟨63244, by norm_num⟩, p := 792793, hp := Block62976.hp792793, r := 722158, t := 93813, hrt := by decide, hc1 := Block62976.hc1792793, hpExp := Block62976.hpExp792793, ht := by decide },
  { original := ⟨63245, by norm_num⟩, p := 792797, hp := Block62976.hp792797, r := 367747, t := 382221, hrt := by decide, hc1 := Block62976.hc1792797, hpExp := Block62976.hpExp792797, ht := by decide },
  { original := ⟨63246, by norm_num⟩, p := 792907, hp := Block62976.hp792907, r := 67090, t := 320552, hrt := by decide, hc1 := Block62976.hc1792907, hpExp := Block62976.hpExp792907, ht := by decide },
  { original := ⟨63247, by norm_num⟩, p := 792919, hp := Block62976.hp792919, r := 732132, t := 5948, hrt := by decide, hc1 := Block62976.hc1792919, hpExp := Block62976.hpExp792919, ht := by decide },
  { original := ⟨63248, by norm_num⟩, p := 792959, hp := Block62976.hp792959, r := 279353, t := 111982, hrt := by decide, hc1 := Block62976.hc1792959, hpExp := Block62976.hpExp792959, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime62976 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert62976 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert62976_original : CertSeq 62976 cert62976 := by intro i; fin_cases i <;> rfl

theorem cert62976_rawRoot (i : Fin 256) : rawEval (cert62976 i).p (cert62976 i).r = 0 := by
  exact cert_rawRoot (cert62976 i)

@[simp] theorem prime62976_absNorm (i : Fin 256) :
    (prime62976 i).asIdeal.absNorm = (cert62976 i).p := by
  simp [prime62976]

@[simp] theorem prime62976_inertiaDeg (i : Fin 256) :
    (prime62976 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime62976]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert62976_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert62976_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62976_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62976_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
