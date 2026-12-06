import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block24320
theorem hp278741 : Nat.Prime 278741 := by norm_num
theorem hc1278741 : (K28Cubic.c1 : ZMod 278741) ≠ 0 := by decide
theorem hpExp278741 : ¬ 278741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278743 : Nat.Prime 278743 := by norm_num
theorem hc1278743 : (K28Cubic.c1 : ZMod 278743) ≠ 0 := by decide
theorem hpExp278743 : ¬ 278743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278753 : Nat.Prime 278753 := by norm_num
theorem hc1278753 : (K28Cubic.c1 : ZMod 278753) ≠ 0 := by decide
theorem hpExp278753 : ¬ 278753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278767 : Nat.Prime 278767 := by norm_num
theorem hc1278767 : (K28Cubic.c1 : ZMod 278767) ≠ 0 := by decide
theorem hpExp278767 : ¬ 278767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278801 : Nat.Prime 278801 := by norm_num
theorem hc1278801 : (K28Cubic.c1 : ZMod 278801) ≠ 0 := by decide
theorem hpExp278801 : ¬ 278801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278813 : Nat.Prime 278813 := by norm_num
theorem hc1278813 : (K28Cubic.c1 : ZMod 278813) ≠ 0 := by decide
theorem hpExp278813 : ¬ 278813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278819 : Nat.Prime 278819 := by norm_num
theorem hc1278819 : (K28Cubic.c1 : ZMod 278819) ≠ 0 := by decide
theorem hpExp278819 : ¬ 278819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278827 : Nat.Prime 278827 := by norm_num
theorem hc1278827 : (K28Cubic.c1 : ZMod 278827) ≠ 0 := by decide
theorem hpExp278827 : ¬ 278827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278867 : Nat.Prime 278867 := by norm_num
theorem hc1278867 : (K28Cubic.c1 : ZMod 278867) ≠ 0 := by decide
theorem hpExp278867 : ¬ 278867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278879 : Nat.Prime 278879 := by norm_num
theorem hc1278879 : (K28Cubic.c1 : ZMod 278879) ≠ 0 := by decide
theorem hpExp278879 : ¬ 278879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278881 : Nat.Prime 278881 := by norm_num
theorem hc1278881 : (K28Cubic.c1 : ZMod 278881) ≠ 0 := by decide
theorem hpExp278881 : ¬ 278881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278891 : Nat.Prime 278891 := by norm_num
theorem hc1278891 : (K28Cubic.c1 : ZMod 278891) ≠ 0 := by decide
theorem hpExp278891 : ¬ 278891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278903 : Nat.Prime 278903 := by norm_num
theorem hc1278903 : (K28Cubic.c1 : ZMod 278903) ≠ 0 := by decide
theorem hpExp278903 : ¬ 278903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278909 : Nat.Prime 278909 := by norm_num
theorem hc1278909 : (K28Cubic.c1 : ZMod 278909) ≠ 0 := by decide
theorem hpExp278909 : ¬ 278909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278911 : Nat.Prime 278911 := by norm_num
theorem hc1278911 : (K28Cubic.c1 : ZMod 278911) ≠ 0 := by decide
theorem hpExp278911 : ¬ 278911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278917 : Nat.Prime 278917 := by norm_num
theorem hc1278917 : (K28Cubic.c1 : ZMod 278917) ≠ 0 := by decide
theorem hpExp278917 : ¬ 278917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279001 : Nat.Prime 279001 := by norm_num
theorem hc1279001 : (K28Cubic.c1 : ZMod 279001) ≠ 0 := by decide
theorem hpExp279001 : ¬ 279001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279007 : Nat.Prime 279007 := by norm_num
theorem hc1279007 : (K28Cubic.c1 : ZMod 279007) ≠ 0 := by decide
theorem hpExp279007 : ¬ 279007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279023 : Nat.Prime 279023 := by norm_num
theorem hc1279023 : (K28Cubic.c1 : ZMod 279023) ≠ 0 := by decide
theorem hpExp279023 : ¬ 279023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279029 : Nat.Prime 279029 := by norm_num
theorem hc1279029 : (K28Cubic.c1 : ZMod 279029) ≠ 0 := by decide
theorem hpExp279029 : ¬ 279029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279047 : Nat.Prime 279047 := by norm_num
theorem hc1279047 : (K28Cubic.c1 : ZMod 279047) ≠ 0 := by decide
theorem hpExp279047 : ¬ 279047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279073 : Nat.Prime 279073 := by norm_num
theorem hc1279073 : (K28Cubic.c1 : ZMod 279073) ≠ 0 := by decide
theorem hpExp279073 : ¬ 279073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279109 : Nat.Prime 279109 := by norm_num
theorem hc1279109 : (K28Cubic.c1 : ZMod 279109) ≠ 0 := by decide
theorem hpExp279109 : ¬ 279109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279119 : Nat.Prime 279119 := by norm_num
theorem hc1279119 : (K28Cubic.c1 : ZMod 279119) ≠ 0 := by decide
theorem hpExp279119 : ¬ 279119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279121 : Nat.Prime 279121 := by norm_num
theorem hc1279121 : (K28Cubic.c1 : ZMod 279121) ≠ 0 := by decide
theorem hpExp279121 : ¬ 279121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279127 : Nat.Prime 279127 := by norm_num
theorem hc1279127 : (K28Cubic.c1 : ZMod 279127) ≠ 0 := by decide
theorem hpExp279127 : ¬ 279127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279173 : Nat.Prime 279173 := by norm_num
theorem hc1279173 : (K28Cubic.c1 : ZMod 279173) ≠ 0 := by decide
theorem hpExp279173 : ¬ 279173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279179 : Nat.Prime 279179 := by norm_num
theorem hc1279179 : (K28Cubic.c1 : ZMod 279179) ≠ 0 := by decide
theorem hpExp279179 : ¬ 279179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279187 : Nat.Prime 279187 := by norm_num
theorem hc1279187 : (K28Cubic.c1 : ZMod 279187) ≠ 0 := by decide
theorem hpExp279187 : ¬ 279187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279203 : Nat.Prime 279203 := by norm_num
theorem hc1279203 : (K28Cubic.c1 : ZMod 279203) ≠ 0 := by decide
theorem hpExp279203 : ¬ 279203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279211 : Nat.Prime 279211 := by norm_num
theorem hc1279211 : (K28Cubic.c1 : ZMod 279211) ≠ 0 := by decide
theorem hpExp279211 : ¬ 279211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279221 : Nat.Prime 279221 := by norm_num
theorem hc1279221 : (K28Cubic.c1 : ZMod 279221) ≠ 0 := by decide
theorem hpExp279221 : ¬ 279221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279269 : Nat.Prime 279269 := by norm_num
theorem hc1279269 : (K28Cubic.c1 : ZMod 279269) ≠ 0 := by decide
theorem hpExp279269 : ¬ 279269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279317 : Nat.Prime 279317 := by norm_num
theorem hc1279317 : (K28Cubic.c1 : ZMod 279317) ≠ 0 := by decide
theorem hpExp279317 : ¬ 279317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279329 : Nat.Prime 279329 := by norm_num
theorem hc1279329 : (K28Cubic.c1 : ZMod 279329) ≠ 0 := by decide
theorem hpExp279329 : ¬ 279329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279337 : Nat.Prime 279337 := by norm_num
theorem hc1279337 : (K28Cubic.c1 : ZMod 279337) ≠ 0 := by decide
theorem hpExp279337 : ¬ 279337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279353 : Nat.Prime 279353 := by norm_num
theorem hc1279353 : (K28Cubic.c1 : ZMod 279353) ≠ 0 := by decide
theorem hpExp279353 : ¬ 279353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279407 : Nat.Prime 279407 := by norm_num
theorem hc1279407 : (K28Cubic.c1 : ZMod 279407) ≠ 0 := by decide
theorem hpExp279407 : ¬ 279407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279421 : Nat.Prime 279421 := by norm_num
theorem hc1279421 : (K28Cubic.c1 : ZMod 279421) ≠ 0 := by decide
theorem hpExp279421 : ¬ 279421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279431 : Nat.Prime 279431 := by norm_num
theorem hc1279431 : (K28Cubic.c1 : ZMod 279431) ≠ 0 := by decide
theorem hpExp279431 : ¬ 279431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279443 : Nat.Prime 279443 := by norm_num
theorem hc1279443 : (K28Cubic.c1 : ZMod 279443) ≠ 0 := by decide
theorem hpExp279443 : ¬ 279443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279479 : Nat.Prime 279479 := by norm_num
theorem hc1279479 : (K28Cubic.c1 : ZMod 279479) ≠ 0 := by decide
theorem hpExp279479 : ¬ 279479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279481 : Nat.Prime 279481 := by norm_num
theorem hc1279481 : (K28Cubic.c1 : ZMod 279481) ≠ 0 := by decide
theorem hpExp279481 : ¬ 279481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279511 : Nat.Prime 279511 := by norm_num
theorem hc1279511 : (K28Cubic.c1 : ZMod 279511) ≠ 0 := by decide
theorem hpExp279511 : ¬ 279511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279523 : Nat.Prime 279523 := by norm_num
theorem hc1279523 : (K28Cubic.c1 : ZMod 279523) ≠ 0 := by decide
theorem hpExp279523 : ¬ 279523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279553 : Nat.Prime 279553 := by norm_num
theorem hc1279553 : (K28Cubic.c1 : ZMod 279553) ≠ 0 := by decide
theorem hpExp279553 : ¬ 279553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279557 : Nat.Prime 279557 := by norm_num
theorem hc1279557 : (K28Cubic.c1 : ZMod 279557) ≠ 0 := by decide
theorem hpExp279557 : ¬ 279557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279571 : Nat.Prime 279571 := by norm_num
theorem hc1279571 : (K28Cubic.c1 : ZMod 279571) ≠ 0 := by decide
theorem hpExp279571 : ¬ 279571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279583 : Nat.Prime 279583 := by norm_num
theorem hc1279583 : (K28Cubic.c1 : ZMod 279583) ≠ 0 := by decide
theorem hpExp279583 : ¬ 279583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279593 : Nat.Prime 279593 := by norm_num
theorem hc1279593 : (K28Cubic.c1 : ZMod 279593) ≠ 0 := by decide
theorem hpExp279593 : ¬ 279593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279637 : Nat.Prime 279637 := by norm_num
theorem hc1279637 : (K28Cubic.c1 : ZMod 279637) ≠ 0 := by decide
theorem hpExp279637 : ¬ 279637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279641 : Nat.Prime 279641 := by norm_num
theorem hc1279641 : (K28Cubic.c1 : ZMod 279641) ≠ 0 := by decide
theorem hpExp279641 : ¬ 279641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279649 : Nat.Prime 279649 := by norm_num
theorem hc1279649 : (K28Cubic.c1 : ZMod 279649) ≠ 0 := by decide
theorem hpExp279649 : ¬ 279649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279659 : Nat.Prime 279659 := by norm_num
theorem hc1279659 : (K28Cubic.c1 : ZMod 279659) ≠ 0 := by decide
theorem hpExp279659 : ¬ 279659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279679 : Nat.Prime 279679 := by norm_num
theorem hc1279679 : (K28Cubic.c1 : ZMod 279679) ≠ 0 := by decide
theorem hpExp279679 : ¬ 279679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279689 : Nat.Prime 279689 := by norm_num
theorem hc1279689 : (K28Cubic.c1 : ZMod 279689) ≠ 0 := by decide
theorem hpExp279689 : ¬ 279689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279709 : Nat.Prime 279709 := by norm_num
theorem hc1279709 : (K28Cubic.c1 : ZMod 279709) ≠ 0 := by decide
theorem hpExp279709 : ¬ 279709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279731 : Nat.Prime 279731 := by norm_num
theorem hc1279731 : (K28Cubic.c1 : ZMod 279731) ≠ 0 := by decide
theorem hpExp279731 : ¬ 279731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279779 : Nat.Prime 279779 := by norm_num
theorem hc1279779 : (K28Cubic.c1 : ZMod 279779) ≠ 0 := by decide
theorem hpExp279779 : ¬ 279779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279817 : Nat.Prime 279817 := by norm_num
theorem hc1279817 : (K28Cubic.c1 : ZMod 279817) ≠ 0 := by decide
theorem hpExp279817 : ¬ 279817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279823 : Nat.Prime 279823 := by norm_num
theorem hc1279823 : (K28Cubic.c1 : ZMod 279823) ≠ 0 := by decide
theorem hpExp279823 : ¬ 279823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279847 : Nat.Prime 279847 := by norm_num
theorem hc1279847 : (K28Cubic.c1 : ZMod 279847) ≠ 0 := by decide
theorem hpExp279847 : ¬ 279847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279857 : Nat.Prime 279857 := by norm_num
theorem hc1279857 : (K28Cubic.c1 : ZMod 279857) ≠ 0 := by decide
theorem hpExp279857 : ¬ 279857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279863 : Nat.Prime 279863 := by norm_num
theorem hc1279863 : (K28Cubic.c1 : ZMod 279863) ≠ 0 := by decide
theorem hpExp279863 : ¬ 279863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279883 : Nat.Prime 279883 := by norm_num
theorem hc1279883 : (K28Cubic.c1 : ZMod 279883) ≠ 0 := by decide
theorem hpExp279883 : ¬ 279883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279913 : Nat.Prime 279913 := by norm_num
theorem hc1279913 : (K28Cubic.c1 : ZMod 279913) ≠ 0 := by decide
theorem hpExp279913 : ¬ 279913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279949 : Nat.Prime 279949 := by norm_num
theorem hc1279949 : (K28Cubic.c1 : ZMod 279949) ≠ 0 := by decide
theorem hpExp279949 : ¬ 279949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279967 : Nat.Prime 279967 := by norm_num
theorem hc1279967 : (K28Cubic.c1 : ZMod 279967) ≠ 0 := by decide
theorem hpExp279967 : ¬ 279967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp279991 : Nat.Prime 279991 := by norm_num
theorem hc1279991 : (K28Cubic.c1 : ZMod 279991) ≠ 0 := by decide
theorem hpExp279991 : ¬ 279991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 279991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280001 : Nat.Prime 280001 := by norm_num
theorem hc1280001 : (K28Cubic.c1 : ZMod 280001) ≠ 0 := by decide
theorem hpExp280001 : ¬ 280001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280009 : Nat.Prime 280009 := by norm_num
theorem hc1280009 : (K28Cubic.c1 : ZMod 280009) ≠ 0 := by decide
theorem hpExp280009 : ¬ 280009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280031 : Nat.Prime 280031 := by norm_num
theorem hc1280031 : (K28Cubic.c1 : ZMod 280031) ≠ 0 := by decide
theorem hpExp280031 : ¬ 280031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280061 : Nat.Prime 280061 := by norm_num
theorem hc1280061 : (K28Cubic.c1 : ZMod 280061) ≠ 0 := by decide
theorem hpExp280061 : ¬ 280061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280069 : Nat.Prime 280069 := by norm_num
theorem hc1280069 : (K28Cubic.c1 : ZMod 280069) ≠ 0 := by decide
theorem hpExp280069 : ¬ 280069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280097 : Nat.Prime 280097 := by norm_num
theorem hc1280097 : (K28Cubic.c1 : ZMod 280097) ≠ 0 := by decide
theorem hpExp280097 : ¬ 280097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280099 : Nat.Prime 280099 := by norm_num
theorem hc1280099 : (K28Cubic.c1 : ZMod 280099) ≠ 0 := by decide
theorem hpExp280099 : ¬ 280099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280103 : Nat.Prime 280103 := by norm_num
theorem hc1280103 : (K28Cubic.c1 : ZMod 280103) ≠ 0 := by decide
theorem hpExp280103 : ¬ 280103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280121 : Nat.Prime 280121 := by norm_num
theorem hc1280121 : (K28Cubic.c1 : ZMod 280121) ≠ 0 := by decide
theorem hpExp280121 : ¬ 280121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280139 : Nat.Prime 280139 := by norm_num
theorem hc1280139 : (K28Cubic.c1 : ZMod 280139) ≠ 0 := by decide
theorem hpExp280139 : ¬ 280139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280183 : Nat.Prime 280183 := by norm_num
theorem hc1280183 : (K28Cubic.c1 : ZMod 280183) ≠ 0 := by decide
theorem hpExp280183 : ¬ 280183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280187 : Nat.Prime 280187 := by norm_num
theorem hc1280187 : (K28Cubic.c1 : ZMod 280187) ≠ 0 := by decide
theorem hpExp280187 : ¬ 280187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280207 : Nat.Prime 280207 := by norm_num
theorem hc1280207 : (K28Cubic.c1 : ZMod 280207) ≠ 0 := by decide
theorem hpExp280207 : ¬ 280207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280219 : Nat.Prime 280219 := by norm_num
theorem hc1280219 : (K28Cubic.c1 : ZMod 280219) ≠ 0 := by decide
theorem hpExp280219 : ¬ 280219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280229 : Nat.Prime 280229 := by norm_num
theorem hc1280229 : (K28Cubic.c1 : ZMod 280229) ≠ 0 := by decide
theorem hpExp280229 : ¬ 280229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280243 : Nat.Prime 280243 := by norm_num
theorem hc1280243 : (K28Cubic.c1 : ZMod 280243) ≠ 0 := by decide
theorem hpExp280243 : ¬ 280243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280253 : Nat.Prime 280253 := by norm_num
theorem hc1280253 : (K28Cubic.c1 : ZMod 280253) ≠ 0 := by decide
theorem hpExp280253 : ¬ 280253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280321 : Nat.Prime 280321 := by norm_num
theorem hc1280321 : (K28Cubic.c1 : ZMod 280321) ≠ 0 := by decide
theorem hpExp280321 : ¬ 280321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280327 : Nat.Prime 280327 := by norm_num
theorem hc1280327 : (K28Cubic.c1 : ZMod 280327) ≠ 0 := by decide
theorem hpExp280327 : ¬ 280327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280337 : Nat.Prime 280337 := by norm_num
theorem hc1280337 : (K28Cubic.c1 : ZMod 280337) ≠ 0 := by decide
theorem hpExp280337 : ¬ 280337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280351 : Nat.Prime 280351 := by norm_num
theorem hc1280351 : (K28Cubic.c1 : ZMod 280351) ≠ 0 := by decide
theorem hpExp280351 : ¬ 280351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280373 : Nat.Prime 280373 := by norm_num
theorem hc1280373 : (K28Cubic.c1 : ZMod 280373) ≠ 0 := by decide
theorem hpExp280373 : ¬ 280373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280409 : Nat.Prime 280409 := by norm_num
theorem hc1280409 : (K28Cubic.c1 : ZMod 280409) ≠ 0 := by decide
theorem hpExp280409 : ¬ 280409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280411 : Nat.Prime 280411 := by norm_num
theorem hc1280411 : (K28Cubic.c1 : ZMod 280411) ≠ 0 := by decide
theorem hpExp280411 : ¬ 280411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280451 : Nat.Prime 280451 := by norm_num
theorem hc1280451 : (K28Cubic.c1 : ZMod 280451) ≠ 0 := by decide
theorem hpExp280451 : ¬ 280451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280463 : Nat.Prime 280463 := by norm_num
theorem hc1280463 : (K28Cubic.c1 : ZMod 280463) ≠ 0 := by decide
theorem hpExp280463 : ¬ 280463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280499 : Nat.Prime 280499 := by norm_num
theorem hc1280499 : (K28Cubic.c1 : ZMod 280499) ≠ 0 := by decide
theorem hpExp280499 : ¬ 280499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280507 : Nat.Prime 280507 := by norm_num
theorem hc1280507 : (K28Cubic.c1 : ZMod 280507) ≠ 0 := by decide
theorem hpExp280507 : ¬ 280507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280537 : Nat.Prime 280537 := by norm_num
theorem hc1280537 : (K28Cubic.c1 : ZMod 280537) ≠ 0 := by decide
theorem hpExp280537 : ¬ 280537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280583 : Nat.Prime 280583 := by norm_num
theorem hc1280583 : (K28Cubic.c1 : ZMod 280583) ≠ 0 := by decide
theorem hpExp280583 : ¬ 280583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280589 : Nat.Prime 280589 := by norm_num
theorem hc1280589 : (K28Cubic.c1 : ZMod 280589) ≠ 0 := by decide
theorem hpExp280589 : ¬ 280589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280591 : Nat.Prime 280591 := by norm_num
theorem hc1280591 : (K28Cubic.c1 : ZMod 280591) ≠ 0 := by decide
theorem hpExp280591 : ¬ 280591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280603 : Nat.Prime 280603 := by norm_num
theorem hc1280603 : (K28Cubic.c1 : ZMod 280603) ≠ 0 := by decide
theorem hpExp280603 : ¬ 280603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280607 : Nat.Prime 280607 := by norm_num
theorem hc1280607 : (K28Cubic.c1 : ZMod 280607) ≠ 0 := by decide
theorem hpExp280607 : ¬ 280607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280613 : Nat.Prime 280613 := by norm_num
theorem hc1280613 : (K28Cubic.c1 : ZMod 280613) ≠ 0 := by decide
theorem hpExp280613 : ¬ 280613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280627 : Nat.Prime 280627 := by norm_num
theorem hc1280627 : (K28Cubic.c1 : ZMod 280627) ≠ 0 := by decide
theorem hpExp280627 : ¬ 280627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280639 : Nat.Prime 280639 := by norm_num
theorem hc1280639 : (K28Cubic.c1 : ZMod 280639) ≠ 0 := by decide
theorem hpExp280639 : ¬ 280639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280673 : Nat.Prime 280673 := by norm_num
theorem hc1280673 : (K28Cubic.c1 : ZMod 280673) ≠ 0 := by decide
theorem hpExp280673 : ¬ 280673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280681 : Nat.Prime 280681 := by norm_num
theorem hc1280681 : (K28Cubic.c1 : ZMod 280681) ≠ 0 := by decide
theorem hpExp280681 : ¬ 280681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280697 : Nat.Prime 280697 := by norm_num
theorem hc1280697 : (K28Cubic.c1 : ZMod 280697) ≠ 0 := by decide
theorem hpExp280697 : ¬ 280697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280699 : Nat.Prime 280699 := by norm_num
theorem hc1280699 : (K28Cubic.c1 : ZMod 280699) ≠ 0 := by decide
theorem hpExp280699 : ¬ 280699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280711 : Nat.Prime 280711 := by norm_num
theorem hc1280711 : (K28Cubic.c1 : ZMod 280711) ≠ 0 := by decide
theorem hpExp280711 : ¬ 280711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280729 : Nat.Prime 280729 := by norm_num
theorem hc1280729 : (K28Cubic.c1 : ZMod 280729) ≠ 0 := by decide
theorem hpExp280729 : ¬ 280729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280751 : Nat.Prime 280751 := by norm_num
theorem hc1280751 : (K28Cubic.c1 : ZMod 280751) ≠ 0 := by decide
theorem hpExp280751 : ¬ 280751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280759 : Nat.Prime 280759 := by norm_num
theorem hc1280759 : (K28Cubic.c1 : ZMod 280759) ≠ 0 := by decide
theorem hpExp280759 : ¬ 280759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280769 : Nat.Prime 280769 := by norm_num
theorem hc1280769 : (K28Cubic.c1 : ZMod 280769) ≠ 0 := by decide
theorem hpExp280769 : ¬ 280769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280771 : Nat.Prime 280771 := by norm_num
theorem hc1280771 : (K28Cubic.c1 : ZMod 280771) ≠ 0 := by decide
theorem hpExp280771 : ¬ 280771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280817 : Nat.Prime 280817 := by norm_num
theorem hc1280817 : (K28Cubic.c1 : ZMod 280817) ≠ 0 := by decide
theorem hpExp280817 : ¬ 280817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280837 : Nat.Prime 280837 := by norm_num
theorem hc1280837 : (K28Cubic.c1 : ZMod 280837) ≠ 0 := by decide
theorem hpExp280837 : ¬ 280837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280843 : Nat.Prime 280843 := by norm_num
theorem hc1280843 : (K28Cubic.c1 : ZMod 280843) ≠ 0 := by decide
theorem hpExp280843 : ¬ 280843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280859 : Nat.Prime 280859 := by norm_num
theorem hc1280859 : (K28Cubic.c1 : ZMod 280859) ≠ 0 := by decide
theorem hpExp280859 : ¬ 280859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280871 : Nat.Prime 280871 := by norm_num
theorem hc1280871 : (K28Cubic.c1 : ZMod 280871) ≠ 0 := by decide
theorem hpExp280871 : ¬ 280871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280879 : Nat.Prime 280879 := by norm_num
theorem hc1280879 : (K28Cubic.c1 : ZMod 280879) ≠ 0 := by decide
theorem hpExp280879 : ¬ 280879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280897 : Nat.Prime 280897 := by norm_num
theorem hc1280897 : (K28Cubic.c1 : ZMod 280897) ≠ 0 := by decide
theorem hpExp280897 : ¬ 280897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280909 : Nat.Prime 280909 := by norm_num
theorem hc1280909 : (K28Cubic.c1 : ZMod 280909) ≠ 0 := by decide
theorem hpExp280909 : ¬ 280909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280913 : Nat.Prime 280913 := by norm_num
theorem hc1280913 : (K28Cubic.c1 : ZMod 280913) ≠ 0 := by decide
theorem hpExp280913 : ¬ 280913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280921 : Nat.Prime 280921 := by norm_num
theorem hc1280921 : (K28Cubic.c1 : ZMod 280921) ≠ 0 := by decide
theorem hpExp280921 : ¬ 280921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280927 : Nat.Prime 280927 := by norm_num
theorem hc1280927 : (K28Cubic.c1 : ZMod 280927) ≠ 0 := by decide
theorem hpExp280927 : ¬ 280927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280933 : Nat.Prime 280933 := by norm_num
theorem hc1280933 : (K28Cubic.c1 : ZMod 280933) ≠ 0 := by decide
theorem hpExp280933 : ¬ 280933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280939 : Nat.Prime 280939 := by norm_num
theorem hc1280939 : (K28Cubic.c1 : ZMod 280939) ≠ 0 := by decide
theorem hpExp280939 : ¬ 280939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280949 : Nat.Prime 280949 := by norm_num
theorem hc1280949 : (K28Cubic.c1 : ZMod 280949) ≠ 0 := by decide
theorem hpExp280949 : ¬ 280949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280963 : Nat.Prime 280963 := by norm_num
theorem hc1280963 : (K28Cubic.c1 : ZMod 280963) ≠ 0 := by decide
theorem hpExp280963 : ¬ 280963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280967 : Nat.Prime 280967 := by norm_num
theorem hc1280967 : (K28Cubic.c1 : ZMod 280967) ≠ 0 := by decide
theorem hpExp280967 : ¬ 280967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280979 : Nat.Prime 280979 := by norm_num
theorem hc1280979 : (K28Cubic.c1 : ZMod 280979) ≠ 0 := by decide
theorem hpExp280979 : ¬ 280979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp280997 : Nat.Prime 280997 := by norm_num
theorem hc1280997 : (K28Cubic.c1 : ZMod 280997) ≠ 0 := by decide
theorem hpExp280997 : ¬ 280997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 280997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281053 : Nat.Prime 281053 := by norm_num
theorem hc1281053 : (K28Cubic.c1 : ZMod 281053) ≠ 0 := by decide
theorem hpExp281053 : ¬ 281053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281063 : Nat.Prime 281063 := by norm_num
theorem hc1281063 : (K28Cubic.c1 : ZMod 281063) ≠ 0 := by decide
theorem hpExp281063 : ¬ 281063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281081 : Nat.Prime 281081 := by norm_num
theorem hc1281081 : (K28Cubic.c1 : ZMod 281081) ≠ 0 := by decide
theorem hpExp281081 : ¬ 281081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281117 : Nat.Prime 281117 := by norm_num
theorem hc1281117 : (K28Cubic.c1 : ZMod 281117) ≠ 0 := by decide
theorem hpExp281117 : ¬ 281117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281153 : Nat.Prime 281153 := by norm_num
theorem hc1281153 : (K28Cubic.c1 : ZMod 281153) ≠ 0 := by decide
theorem hpExp281153 : ¬ 281153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281159 : Nat.Prime 281159 := by norm_num
theorem hc1281159 : (K28Cubic.c1 : ZMod 281159) ≠ 0 := by decide
theorem hpExp281159 : ¬ 281159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281167 : Nat.Prime 281167 := by norm_num
theorem hc1281167 : (K28Cubic.c1 : ZMod 281167) ≠ 0 := by decide
theorem hpExp281167 : ¬ 281167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281189 : Nat.Prime 281189 := by norm_num
theorem hc1281189 : (K28Cubic.c1 : ZMod 281189) ≠ 0 := by decide
theorem hpExp281189 : ¬ 281189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281191 : Nat.Prime 281191 := by norm_num
theorem hc1281191 : (K28Cubic.c1 : ZMod 281191) ≠ 0 := by decide
theorem hpExp281191 : ¬ 281191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281243 : Nat.Prime 281243 := by norm_num
theorem hc1281243 : (K28Cubic.c1 : ZMod 281243) ≠ 0 := by decide
theorem hpExp281243 : ¬ 281243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281273 : Nat.Prime 281273 := by norm_num
theorem hc1281273 : (K28Cubic.c1 : ZMod 281273) ≠ 0 := by decide
theorem hpExp281273 : ¬ 281273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281297 : Nat.Prime 281297 := by norm_num
theorem hc1281297 : (K28Cubic.c1 : ZMod 281297) ≠ 0 := by decide
theorem hpExp281297 : ¬ 281297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281317 : Nat.Prime 281317 := by norm_num
theorem hc1281317 : (K28Cubic.c1 : ZMod 281317) ≠ 0 := by decide
theorem hpExp281317 : ¬ 281317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281321 : Nat.Prime 281321 := by norm_num
theorem hc1281321 : (K28Cubic.c1 : ZMod 281321) ≠ 0 := by decide
theorem hpExp281321 : ¬ 281321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281327 : Nat.Prime 281327 := by norm_num
theorem hc1281327 : (K28Cubic.c1 : ZMod 281327) ≠ 0 := by decide
theorem hpExp281327 : ¬ 281327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281381 : Nat.Prime 281381 := by norm_num
theorem hc1281381 : (K28Cubic.c1 : ZMod 281381) ≠ 0 := by decide
theorem hpExp281381 : ¬ 281381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281423 : Nat.Prime 281423 := by norm_num
theorem hc1281423 : (K28Cubic.c1 : ZMod 281423) ≠ 0 := by decide
theorem hpExp281423 : ¬ 281423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281431 : Nat.Prime 281431 := by norm_num
theorem hc1281431 : (K28Cubic.c1 : ZMod 281431) ≠ 0 := by decide
theorem hpExp281431 : ¬ 281431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281527 : Nat.Prime 281527 := by norm_num
theorem hc1281527 : (K28Cubic.c1 : ZMod 281527) ≠ 0 := by decide
theorem hpExp281527 : ¬ 281527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281539 : Nat.Prime 281539 := by norm_num
theorem hc1281539 : (K28Cubic.c1 : ZMod 281539) ≠ 0 := by decide
theorem hpExp281539 : ¬ 281539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281549 : Nat.Prime 281549 := by norm_num
theorem hc1281549 : (K28Cubic.c1 : ZMod 281549) ≠ 0 := by decide
theorem hpExp281549 : ¬ 281549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281557 : Nat.Prime 281557 := by norm_num
theorem hc1281557 : (K28Cubic.c1 : ZMod 281557) ≠ 0 := by decide
theorem hpExp281557 : ¬ 281557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281579 : Nat.Prime 281579 := by norm_num
theorem hc1281579 : (K28Cubic.c1 : ZMod 281579) ≠ 0 := by decide
theorem hpExp281579 : ¬ 281579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281609 : Nat.Prime 281609 := by norm_num
theorem hc1281609 : (K28Cubic.c1 : ZMod 281609) ≠ 0 := by decide
theorem hpExp281609 : ¬ 281609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281621 : Nat.Prime 281621 := by norm_num
theorem hc1281621 : (K28Cubic.c1 : ZMod 281621) ≠ 0 := by decide
theorem hpExp281621 : ¬ 281621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281627 : Nat.Prime 281627 := by norm_num
theorem hc1281627 : (K28Cubic.c1 : ZMod 281627) ≠ 0 := by decide
theorem hpExp281627 : ¬ 281627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281641 : Nat.Prime 281641 := by norm_num
theorem hc1281641 : (K28Cubic.c1 : ZMod 281641) ≠ 0 := by decide
theorem hpExp281641 : ¬ 281641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281651 : Nat.Prime 281651 := by norm_num
theorem hc1281651 : (K28Cubic.c1 : ZMod 281651) ≠ 0 := by decide
theorem hpExp281651 : ¬ 281651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281663 : Nat.Prime 281663 := by norm_num
theorem hc1281663 : (K28Cubic.c1 : ZMod 281663) ≠ 0 := by decide
theorem hpExp281663 : ¬ 281663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281669 : Nat.Prime 281669 := by norm_num
theorem hc1281669 : (K28Cubic.c1 : ZMod 281669) ≠ 0 := by decide
theorem hpExp281669 : ¬ 281669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281683 : Nat.Prime 281683 := by norm_num
theorem hc1281683 : (K28Cubic.c1 : ZMod 281683) ≠ 0 := by decide
theorem hpExp281683 : ¬ 281683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281717 : Nat.Prime 281717 := by norm_num
theorem hc1281717 : (K28Cubic.c1 : ZMod 281717) ≠ 0 := by decide
theorem hpExp281717 : ¬ 281717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281719 : Nat.Prime 281719 := by norm_num
theorem hc1281719 : (K28Cubic.c1 : ZMod 281719) ≠ 0 := by decide
theorem hpExp281719 : ¬ 281719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281737 : Nat.Prime 281737 := by norm_num
theorem hc1281737 : (K28Cubic.c1 : ZMod 281737) ≠ 0 := by decide
theorem hpExp281737 : ¬ 281737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281761 : Nat.Prime 281761 := by norm_num
theorem hc1281761 : (K28Cubic.c1 : ZMod 281761) ≠ 0 := by decide
theorem hpExp281761 : ¬ 281761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281767 : Nat.Prime 281767 := by norm_num
theorem hc1281767 : (K28Cubic.c1 : ZMod 281767) ≠ 0 := by decide
theorem hpExp281767 : ¬ 281767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281777 : Nat.Prime 281777 := by norm_num
theorem hc1281777 : (K28Cubic.c1 : ZMod 281777) ≠ 0 := by decide
theorem hpExp281777 : ¬ 281777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281783 : Nat.Prime 281783 := by norm_num
theorem hc1281783 : (K28Cubic.c1 : ZMod 281783) ≠ 0 := by decide
theorem hpExp281783 : ¬ 281783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281797 : Nat.Prime 281797 := by norm_num
theorem hc1281797 : (K28Cubic.c1 : ZMod 281797) ≠ 0 := by decide
theorem hpExp281797 : ¬ 281797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281803 : Nat.Prime 281803 := by norm_num
theorem hc1281803 : (K28Cubic.c1 : ZMod 281803) ≠ 0 := by decide
theorem hpExp281803 : ¬ 281803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281807 : Nat.Prime 281807 := by norm_num
theorem hc1281807 : (K28Cubic.c1 : ZMod 281807) ≠ 0 := by decide
theorem hpExp281807 : ¬ 281807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281837 : Nat.Prime 281837 := by norm_num
theorem hc1281837 : (K28Cubic.c1 : ZMod 281837) ≠ 0 := by decide
theorem hpExp281837 : ¬ 281837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281849 : Nat.Prime 281849 := by norm_num
theorem hc1281849 : (K28Cubic.c1 : ZMod 281849) ≠ 0 := by decide
theorem hpExp281849 : ¬ 281849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281857 : Nat.Prime 281857 := by norm_num
theorem hc1281857 : (K28Cubic.c1 : ZMod 281857) ≠ 0 := by decide
theorem hpExp281857 : ¬ 281857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281867 : Nat.Prime 281867 := by norm_num
theorem hc1281867 : (K28Cubic.c1 : ZMod 281867) ≠ 0 := by decide
theorem hpExp281867 : ¬ 281867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281893 : Nat.Prime 281893 := by norm_num
theorem hc1281893 : (K28Cubic.c1 : ZMod 281893) ≠ 0 := by decide
theorem hpExp281893 : ¬ 281893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281921 : Nat.Prime 281921 := by norm_num
theorem hc1281921 : (K28Cubic.c1 : ZMod 281921) ≠ 0 := by decide
theorem hpExp281921 : ¬ 281921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp281927 : Nat.Prime 281927 := by norm_num
theorem hc1281927 : (K28Cubic.c1 : ZMod 281927) ≠ 0 := by decide
theorem hpExp281927 : ¬ 281927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block24320

/-- Raw-root certificates 24320 through 24575; original columns are stored explicitly. -/
def cert24320 : Fin 256 → RootCert := ![
  { original := ⟨24337, by norm_num⟩, p := 278741, hp := Block24320.hp278741, r := 7458, t := 3722, hrt := by decide, hc1 := Block24320.hc1278741, hpExp := Block24320.hpExp278741, ht := by decide },
  { original := ⟨24338, by norm_num⟩, p := 278743, hp := Block24320.hp278743, r := 50219, t := 266409, hrt := by decide, hc1 := Block24320.hc1278743, hpExp := Block24320.hpExp278743, ht := by decide },
  { original := ⟨24339, by norm_num⟩, p := 278753, hp := Block24320.hp278753, r := 79866, t := 78408, hrt := by decide, hc1 := Block24320.hc1278753, hpExp := Block24320.hpExp278753, ht := by decide },
  { original := ⟨24340, by norm_num⟩, p := 278767, hp := Block24320.hp278767, r := 115940, t := 169657, hrt := by decide, hc1 := Block24320.hc1278767, hpExp := Block24320.hpExp278767, ht := by decide },
  { original := ⟨24341, by norm_num⟩, p := 278801, hp := Block24320.hp278801, r := 119804, t := 187350, hrt := by decide, hc1 := Block24320.hc1278801, hpExp := Block24320.hpExp278801, ht := by decide },
  { original := ⟨24342, by norm_num⟩, p := 278801, hp := Block24320.hp278801, r := 176839, t := 167023, hrt := by decide, hc1 := Block24320.hc1278801, hpExp := Block24320.hpExp278801, ht := by decide },
  { original := ⟨24343, by norm_num⟩, p := 278801, hp := Block24320.hp278801, r := 232556, t := 203229, hrt := by decide, hc1 := Block24320.hc1278801, hpExp := Block24320.hpExp278801, ht := by decide },
  { original := ⟨24344, by norm_num⟩, p := 278813, hp := Block24320.hp278813, r := 181238, t := 232409, hrt := by decide, hc1 := Block24320.hc1278813, hpExp := Block24320.hpExp278813, ht := by decide },
  { original := ⟨24345, by norm_num⟩, p := 278819, hp := Block24320.hp278819, r := 201452, t := 89901, hrt := by decide, hc1 := Block24320.hc1278819, hpExp := Block24320.hpExp278819, ht := by decide },
  { original := ⟨24346, by norm_num⟩, p := 278827, hp := Block24320.hp278827, r := 208849, t := 161042, hrt := by decide, hc1 := Block24320.hc1278827, hpExp := Block24320.hpExp278827, ht := by decide },
  { original := ⟨24347, by norm_num⟩, p := 278867, hp := Block24320.hp278867, r := 115637, t := 40814, hrt := by decide, hc1 := Block24320.hc1278867, hpExp := Block24320.hpExp278867, ht := by decide },
  { original := ⟨24348, by norm_num⟩, p := 278879, hp := Block24320.hp278879, r := 203008, t := 24009, hrt := by decide, hc1 := Block24320.hc1278879, hpExp := Block24320.hpExp278879, ht := by decide },
  { original := ⟨24349, by norm_num⟩, p := 278881, hp := Block24320.hp278881, r := 224507, t := 17960, hrt := by decide, hc1 := Block24320.hc1278881, hpExp := Block24320.hpExp278881, ht := by decide },
  { original := ⟨24350, by norm_num⟩, p := 278891, hp := Block24320.hp278891, r := 242972, t := 55642, hrt := by decide, hc1 := Block24320.hc1278891, hpExp := Block24320.hpExp278891, ht := by decide },
  { original := ⟨24351, by norm_num⟩, p := 278903, hp := Block24320.hp278903, r := 132640, t := 175891, hrt := by decide, hc1 := Block24320.hc1278903, hpExp := Block24320.hpExp278903, ht := by decide },
  { original := ⟨24352, by norm_num⟩, p := 278909, hp := Block24320.hp278909, r := 17286, t := 7067, hrt := by decide, hc1 := Block24320.hc1278909, hpExp := Block24320.hpExp278909, ht := by decide },
  { original := ⟨24353, by norm_num⟩, p := 278911, hp := Block24320.hp278911, r := 124609, t := 147409, hrt := by decide, hc1 := Block24320.hc1278911, hpExp := Block24320.hpExp278911, ht := by decide },
  { original := ⟨24354, by norm_num⟩, p := 278917, hp := Block24320.hp278917, r := 21084, t := 3495, hrt := by decide, hc1 := Block24320.hc1278917, hpExp := Block24320.hpExp278917, ht := by decide },
  { original := ⟨24355, by norm_num⟩, p := 279001, hp := Block24320.hp279001, r := 18588, t := 14229, hrt := by decide, hc1 := Block24320.hc1279001, hpExp := Block24320.hpExp279001, ht := by decide },
  { original := ⟨24356, by norm_num⟩, p := 279007, hp := Block24320.hp279007, r := 27614, t := 99359, hrt := by decide, hc1 := Block24320.hc1279007, hpExp := Block24320.hpExp279007, ht := by decide },
  { original := ⟨24357, by norm_num⟩, p := 279023, hp := Block24320.hp279023, r := 32113, t := 199638, hrt := by decide, hc1 := Block24320.hc1279023, hpExp := Block24320.hpExp279023, ht := by decide },
  { original := ⟨24358, by norm_num⟩, p := 279023, hp := Block24320.hp279023, r := 92038, t := 145136, hrt := by decide, hc1 := Block24320.hc1279023, hpExp := Block24320.hpExp279023, ht := by decide },
  { original := ⟨24359, by norm_num⟩, p := 279023, hp := Block24320.hp279023, r := 264640, t := 213272, hrt := by decide, hc1 := Block24320.hc1279023, hpExp := Block24320.hpExp279023, ht := by decide },
  { original := ⟨24360, by norm_num⟩, p := 279029, hp := Block24320.hp279029, r := 112906, t := 30565, hrt := by decide, hc1 := Block24320.hc1279029, hpExp := Block24320.hpExp279029, ht := by decide },
  { original := ⟨24361, by norm_num⟩, p := 279047, hp := Block24320.hp279047, r := 34757, t := 45714, hrt := by decide, hc1 := Block24320.hc1279047, hpExp := Block24320.hpExp279047, ht := by decide },
  { original := ⟨24362, by norm_num⟩, p := 279047, hp := Block24320.hp279047, r := 210108, t := 52426, hrt := by decide, hc1 := Block24320.hc1279047, hpExp := Block24320.hpExp279047, ht := by decide },
  { original := ⟨24363, by norm_num⟩, p := 279047, hp := Block24320.hp279047, r := 252991, t := 180907, hrt := by decide, hc1 := Block24320.hc1279047, hpExp := Block24320.hpExp279047, ht := by decide },
  { original := ⟨24364, by norm_num⟩, p := 279073, hp := Block24320.hp279073, r := 224354, t := 126503, hrt := by decide, hc1 := Block24320.hc1279073, hpExp := Block24320.hpExp279073, ht := by decide },
  { original := ⟨24365, by norm_num⟩, p := 279109, hp := Block24320.hp279109, r := 229224, t := 276452, hrt := by decide, hc1 := Block24320.hc1279109, hpExp := Block24320.hpExp279109, ht := by decide },
  { original := ⟨24366, by norm_num⟩, p := 279119, hp := Block24320.hp279119, r := 186517, t := 257581, hrt := by decide, hc1 := Block24320.hc1279119, hpExp := Block24320.hpExp279119, ht := by decide },
  { original := ⟨24367, by norm_num⟩, p := 279121, hp := Block24320.hp279121, r := 64503, t := 142279, hrt := by decide, hc1 := Block24320.hc1279121, hpExp := Block24320.hpExp279121, ht := by decide },
  { original := ⟨24368, by norm_num⟩, p := 279127, hp := Block24320.hp279127, r := 130783, t := 4250, hrt := by decide, hc1 := Block24320.hc1279127, hpExp := Block24320.hpExp279127, ht := by decide },
  { original := ⟨24369, by norm_num⟩, p := 279173, hp := Block24320.hp279173, r := 169020, t := 96067, hrt := by decide, hc1 := Block24320.hc1279173, hpExp := Block24320.hpExp279173, ht := by decide },
  { original := ⟨24370, by norm_num⟩, p := 279179, hp := Block24320.hp279179, r := 123760, t := 195766, hrt := by decide, hc1 := Block24320.hc1279179, hpExp := Block24320.hpExp279179, ht := by decide },
  { original := ⟨24371, by norm_num⟩, p := 279187, hp := Block24320.hp279187, r := 195932, t := 159396, hrt := by decide, hc1 := Block24320.hc1279187, hpExp := Block24320.hpExp279187, ht := by decide },
  { original := ⟨24372, by norm_num⟩, p := 279203, hp := Block24320.hp279203, r := 99623, t := 262611, hrt := by decide, hc1 := Block24320.hc1279203, hpExp := Block24320.hpExp279203, ht := by decide },
  { original := ⟨24373, by norm_num⟩, p := 279203, hp := Block24320.hp279203, r := 129308, t := 219899, hrt := by decide, hc1 := Block24320.hc1279203, hpExp := Block24320.hpExp279203, ht := by decide },
  { original := ⟨24374, by norm_num⟩, p := 279203, hp := Block24320.hp279203, r := 232914, t := 75896, hrt := by decide, hc1 := Block24320.hc1279203, hpExp := Block24320.hpExp279203, ht := by decide },
  { original := ⟨24375, by norm_num⟩, p := 279211, hp := Block24320.hp279211, r := 43943, t := 68686, hrt := by decide, hc1 := Block24320.hc1279211, hpExp := Block24320.hpExp279211, ht := by decide },
  { original := ⟨24376, by norm_num⟩, p := 279211, hp := Block24320.hp279211, r := 192564, t := 109358, hrt := by decide, hc1 := Block24320.hc1279211, hpExp := Block24320.hpExp279211, ht := by decide },
  { original := ⟨24377, by norm_num⟩, p := 279211, hp := Block24320.hp279211, r := 265614, t := 101167, hrt := by decide, hc1 := Block24320.hc1279211, hpExp := Block24320.hpExp279211, ht := by decide },
  { original := ⟨24378, by norm_num⟩, p := 279221, hp := Block24320.hp279221, r := 228212, t := 146463, hrt := by decide, hc1 := Block24320.hc1279221, hpExp := Block24320.hpExp279221, ht := by decide },
  { original := ⟨24379, by norm_num⟩, p := 279269, hp := Block24320.hp279269, r := 234435, t := 31976, hrt := by decide, hc1 := Block24320.hc1279269, hpExp := Block24320.hpExp279269, ht := by decide },
  { original := ⟨24380, by norm_num⟩, p := 279317, hp := Block24320.hp279317, r := 212146, t := 87878, hrt := by decide, hc1 := Block24320.hc1279317, hpExp := Block24320.hpExp279317, ht := by decide },
  { original := ⟨24381, by norm_num⟩, p := 279329, hp := Block24320.hp279329, r := 195768, t := 4837, hrt := by decide, hc1 := Block24320.hc1279329, hpExp := Block24320.hpExp279329, ht := by decide },
  { original := ⟨24382, by norm_num⟩, p := 279337, hp := Block24320.hp279337, r := 154706, t := 87240, hrt := by decide, hc1 := Block24320.hc1279337, hpExp := Block24320.hpExp279337, ht := by decide },
  { original := ⟨24383, by norm_num⟩, p := 279337, hp := Block24320.hp279337, r := 167842, t := 183085, hrt := by decide, hc1 := Block24320.hc1279337, hpExp := Block24320.hpExp279337, ht := by decide },
  { original := ⟨24384, by norm_num⟩, p := 279337, hp := Block24320.hp279337, r := 263941, t := 9012, hrt := by decide, hc1 := Block24320.hc1279337, hpExp := Block24320.hpExp279337, ht := by decide },
  { original := ⟨24385, by norm_num⟩, p := 279353, hp := Block24320.hp279353, r := 188104, t := 128205, hrt := by decide, hc1 := Block24320.hc1279353, hpExp := Block24320.hpExp279353, ht := by decide },
  { original := ⟨24386, by norm_num⟩, p := 279353, hp := Block24320.hp279353, r := 195418, t := 32938, hrt := by decide, hc1 := Block24320.hc1279353, hpExp := Block24320.hpExp279353, ht := by decide },
  { original := ⟨24387, by norm_num⟩, p := 279353, hp := Block24320.hp279353, r := 276791, t := 118210, hrt := by decide, hc1 := Block24320.hc1279353, hpExp := Block24320.hpExp279353, ht := by decide },
  { original := ⟨24388, by norm_num⟩, p := 279407, hp := Block24320.hp279407, r := 149704, t := 163571, hrt := by decide, hc1 := Block24320.hc1279407, hpExp := Block24320.hpExp279407, ht := by decide },
  { original := ⟨24389, by norm_num⟩, p := 279407, hp := Block24320.hp279407, r := 218783, t := 149763, hrt := by decide, hc1 := Block24320.hc1279407, hpExp := Block24320.hpExp279407, ht := by decide },
  { original := ⟨24390, by norm_num⟩, p := 279407, hp := Block24320.hp279407, r := 274075, t := 245480, hrt := by decide, hc1 := Block24320.hc1279407, hpExp := Block24320.hpExp279407, ht := by decide },
  { original := ⟨24391, by norm_num⟩, p := 279421, hp := Block24320.hp279421, r := 272026, t := 228189, hrt := by decide, hc1 := Block24320.hc1279421, hpExp := Block24320.hpExp279421, ht := by decide },
  { original := ⟨24392, by norm_num⟩, p := 279431, hp := Block24320.hp279431, r := 160431, t := 192536, hrt := by decide, hc1 := Block24320.hc1279431, hpExp := Block24320.hpExp279431, ht := by decide },
  { original := ⟨24393, by norm_num⟩, p := 279443, hp := Block24320.hp279443, r := 151565, t := 248499, hrt := by decide, hc1 := Block24320.hc1279443, hpExp := Block24320.hpExp279443, ht := by decide },
  { original := ⟨24394, by norm_num⟩, p := 279479, hp := Block24320.hp279479, r := 166945, t := 256941, hrt := by decide, hc1 := Block24320.hc1279479, hpExp := Block24320.hpExp279479, ht := by decide },
  { original := ⟨24395, by norm_num⟩, p := 279481, hp := Block24320.hp279481, r := 37968, t := 253177, hrt := by decide, hc1 := Block24320.hc1279481, hpExp := Block24320.hpExp279481, ht := by decide },
  { original := ⟨24396, by norm_num⟩, p := 279511, hp := Block24320.hp279511, r := 49286, t := 19036, hrt := by decide, hc1 := Block24320.hc1279511, hpExp := Block24320.hpExp279511, ht := by decide },
  { original := ⟨24397, by norm_num⟩, p := 279523, hp := Block24320.hp279523, r := 106801, t := 16301, hrt := by decide, hc1 := Block24320.hc1279523, hpExp := Block24320.hpExp279523, ht := by decide },
  { original := ⟨24398, by norm_num⟩, p := 279553, hp := Block24320.hp279553, r := 223147, t := 117048, hrt := by decide, hc1 := Block24320.hc1279553, hpExp := Block24320.hpExp279553, ht := by decide },
  { original := ⟨24399, by norm_num⟩, p := 279557, hp := Block24320.hp279557, r := 52493, t := 257710, hrt := by decide, hc1 := Block24320.hc1279557, hpExp := Block24320.hpExp279557, ht := by decide },
  { original := ⟨24400, by norm_num⟩, p := 279571, hp := Block24320.hp279571, r := 206915, t := 70430, hrt := by decide, hc1 := Block24320.hc1279571, hpExp := Block24320.hpExp279571, ht := by decide },
  { original := ⟨24401, by norm_num⟩, p := 279583, hp := Block24320.hp279583, r := 48341, t := 27904, hrt := by decide, hc1 := Block24320.hc1279583, hpExp := Block24320.hpExp279583, ht := by decide },
  { original := ⟨24402, by norm_num⟩, p := 279583, hp := Block24320.hp279583, r := 66367, t := 12106, hrt := by decide, hc1 := Block24320.hc1279583, hpExp := Block24320.hpExp279583, ht := by decide },
  { original := ⟨24403, by norm_num⟩, p := 279583, hp := Block24320.hp279583, r := 112029, t := 239573, hrt := by decide, hc1 := Block24320.hc1279583, hpExp := Block24320.hpExp279583, ht := by decide },
  { original := ⟨24404, by norm_num⟩, p := 279593, hp := Block24320.hp279593, r := 195160, t := 205231, hrt := by decide, hc1 := Block24320.hc1279593, hpExp := Block24320.hpExp279593, ht := by decide },
  { original := ⟨24405, by norm_num⟩, p := 279637, hp := Block24320.hp279637, r := 78684, t := 167374, hrt := by decide, hc1 := Block24320.hc1279637, hpExp := Block24320.hpExp279637, ht := by decide },
  { original := ⟨24406, by norm_num⟩, p := 279641, hp := Block24320.hp279641, r := 34946, t := 190136, hrt := by decide, hc1 := Block24320.hc1279641, hpExp := Block24320.hpExp279641, ht := by decide },
  { original := ⟨24407, by norm_num⟩, p := 279649, hp := Block24320.hp279649, r := 128181, t := 167463, hrt := by decide, hc1 := Block24320.hc1279649, hpExp := Block24320.hpExp279649, ht := by decide },
  { original := ⟨24408, by norm_num⟩, p := 279659, hp := Block24320.hp279659, r := 44199, t := 115826, hrt := by decide, hc1 := Block24320.hc1279659, hpExp := Block24320.hpExp279659, ht := by decide },
  { original := ⟨24409, by norm_num⟩, p := 279679, hp := Block24320.hp279679, r := 81035, t := 16373, hrt := by decide, hc1 := Block24320.hc1279679, hpExp := Block24320.hpExp279679, ht := by decide },
  { original := ⟨24410, by norm_num⟩, p := 279689, hp := Block24320.hp279689, r := 235280, t := 164887, hrt := by decide, hc1 := Block24320.hc1279689, hpExp := Block24320.hpExp279689, ht := by decide },
  { original := ⟨24411, by norm_num⟩, p := 279709, hp := Block24320.hp279709, r := 58552, t := 28958, hrt := by decide, hc1 := Block24320.hc1279709, hpExp := Block24320.hpExp279709, ht := by decide },
  { original := ⟨24412, by norm_num⟩, p := 279731, hp := Block24320.hp279731, r := 198895, t := 247887, hrt := by decide, hc1 := Block24320.hc1279731, hpExp := Block24320.hpExp279731, ht := by decide },
  { original := ⟨24413, by norm_num⟩, p := 279779, hp := Block24320.hp279779, r := 79768, t := 266116, hrt := by decide, hc1 := Block24320.hc1279779, hpExp := Block24320.hpExp279779, ht := by decide },
  { original := ⟨24414, by norm_num⟩, p := 279817, hp := Block24320.hp279817, r := 13905, t := 92673, hrt := by decide, hc1 := Block24320.hc1279817, hpExp := Block24320.hpExp279817, ht := by decide },
  { original := ⟨24415, by norm_num⟩, p := 279823, hp := Block24320.hp279823, r := 69418, t := 275835, hrt := by decide, hc1 := Block24320.hc1279823, hpExp := Block24320.hpExp279823, ht := by decide },
  { original := ⟨24416, by norm_num⟩, p := 279823, hp := Block24320.hp279823, r := 151598, t := 80970, hrt := by decide, hc1 := Block24320.hc1279823, hpExp := Block24320.hpExp279823, ht := by decide },
  { original := ⟨24417, by norm_num⟩, p := 279823, hp := Block24320.hp279823, r := 252021, t := 202841, hrt := by decide, hc1 := Block24320.hc1279823, hpExp := Block24320.hpExp279823, ht := by decide },
  { original := ⟨24418, by norm_num⟩, p := 279847, hp := Block24320.hp279847, r := 97220, t := 213824, hrt := by decide, hc1 := Block24320.hc1279847, hpExp := Block24320.hpExp279847, ht := by decide },
  { original := ⟨24419, by norm_num⟩, p := 279857, hp := Block24320.hp279857, r := 37381, t := 7666, hrt := by decide, hc1 := Block24320.hc1279857, hpExp := Block24320.hpExp279857, ht := by decide },
  { original := ⟨24420, by norm_num⟩, p := 279863, hp := Block24320.hp279863, r := 248889, t := 216358, hrt := by decide, hc1 := Block24320.hc1279863, hpExp := Block24320.hpExp279863, ht := by decide },
  { original := ⟨24421, by norm_num⟩, p := 279883, hp := Block24320.hp279883, r := 122922, t := 193558, hrt := by decide, hc1 := Block24320.hc1279883, hpExp := Block24320.hpExp279883, ht := by decide },
  { original := ⟨24422, by norm_num⟩, p := 279913, hp := Block24320.hp279913, r := 7726, t := 218006, hrt := by decide, hc1 := Block24320.hc1279913, hpExp := Block24320.hpExp279913, ht := by decide },
  { original := ⟨24423, by norm_num⟩, p := 279949, hp := Block24320.hp279949, r := 141394, t := 238457, hrt := by decide, hc1 := Block24320.hc1279949, hpExp := Block24320.hpExp279949, ht := by decide },
  { original := ⟨24424, by norm_num⟩, p := 279967, hp := Block24320.hp279967, r := 8056, t := 210293, hrt := by decide, hc1 := Block24320.hc1279967, hpExp := Block24320.hpExp279967, ht := by decide },
  { original := ⟨24425, by norm_num⟩, p := 279991, hp := Block24320.hp279991, r := 263035, t := 86406, hrt := by decide, hc1 := Block24320.hc1279991, hpExp := Block24320.hpExp279991, ht := by decide },
  { original := ⟨24426, by norm_num⟩, p := 280001, hp := Block24320.hp280001, r := 212676, t := 68610, hrt := by decide, hc1 := Block24320.hc1280001, hpExp := Block24320.hpExp280001, ht := by decide },
  { original := ⟨24427, by norm_num⟩, p := 280009, hp := Block24320.hp280009, r := 70560, t := 97372, hrt := by decide, hc1 := Block24320.hc1280009, hpExp := Block24320.hpExp280009, ht := by decide },
  { original := ⟨24428, by norm_num⟩, p := 280031, hp := Block24320.hp280031, r := 108233, t := 128649, hrt := by decide, hc1 := Block24320.hc1280031, hpExp := Block24320.hpExp280031, ht := by decide },
  { original := ⟨24429, by norm_num⟩, p := 280061, hp := Block24320.hp280061, r := 45578, t := 179328, hrt := by decide, hc1 := Block24320.hc1280061, hpExp := Block24320.hpExp280061, ht := by decide },
  { original := ⟨24430, by norm_num⟩, p := 280069, hp := Block24320.hp280069, r := 75185, t := 111136, hrt := by decide, hc1 := Block24320.hc1280069, hpExp := Block24320.hpExp280069, ht := by decide },
  { original := ⟨24431, by norm_num⟩, p := 280069, hp := Block24320.hp280069, r := 145071, t := 217579, hrt := by decide, hc1 := Block24320.hc1280069, hpExp := Block24320.hpExp280069, ht := by decide },
  { original := ⟨24432, by norm_num⟩, p := 280069, hp := Block24320.hp280069, r := 180993, t := 231423, hrt := by decide, hc1 := Block24320.hc1280069, hpExp := Block24320.hpExp280069, ht := by decide },
  { original := ⟨24433, by norm_num⟩, p := 280097, hp := Block24320.hp280097, r := 192293, t := 211782, hrt := by decide, hc1 := Block24320.hc1280097, hpExp := Block24320.hpExp280097, ht := by decide },
  { original := ⟨24434, by norm_num⟩, p := 280097, hp := Block24320.hp280097, r := 207521, t := 48814, hrt := by decide, hc1 := Block24320.hc1280097, hpExp := Block24320.hpExp280097, ht := by decide },
  { original := ⟨24435, by norm_num⟩, p := 280097, hp := Block24320.hp280097, r := 238619, t := 19501, hrt := by decide, hc1 := Block24320.hc1280097, hpExp := Block24320.hpExp280097, ht := by decide },
  { original := ⟨24436, by norm_num⟩, p := 280099, hp := Block24320.hp280099, r := 1285, t := 257798, hrt := by decide, hc1 := Block24320.hc1280099, hpExp := Block24320.hpExp280099, ht := by decide },
  { original := ⟨24437, by norm_num⟩, p := 280099, hp := Block24320.hp280099, r := 4050, t := 5898, hrt := by decide, hc1 := Block24320.hc1280099, hpExp := Block24320.hpExp280099, ht := by decide },
  { original := ⟨24438, by norm_num⟩, p := 280099, hp := Block24320.hp280099, r := 78852, t := 16403, hrt := by decide, hc1 := Block24320.hc1280099, hpExp := Block24320.hpExp280099, ht := by decide },
  { original := ⟨24439, by norm_num⟩, p := 280103, hp := Block24320.hp280103, r := 198566, t := 26523, hrt := by decide, hc1 := Block24320.hc1280103, hpExp := Block24320.hpExp280103, ht := by decide },
  { original := ⟨24440, by norm_num⟩, p := 280103, hp := Block24320.hp280103, r := 205346, t := 37923, hrt := by decide, hc1 := Block24320.hc1280103, hpExp := Block24320.hpExp280103, ht := by decide },
  { original := ⟨24441, by norm_num⟩, p := 280103, hp := Block24320.hp280103, r := 246185, t := 215657, hrt := by decide, hc1 := Block24320.hc1280103, hpExp := Block24320.hpExp280103, ht := by decide },
  { original := ⟨24442, by norm_num⟩, p := 280121, hp := Block24320.hp280121, r := 265218, t := 43225, hrt := by decide, hc1 := Block24320.hc1280121, hpExp := Block24320.hpExp280121, ht := by decide },
  { original := ⟨24443, by norm_num⟩, p := 280139, hp := Block24320.hp280139, r := 30205, t := 141336, hrt := by decide, hc1 := Block24320.hc1280139, hpExp := Block24320.hpExp280139, ht := by decide },
  { original := ⟨24444, by norm_num⟩, p := 280183, hp := Block24320.hp280183, r := 117962, t := 51419, hrt := by decide, hc1 := Block24320.hc1280183, hpExp := Block24320.hpExp280183, ht := by decide },
  { original := ⟨24445, by norm_num⟩, p := 280183, hp := Block24320.hp280183, r := 151645, t := 90230, hrt := by decide, hc1 := Block24320.hc1280183, hpExp := Block24320.hpExp280183, ht := by decide },
  { original := ⟨24446, by norm_num⟩, p := 280183, hp := Block24320.hp280183, r := 231193, t := 138534, hrt := by decide, hc1 := Block24320.hc1280183, hpExp := Block24320.hpExp280183, ht := by decide },
  { original := ⟨24447, by norm_num⟩, p := 280187, hp := Block24320.hp280187, r := 43559, t := 23253, hrt := by decide, hc1 := Block24320.hc1280187, hpExp := Block24320.hpExp280187, ht := by decide },
  { original := ⟨24448, by norm_num⟩, p := 280207, hp := Block24320.hp280207, r := 187201, t := 107842, hrt := by decide, hc1 := Block24320.hc1280207, hpExp := Block24320.hpExp280207, ht := by decide },
  { original := ⟨24449, by norm_num⟩, p := 280207, hp := Block24320.hp280207, r := 244057, t := 20469, hrt := by decide, hc1 := Block24320.hc1280207, hpExp := Block24320.hpExp280207, ht := by decide },
  { original := ⟨24450, by norm_num⟩, p := 280207, hp := Block24320.hp280207, r := 271979, t := 151896, hrt := by decide, hc1 := Block24320.hc1280207, hpExp := Block24320.hpExp280207, ht := by decide },
  { original := ⟨24451, by norm_num⟩, p := 280219, hp := Block24320.hp280219, r := 118446, t := 252910, hrt := by decide, hc1 := Block24320.hc1280219, hpExp := Block24320.hpExp280219, ht := by decide },
  { original := ⟨24452, by norm_num⟩, p := 280219, hp := Block24320.hp280219, r := 247013, t := 265061, hrt := by decide, hc1 := Block24320.hc1280219, hpExp := Block24320.hpExp280219, ht := by decide },
  { original := ⟨24453, by norm_num⟩, p := 280219, hp := Block24320.hp280219, r := 269933, t := 42467, hrt := by decide, hc1 := Block24320.hc1280219, hpExp := Block24320.hpExp280219, ht := by decide },
  { original := ⟨24454, by norm_num⟩, p := 280229, hp := Block24320.hp280229, r := 26970, t := 187477, hrt := by decide, hc1 := Block24320.hc1280229, hpExp := Block24320.hpExp280229, ht := by decide },
  { original := ⟨24455, by norm_num⟩, p := 280229, hp := Block24320.hp280229, r := 174255, t := 86626, hrt := by decide, hc1 := Block24320.hc1280229, hpExp := Block24320.hpExp280229, ht := by decide },
  { original := ⟨24456, by norm_num⟩, p := 280229, hp := Block24320.hp280229, r := 264152, t := 6126, hrt := by decide, hc1 := Block24320.hc1280229, hpExp := Block24320.hpExp280229, ht := by decide },
  { original := ⟨24457, by norm_num⟩, p := 280243, hp := Block24320.hp280243, r := 89449, t := 123853, hrt := by decide, hc1 := Block24320.hc1280243, hpExp := Block24320.hpExp280243, ht := by decide },
  { original := ⟨24458, by norm_num⟩, p := 280253, hp := Block24320.hp280253, r := 29034, t := 50700, hrt := by decide, hc1 := Block24320.hc1280253, hpExp := Block24320.hpExp280253, ht := by decide },
  { original := ⟨24459, by norm_num⟩, p := 280321, hp := Block24320.hp280321, r := 144682, t := 279395, hrt := by decide, hc1 := Block24320.hc1280321, hpExp := Block24320.hpExp280321, ht := by decide },
  { original := ⟨24460, by norm_num⟩, p := 280327, hp := Block24320.hp280327, r := 163488, t := 88103, hrt := by decide, hc1 := Block24320.hc1280327, hpExp := Block24320.hpExp280327, ht := by decide },
  { original := ⟨24461, by norm_num⟩, p := 280337, hp := Block24320.hp280337, r := 209164, t := 27446, hrt := by decide, hc1 := Block24320.hc1280337, hpExp := Block24320.hpExp280337, ht := by decide },
  { original := ⟨24462, by norm_num⟩, p := 280351, hp := Block24320.hp280351, r := 190214, t := 184933, hrt := by decide, hc1 := Block24320.hc1280351, hpExp := Block24320.hpExp280351, ht := by decide },
  { original := ⟨24463, by norm_num⟩, p := 280373, hp := Block24320.hp280373, r := 234652, t := 193569, hrt := by decide, hc1 := Block24320.hc1280373, hpExp := Block24320.hpExp280373, ht := by decide },
  { original := ⟨24464, by norm_num⟩, p := 280409, hp := Block24320.hp280409, r := 258159, t := 234845, hrt := by decide, hc1 := Block24320.hc1280409, hpExp := Block24320.hpExp280409, ht := by decide },
  { original := ⟨24465, by norm_num⟩, p := 280411, hp := Block24320.hp280411, r := 134682, t := 172717, hrt := by decide, hc1 := Block24320.hc1280411, hpExp := Block24320.hpExp280411, ht := by decide },
  { original := ⟨24466, by norm_num⟩, p := 280451, hp := Block24320.hp280451, r := 122576, t := 177527, hrt := by decide, hc1 := Block24320.hc1280451, hpExp := Block24320.hpExp280451, ht := by decide },
  { original := ⟨24467, by norm_num⟩, p := 280463, hp := Block24320.hp280463, r := 51005, t := 47006, hrt := by decide, hc1 := Block24320.hc1280463, hpExp := Block24320.hpExp280463, ht := by decide },
  { original := ⟨24468, by norm_num⟩, p := 280499, hp := Block24320.hp280499, r := 241337, t := 46104, hrt := by decide, hc1 := Block24320.hc1280499, hpExp := Block24320.hpExp280499, ht := by decide },
  { original := ⟨24469, by norm_num⟩, p := 280507, hp := Block24320.hp280507, r := 32667, t := 94913, hrt := by decide, hc1 := Block24320.hc1280507, hpExp := Block24320.hpExp280507, ht := by decide },
  { original := ⟨24470, by norm_num⟩, p := 280537, hp := Block24320.hp280537, r := 175749, t := 156071, hrt := by decide, hc1 := Block24320.hc1280537, hpExp := Block24320.hpExp280537, ht := by decide },
  { original := ⟨24471, by norm_num⟩, p := 280537, hp := Block24320.hp280537, r := 237499, t := 173144, hrt := by decide, hc1 := Block24320.hc1280537, hpExp := Block24320.hpExp280537, ht := by decide },
  { original := ⟨24472, by norm_num⟩, p := 280537, hp := Block24320.hp280537, r := 263444, t := 231859, hrt := by decide, hc1 := Block24320.hc1280537, hpExp := Block24320.hpExp280537, ht := by decide },
  { original := ⟨24473, by norm_num⟩, p := 280583, hp := Block24320.hp280583, r := 94328, t := 92822, hrt := by decide, hc1 := Block24320.hc1280583, hpExp := Block24320.hpExp280583, ht := by decide },
  { original := ⟨24474, by norm_num⟩, p := 280583, hp := Block24320.hp280583, r := 106530, t := 14978, hrt := by decide, hc1 := Block24320.hc1280583, hpExp := Block24320.hpExp280583, ht := by decide },
  { original := ⟨24475, by norm_num⟩, p := 280583, hp := Block24320.hp280583, r := 276426, t := 172783, hrt := by decide, hc1 := Block24320.hc1280583, hpExp := Block24320.hpExp280583, ht := by decide },
  { original := ⟨24476, by norm_num⟩, p := 280589, hp := Block24320.hp280589, r := 240550, t := 35897, hrt := by decide, hc1 := Block24320.hc1280589, hpExp := Block24320.hpExp280589, ht := by decide },
  { original := ⟨24477, by norm_num⟩, p := 280591, hp := Block24320.hp280591, r := 69381, t := 171865, hrt := by decide, hc1 := Block24320.hc1280591, hpExp := Block24320.hpExp280591, ht := by decide },
  { original := ⟨24478, by norm_num⟩, p := 280603, hp := Block24320.hp280603, r := 27018, t := 222734, hrt := by decide, hc1 := Block24320.hc1280603, hpExp := Block24320.hpExp280603, ht := by decide },
  { original := ⟨24479, by norm_num⟩, p := 280603, hp := Block24320.hp280603, r := 226347, t := 139022, hrt := by decide, hc1 := Block24320.hc1280603, hpExp := Block24320.hpExp280603, ht := by decide },
  { original := ⟨24480, by norm_num⟩, p := 280603, hp := Block24320.hp280603, r := 246695, t := 199450, hrt := by decide, hc1 := Block24320.hc1280603, hpExp := Block24320.hpExp280603, ht := by decide },
  { original := ⟨24481, by norm_num⟩, p := 280607, hp := Block24320.hp280607, r := 227963, t := 59097, hrt := by decide, hc1 := Block24320.hc1280607, hpExp := Block24320.hpExp280607, ht := by decide },
  { original := ⟨24482, by norm_num⟩, p := 280613, hp := Block24320.hp280613, r := 28810, t := 53603, hrt := by decide, hc1 := Block24320.hc1280613, hpExp := Block24320.hpExp280613, ht := by decide },
  { original := ⟨24483, by norm_num⟩, p := 280627, hp := Block24320.hp280627, r := 156108, t := 264867, hrt := by decide, hc1 := Block24320.hc1280627, hpExp := Block24320.hpExp280627, ht := by decide },
  { original := ⟨24484, by norm_num⟩, p := 280639, hp := Block24320.hp280639, r := 43116, t := 213256, hrt := by decide, hc1 := Block24320.hc1280639, hpExp := Block24320.hpExp280639, ht := by decide },
  { original := ⟨24485, by norm_num⟩, p := 280673, hp := Block24320.hp280673, r := 84560, t := 125922, hrt := by decide, hc1 := Block24320.hc1280673, hpExp := Block24320.hpExp280673, ht := by decide },
  { original := ⟨24486, by norm_num⟩, p := 280681, hp := Block24320.hp280681, r := 59272, t := 110830, hrt := by decide, hc1 := Block24320.hc1280681, hpExp := Block24320.hpExp280681, ht := by decide },
  { original := ⟨24487, by norm_num⟩, p := 280697, hp := Block24320.hp280697, r := 190075, t := 20673, hrt := by decide, hc1 := Block24320.hc1280697, hpExp := Block24320.hpExp280697, ht := by decide },
  { original := ⟨24488, by norm_num⟩, p := 280699, hp := Block24320.hp280699, r := 3850, t := 207035, hrt := by decide, hc1 := Block24320.hc1280699, hpExp := Block24320.hpExp280699, ht := by decide },
  { original := ⟨24489, by norm_num⟩, p := 280711, hp := Block24320.hp280711, r := 162092, t := 150757, hrt := by decide, hc1 := Block24320.hc1280711, hpExp := Block24320.hpExp280711, ht := by decide },
  { original := ⟨24490, by norm_num⟩, p := 280729, hp := Block24320.hp280729, r := 189886, t := 54095, hrt := by decide, hc1 := Block24320.hc1280729, hpExp := Block24320.hpExp280729, ht := by decide },
  { original := ⟨24491, by norm_num⟩, p := 280751, hp := Block24320.hp280751, r := 220889, t := 37067, hrt := by decide, hc1 := Block24320.hc1280751, hpExp := Block24320.hpExp280751, ht := by decide },
  { original := ⟨24492, by norm_num⟩, p := 280759, hp := Block24320.hp280759, r := 159648, t := 6674, hrt := by decide, hc1 := Block24320.hc1280759, hpExp := Block24320.hpExp280759, ht := by decide },
  { original := ⟨24493, by norm_num⟩, p := 280769, hp := Block24320.hp280769, r := 18917, t := 17157, hrt := by decide, hc1 := Block24320.hc1280769, hpExp := Block24320.hpExp280769, ht := by decide },
  { original := ⟨24494, by norm_num⟩, p := 280771, hp := Block24320.hp280771, r := 32455, t := 79845, hrt := by decide, hc1 := Block24320.hc1280771, hpExp := Block24320.hpExp280771, ht := by decide },
  { original := ⟨24495, by norm_num⟩, p := 280817, hp := Block24320.hp280817, r := 250655, t := 177689, hrt := by decide, hc1 := Block24320.hc1280817, hpExp := Block24320.hpExp280817, ht := by decide },
  { original := ⟨24496, by norm_num⟩, p := 280837, hp := Block24320.hp280837, r := 181539, t := 235305, hrt := by decide, hc1 := Block24320.hc1280837, hpExp := Block24320.hpExp280837, ht := by decide },
  { original := ⟨24497, by norm_num⟩, p := 280843, hp := Block24320.hp280843, r := 17897, t := 23074, hrt := by decide, hc1 := Block24320.hc1280843, hpExp := Block24320.hpExp280843, ht := by decide },
  { original := ⟨24498, by norm_num⟩, p := 280859, hp := Block24320.hp280859, r := 275231, t := 256913, hrt := by decide, hc1 := Block24320.hc1280859, hpExp := Block24320.hpExp280859, ht := by decide },
  { original := ⟨24499, by norm_num⟩, p := 280871, hp := Block24320.hp280871, r := 239376, t := 273476, hrt := by decide, hc1 := Block24320.hc1280871, hpExp := Block24320.hpExp280871, ht := by decide },
  { original := ⟨24500, by norm_num⟩, p := 280879, hp := Block24320.hp280879, r := 101046, t := 249036, hrt := by decide, hc1 := Block24320.hc1280879, hpExp := Block24320.hpExp280879, ht := by decide },
  { original := ⟨24501, by norm_num⟩, p := 280897, hp := Block24320.hp280897, r := 86634, t := 83007, hrt := by decide, hc1 := Block24320.hc1280897, hpExp := Block24320.hpExp280897, ht := by decide },
  { original := ⟨24502, by norm_num⟩, p := 280909, hp := Block24320.hp280909, r := 232947, t := 133169, hrt := by decide, hc1 := Block24320.hc1280909, hpExp := Block24320.hpExp280909, ht := by decide },
  { original := ⟨24503, by norm_num⟩, p := 280913, hp := Block24320.hp280913, r := 27391, t := 69842, hrt := by decide, hc1 := Block24320.hc1280913, hpExp := Block24320.hpExp280913, ht := by decide },
  { original := ⟨24504, by norm_num⟩, p := 280921, hp := Block24320.hp280921, r := 146331, t := 10952, hrt := by decide, hc1 := Block24320.hc1280921, hpExp := Block24320.hpExp280921, ht := by decide },
  { original := ⟨24505, by norm_num⟩, p := 280927, hp := Block24320.hp280927, r := 85467, t := 259302, hrt := by decide, hc1 := Block24320.hc1280927, hpExp := Block24320.hpExp280927, ht := by decide },
  { original := ⟨24506, by norm_num⟩, p := 280933, hp := Block24320.hp280933, r := 110203, t := 101194, hrt := by decide, hc1 := Block24320.hc1280933, hpExp := Block24320.hpExp280933, ht := by decide },
  { original := ⟨24507, by norm_num⟩, p := 280939, hp := Block24320.hp280939, r := 264557, t := 268674, hrt := by decide, hc1 := Block24320.hc1280939, hpExp := Block24320.hpExp280939, ht := by decide },
  { original := ⟨24508, by norm_num⟩, p := 280949, hp := Block24320.hp280949, r := 112381, t := 185004, hrt := by decide, hc1 := Block24320.hc1280949, hpExp := Block24320.hpExp280949, ht := by decide },
  { original := ⟨24509, by norm_num⟩, p := 280963, hp := Block24320.hp280963, r := 49165, t := 116774, hrt := by decide, hc1 := Block24320.hc1280963, hpExp := Block24320.hpExp280963, ht := by decide },
  { original := ⟨24510, by norm_num⟩, p := 280967, hp := Block24320.hp280967, r := 14773, t := 94505, hrt := by decide, hc1 := Block24320.hc1280967, hpExp := Block24320.hpExp280967, ht := by decide },
  { original := ⟨24511, by norm_num⟩, p := 280967, hp := Block24320.hp280967, r := 144009, t := 64778, hrt := by decide, hc1 := Block24320.hc1280967, hpExp := Block24320.hpExp280967, ht := by decide },
  { original := ⟨24512, by norm_num⟩, p := 280967, hp := Block24320.hp280967, r := 150011, t := 121684, hrt := by decide, hc1 := Block24320.hc1280967, hpExp := Block24320.hpExp280967, ht := by decide },
  { original := ⟨24513, by norm_num⟩, p := 280979, hp := Block24320.hp280979, r := 273163, t := 144546, hrt := by decide, hc1 := Block24320.hc1280979, hpExp := Block24320.hpExp280979, ht := by decide },
  { original := ⟨24514, by norm_num⟩, p := 280997, hp := Block24320.hp280997, r := 126816, t := 29877, hrt := by decide, hc1 := Block24320.hc1280997, hpExp := Block24320.hpExp280997, ht := by decide },
  { original := ⟨24515, by norm_num⟩, p := 281053, hp := Block24320.hp281053, r := 12376, t := 184272, hrt := by decide, hc1 := Block24320.hc1281053, hpExp := Block24320.hpExp281053, ht := by decide },
  { original := ⟨24516, by norm_num⟩, p := 281053, hp := Block24320.hp281053, r := 193481, t := 279004, hrt := by decide, hc1 := Block24320.hc1281053, hpExp := Block24320.hpExp281053, ht := by decide },
  { original := ⟨24517, by norm_num⟩, p := 281053, hp := Block24320.hp281053, r := 210230, t := 98830, hrt := by decide, hc1 := Block24320.hc1281053, hpExp := Block24320.hpExp281053, ht := by decide },
  { original := ⟨24518, by norm_num⟩, p := 281063, hp := Block24320.hp281063, r := 261403, t := 167144, hrt := by decide, hc1 := Block24320.hc1281063, hpExp := Block24320.hpExp281063, ht := by decide },
  { original := ⟨24519, by norm_num⟩, p := 281081, hp := Block24320.hp281081, r := 159418, t := 174116, hrt := by decide, hc1 := Block24320.hc1281081, hpExp := Block24320.hpExp281081, ht := by decide },
  { original := ⟨24520, by norm_num⟩, p := 281117, hp := Block24320.hp281117, r := 234398, t := 185231, hrt := by decide, hc1 := Block24320.hc1281117, hpExp := Block24320.hpExp281117, ht := by decide },
  { original := ⟨24521, by norm_num⟩, p := 281153, hp := Block24320.hp281153, r := 20213, t := 39637, hrt := by decide, hc1 := Block24320.hc1281153, hpExp := Block24320.hpExp281153, ht := by decide },
  { original := ⟨24522, by norm_num⟩, p := 281153, hp := Block24320.hp281153, r := 123293, t := 89466, hrt := by decide, hc1 := Block24320.hc1281153, hpExp := Block24320.hpExp281153, ht := by decide },
  { original := ⟨24523, by norm_num⟩, p := 281153, hp := Block24320.hp281153, r := 215920, t := 152050, hrt := by decide, hc1 := Block24320.hc1281153, hpExp := Block24320.hpExp281153, ht := by decide },
  { original := ⟨24524, by norm_num⟩, p := 281159, hp := Block24320.hp281159, r := 39273, t := 53623, hrt := by decide, hc1 := Block24320.hc1281159, hpExp := Block24320.hpExp281159, ht := by decide },
  { original := ⟨24525, by norm_num⟩, p := 281167, hp := Block24320.hp281167, r := 8031, t := 107443, hrt := by decide, hc1 := Block24320.hc1281167, hpExp := Block24320.hpExp281167, ht := by decide },
  { original := ⟨24526, by norm_num⟩, p := 281189, hp := Block24320.hp281189, r := 201913, t := 264303, hrt := by decide, hc1 := Block24320.hc1281189, hpExp := Block24320.hpExp281189, ht := by decide },
  { original := ⟨24527, by norm_num⟩, p := 281191, hp := Block24320.hp281191, r := 93972, t := 157395, hrt := by decide, hc1 := Block24320.hc1281191, hpExp := Block24320.hpExp281191, ht := by decide },
  { original := ⟨24528, by norm_num⟩, p := 281243, hp := Block24320.hp281243, r := 145277, t := 60757, hrt := by decide, hc1 := Block24320.hc1281243, hpExp := Block24320.hpExp281243, ht := by decide },
  { original := ⟨24529, by norm_num⟩, p := 281273, hp := Block24320.hp281273, r := 116912, t := 195268, hrt := by decide, hc1 := Block24320.hc1281273, hpExp := Block24320.hpExp281273, ht := by decide },
  { original := ⟨24530, by norm_num⟩, p := 281297, hp := Block24320.hp281297, r := 43245, t := 32228, hrt := by decide, hc1 := Block24320.hc1281297, hpExp := Block24320.hpExp281297, ht := by decide },
  { original := ⟨24531, by norm_num⟩, p := 281297, hp := Block24320.hp281297, r := 144988, t := 139863, hrt := by decide, hc1 := Block24320.hc1281297, hpExp := Block24320.hpExp281297, ht := by decide },
  { original := ⟨24532, by norm_num⟩, p := 281297, hp := Block24320.hp281297, r := 237986, t := 109206, hrt := by decide, hc1 := Block24320.hc1281297, hpExp := Block24320.hpExp281297, ht := by decide },
  { original := ⟨24533, by norm_num⟩, p := 281317, hp := Block24320.hp281317, r := 9827, t := 191213, hrt := by decide, hc1 := Block24320.hc1281317, hpExp := Block24320.hpExp281317, ht := by decide },
  { original := ⟨24534, by norm_num⟩, p := 281321, hp := Block24320.hp281321, r := 161135, t := 147112, hrt := by decide, hc1 := Block24320.hc1281321, hpExp := Block24320.hpExp281321, ht := by decide },
  { original := ⟨24535, by norm_num⟩, p := 281327, hp := Block24320.hp281327, r := 120216, t := 265293, hrt := by decide, hc1 := Block24320.hc1281327, hpExp := Block24320.hpExp281327, ht := by decide },
  { original := ⟨24536, by norm_num⟩, p := 281327, hp := Block24320.hp281327, r := 132962, t := 174361, hrt := by decide, hc1 := Block24320.hc1281327, hpExp := Block24320.hpExp281327, ht := by decide },
  { original := ⟨24537, by norm_num⟩, p := 281327, hp := Block24320.hp281327, r := 243798, t := 123000, hrt := by decide, hc1 := Block24320.hc1281327, hpExp := Block24320.hpExp281327, ht := by decide },
  { original := ⟨24538, by norm_num⟩, p := 281381, hp := Block24320.hp281381, r := 216569, t := 240054, hrt := by decide, hc1 := Block24320.hc1281381, hpExp := Block24320.hpExp281381, ht := by decide },
  { original := ⟨24539, by norm_num⟩, p := 281423, hp := Block24320.hp281423, r := 4226, t := 263473, hrt := by decide, hc1 := Block24320.hc1281423, hpExp := Block24320.hpExp281423, ht := by decide },
  { original := ⟨24540, by norm_num⟩, p := 281431, hp := Block24320.hp281431, r := 271112, t := 250685, hrt := by decide, hc1 := Block24320.hc1281431, hpExp := Block24320.hpExp281431, ht := by decide },
  { original := ⟨24541, by norm_num⟩, p := 281527, hp := Block24320.hp281527, r := 12522, t := 66449, hrt := by decide, hc1 := Block24320.hc1281527, hpExp := Block24320.hpExp281527, ht := by decide },
  { original := ⟨24542, by norm_num⟩, p := 281539, hp := Block24320.hp281539, r := 86403, t := 264551, hrt := by decide, hc1 := Block24320.hc1281539, hpExp := Block24320.hpExp281539, ht := by decide },
  { original := ⟨24543, by norm_num⟩, p := 281549, hp := Block24320.hp281549, r := 137073, t := 186446, hrt := by decide, hc1 := Block24320.hc1281549, hpExp := Block24320.hpExp281549, ht := by decide },
  { original := ⟨24544, by norm_num⟩, p := 281549, hp := Block24320.hp281549, r := 229586, t := 67899, hrt := by decide, hc1 := Block24320.hc1281549, hpExp := Block24320.hpExp281549, ht := by decide },
  { original := ⟨24545, by norm_num⟩, p := 281549, hp := Block24320.hp281549, r := 278615, t := 27204, hrt := by decide, hc1 := Block24320.hc1281549, hpExp := Block24320.hpExp281549, ht := by decide },
  { original := ⟨24546, by norm_num⟩, p := 281557, hp := Block24320.hp281557, r := 24204, t := 29637, hrt := by decide, hc1 := Block24320.hc1281557, hpExp := Block24320.hpExp281557, ht := by decide },
  { original := ⟨24547, by norm_num⟩, p := 281579, hp := Block24320.hp281579, r := 130952, t := 116609, hrt := by decide, hc1 := Block24320.hc1281579, hpExp := Block24320.hpExp281579, ht := by decide },
  { original := ⟨24548, by norm_num⟩, p := 281579, hp := Block24320.hp281579, r := 180822, t := 83677, hrt := by decide, hc1 := Block24320.hc1281579, hpExp := Block24320.hpExp281579, ht := by decide },
  { original := ⟨24549, by norm_num⟩, p := 281579, hp := Block24320.hp281579, r := 190691, t := 81293, hrt := by decide, hc1 := Block24320.hc1281579, hpExp := Block24320.hpExp281579, ht := by decide },
  { original := ⟨24550, by norm_num⟩, p := 281609, hp := Block24320.hp281609, r := 75312, t := 57922, hrt := by decide, hc1 := Block24320.hc1281609, hpExp := Block24320.hpExp281609, ht := by decide },
  { original := ⟨24551, by norm_num⟩, p := 281621, hp := Block24320.hp281621, r := 239414, t := 82910, hrt := by decide, hc1 := Block24320.hc1281621, hpExp := Block24320.hpExp281621, ht := by decide },
  { original := ⟨24552, by norm_num⟩, p := 281627, hp := Block24320.hp281627, r := 71286, t := 139107, hrt := by decide, hc1 := Block24320.hc1281627, hpExp := Block24320.hpExp281627, ht := by decide },
  { original := ⟨24553, by norm_num⟩, p := 281627, hp := Block24320.hp281627, r := 85835, t := 281322, hrt := by decide, hc1 := Block24320.hc1281627, hpExp := Block24320.hpExp281627, ht := by decide },
  { original := ⟨24554, by norm_num⟩, p := 281627, hp := Block24320.hp281627, r := 231355, t := 142825, hrt := by decide, hc1 := Block24320.hc1281627, hpExp := Block24320.hpExp281627, ht := by decide },
  { original := ⟨24555, by norm_num⟩, p := 281641, hp := Block24320.hp281641, r := 134358, t := 169689, hrt := by decide, hc1 := Block24320.hc1281641, hpExp := Block24320.hpExp281641, ht := by decide },
  { original := ⟨24556, by norm_num⟩, p := 281641, hp := Block24320.hp281641, r := 214791, t := 269708, hrt := by decide, hc1 := Block24320.hc1281641, hpExp := Block24320.hpExp281641, ht := by decide },
  { original := ⟨24557, by norm_num⟩, p := 281641, hp := Block24320.hp281641, r := 269320, t := 123885, hrt := by decide, hc1 := Block24320.hc1281641, hpExp := Block24320.hpExp281641, ht := by decide },
  { original := ⟨24558, by norm_num⟩, p := 281651, hp := Block24320.hp281651, r := 40116, t := 58761, hrt := by decide, hc1 := Block24320.hc1281651, hpExp := Block24320.hpExp281651, ht := by decide },
  { original := ⟨24559, by norm_num⟩, p := 281663, hp := Block24320.hp281663, r := 165284, t := 154233, hrt := by decide, hc1 := Block24320.hc1281663, hpExp := Block24320.hpExp281663, ht := by decide },
  { original := ⟨24560, by norm_num⟩, p := 281663, hp := Block24320.hp281663, r := 229206, t := 126307, hrt := by decide, hc1 := Block24320.hc1281663, hpExp := Block24320.hpExp281663, ht := by decide },
  { original := ⟨24561, by norm_num⟩, p := 281663, hp := Block24320.hp281663, r := 232513, t := 1123, hrt := by decide, hc1 := Block24320.hc1281663, hpExp := Block24320.hpExp281663, ht := by decide },
  { original := ⟨24562, by norm_num⟩, p := 281669, hp := Block24320.hp281669, r := 192084, t := 153509, hrt := by decide, hc1 := Block24320.hc1281669, hpExp := Block24320.hpExp281669, ht := by decide },
  { original := ⟨24563, by norm_num⟩, p := 281683, hp := Block24320.hp281683, r := 200775, t := 132335, hrt := by decide, hc1 := Block24320.hc1281683, hpExp := Block24320.hpExp281683, ht := by decide },
  { original := ⟨24564, by norm_num⟩, p := 281717, hp := Block24320.hp281717, r := 35002, t := 103549, hrt := by decide, hc1 := Block24320.hc1281717, hpExp := Block24320.hpExp281717, ht := by decide },
  { original := ⟨24565, by norm_num⟩, p := 281717, hp := Block24320.hp281717, r := 91646, t := 228502, hrt := by decide, hc1 := Block24320.hc1281717, hpExp := Block24320.hpExp281717, ht := by decide },
  { original := ⟨24566, by norm_num⟩, p := 281717, hp := Block24320.hp281717, r := 134504, t := 231383, hrt := by decide, hc1 := Block24320.hc1281717, hpExp := Block24320.hpExp281717, ht := by decide },
  { original := ⟨24567, by norm_num⟩, p := 281719, hp := Block24320.hp281719, r := 128073, t := 235245, hrt := by decide, hc1 := Block24320.hc1281719, hpExp := Block24320.hpExp281719, ht := by decide },
  { original := ⟨24568, by norm_num⟩, p := 281737, hp := Block24320.hp281737, r := 129858, t := 2179, hrt := by decide, hc1 := Block24320.hc1281737, hpExp := Block24320.hpExp281737, ht := by decide },
  { original := ⟨24569, by norm_num⟩, p := 281761, hp := Block24320.hp281761, r := 47406, t := 71483, hrt := by decide, hc1 := Block24320.hc1281761, hpExp := Block24320.hpExp281761, ht := by decide },
  { original := ⟨24570, by norm_num⟩, p := 281761, hp := Block24320.hp281761, r := 76776, t := 68865, hrt := by decide, hc1 := Block24320.hc1281761, hpExp := Block24320.hpExp281761, ht := by decide },
  { original := ⟨24571, by norm_num⟩, p := 281761, hp := Block24320.hp281761, r := 91606, t := 141413, hrt := by decide, hc1 := Block24320.hc1281761, hpExp := Block24320.hpExp281761, ht := by decide },
  { original := ⟨24572, by norm_num⟩, p := 281767, hp := Block24320.hp281767, r := 69680, t := 183703, hrt := by decide, hc1 := Block24320.hc1281767, hpExp := Block24320.hpExp281767, ht := by decide },
  { original := ⟨24573, by norm_num⟩, p := 281777, hp := Block24320.hp281777, r := 80422, t := 165149, hrt := by decide, hc1 := Block24320.hc1281777, hpExp := Block24320.hpExp281777, ht := by decide },
  { original := ⟨24574, by norm_num⟩, p := 281783, hp := Block24320.hp281783, r := 147523, t := 96287, hrt := by decide, hc1 := Block24320.hc1281783, hpExp := Block24320.hpExp281783, ht := by decide },
  { original := ⟨24575, by norm_num⟩, p := 281797, hp := Block24320.hp281797, r := 141013, t := 134963, hrt := by decide, hc1 := Block24320.hc1281797, hpExp := Block24320.hpExp281797, ht := by decide },
  { original := ⟨24576, by norm_num⟩, p := 281803, hp := Block24320.hp281803, r := 131244, t := 200595, hrt := by decide, hc1 := Block24320.hc1281803, hpExp := Block24320.hpExp281803, ht := by decide },
  { original := ⟨24577, by norm_num⟩, p := 281803, hp := Block24320.hp281803, r := 234065, t := 193313, hrt := by decide, hc1 := Block24320.hc1281803, hpExp := Block24320.hpExp281803, ht := by decide },
  { original := ⟨24578, by norm_num⟩, p := 281803, hp := Block24320.hp281803, r := 263374, t := 169698, hrt := by decide, hc1 := Block24320.hc1281803, hpExp := Block24320.hpExp281803, ht := by decide },
  { original := ⟨24579, by norm_num⟩, p := 281807, hp := Block24320.hp281807, r := 11429, t := 191421, hrt := by decide, hc1 := Block24320.hc1281807, hpExp := Block24320.hpExp281807, ht := by decide },
  { original := ⟨24580, by norm_num⟩, p := 281807, hp := Block24320.hp281807, r := 101531, t := 82581, hrt := by decide, hc1 := Block24320.hc1281807, hpExp := Block24320.hpExp281807, ht := by decide },
  { original := ⟨24581, by norm_num⟩, p := 281807, hp := Block24320.hp281807, r := 280009, t := 7805, hrt := by decide, hc1 := Block24320.hc1281807, hpExp := Block24320.hpExp281807, ht := by decide },
  { original := ⟨24582, by norm_num⟩, p := 281837, hp := Block24320.hp281837, r := 173356, t := 144971, hrt := by decide, hc1 := Block24320.hc1281837, hpExp := Block24320.hpExp281837, ht := by decide },
  { original := ⟨24583, by norm_num⟩, p := 281849, hp := Block24320.hp281849, r := 215536, t := 90106, hrt := by decide, hc1 := Block24320.hc1281849, hpExp := Block24320.hpExp281849, ht := by decide },
  { original := ⟨24584, by norm_num⟩, p := 281849, hp := Block24320.hp281849, r := 220644, t := 145831, hrt := by decide, hc1 := Block24320.hc1281849, hpExp := Block24320.hpExp281849, ht := by decide },
  { original := ⟨24585, by norm_num⟩, p := 281849, hp := Block24320.hp281849, r := 241822, t := 45912, hrt := by decide, hc1 := Block24320.hc1281849, hpExp := Block24320.hpExp281849, ht := by decide },
  { original := ⟨24586, by norm_num⟩, p := 281857, hp := Block24320.hp281857, r := 142130, t := 213209, hrt := by decide, hc1 := Block24320.hc1281857, hpExp := Block24320.hpExp281857, ht := by decide },
  { original := ⟨24587, by norm_num⟩, p := 281867, hp := Block24320.hp281867, r := 200208, t := 147151, hrt := by decide, hc1 := Block24320.hc1281867, hpExp := Block24320.hpExp281867, ht := by decide },
  { original := ⟨24588, by norm_num⟩, p := 281867, hp := Block24320.hp281867, r := 247988, t := 258273, hrt := by decide, hc1 := Block24320.hc1281867, hpExp := Block24320.hpExp281867, ht := by decide },
  { original := ⟨24589, by norm_num⟩, p := 281867, hp := Block24320.hp281867, r := 271058, t := 158310, hrt := by decide, hc1 := Block24320.hc1281867, hpExp := Block24320.hpExp281867, ht := by decide },
  { original := ⟨24590, by norm_num⟩, p := 281893, hp := Block24320.hp281893, r := 104596, t := 101612, hrt := by decide, hc1 := Block24320.hc1281893, hpExp := Block24320.hpExp281893, ht := by decide },
  { original := ⟨24591, by norm_num⟩, p := 281921, hp := Block24320.hp281921, r := 89000, t := 214473, hrt := by decide, hc1 := Block24320.hc1281921, hpExp := Block24320.hpExp281921, ht := by decide },
  { original := ⟨24592, by norm_num⟩, p := 281927, hp := Block24320.hp281927, r := 225560, t := 240588, hrt := by decide, hc1 := Block24320.hc1281927, hpExp := Block24320.hpExp281927, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime24320 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert24320 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert24320_original : CertSeq 24320 cert24320 := by intro i; fin_cases i <;> rfl

theorem cert24320_rawRoot (i : Fin 256) : rawEval (cert24320 i).p (cert24320 i).r = 0 := by
  exact cert_rawRoot (cert24320 i)

@[simp] theorem prime24320_absNorm (i : Fin 256) :
    (prime24320 i).asIdeal.absNorm = (cert24320 i).p := by
  simp [prime24320]

@[simp] theorem prime24320_inertiaDeg (i : Fin 256) :
    (prime24320 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime24320]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert24320_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert24320_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24320_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24320_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
