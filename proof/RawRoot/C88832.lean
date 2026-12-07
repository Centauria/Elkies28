import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block88832
theorem hp1145537 : Nat.Prime 1145537 := by norm_num
theorem hc11145537 : (K28Cubic.c1 : ZMod 1145537) ≠ 0 := by decide
theorem hpExp1145537 : ¬ 1145537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145539 : Nat.Prime 1145539 := by norm_num
theorem hc11145539 : (K28Cubic.c1 : ZMod 1145539) ≠ 0 := by decide
theorem hpExp1145539 : ¬ 1145539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145593 : Nat.Prime 1145593 := by norm_num
theorem hc11145593 : (K28Cubic.c1 : ZMod 1145593) ≠ 0 := by decide
theorem hpExp1145593 : ¬ 1145593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145611 : Nat.Prime 1145611 := by norm_num
theorem hc11145611 : (K28Cubic.c1 : ZMod 1145611) ≠ 0 := by decide
theorem hpExp1145611 : ¬ 1145611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145621 : Nat.Prime 1145621 := by norm_num
theorem hc11145621 : (K28Cubic.c1 : ZMod 1145621) ≠ 0 := by decide
theorem hpExp1145621 : ¬ 1145621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145623 : Nat.Prime 1145623 := by norm_num
theorem hc11145623 : (K28Cubic.c1 : ZMod 1145623) ≠ 0 := by decide
theorem hpExp1145623 : ¬ 1145623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145693 : Nat.Prime 1145693 := by norm_num
theorem hc11145693 : (K28Cubic.c1 : ZMod 1145693) ≠ 0 := by decide
theorem hpExp1145693 : ¬ 1145693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145713 : Nat.Prime 1145713 := by norm_num
theorem hc11145713 : (K28Cubic.c1 : ZMod 1145713) ≠ 0 := by decide
theorem hpExp1145713 : ¬ 1145713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145741 : Nat.Prime 1145741 := by norm_num
theorem hc11145741 : (K28Cubic.c1 : ZMod 1145741) ≠ 0 := by decide
theorem hpExp1145741 : ¬ 1145741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145743 : Nat.Prime 1145743 := by norm_num
theorem hc11145743 : (K28Cubic.c1 : ZMod 1145743) ≠ 0 := by decide
theorem hpExp1145743 : ¬ 1145743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145747 : Nat.Prime 1145747 := by norm_num
theorem hc11145747 : (K28Cubic.c1 : ZMod 1145747) ≠ 0 := by decide
theorem hpExp1145747 : ¬ 1145747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145773 : Nat.Prime 1145773 := by norm_num
theorem hc11145773 : (K28Cubic.c1 : ZMod 1145773) ≠ 0 := by decide
theorem hpExp1145773 : ¬ 1145773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145789 : Nat.Prime 1145789 := by norm_num
theorem hc11145789 : (K28Cubic.c1 : ZMod 1145789) ≠ 0 := by decide
theorem hpExp1145789 : ¬ 1145789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145797 : Nat.Prime 1145797 := by norm_num
theorem hc11145797 : (K28Cubic.c1 : ZMod 1145797) ≠ 0 := by decide
theorem hpExp1145797 : ¬ 1145797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145803 : Nat.Prime 1145803 := by norm_num
theorem hc11145803 : (K28Cubic.c1 : ZMod 1145803) ≠ 0 := by decide
theorem hpExp1145803 : ¬ 1145803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145843 : Nat.Prime 1145843 := by norm_num
theorem hc11145843 : (K28Cubic.c1 : ZMod 1145843) ≠ 0 := by decide
theorem hpExp1145843 : ¬ 1145843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145849 : Nat.Prime 1145849 := by norm_num
theorem hc11145849 : (K28Cubic.c1 : ZMod 1145849) ≠ 0 := by decide
theorem hpExp1145849 : ¬ 1145849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145873 : Nat.Prime 1145873 := by norm_num
theorem hc11145873 : (K28Cubic.c1 : ZMod 1145873) ≠ 0 := by decide
theorem hpExp1145873 : ¬ 1145873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145897 : Nat.Prime 1145897 := by norm_num
theorem hc11145897 : (K28Cubic.c1 : ZMod 1145897) ≠ 0 := by decide
theorem hpExp1145897 : ¬ 1145897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145899 : Nat.Prime 1145899 := by norm_num
theorem hc11145899 : (K28Cubic.c1 : ZMod 1145899) ≠ 0 := by decide
theorem hpExp1145899 : ¬ 1145899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145971 : Nat.Prime 1145971 := by norm_num
theorem hc11145971 : (K28Cubic.c1 : ZMod 1145971) ≠ 0 := by decide
theorem hpExp1145971 : ¬ 1145971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145983 : Nat.Prime 1145983 := by norm_num
theorem hc11145983 : (K28Cubic.c1 : ZMod 1145983) ≠ 0 := by decide
theorem hpExp1145983 : ¬ 1145983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1145999 : Nat.Prime 1145999 := by norm_num
theorem hc11145999 : (K28Cubic.c1 : ZMod 1145999) ≠ 0 := by decide
theorem hpExp1145999 : ¬ 1145999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1145999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146043 : Nat.Prime 1146043 := by norm_num
theorem hc11146043 : (K28Cubic.c1 : ZMod 1146043) ≠ 0 := by decide
theorem hpExp1146043 : ¬ 1146043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146049 : Nat.Prime 1146049 := by norm_num
theorem hc11146049 : (K28Cubic.c1 : ZMod 1146049) ≠ 0 := by decide
theorem hpExp1146049 : ¬ 1146049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146071 : Nat.Prime 1146071 := by norm_num
theorem hc11146071 : (K28Cubic.c1 : ZMod 1146071) ≠ 0 := by decide
theorem hpExp1146071 : ¬ 1146071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146083 : Nat.Prime 1146083 := by norm_num
theorem hc11146083 : (K28Cubic.c1 : ZMod 1146083) ≠ 0 := by decide
theorem hpExp1146083 : ¬ 1146083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146091 : Nat.Prime 1146091 := by norm_num
theorem hc11146091 : (K28Cubic.c1 : ZMod 1146091) ≠ 0 := by decide
theorem hpExp1146091 : ¬ 1146091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146179 : Nat.Prime 1146179 := by norm_num
theorem hc11146179 : (K28Cubic.c1 : ZMod 1146179) ≠ 0 := by decide
theorem hpExp1146179 : ¬ 1146179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146221 : Nat.Prime 1146221 := by norm_num
theorem hc11146221 : (K28Cubic.c1 : ZMod 1146221) ≠ 0 := by decide
theorem hpExp1146221 : ¬ 1146221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146281 : Nat.Prime 1146281 := by norm_num
theorem hc11146281 : (K28Cubic.c1 : ZMod 1146281) ≠ 0 := by decide
theorem hpExp1146281 : ¬ 1146281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146307 : Nat.Prime 1146307 := by norm_num
theorem hc11146307 : (K28Cubic.c1 : ZMod 1146307) ≠ 0 := by decide
theorem hpExp1146307 : ¬ 1146307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146323 : Nat.Prime 1146323 := by norm_num
theorem hc11146323 : (K28Cubic.c1 : ZMod 1146323) ≠ 0 := by decide
theorem hpExp1146323 : ¬ 1146323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146331 : Nat.Prime 1146331 := by norm_num
theorem hc11146331 : (K28Cubic.c1 : ZMod 1146331) ≠ 0 := by decide
theorem hpExp1146331 : ¬ 1146331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146347 : Nat.Prime 1146347 := by norm_num
theorem hc11146347 : (K28Cubic.c1 : ZMod 1146347) ≠ 0 := by decide
theorem hpExp1146347 : ¬ 1146347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146367 : Nat.Prime 1146367 := by norm_num
theorem hc11146367 : (K28Cubic.c1 : ZMod 1146367) ≠ 0 := by decide
theorem hpExp1146367 : ¬ 1146367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146391 : Nat.Prime 1146391 := by norm_num
theorem hc11146391 : (K28Cubic.c1 : ZMod 1146391) ≠ 0 := by decide
theorem hpExp1146391 : ¬ 1146391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146407 : Nat.Prime 1146407 := by norm_num
theorem hc11146407 : (K28Cubic.c1 : ZMod 1146407) ≠ 0 := by decide
theorem hpExp1146407 : ¬ 1146407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146413 : Nat.Prime 1146413 := by norm_num
theorem hc11146413 : (K28Cubic.c1 : ZMod 1146413) ≠ 0 := by decide
theorem hpExp1146413 : ¬ 1146413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146421 : Nat.Prime 1146421 := by norm_num
theorem hc11146421 : (K28Cubic.c1 : ZMod 1146421) ≠ 0 := by decide
theorem hpExp1146421 : ¬ 1146421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146461 : Nat.Prime 1146461 := by norm_num
theorem hc11146461 : (K28Cubic.c1 : ZMod 1146461) ≠ 0 := by decide
theorem hpExp1146461 : ¬ 1146461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146521 : Nat.Prime 1146521 := by norm_num
theorem hc11146521 : (K28Cubic.c1 : ZMod 1146521) ≠ 0 := by decide
theorem hpExp1146521 : ¬ 1146521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146533 : Nat.Prime 1146533 := by norm_num
theorem hc11146533 : (K28Cubic.c1 : ZMod 1146533) ≠ 0 := by decide
theorem hpExp1146533 : ¬ 1146533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146539 : Nat.Prime 1146539 := by norm_num
theorem hc11146539 : (K28Cubic.c1 : ZMod 1146539) ≠ 0 := by decide
theorem hpExp1146539 : ¬ 1146539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146569 : Nat.Prime 1146569 := by norm_num
theorem hc11146569 : (K28Cubic.c1 : ZMod 1146569) ≠ 0 := by decide
theorem hpExp1146569 : ¬ 1146569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146661 : Nat.Prime 1146661 := by norm_num
theorem hc11146661 : (K28Cubic.c1 : ZMod 1146661) ≠ 0 := by decide
theorem hpExp1146661 : ¬ 1146661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146679 : Nat.Prime 1146679 := by norm_num
theorem hc11146679 : (K28Cubic.c1 : ZMod 1146679) ≠ 0 := by decide
theorem hpExp1146679 : ¬ 1146679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146697 : Nat.Prime 1146697 := by norm_num
theorem hc11146697 : (K28Cubic.c1 : ZMod 1146697) ≠ 0 := by decide
theorem hpExp1146697 : ¬ 1146697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146703 : Nat.Prime 1146703 := by norm_num
theorem hc11146703 : (K28Cubic.c1 : ZMod 1146703) ≠ 0 := by decide
theorem hpExp1146703 : ¬ 1146703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146709 : Nat.Prime 1146709 := by norm_num
theorem hc11146709 : (K28Cubic.c1 : ZMod 1146709) ≠ 0 := by decide
theorem hpExp1146709 : ¬ 1146709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146713 : Nat.Prime 1146713 := by norm_num
theorem hc11146713 : (K28Cubic.c1 : ZMod 1146713) ≠ 0 := by decide
theorem hpExp1146713 : ¬ 1146713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146731 : Nat.Prime 1146731 := by norm_num
theorem hc11146731 : (K28Cubic.c1 : ZMod 1146731) ≠ 0 := by decide
theorem hpExp1146731 : ¬ 1146731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146763 : Nat.Prime 1146763 := by norm_num
theorem hc11146763 : (K28Cubic.c1 : ZMod 1146763) ≠ 0 := by decide
theorem hpExp1146763 : ¬ 1146763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146779 : Nat.Prime 1146779 := by norm_num
theorem hc11146779 : (K28Cubic.c1 : ZMod 1146779) ≠ 0 := by decide
theorem hpExp1146779 : ¬ 1146779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146781 : Nat.Prime 1146781 := by norm_num
theorem hc11146781 : (K28Cubic.c1 : ZMod 1146781) ≠ 0 := by decide
theorem hpExp1146781 : ¬ 1146781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146787 : Nat.Prime 1146787 := by norm_num
theorem hc11146787 : (K28Cubic.c1 : ZMod 1146787) ≠ 0 := by decide
theorem hpExp1146787 : ¬ 1146787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146793 : Nat.Prime 1146793 := by norm_num
theorem hc11146793 : (K28Cubic.c1 : ZMod 1146793) ≠ 0 := by decide
theorem hpExp1146793 : ¬ 1146793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146799 : Nat.Prime 1146799 := by norm_num
theorem hc11146799 : (K28Cubic.c1 : ZMod 1146799) ≠ 0 := by decide
theorem hpExp1146799 : ¬ 1146799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146823 : Nat.Prime 1146823 := by norm_num
theorem hc11146823 : (K28Cubic.c1 : ZMod 1146823) ≠ 0 := by decide
theorem hpExp1146823 : ¬ 1146823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146829 : Nat.Prime 1146829 := by norm_num
theorem hc11146829 : (K28Cubic.c1 : ZMod 1146829) ≠ 0 := by decide
theorem hpExp1146829 : ¬ 1146829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146833 : Nat.Prime 1146833 := by norm_num
theorem hc11146833 : (K28Cubic.c1 : ZMod 1146833) ≠ 0 := by decide
theorem hpExp1146833 : ¬ 1146833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146841 : Nat.Prime 1146841 := by norm_num
theorem hc11146841 : (K28Cubic.c1 : ZMod 1146841) ≠ 0 := by decide
theorem hpExp1146841 : ¬ 1146841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146857 : Nat.Prime 1146857 := by norm_num
theorem hc11146857 : (K28Cubic.c1 : ZMod 1146857) ≠ 0 := by decide
theorem hpExp1146857 : ¬ 1146857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146869 : Nat.Prime 1146869 := by norm_num
theorem hc11146869 : (K28Cubic.c1 : ZMod 1146869) ≠ 0 := by decide
theorem hpExp1146869 : ¬ 1146869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146881 : Nat.Prime 1146881 := by norm_num
theorem hc11146881 : (K28Cubic.c1 : ZMod 1146881) ≠ 0 := by decide
theorem hpExp1146881 : ¬ 1146881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146911 : Nat.Prime 1146911 := by norm_num
theorem hc11146911 : (K28Cubic.c1 : ZMod 1146911) ≠ 0 := by decide
theorem hpExp1146911 : ¬ 1146911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146931 : Nat.Prime 1146931 := by norm_num
theorem hc11146931 : (K28Cubic.c1 : ZMod 1146931) ≠ 0 := by decide
theorem hpExp1146931 : ¬ 1146931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146947 : Nat.Prime 1146947 := by norm_num
theorem hc11146947 : (K28Cubic.c1 : ZMod 1146947) ≠ 0 := by decide
theorem hpExp1146947 : ¬ 1146947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1146967 : Nat.Prime 1146967 := by norm_num
theorem hc11146967 : (K28Cubic.c1 : ZMod 1146967) ≠ 0 := by decide
theorem hpExp1146967 : ¬ 1146967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1146967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147009 : Nat.Prime 1147009 := by norm_num
theorem hc11147009 : (K28Cubic.c1 : ZMod 1147009) ≠ 0 := by decide
theorem hpExp1147009 : ¬ 1147009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147021 : Nat.Prime 1147021 := by norm_num
theorem hc11147021 : (K28Cubic.c1 : ZMod 1147021) ≠ 0 := by decide
theorem hpExp1147021 : ¬ 1147021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147039 : Nat.Prime 1147039 := by norm_num
theorem hc11147039 : (K28Cubic.c1 : ZMod 1147039) ≠ 0 := by decide
theorem hpExp1147039 : ¬ 1147039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147043 : Nat.Prime 1147043 := by norm_num
theorem hc11147043 : (K28Cubic.c1 : ZMod 1147043) ≠ 0 := by decide
theorem hpExp1147043 : ¬ 1147043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147051 : Nat.Prime 1147051 := by norm_num
theorem hc11147051 : (K28Cubic.c1 : ZMod 1147051) ≠ 0 := by decide
theorem hpExp1147051 : ¬ 1147051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147067 : Nat.Prime 1147067 := by norm_num
theorem hc11147067 : (K28Cubic.c1 : ZMod 1147067) ≠ 0 := by decide
theorem hpExp1147067 : ¬ 1147067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147117 : Nat.Prime 1147117 := by norm_num
theorem hc11147117 : (K28Cubic.c1 : ZMod 1147117) ≠ 0 := by decide
theorem hpExp1147117 : ¬ 1147117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147127 : Nat.Prime 1147127 := by norm_num
theorem hc11147127 : (K28Cubic.c1 : ZMod 1147127) ≠ 0 := by decide
theorem hpExp1147127 : ¬ 1147127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147141 : Nat.Prime 1147141 := by norm_num
theorem hc11147141 : (K28Cubic.c1 : ZMod 1147141) ≠ 0 := by decide
theorem hpExp1147141 : ¬ 1147141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147169 : Nat.Prime 1147169 := by norm_num
theorem hc11147169 : (K28Cubic.c1 : ZMod 1147169) ≠ 0 := by decide
theorem hpExp1147169 : ¬ 1147169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147183 : Nat.Prime 1147183 := by norm_num
theorem hc11147183 : (K28Cubic.c1 : ZMod 1147183) ≠ 0 := by decide
theorem hpExp1147183 : ¬ 1147183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147187 : Nat.Prime 1147187 := by norm_num
theorem hc11147187 : (K28Cubic.c1 : ZMod 1147187) ≠ 0 := by decide
theorem hpExp1147187 : ¬ 1147187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147189 : Nat.Prime 1147189 := by norm_num
theorem hc11147189 : (K28Cubic.c1 : ZMod 1147189) ≠ 0 := by decide
theorem hpExp1147189 : ¬ 1147189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147193 : Nat.Prime 1147193 := by norm_num
theorem hc11147193 : (K28Cubic.c1 : ZMod 1147193) ≠ 0 := by decide
theorem hpExp1147193 : ¬ 1147193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147213 : Nat.Prime 1147213 := by norm_num
theorem hc11147213 : (K28Cubic.c1 : ZMod 1147213) ≠ 0 := by decide
theorem hpExp1147213 : ¬ 1147213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147243 : Nat.Prime 1147243 := by norm_num
theorem hc11147243 : (K28Cubic.c1 : ZMod 1147243) ≠ 0 := by decide
theorem hpExp1147243 : ¬ 1147243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147249 : Nat.Prime 1147249 := by norm_num
theorem hc11147249 : (K28Cubic.c1 : ZMod 1147249) ≠ 0 := by decide
theorem hpExp1147249 : ¬ 1147249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147253 : Nat.Prime 1147253 := by norm_num
theorem hc11147253 : (K28Cubic.c1 : ZMod 1147253) ≠ 0 := by decide
theorem hpExp1147253 : ¬ 1147253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147273 : Nat.Prime 1147273 := by norm_num
theorem hc11147273 : (K28Cubic.c1 : ZMod 1147273) ≠ 0 := by decide
theorem hpExp1147273 : ¬ 1147273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147301 : Nat.Prime 1147301 := by norm_num
theorem hc11147301 : (K28Cubic.c1 : ZMod 1147301) ≠ 0 := by decide
theorem hpExp1147301 : ¬ 1147301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147339 : Nat.Prime 1147339 := by norm_num
theorem hc11147339 : (K28Cubic.c1 : ZMod 1147339) ≠ 0 := by decide
theorem hpExp1147339 : ¬ 1147339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147351 : Nat.Prime 1147351 := by norm_num
theorem hc11147351 : (K28Cubic.c1 : ZMod 1147351) ≠ 0 := by decide
theorem hpExp1147351 : ¬ 1147351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147379 : Nat.Prime 1147379 := by norm_num
theorem hc11147379 : (K28Cubic.c1 : ZMod 1147379) ≠ 0 := by decide
theorem hpExp1147379 : ¬ 1147379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147387 : Nat.Prime 1147387 := by norm_num
theorem hc11147387 : (K28Cubic.c1 : ZMod 1147387) ≠ 0 := by decide
theorem hpExp1147387 : ¬ 1147387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147427 : Nat.Prime 1147427 := by norm_num
theorem hc11147427 : (K28Cubic.c1 : ZMod 1147427) ≠ 0 := by decide
theorem hpExp1147427 : ¬ 1147427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147451 : Nat.Prime 1147451 := by norm_num
theorem hc11147451 : (K28Cubic.c1 : ZMod 1147451) ≠ 0 := by decide
theorem hpExp1147451 : ¬ 1147451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147507 : Nat.Prime 1147507 := by norm_num
theorem hc11147507 : (K28Cubic.c1 : ZMod 1147507) ≠ 0 := by decide
theorem hpExp1147507 : ¬ 1147507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147511 : Nat.Prime 1147511 := by norm_num
theorem hc11147511 : (K28Cubic.c1 : ZMod 1147511) ≠ 0 := by decide
theorem hpExp1147511 : ¬ 1147511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147579 : Nat.Prime 1147579 := by norm_num
theorem hc11147579 : (K28Cubic.c1 : ZMod 1147579) ≠ 0 := by decide
theorem hpExp1147579 : ¬ 1147579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147583 : Nat.Prime 1147583 := by norm_num
theorem hc11147583 : (K28Cubic.c1 : ZMod 1147583) ≠ 0 := by decide
theorem hpExp1147583 : ¬ 1147583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147613 : Nat.Prime 1147613 := by norm_num
theorem hc11147613 : (K28Cubic.c1 : ZMod 1147613) ≠ 0 := by decide
theorem hpExp1147613 : ¬ 1147613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147621 : Nat.Prime 1147621 := by norm_num
theorem hc11147621 : (K28Cubic.c1 : ZMod 1147621) ≠ 0 := by decide
theorem hpExp1147621 : ¬ 1147621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147637 : Nat.Prime 1147637 := by norm_num
theorem hc11147637 : (K28Cubic.c1 : ZMod 1147637) ≠ 0 := by decide
theorem hpExp1147637 : ¬ 1147637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147639 : Nat.Prime 1147639 := by norm_num
theorem hc11147639 : (K28Cubic.c1 : ZMod 1147639) ≠ 0 := by decide
theorem hpExp1147639 : ¬ 1147639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147669 : Nat.Prime 1147669 := by norm_num
theorem hc11147669 : (K28Cubic.c1 : ZMod 1147669) ≠ 0 := by decide
theorem hpExp1147669 : ¬ 1147669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147697 : Nat.Prime 1147697 := by norm_num
theorem hc11147697 : (K28Cubic.c1 : ZMod 1147697) ≠ 0 := by decide
theorem hpExp1147697 : ¬ 1147697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147711 : Nat.Prime 1147711 := by norm_num
theorem hc11147711 : (K28Cubic.c1 : ZMod 1147711) ≠ 0 := by decide
theorem hpExp1147711 : ¬ 1147711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147717 : Nat.Prime 1147717 := by norm_num
theorem hc11147717 : (K28Cubic.c1 : ZMod 1147717) ≠ 0 := by decide
theorem hpExp1147717 : ¬ 1147717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147739 : Nat.Prime 1147739 := by norm_num
theorem hc11147739 : (K28Cubic.c1 : ZMod 1147739) ≠ 0 := by decide
theorem hpExp1147739 : ¬ 1147739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147759 : Nat.Prime 1147759 := by norm_num
theorem hc11147759 : (K28Cubic.c1 : ZMod 1147759) ≠ 0 := by decide
theorem hpExp1147759 : ¬ 1147759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147793 : Nat.Prime 1147793 := by norm_num
theorem hc11147793 : (K28Cubic.c1 : ZMod 1147793) ≠ 0 := by decide
theorem hpExp1147793 : ¬ 1147793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147819 : Nat.Prime 1147819 := by norm_num
theorem hc11147819 : (K28Cubic.c1 : ZMod 1147819) ≠ 0 := by decide
theorem hpExp1147819 : ¬ 1147819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147843 : Nat.Prime 1147843 := by norm_num
theorem hc11147843 : (K28Cubic.c1 : ZMod 1147843) ≠ 0 := by decide
theorem hpExp1147843 : ¬ 1147843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147889 : Nat.Prime 1147889 := by norm_num
theorem hc11147889 : (K28Cubic.c1 : ZMod 1147889) ≠ 0 := by decide
theorem hpExp1147889 : ¬ 1147889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147897 : Nat.Prime 1147897 := by norm_num
theorem hc11147897 : (K28Cubic.c1 : ZMod 1147897) ≠ 0 := by decide
theorem hpExp1147897 : ¬ 1147897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147903 : Nat.Prime 1147903 := by norm_num
theorem hc11147903 : (K28Cubic.c1 : ZMod 1147903) ≠ 0 := by decide
theorem hpExp1147903 : ¬ 1147903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147921 : Nat.Prime 1147921 := by norm_num
theorem hc11147921 : (K28Cubic.c1 : ZMod 1147921) ≠ 0 := by decide
theorem hpExp1147921 : ¬ 1147921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147931 : Nat.Prime 1147931 := by norm_num
theorem hc11147931 : (K28Cubic.c1 : ZMod 1147931) ≠ 0 := by decide
theorem hpExp1147931 : ¬ 1147931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147969 : Nat.Prime 1147969 := by norm_num
theorem hc11147969 : (K28Cubic.c1 : ZMod 1147969) ≠ 0 := by decide
theorem hpExp1147969 : ¬ 1147969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147981 : Nat.Prime 1147981 := by norm_num
theorem hc11147981 : (K28Cubic.c1 : ZMod 1147981) ≠ 0 := by decide
theorem hpExp1147981 : ¬ 1147981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147987 : Nat.Prime 1147987 := by norm_num
theorem hc11147987 : (K28Cubic.c1 : ZMod 1147987) ≠ 0 := by decide
theorem hpExp1147987 : ¬ 1147987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1147997 : Nat.Prime 1147997 := by norm_num
theorem hc11147997 : (K28Cubic.c1 : ZMod 1147997) ≠ 0 := by decide
theorem hpExp1147997 : ¬ 1147997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1147997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148029 : Nat.Prime 1148029 := by norm_num
theorem hc11148029 : (K28Cubic.c1 : ZMod 1148029) ≠ 0 := by decide
theorem hpExp1148029 : ¬ 1148029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148039 : Nat.Prime 1148039 := by norm_num
theorem hc11148039 : (K28Cubic.c1 : ZMod 1148039) ≠ 0 := by decide
theorem hpExp1148039 : ¬ 1148039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148047 : Nat.Prime 1148047 := by norm_num
theorem hc11148047 : (K28Cubic.c1 : ZMod 1148047) ≠ 0 := by decide
theorem hpExp1148047 : ¬ 1148047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148087 : Nat.Prime 1148087 := by norm_num
theorem hc11148087 : (K28Cubic.c1 : ZMod 1148087) ≠ 0 := by decide
theorem hpExp1148087 : ¬ 1148087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148089 : Nat.Prime 1148089 := by norm_num
theorem hc11148089 : (K28Cubic.c1 : ZMod 1148089) ≠ 0 := by decide
theorem hpExp1148089 : ¬ 1148089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148099 : Nat.Prime 1148099 := by norm_num
theorem hc11148099 : (K28Cubic.c1 : ZMod 1148099) ≠ 0 := by decide
theorem hpExp1148099 : ¬ 1148099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148111 : Nat.Prime 1148111 := by norm_num
theorem hc11148111 : (K28Cubic.c1 : ZMod 1148111) ≠ 0 := by decide
theorem hpExp1148111 : ¬ 1148111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148219 : Nat.Prime 1148219 := by norm_num
theorem hc11148219 : (K28Cubic.c1 : ZMod 1148219) ≠ 0 := by decide
theorem hpExp1148219 : ¬ 1148219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148261 : Nat.Prime 1148261 := by norm_num
theorem hc11148261 : (K28Cubic.c1 : ZMod 1148261) ≠ 0 := by decide
theorem hpExp1148261 : ¬ 1148261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148297 : Nat.Prime 1148297 := by norm_num
theorem hc11148297 : (K28Cubic.c1 : ZMod 1148297) ≠ 0 := by decide
theorem hpExp1148297 : ¬ 1148297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148327 : Nat.Prime 1148327 := by norm_num
theorem hc11148327 : (K28Cubic.c1 : ZMod 1148327) ≠ 0 := by decide
theorem hpExp1148327 : ¬ 1148327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148339 : Nat.Prime 1148339 := by norm_num
theorem hc11148339 : (K28Cubic.c1 : ZMod 1148339) ≠ 0 := by decide
theorem hpExp1148339 : ¬ 1148339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148359 : Nat.Prime 1148359 := by norm_num
theorem hc11148359 : (K28Cubic.c1 : ZMod 1148359) ≠ 0 := by decide
theorem hpExp1148359 : ¬ 1148359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148453 : Nat.Prime 1148453 := by norm_num
theorem hc11148453 : (K28Cubic.c1 : ZMod 1148453) ≠ 0 := by decide
theorem hpExp1148453 : ¬ 1148453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148489 : Nat.Prime 1148489 := by norm_num
theorem hc11148489 : (K28Cubic.c1 : ZMod 1148489) ≠ 0 := by decide
theorem hpExp1148489 : ¬ 1148489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148507 : Nat.Prime 1148507 := by norm_num
theorem hc11148507 : (K28Cubic.c1 : ZMod 1148507) ≠ 0 := by decide
theorem hpExp1148507 : ¬ 1148507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148527 : Nat.Prime 1148527 := by norm_num
theorem hc11148527 : (K28Cubic.c1 : ZMod 1148527) ≠ 0 := by decide
theorem hpExp1148527 : ¬ 1148527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148561 : Nat.Prime 1148561 := by norm_num
theorem hc11148561 : (K28Cubic.c1 : ZMod 1148561) ≠ 0 := by decide
theorem hpExp1148561 : ¬ 1148561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148593 : Nat.Prime 1148593 := by norm_num
theorem hc11148593 : (K28Cubic.c1 : ZMod 1148593) ≠ 0 := by decide
theorem hpExp1148593 : ¬ 1148593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148599 : Nat.Prime 1148599 := by norm_num
theorem hc11148599 : (K28Cubic.c1 : ZMod 1148599) ≠ 0 := by decide
theorem hpExp1148599 : ¬ 1148599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148677 : Nat.Prime 1148677 := by norm_num
theorem hc11148677 : (K28Cubic.c1 : ZMod 1148677) ≠ 0 := by decide
theorem hpExp1148677 : ¬ 1148677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148701 : Nat.Prime 1148701 := by norm_num
theorem hc11148701 : (K28Cubic.c1 : ZMod 1148701) ≠ 0 := by decide
theorem hpExp1148701 : ¬ 1148701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148713 : Nat.Prime 1148713 := by norm_num
theorem hc11148713 : (K28Cubic.c1 : ZMod 1148713) ≠ 0 := by decide
theorem hpExp1148713 : ¬ 1148713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148729 : Nat.Prime 1148729 := by norm_num
theorem hc11148729 : (K28Cubic.c1 : ZMod 1148729) ≠ 0 := by decide
theorem hpExp1148729 : ¬ 1148729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148731 : Nat.Prime 1148731 := by norm_num
theorem hc11148731 : (K28Cubic.c1 : ZMod 1148731) ≠ 0 := by decide
theorem hpExp1148731 : ¬ 1148731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148737 : Nat.Prime 1148737 := by norm_num
theorem hc11148737 : (K28Cubic.c1 : ZMod 1148737) ≠ 0 := by decide
theorem hpExp1148737 : ¬ 1148737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148773 : Nat.Prime 1148773 := by norm_num
theorem hc11148773 : (K28Cubic.c1 : ZMod 1148773) ≠ 0 := by decide
theorem hpExp1148773 : ¬ 1148773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148867 : Nat.Prime 1148867 := by norm_num
theorem hc11148867 : (K28Cubic.c1 : ZMod 1148867) ≠ 0 := by decide
theorem hpExp1148867 : ¬ 1148867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148879 : Nat.Prime 1148879 := by norm_num
theorem hc11148879 : (K28Cubic.c1 : ZMod 1148879) ≠ 0 := by decide
theorem hpExp1148879 : ¬ 1148879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148921 : Nat.Prime 1148921 := by norm_num
theorem hc11148921 : (K28Cubic.c1 : ZMod 1148921) ≠ 0 := by decide
theorem hpExp1148921 : ¬ 1148921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148933 : Nat.Prime 1148933 := by norm_num
theorem hc11148933 : (K28Cubic.c1 : ZMod 1148933) ≠ 0 := by decide
theorem hpExp1148933 : ¬ 1148933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148941 : Nat.Prime 1148941 := by norm_num
theorem hc11148941 : (K28Cubic.c1 : ZMod 1148941) ≠ 0 := by decide
theorem hpExp1148941 : ¬ 1148941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148957 : Nat.Prime 1148957 := by norm_num
theorem hc11148957 : (K28Cubic.c1 : ZMod 1148957) ≠ 0 := by decide
theorem hpExp1148957 : ¬ 1148957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148963 : Nat.Prime 1148963 := by norm_num
theorem hc11148963 : (K28Cubic.c1 : ZMod 1148963) ≠ 0 := by decide
theorem hpExp1148963 : ¬ 1148963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148971 : Nat.Prime 1148971 := by norm_num
theorem hc11148971 : (K28Cubic.c1 : ZMod 1148971) ≠ 0 := by decide
theorem hpExp1148971 : ¬ 1148971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1148977 : Nat.Prime 1148977 := by norm_num
theorem hc11148977 : (K28Cubic.c1 : ZMod 1148977) ≠ 0 := by decide
theorem hpExp1148977 : ¬ 1148977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1148977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149007 : Nat.Prime 1149007 := by norm_num
theorem hc11149007 : (K28Cubic.c1 : ZMod 1149007) ≠ 0 := by decide
theorem hpExp1149007 : ¬ 1149007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149017 : Nat.Prime 1149017 := by norm_num
theorem hc11149017 : (K28Cubic.c1 : ZMod 1149017) ≠ 0 := by decide
theorem hpExp1149017 : ¬ 1149017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149037 : Nat.Prime 1149037 := by norm_num
theorem hc11149037 : (K28Cubic.c1 : ZMod 1149037) ≠ 0 := by decide
theorem hpExp1149037 : ¬ 1149037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149053 : Nat.Prime 1149053 := by norm_num
theorem hc11149053 : (K28Cubic.c1 : ZMod 1149053) ≠ 0 := by decide
theorem hpExp1149053 : ¬ 1149053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149059 : Nat.Prime 1149059 := by norm_num
theorem hc11149059 : (K28Cubic.c1 : ZMod 1149059) ≠ 0 := by decide
theorem hpExp1149059 : ¬ 1149059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149061 : Nat.Prime 1149061 := by norm_num
theorem hc11149061 : (K28Cubic.c1 : ZMod 1149061) ≠ 0 := by decide
theorem hpExp1149061 : ¬ 1149061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149131 : Nat.Prime 1149131 := by norm_num
theorem hc11149131 : (K28Cubic.c1 : ZMod 1149131) ≠ 0 := by decide
theorem hpExp1149131 : ¬ 1149131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149157 : Nat.Prime 1149157 := by norm_num
theorem hc11149157 : (K28Cubic.c1 : ZMod 1149157) ≠ 0 := by decide
theorem hpExp1149157 : ¬ 1149157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149163 : Nat.Prime 1149163 := by norm_num
theorem hc11149163 : (K28Cubic.c1 : ZMod 1149163) ≠ 0 := by decide
theorem hpExp1149163 : ¬ 1149163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149167 : Nat.Prime 1149167 := by norm_num
theorem hc11149167 : (K28Cubic.c1 : ZMod 1149167) ≠ 0 := by decide
theorem hpExp1149167 : ¬ 1149167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149191 : Nat.Prime 1149191 := by norm_num
theorem hc11149191 : (K28Cubic.c1 : ZMod 1149191) ≠ 0 := by decide
theorem hpExp1149191 : ¬ 1149191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149193 : Nat.Prime 1149193 := by norm_num
theorem hc11149193 : (K28Cubic.c1 : ZMod 1149193) ≠ 0 := by decide
theorem hpExp1149193 : ¬ 1149193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1149209 : Nat.Prime 1149209 := by norm_num
theorem hc11149209 : (K28Cubic.c1 : ZMod 1149209) ≠ 0 := by decide
theorem hpExp1149209 : ¬ 1149209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1149209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block88832

/-- Raw-root certificates 88832 through 89087; original columns are stored explicitly. -/
def cert88832 : Fin 256 → RootCert := ![
  { original := ⟨88849, by norm_num⟩, p := 1145537, hp := Block88832.hp1145537, r := 308168, t := 417122, hrt := by decide, hc1 := Block88832.hc11145537, hpExp := Block88832.hpExp1145537, ht := by decide },
  { original := ⟨88850, by norm_num⟩, p := 1145539, hp := Block88832.hp1145539, r := 788771, t := 911803, hrt := by decide, hc1 := Block88832.hc11145539, hpExp := Block88832.hpExp1145539, ht := by decide },
  { original := ⟨88851, by norm_num⟩, p := 1145593, hp := Block88832.hp1145593, r := 810727, t := 1053555, hrt := by decide, hc1 := Block88832.hc11145593, hpExp := Block88832.hpExp1145593, ht := by decide },
  { original := ⟨88852, by norm_num⟩, p := 1145611, hp := Block88832.hp1145611, r := 359081, t := 57046, hrt := by decide, hc1 := Block88832.hc11145611, hpExp := Block88832.hpExp1145611, ht := by decide },
  { original := ⟨88853, by norm_num⟩, p := 1145611, hp := Block88832.hp1145611, r := 496107, t := 674363, hrt := by decide, hc1 := Block88832.hc11145611, hpExp := Block88832.hpExp1145611, ht := by decide },
  { original := ⟨88854, by norm_num⟩, p := 1145611, hp := Block88832.hp1145611, r := 1124081, t := 414202, hrt := by decide, hc1 := Block88832.hc11145611, hpExp := Block88832.hpExp1145611, ht := by decide },
  { original := ⟨88855, by norm_num⟩, p := 1145621, hp := Block88832.hp1145621, r := 668174, t := 352283, hrt := by decide, hc1 := Block88832.hc11145621, hpExp := Block88832.hpExp1145621, ht := by decide },
  { original := ⟨88856, by norm_num⟩, p := 1145623, hp := Block88832.hp1145623, r := 112499, t := 449226, hrt := by decide, hc1 := Block88832.hc11145623, hpExp := Block88832.hpExp1145623, ht := by decide },
  { original := ⟨88857, by norm_num⟩, p := 1145623, hp := Block88832.hp1145623, r := 550618, t := 1077004, hrt := by decide, hc1 := Block88832.hc11145623, hpExp := Block88832.hpExp1145623, ht := by decide },
  { original := ⟨88858, by norm_num⟩, p := 1145623, hp := Block88832.hp1145623, r := 1141054, t := 765016, hrt := by decide, hc1 := Block88832.hc11145623, hpExp := Block88832.hpExp1145623, ht := by decide },
  { original := ⟨88859, by norm_num⟩, p := 1145693, hp := Block88832.hp1145693, r := 158942, t := 897591, hrt := by decide, hc1 := Block88832.hc11145693, hpExp := Block88832.hpExp1145693, ht := by decide },
  { original := ⟨88860, by norm_num⟩, p := 1145713, hp := Block88832.hp1145713, r := 721841, t := 77993, hrt := by decide, hc1 := Block88832.hc11145713, hpExp := Block88832.hpExp1145713, ht := by decide },
  { original := ⟨88861, by norm_num⟩, p := 1145741, hp := Block88832.hp1145741, r := 526712, t := 1085964, hrt := by decide, hc1 := Block88832.hc11145741, hpExp := Block88832.hpExp1145741, ht := by decide },
  { original := ⟨88862, by norm_num⟩, p := 1145743, hp := Block88832.hp1145743, r := 27289, t := 98181, hrt := by decide, hc1 := Block88832.hc11145743, hpExp := Block88832.hpExp1145743, ht := by decide },
  { original := ⟨88863, by norm_num⟩, p := 1145743, hp := Block88832.hp1145743, r := 168260, t := 149057, hrt := by decide, hc1 := Block88832.hc11145743, hpExp := Block88832.hpExp1145743, ht := by decide },
  { original := ⟨88864, by norm_num⟩, p := 1145743, hp := Block88832.hp1145743, r := 830521, t := 898505, hrt := by decide, hc1 := Block88832.hc11145743, hpExp := Block88832.hpExp1145743, ht := by decide },
  { original := ⟨88865, by norm_num⟩, p := 1145747, hp := Block88832.hp1145747, r := 738465, t := 378348, hrt := by decide, hc1 := Block88832.hc11145747, hpExp := Block88832.hpExp1145747, ht := by decide },
  { original := ⟨88866, by norm_num⟩, p := 1145773, hp := Block88832.hp1145773, r := 481075, t := 511872, hrt := by decide, hc1 := Block88832.hc11145773, hpExp := Block88832.hpExp1145773, ht := by decide },
  { original := ⟨88867, by norm_num⟩, p := 1145789, hp := Block88832.hp1145789, r := 969263, t := 18474, hrt := by decide, hc1 := Block88832.hc11145789, hpExp := Block88832.hpExp1145789, ht := by decide },
  { original := ⟨88868, by norm_num⟩, p := 1145797, hp := Block88832.hp1145797, r := 933395, t := 599666, hrt := by decide, hc1 := Block88832.hc11145797, hpExp := Block88832.hpExp1145797, ht := by decide },
  { original := ⟨88869, by norm_num⟩, p := 1145803, hp := Block88832.hp1145803, r := 173946, t := 771630, hrt := by decide, hc1 := Block88832.hc11145803, hpExp := Block88832.hpExp1145803, ht := by decide },
  { original := ⟨88870, by norm_num⟩, p := 1145803, hp := Block88832.hp1145803, r := 747879, t := 1025602, hrt := by decide, hc1 := Block88832.hc11145803, hpExp := Block88832.hpExp1145803, ht := by decide },
  { original := ⟨88871, by norm_num⟩, p := 1145803, hp := Block88832.hp1145803, r := 911809, t := 494374, hrt := by decide, hc1 := Block88832.hc11145803, hpExp := Block88832.hpExp1145803, ht := by decide },
  { original := ⟨88872, by norm_num⟩, p := 1145843, hp := Block88832.hp1145843, r := 304293, t := 92906, hrt := by decide, hc1 := Block88832.hc11145843, hpExp := Block88832.hpExp1145843, ht := by decide },
  { original := ⟨88873, by norm_num⟩, p := 1145849, hp := Block88832.hp1145849, r := 370165, t := 800795, hrt := by decide, hc1 := Block88832.hc11145849, hpExp := Block88832.hpExp1145849, ht := by decide },
  { original := ⟨88874, by norm_num⟩, p := 1145873, hp := Block88832.hp1145873, r := 205181, t := 861388, hrt := by decide, hc1 := Block88832.hc11145873, hpExp := Block88832.hpExp1145873, ht := by decide },
  { original := ⟨88875, by norm_num⟩, p := 1145897, hp := Block88832.hp1145897, r := 1105568, t := 821540, hrt := by decide, hc1 := Block88832.hc11145897, hpExp := Block88832.hpExp1145897, ht := by decide },
  { original := ⟨88876, by norm_num⟩, p := 1145899, hp := Block88832.hp1145899, r := 29302, t := 66291, hrt := by decide, hc1 := Block88832.hc11145899, hpExp := Block88832.hpExp1145899, ht := by decide },
  { original := ⟨88877, by norm_num⟩, p := 1145899, hp := Block88832.hp1145899, r := 722125, t := 105180, hrt := by decide, hc1 := Block88832.hc11145899, hpExp := Block88832.hpExp1145899, ht := by decide },
  { original := ⟨88878, by norm_num⟩, p := 1145899, hp := Block88832.hp1145899, r := 886244, t := 974428, hrt := by decide, hc1 := Block88832.hc11145899, hpExp := Block88832.hpExp1145899, ht := by decide },
  { original := ⟨88879, by norm_num⟩, p := 1145971, hp := Block88832.hp1145971, r := 154126, t := 127624, hrt := by decide, hc1 := Block88832.hc11145971, hpExp := Block88832.hpExp1145971, ht := by decide },
  { original := ⟨88880, by norm_num⟩, p := 1145983, hp := Block88832.hp1145983, r := 256555, t := 493656, hrt := by decide, hc1 := Block88832.hc11145983, hpExp := Block88832.hpExp1145983, ht := by decide },
  { original := ⟨88881, by norm_num⟩, p := 1145983, hp := Block88832.hp1145983, r := 470973, t := 571330, hrt := by decide, hc1 := Block88832.hc11145983, hpExp := Block88832.hpExp1145983, ht := by decide },
  { original := ⟨88882, by norm_num⟩, p := 1145983, hp := Block88832.hp1145983, r := 856824, t := 80997, hrt := by decide, hc1 := Block88832.hc11145983, hpExp := Block88832.hpExp1145983, ht := by decide },
  { original := ⟨88883, by norm_num⟩, p := 1145999, hp := Block88832.hp1145999, r := 802914, t := 691912, hrt := by decide, hc1 := Block88832.hc11145999, hpExp := Block88832.hpExp1145999, ht := by decide },
  { original := ⟨88884, by norm_num⟩, p := 1146043, hp := Block88832.hp1146043, r := 719009, t := 147539, hrt := by decide, hc1 := Block88832.hc11146043, hpExp := Block88832.hpExp1146043, ht := by decide },
  { original := ⟨88885, by norm_num⟩, p := 1146049, hp := Block88832.hp1146049, r := 447117, t := 104298, hrt := by decide, hc1 := Block88832.hc11146049, hpExp := Block88832.hpExp1146049, ht := by decide },
  { original := ⟨88886, by norm_num⟩, p := 1146071, hp := Block88832.hp1146071, r := 444190, t := 505779, hrt := by decide, hc1 := Block88832.hc11146071, hpExp := Block88832.hpExp1146071, ht := by decide },
  { original := ⟨88887, by norm_num⟩, p := 1146071, hp := Block88832.hp1146071, r := 955552, t := 475793, hrt := by decide, hc1 := Block88832.hc11146071, hpExp := Block88832.hpExp1146071, ht := by decide },
  { original := ⟨88888, by norm_num⟩, p := 1146071, hp := Block88832.hp1146071, r := 1103439, t := 164499, hrt := by decide, hc1 := Block88832.hc11146071, hpExp := Block88832.hpExp1146071, ht := by decide },
  { original := ⟨88889, by norm_num⟩, p := 1146083, hp := Block88832.hp1146083, r := 338809, t := 211495, hrt := by decide, hc1 := Block88832.hc11146083, hpExp := Block88832.hpExp1146083, ht := by decide },
  { original := ⟨88890, by norm_num⟩, p := 1146091, hp := Block88832.hp1146091, r := 948009, t := 1003326, hrt := by decide, hc1 := Block88832.hc11146091, hpExp := Block88832.hpExp1146091, ht := by decide },
  { original := ⟨88891, by norm_num⟩, p := 1146179, hp := Block88832.hp1146179, r := 7445, t := 885177, hrt := by decide, hc1 := Block88832.hc11146179, hpExp := Block88832.hpExp1146179, ht := by decide },
  { original := ⟨88892, by norm_num⟩, p := 1146221, hp := Block88832.hp1146221, r := 1120237, t := 281362, hrt := by decide, hc1 := Block88832.hc11146221, hpExp := Block88832.hpExp1146221, ht := by decide },
  { original := ⟨88893, by norm_num⟩, p := 1146281, hp := Block88832.hp1146281, r := 950802, t := 19085, hrt := by decide, hc1 := Block88832.hc11146281, hpExp := Block88832.hpExp1146281, ht := by decide },
  { original := ⟨88894, by norm_num⟩, p := 1146307, hp := Block88832.hp1146307, r := 241554, t := 61257, hrt := by decide, hc1 := Block88832.hc11146307, hpExp := Block88832.hpExp1146307, ht := by decide },
  { original := ⟨88895, by norm_num⟩, p := 1146323, hp := Block88832.hp1146323, r := 582766, t := 408408, hrt := by decide, hc1 := Block88832.hc11146323, hpExp := Block88832.hpExp1146323, ht := by decide },
  { original := ⟨88896, by norm_num⟩, p := 1146323, hp := Block88832.hp1146323, r := 657343, t := 632359, hrt := by decide, hc1 := Block88832.hc11146323, hpExp := Block88832.hpExp1146323, ht := by decide },
  { original := ⟨88897, by norm_num⟩, p := 1146323, hp := Block88832.hp1146323, r := 779778, t := 105556, hrt := by decide, hc1 := Block88832.hc11146323, hpExp := Block88832.hpExp1146323, ht := by decide },
  { original := ⟨88898, by norm_num⟩, p := 1146331, hp := Block88832.hp1146331, r := 637806, t := 1117566, hrt := by decide, hc1 := Block88832.hc11146331, hpExp := Block88832.hpExp1146331, ht := by decide },
  { original := ⟨88899, by norm_num⟩, p := 1146347, hp := Block88832.hp1146347, r := 390169, t := 995535, hrt := by decide, hc1 := Block88832.hc11146347, hpExp := Block88832.hpExp1146347, ht := by decide },
  { original := ⟨88900, by norm_num⟩, p := 1146367, hp := Block88832.hp1146367, r := 574769, t := 1072179, hrt := by decide, hc1 := Block88832.hc11146367, hpExp := Block88832.hpExp1146367, ht := by decide },
  { original := ⟨88901, by norm_num⟩, p := 1146391, hp := Block88832.hp1146391, r := 234951, t := 88855, hrt := by decide, hc1 := Block88832.hc11146391, hpExp := Block88832.hpExp1146391, ht := by decide },
  { original := ⟨88902, by norm_num⟩, p := 1146391, hp := Block88832.hp1146391, r := 316579, t := 37326, hrt := by decide, hc1 := Block88832.hc11146391, hpExp := Block88832.hpExp1146391, ht := by decide },
  { original := ⟨88903, by norm_num⟩, p := 1146391, hp := Block88832.hp1146391, r := 1050822, t := 1020210, hrt := by decide, hc1 := Block88832.hc11146391, hpExp := Block88832.hpExp1146391, ht := by decide },
  { original := ⟨88904, by norm_num⟩, p := 1146407, hp := Block88832.hp1146407, r := 392206, t := 280907, hrt := by decide, hc1 := Block88832.hc11146407, hpExp := Block88832.hpExp1146407, ht := by decide },
  { original := ⟨88905, by norm_num⟩, p := 1146413, hp := Block88832.hp1146413, r := 1792, t := 170384, hrt := by decide, hc1 := Block88832.hc11146413, hpExp := Block88832.hpExp1146413, ht := by decide },
  { original := ⟨88906, by norm_num⟩, p := 1146413, hp := Block88832.hp1146413, r := 412041, t := 531837, hrt := by decide, hc1 := Block88832.hc11146413, hpExp := Block88832.hpExp1146413, ht := by decide },
  { original := ⟨88907, by norm_num⟩, p := 1146413, hp := Block88832.hp1146413, r := 751074, t := 444192, hrt := by decide, hc1 := Block88832.hc11146413, hpExp := Block88832.hpExp1146413, ht := by decide },
  { original := ⟨88908, by norm_num⟩, p := 1146421, hp := Block88832.hp1146421, r := 614155, t := 768955, hrt := by decide, hc1 := Block88832.hc11146421, hpExp := Block88832.hpExp1146421, ht := by decide },
  { original := ⟨88909, by norm_num⟩, p := 1146461, hp := Block88832.hp1146461, r := 3583, t := 776879, hrt := by decide, hc1 := Block88832.hc11146461, hpExp := Block88832.hpExp1146461, ht := by decide },
  { original := ⟨88910, by norm_num⟩, p := 1146521, hp := Block88832.hp1146521, r := 746779, t := 358721, hrt := by decide, hc1 := Block88832.hc11146521, hpExp := Block88832.hpExp1146521, ht := by decide },
  { original := ⟨88911, by norm_num⟩, p := 1146533, hp := Block88832.hp1146533, r := 877644, t := 1043048, hrt := by decide, hc1 := Block88832.hc11146533, hpExp := Block88832.hpExp1146533, ht := by decide },
  { original := ⟨88912, by norm_num⟩, p := 1146539, hp := Block88832.hp1146539, r := 794246, t := 50445, hrt := by decide, hc1 := Block88832.hc11146539, hpExp := Block88832.hpExp1146539, ht := by decide },
  { original := ⟨88913, by norm_num⟩, p := 1146569, hp := Block88832.hp1146569, r := 410612, t := 691806, hrt := by decide, hc1 := Block88832.hc11146569, hpExp := Block88832.hpExp1146569, ht := by decide },
  { original := ⟨88914, by norm_num⟩, p := 1146661, hp := Block88832.hp1146661, r := 600874, t := 849460, hrt := by decide, hc1 := Block88832.hc11146661, hpExp := Block88832.hpExp1146661, ht := by decide },
  { original := ⟨88915, by norm_num⟩, p := 1146679, hp := Block88832.hp1146679, r := 215872, t := 1068682, hrt := by decide, hc1 := Block88832.hc11146679, hpExp := Block88832.hpExp1146679, ht := by decide },
  { original := ⟨88916, by norm_num⟩, p := 1146697, hp := Block88832.hp1146697, r := 92929, t := 12746, hrt := by decide, hc1 := Block88832.hc11146697, hpExp := Block88832.hpExp1146697, ht := by decide },
  { original := ⟨88917, by norm_num⟩, p := 1146703, hp := Block88832.hp1146703, r := 438629, t := 435503, hrt := by decide, hc1 := Block88832.hc11146703, hpExp := Block88832.hpExp1146703, ht := by decide },
  { original := ⟨88918, by norm_num⟩, p := 1146709, hp := Block88832.hp1146709, r := 316101, t := 23639, hrt := by decide, hc1 := Block88832.hc11146709, hpExp := Block88832.hpExp1146709, ht := by decide },
  { original := ⟨88919, by norm_num⟩, p := 1146713, hp := Block88832.hp1146713, r := 276658, t := 368825, hrt := by decide, hc1 := Block88832.hc11146713, hpExp := Block88832.hpExp1146713, ht := by decide },
  { original := ⟨88920, by norm_num⟩, p := 1146731, hp := Block88832.hp1146731, r := 11279, t := 774019, hrt := by decide, hc1 := Block88832.hc11146731, hpExp := Block88832.hpExp1146731, ht := by decide },
  { original := ⟨88921, by norm_num⟩, p := 1146763, hp := Block88832.hp1146763, r := 639908, t := 1082002, hrt := by decide, hc1 := Block88832.hc11146763, hpExp := Block88832.hpExp1146763, ht := by decide },
  { original := ⟨88922, by norm_num⟩, p := 1146779, hp := Block88832.hp1146779, r := 120392, t := 530422, hrt := by decide, hc1 := Block88832.hc11146779, hpExp := Block88832.hpExp1146779, ht := by decide },
  { original := ⟨88923, by norm_num⟩, p := 1146781, hp := Block88832.hp1146781, r := 459669, t := 892137, hrt := by decide, hc1 := Block88832.hc11146781, hpExp := Block88832.hpExp1146781, ht := by decide },
  { original := ⟨88924, by norm_num⟩, p := 1146787, hp := Block88832.hp1146787, r := 466185, t := 534921, hrt := by decide, hc1 := Block88832.hc11146787, hpExp := Block88832.hpExp1146787, ht := by decide },
  { original := ⟨88925, by norm_num⟩, p := 1146793, hp := Block88832.hp1146793, r := 401578, t := 1013466, hrt := by decide, hc1 := Block88832.hc11146793, hpExp := Block88832.hpExp1146793, ht := by decide },
  { original := ⟨88926, by norm_num⟩, p := 1146799, hp := Block88832.hp1146799, r := 318509, t := 897881, hrt := by decide, hc1 := Block88832.hc11146799, hpExp := Block88832.hpExp1146799, ht := by decide },
  { original := ⟨88927, by norm_num⟩, p := 1146823, hp := Block88832.hp1146823, r := 762816, t := 1007944, hrt := by decide, hc1 := Block88832.hc11146823, hpExp := Block88832.hpExp1146823, ht := by decide },
  { original := ⟨88928, by norm_num⟩, p := 1146829, hp := Block88832.hp1146829, r := 25527, t := 267680, hrt := by decide, hc1 := Block88832.hc11146829, hpExp := Block88832.hpExp1146829, ht := by decide },
  { original := ⟨88929, by norm_num⟩, p := 1146829, hp := Block88832.hp1146829, r := 544289, t := 232274, hrt := by decide, hc1 := Block88832.hc11146829, hpExp := Block88832.hpExp1146829, ht := by decide },
  { original := ⟨88930, by norm_num⟩, p := 1146829, hp := Block88832.hp1146829, r := 830217, t := 646875, hrt := by decide, hc1 := Block88832.hc11146829, hpExp := Block88832.hpExp1146829, ht := by decide },
  { original := ⟨88931, by norm_num⟩, p := 1146833, hp := Block88832.hp1146833, r := 922272, t := 382732, hrt := by decide, hc1 := Block88832.hc11146833, hpExp := Block88832.hpExp1146833, ht := by decide },
  { original := ⟨88932, by norm_num⟩, p := 1146841, hp := Block88832.hp1146841, r := 796808, t := 832549, hrt := by decide, hc1 := Block88832.hc11146841, hpExp := Block88832.hpExp1146841, ht := by decide },
  { original := ⟨88933, by norm_num⟩, p := 1146857, hp := Block88832.hp1146857, r := 313059, t := 700148, hrt := by decide, hc1 := Block88832.hc11146857, hpExp := Block88832.hpExp1146857, ht := by decide },
  { original := ⟨88934, by norm_num⟩, p := 1146857, hp := Block88832.hp1146857, r := 340048, t := 499374, hrt := by decide, hc1 := Block88832.hc11146857, hpExp := Block88832.hpExp1146857, ht := by decide },
  { original := ⟨88935, by norm_num⟩, p := 1146857, hp := Block88832.hp1146857, r := 500641, t := 1094192, hrt := by decide, hc1 := Block88832.hc11146857, hpExp := Block88832.hpExp1146857, ht := by decide },
  { original := ⟨88936, by norm_num⟩, p := 1146869, hp := Block88832.hp1146869, r := 239410, t := 927915, hrt := by decide, hc1 := Block88832.hc11146869, hpExp := Block88832.hpExp1146869, ht := by decide },
  { original := ⟨88937, by norm_num⟩, p := 1146881, hp := Block88832.hp1146881, r := 927399, t := 290277, hrt := by decide, hc1 := Block88832.hc11146881, hpExp := Block88832.hpExp1146881, ht := by decide },
  { original := ⟨88938, by norm_num⟩, p := 1146911, hp := Block88832.hp1146911, r := 930437, t := 240823, hrt := by decide, hc1 := Block88832.hc11146911, hpExp := Block88832.hpExp1146911, ht := by decide },
  { original := ⟨88939, by norm_num⟩, p := 1146931, hp := Block88832.hp1146931, r := 368784, t := 449209, hrt := by decide, hc1 := Block88832.hc11146931, hpExp := Block88832.hpExp1146931, ht := by decide },
  { original := ⟨88940, by norm_num⟩, p := 1146931, hp := Block88832.hp1146931, r := 558938, t := 551056, hrt := by decide, hc1 := Block88832.hc11146931, hpExp := Block88832.hpExp1146931, ht := by decide },
  { original := ⟨88941, by norm_num⟩, p := 1146931, hp := Block88832.hp1146931, r := 958632, t := 146666, hrt := by decide, hc1 := Block88832.hc11146931, hpExp := Block88832.hpExp1146931, ht := by decide },
  { original := ⟨88942, by norm_num⟩, p := 1146947, hp := Block88832.hp1146947, r := 63423, t := 396547, hrt := by decide, hc1 := Block88832.hc11146947, hpExp := Block88832.hpExp1146947, ht := by decide },
  { original := ⟨88943, by norm_num⟩, p := 1146947, hp := Block88832.hp1146947, r := 883776, t := 900116, hrt := by decide, hc1 := Block88832.hc11146947, hpExp := Block88832.hpExp1146947, ht := by decide },
  { original := ⟨88944, by norm_num⟩, p := 1146947, hp := Block88832.hp1146947, r := 1113283, t := 997231, hrt := by decide, hc1 := Block88832.hc11146947, hpExp := Block88832.hpExp1146947, ht := by decide },
  { original := ⟨88945, by norm_num⟩, p := 1146967, hp := Block88832.hp1146967, r := 670705, t := 747073, hrt := by decide, hc1 := Block88832.hc11146967, hpExp := Block88832.hpExp1146967, ht := by decide },
  { original := ⟨88946, by norm_num⟩, p := 1147009, hp := Block88832.hp1147009, r := 404843, t := 118292, hrt := by decide, hc1 := Block88832.hc11147009, hpExp := Block88832.hpExp1147009, ht := by decide },
  { original := ⟨88947, by norm_num⟩, p := 1147021, hp := Block88832.hp1147021, r := 580239, t := 437789, hrt := by decide, hc1 := Block88832.hc11147021, hpExp := Block88832.hpExp1147021, ht := by decide },
  { original := ⟨88948, by norm_num⟩, p := 1147039, hp := Block88832.hp1147039, r := 362755, t := 893597, hrt := by decide, hc1 := Block88832.hc11147039, hpExp := Block88832.hpExp1147039, ht := by decide },
  { original := ⟨88949, by norm_num⟩, p := 1147039, hp := Block88832.hp1147039, r := 467869, t := 774152, hrt := by decide, hc1 := Block88832.hc11147039, hpExp := Block88832.hpExp1147039, ht := by decide },
  { original := ⟨88950, by norm_num⟩, p := 1147039, hp := Block88832.hp1147039, r := 1106122, t := 626329, hrt := by decide, hc1 := Block88832.hc11147039, hpExp := Block88832.hpExp1147039, ht := by decide },
  { original := ⟨88951, by norm_num⟩, p := 1147043, hp := Block88832.hp1147043, r := 956309, t := 1066418, hrt := by decide, hc1 := Block88832.hc11147043, hpExp := Block88832.hpExp1147043, ht := by decide },
  { original := ⟨88952, by norm_num⟩, p := 1147051, hp := Block88832.hp1147051, r := 382759, t := 600341, hrt := by decide, hc1 := Block88832.hc11147051, hpExp := Block88832.hpExp1147051, ht := by decide },
  { original := ⟨88953, by norm_num⟩, p := 1147067, hp := Block88832.hp1147067, r := 71919, t := 844578, hrt := by decide, hc1 := Block88832.hc11147067, hpExp := Block88832.hpExp1147067, ht := by decide },
  { original := ⟨88954, by norm_num⟩, p := 1147117, hp := Block88832.hp1147117, r := 414710, t := 215809, hrt := by decide, hc1 := Block88832.hc11147117, hpExp := Block88832.hpExp1147117, ht := by decide },
  { original := ⟨88955, by norm_num⟩, p := 1147117, hp := Block88832.hp1147117, r := 843948, t := 746739, hrt := by decide, hc1 := Block88832.hc11147117, hpExp := Block88832.hpExp1147117, ht := by decide },
  { original := ⟨88956, by norm_num⟩, p := 1147117, hp := Block88832.hp1147117, r := 1131721, t := 184569, hrt := by decide, hc1 := Block88832.hc11147117, hpExp := Block88832.hpExp1147117, ht := by decide },
  { original := ⟨88957, by norm_num⟩, p := 1147127, hp := Block88832.hp1147127, r := 888589, t := 202629, hrt := by decide, hc1 := Block88832.hc11147127, hpExp := Block88832.hpExp1147127, ht := by decide },
  { original := ⟨88958, by norm_num⟩, p := 1147141, hp := Block88832.hp1147141, r := 109093, t := 57441, hrt := by decide, hc1 := Block88832.hc11147141, hpExp := Block88832.hpExp1147141, ht := by decide },
  { original := ⟨88959, by norm_num⟩, p := 1147169, hp := Block88832.hp1147169, r := 254717, t := 1056785, hrt := by decide, hc1 := Block88832.hc11147169, hpExp := Block88832.hpExp1147169, ht := by decide },
  { original := ⟨88960, by norm_num⟩, p := 1147169, hp := Block88832.hp1147169, r := 526705, t := 444147, hrt := by decide, hc1 := Block88832.hc11147169, hpExp := Block88832.hpExp1147169, ht := by decide },
  { original := ⟨88961, by norm_num⟩, p := 1147169, hp := Block88832.hp1147169, r := 1019516, t := 793406, hrt := by decide, hc1 := Block88832.hc11147169, hpExp := Block88832.hpExp1147169, ht := by decide },
  { original := ⟨88962, by norm_num⟩, p := 1147183, hp := Block88832.hp1147183, r := 845464, t := 719087, hrt := by decide, hc1 := Block88832.hc11147183, hpExp := Block88832.hpExp1147183, ht := by decide },
  { original := ⟨88963, by norm_num⟩, p := 1147187, hp := Block88832.hp1147187, r := 202849, t := 964302, hrt := by decide, hc1 := Block88832.hc11147187, hpExp := Block88832.hpExp1147187, ht := by decide },
  { original := ⟨88964, by norm_num⟩, p := 1147189, hp := Block88832.hp1147189, r := 1142796, t := 123506, hrt := by decide, hc1 := Block88832.hc11147189, hpExp := Block88832.hpExp1147189, ht := by decide },
  { original := ⟨88965, by norm_num⟩, p := 1147193, hp := Block88832.hp1147193, r := 444740, t := 643863, hrt := by decide, hc1 := Block88832.hc11147193, hpExp := Block88832.hpExp1147193, ht := by decide },
  { original := ⟨88966, by norm_num⟩, p := 1147213, hp := Block88832.hp1147213, r := 543668, t := 892083, hrt := by decide, hc1 := Block88832.hc11147213, hpExp := Block88832.hpExp1147213, ht := by decide },
  { original := ⟨88967, by norm_num⟩, p := 1147243, hp := Block88832.hp1147243, r := 268038, t := 137271, hrt := by decide, hc1 := Block88832.hc11147243, hpExp := Block88832.hpExp1147243, ht := by decide },
  { original := ⟨88968, by norm_num⟩, p := 1147249, hp := Block88832.hp1147249, r := 706759, t := 150044, hrt := by decide, hc1 := Block88832.hc11147249, hpExp := Block88832.hpExp1147249, ht := by decide },
  { original := ⟨88969, by norm_num⟩, p := 1147249, hp := Block88832.hp1147249, r := 819042, t := 914653, hrt := by decide, hc1 := Block88832.hc11147249, hpExp := Block88832.hpExp1147249, ht := by decide },
  { original := ⟨88970, by norm_num⟩, p := 1147249, hp := Block88832.hp1147249, r := 1048084, t := 82552, hrt := by decide, hc1 := Block88832.hc11147249, hpExp := Block88832.hpExp1147249, ht := by decide },
  { original := ⟨88971, by norm_num⟩, p := 1147253, hp := Block88832.hp1147253, r := 917424, t := 418796, hrt := by decide, hc1 := Block88832.hc11147253, hpExp := Block88832.hpExp1147253, ht := by decide },
  { original := ⟨88972, by norm_num⟩, p := 1147273, hp := Block88832.hp1147273, r := 259466, t := 821719, hrt := by decide, hc1 := Block88832.hc11147273, hpExp := Block88832.hpExp1147273, ht := by decide },
  { original := ⟨88973, by norm_num⟩, p := 1147301, hp := Block88832.hp1147301, r := 772899, t := 957101, hrt := by decide, hc1 := Block88832.hc11147301, hpExp := Block88832.hpExp1147301, ht := by decide },
  { original := ⟨88974, by norm_num⟩, p := 1147301, hp := Block88832.hp1147301, r := 842472, t := 985227, hrt := by decide, hc1 := Block88832.hc11147301, hpExp := Block88832.hpExp1147301, ht := by decide },
  { original := ⟨88975, by norm_num⟩, p := 1147301, hp := Block88832.hp1147301, r := 1004021, t := 352274, hrt := by decide, hc1 := Block88832.hc11147301, hpExp := Block88832.hpExp1147301, ht := by decide },
  { original := ⟨88976, by norm_num⟩, p := 1147339, hp := Block88832.hp1147339, r := 648762, t := 1073091, hrt := by decide, hc1 := Block88832.hc11147339, hpExp := Block88832.hpExp1147339, ht := by decide },
  { original := ⟨88977, by norm_num⟩, p := 1147339, hp := Block88832.hp1147339, r := 852549, t := 1083183, hrt := by decide, hc1 := Block88832.hc11147339, hpExp := Block88832.hpExp1147339, ht := by decide },
  { original := ⟨88978, by norm_num⟩, p := 1147339, hp := Block88832.hp1147339, r := 919638, t := 138404, hrt := by decide, hc1 := Block88832.hc11147339, hpExp := Block88832.hpExp1147339, ht := by decide },
  { original := ⟨88979, by norm_num⟩, p := 1147351, hp := Block88832.hp1147351, r := 163752, t := 368027, hrt := by decide, hc1 := Block88832.hc11147351, hpExp := Block88832.hpExp1147351, ht := by decide },
  { original := ⟨88980, by norm_num⟩, p := 1147351, hp := Block88832.hp1147351, r := 388108, t := 135375, hrt := by decide, hc1 := Block88832.hc11147351, hpExp := Block88832.hpExp1147351, ht := by decide },
  { original := ⟨88981, by norm_num⟩, p := 1147351, hp := Block88832.hp1147351, r := 600326, t := 643949, hrt := by decide, hc1 := Block88832.hc11147351, hpExp := Block88832.hpExp1147351, ht := by decide },
  { original := ⟨88982, by norm_num⟩, p := 1147379, hp := Block88832.hp1147379, r := 998956, t := 248466, hrt := by decide, hc1 := Block88832.hc11147379, hpExp := Block88832.hpExp1147379, ht := by decide },
  { original := ⟨88983, by norm_num⟩, p := 1147387, hp := Block88832.hp1147387, r := 248613, t := 885453, hrt := by decide, hc1 := Block88832.hc11147387, hpExp := Block88832.hpExp1147387, ht := by decide },
  { original := ⟨88984, by norm_num⟩, p := 1147427, hp := Block88832.hp1147427, r := 901123, t := 807495, hrt := by decide, hc1 := Block88832.hc11147427, hpExp := Block88832.hpExp1147427, ht := by decide },
  { original := ⟨88985, by norm_num⟩, p := 1147451, hp := Block88832.hp1147451, r := 881114, t := 736362, hrt := by decide, hc1 := Block88832.hc11147451, hpExp := Block88832.hpExp1147451, ht := by decide },
  { original := ⟨88986, by norm_num⟩, p := 1147507, hp := Block88832.hp1147507, r := 350585, t := 717277, hrt := by decide, hc1 := Block88832.hc11147507, hpExp := Block88832.hpExp1147507, ht := by decide },
  { original := ⟨88987, by norm_num⟩, p := 1147511, hp := Block88832.hp1147511, r := 254586, t := 774353, hrt := by decide, hc1 := Block88832.hc11147511, hpExp := Block88832.hpExp1147511, ht := by decide },
  { original := ⟨88988, by norm_num⟩, p := 1147579, hp := Block88832.hp1147579, r := 323669, t := 471850, hrt := by decide, hc1 := Block88832.hc11147579, hpExp := Block88832.hpExp1147579, ht := by decide },
  { original := ⟨88989, by norm_num⟩, p := 1147583, hp := Block88832.hp1147583, r := 2471, t := 208765, hrt := by decide, hc1 := Block88832.hc11147583, hpExp := Block88832.hpExp1147583, ht := by decide },
  { original := ⟨88990, by norm_num⟩, p := 1147613, hp := Block88832.hp1147613, r := 280782, t := 675738, hrt := by decide, hc1 := Block88832.hc11147613, hpExp := Block88832.hpExp1147613, ht := by decide },
  { original := ⟨88991, by norm_num⟩, p := 1147621, hp := Block88832.hp1147621, r := 224752, t := 230901, hrt := by decide, hc1 := Block88832.hc11147621, hpExp := Block88832.hpExp1147621, ht := by decide },
  { original := ⟨88992, by norm_num⟩, p := 1147621, hp := Block88832.hp1147621, r := 283484, t := 730667, hrt := by decide, hc1 := Block88832.hc11147621, hpExp := Block88832.hpExp1147621, ht := by decide },
  { original := ⟨88993, by norm_num⟩, p := 1147621, hp := Block88832.hp1147621, r := 1101212, t := 186053, hrt := by decide, hc1 := Block88832.hc11147621, hpExp := Block88832.hpExp1147621, ht := by decide },
  { original := ⟨88994, by norm_num⟩, p := 1147637, hp := Block88832.hp1147637, r := 261682, t := 405313, hrt := by decide, hc1 := Block88832.hc11147637, hpExp := Block88832.hpExp1147637, ht := by decide },
  { original := ⟨88995, by norm_num⟩, p := 1147637, hp := Block88832.hp1147637, r := 450070, t := 720001, hrt := by decide, hc1 := Block88832.hc11147637, hpExp := Block88832.hpExp1147637, ht := by decide },
  { original := ⟨88996, by norm_num⟩, p := 1147637, hp := Block88832.hp1147637, r := 715193, t := 22323, hrt := by decide, hc1 := Block88832.hc11147637, hpExp := Block88832.hpExp1147637, ht := by decide },
  { original := ⟨88997, by norm_num⟩, p := 1147639, hp := Block88832.hp1147639, r := 63337, t := 924420, hrt := by decide, hc1 := Block88832.hc11147639, hpExp := Block88832.hpExp1147639, ht := by decide },
  { original := ⟨88998, by norm_num⟩, p := 1147669, hp := Block88832.hp1147669, r := 1019954, t := 1013010, hrt := by decide, hc1 := Block88832.hc11147669, hpExp := Block88832.hpExp1147669, ht := by decide },
  { original := ⟨88999, by norm_num⟩, p := 1147669, hp := Block88832.hp1147669, r := 1048851, t := 1121133, hrt := by decide, hc1 := Block88832.hc11147669, hpExp := Block88832.hpExp1147669, ht := by decide },
  { original := ⟨89000, by norm_num⟩, p := 1147669, hp := Block88832.hp1147669, r := 1115105, t := 161195, hrt := by decide, hc1 := Block88832.hc11147669, hpExp := Block88832.hpExp1147669, ht := by decide },
  { original := ⟨89001, by norm_num⟩, p := 1147697, hp := Block88832.hp1147697, r := 428158, t := 895601, hrt := by decide, hc1 := Block88832.hc11147697, hpExp := Block88832.hpExp1147697, ht := by decide },
  { original := ⟨89002, by norm_num⟩, p := 1147711, hp := Block88832.hp1147711, r := 622370, t := 147136, hrt := by decide, hc1 := Block88832.hc11147711, hpExp := Block88832.hpExp1147711, ht := by decide },
  { original := ⟨89003, by norm_num⟩, p := 1147711, hp := Block88832.hp1147711, r := 854269, t := 663247, hrt := by decide, hc1 := Block88832.hc11147711, hpExp := Block88832.hpExp1147711, ht := by decide },
  { original := ⟨89004, by norm_num⟩, p := 1147711, hp := Block88832.hp1147711, r := 1134259, t := 337328, hrt := by decide, hc1 := Block88832.hc11147711, hpExp := Block88832.hpExp1147711, ht := by decide },
  { original := ⟨89005, by norm_num⟩, p := 1147717, hp := Block88832.hp1147717, r := 40791, t := 720879, hrt := by decide, hc1 := Block88832.hc11147717, hpExp := Block88832.hpExp1147717, ht := by decide },
  { original := ⟨89006, by norm_num⟩, p := 1147739, hp := Block88832.hp1147739, r := 226638, t := 1032507, hrt := by decide, hc1 := Block88832.hc11147739, hpExp := Block88832.hpExp1147739, ht := by decide },
  { original := ⟨89007, by norm_num⟩, p := 1147759, hp := Block88832.hp1147759, r := 369175, t := 820257, hrt := by decide, hc1 := Block88832.hc11147759, hpExp := Block88832.hpExp1147759, ht := by decide },
  { original := ⟨89008, by norm_num⟩, p := 1147793, hp := Block88832.hp1147793, r := 1113713, t := 16834, hrt := by decide, hc1 := Block88832.hc11147793, hpExp := Block88832.hpExp1147793, ht := by decide },
  { original := ⟨89009, by norm_num⟩, p := 1147819, hp := Block88832.hp1147819, r := 307972, t := 97323, hrt := by decide, hc1 := Block88832.hc11147819, hpExp := Block88832.hpExp1147819, ht := by decide },
  { original := ⟨89010, by norm_num⟩, p := 1147843, hp := Block88832.hp1147843, r := 165473, t := 1013685, hrt := by decide, hc1 := Block88832.hc11147843, hpExp := Block88832.hpExp1147843, ht := by decide },
  { original := ⟨89011, by norm_num⟩, p := 1147889, hp := Block88832.hp1147889, r := 8719, t := 741774, hrt := by decide, hc1 := Block88832.hc11147889, hpExp := Block88832.hpExp1147889, ht := by decide },
  { original := ⟨89012, by norm_num⟩, p := 1147889, hp := Block88832.hp1147889, r := 487920, t := 632748, hrt := by decide, hc1 := Block88832.hc11147889, hpExp := Block88832.hpExp1147889, ht := by decide },
  { original := ⟨89013, by norm_num⟩, p := 1147889, hp := Block88832.hp1147889, r := 903595, t := 921256, hrt := by decide, hc1 := Block88832.hc11147889, hpExp := Block88832.hpExp1147889, ht := by decide },
  { original := ⟨89014, by norm_num⟩, p := 1147897, hp := Block88832.hp1147897, r := 926330, t := 1106881, hrt := by decide, hc1 := Block88832.hc11147897, hpExp := Block88832.hpExp1147897, ht := by decide },
  { original := ⟨89015, by norm_num⟩, p := 1147903, hp := Block88832.hp1147903, r := 319281, t := 241884, hrt := by decide, hc1 := Block88832.hc11147903, hpExp := Block88832.hpExp1147903, ht := by decide },
  { original := ⟨89016, by norm_num⟩, p := 1147903, hp := Block88832.hp1147903, r := 677993, t := 462906, hrt := by decide, hc1 := Block88832.hc11147903, hpExp := Block88832.hpExp1147903, ht := by decide },
  { original := ⟨89017, by norm_num⟩, p := 1147903, hp := Block88832.hp1147903, r := 708463, t := 443113, hrt := by decide, hc1 := Block88832.hc11147903, hpExp := Block88832.hpExp1147903, ht := by decide },
  { original := ⟨89018, by norm_num⟩, p := 1147921, hp := Block88832.hp1147921, r := 7744, t := 565989, hrt := by decide, hc1 := Block88832.hc11147921, hpExp := Block88832.hpExp1147921, ht := by decide },
  { original := ⟨89019, by norm_num⟩, p := 1147921, hp := Block88832.hp1147921, r := 516394, t := 498556, hrt := by decide, hc1 := Block88832.hc11147921, hpExp := Block88832.hpExp1147921, ht := by decide },
  { original := ⟨89020, by norm_num⟩, p := 1147921, hp := Block88832.hp1147921, r := 586640, t := 83376, hrt := by decide, hc1 := Block88832.hc11147921, hpExp := Block88832.hpExp1147921, ht := by decide },
  { original := ⟨89021, by norm_num⟩, p := 1147931, hp := Block88832.hp1147931, r := 129873, t := 379844, hrt := by decide, hc1 := Block88832.hc11147931, hpExp := Block88832.hpExp1147931, ht := by decide },
  { original := ⟨89022, by norm_num⟩, p := 1147969, hp := Block88832.hp1147969, r := 351325, t := 853092, hrt := by decide, hc1 := Block88832.hc11147969, hpExp := Block88832.hpExp1147969, ht := by decide },
  { original := ⟨89023, by norm_num⟩, p := 1147981, hp := Block88832.hp1147981, r := 1113199, t := 80844, hrt := by decide, hc1 := Block88832.hc11147981, hpExp := Block88832.hpExp1147981, ht := by decide },
  { original := ⟨89024, by norm_num⟩, p := 1147987, hp := Block88832.hp1147987, r := 481891, t := 165793, hrt := by decide, hc1 := Block88832.hc11147987, hpExp := Block88832.hpExp1147987, ht := by decide },
  { original := ⟨89025, by norm_num⟩, p := 1147997, hp := Block88832.hp1147997, r := 671523, t := 174505, hrt := by decide, hc1 := Block88832.hc11147997, hpExp := Block88832.hpExp1147997, ht := by decide },
  { original := ⟨89026, by norm_num⟩, p := 1148029, hp := Block88832.hp1148029, r := 824441, t := 537081, hrt := by decide, hc1 := Block88832.hc11148029, hpExp := Block88832.hpExp1148029, ht := by decide },
  { original := ⟨89027, by norm_num⟩, p := 1148029, hp := Block88832.hp1148029, r := 922850, t := 217200, hrt := by decide, hc1 := Block88832.hc11148029, hpExp := Block88832.hpExp1148029, ht := by decide },
  { original := ⟨89028, by norm_num⟩, p := 1148029, hp := Block88832.hp1148029, r := 1115903, t := 393748, hrt := by decide, hc1 := Block88832.hc11148029, hpExp := Block88832.hpExp1148029, ht := by decide },
  { original := ⟨89029, by norm_num⟩, p := 1148039, hp := Block88832.hp1148039, r := 535623, t := 495059, hrt := by decide, hc1 := Block88832.hc11148039, hpExp := Block88832.hpExp1148039, ht := by decide },
  { original := ⟨89030, by norm_num⟩, p := 1148047, hp := Block88832.hp1148047, r := 121393, t := 603512, hrt := by decide, hc1 := Block88832.hc11148047, hpExp := Block88832.hpExp1148047, ht := by decide },
  { original := ⟨89031, by norm_num⟩, p := 1148047, hp := Block88832.hp1148047, r := 664194, t := 11087, hrt := by decide, hc1 := Block88832.hc11148047, hpExp := Block88832.hpExp1148047, ht := by decide },
  { original := ⟨89032, by norm_num⟩, p := 1148047, hp := Block88832.hp1148047, r := 916290, t := 533448, hrt := by decide, hc1 := Block88832.hc11148047, hpExp := Block88832.hpExp1148047, ht := by decide },
  { original := ⟨89033, by norm_num⟩, p := 1148087, hp := Block88832.hp1148087, r := 423083, t := 109688, hrt := by decide, hc1 := Block88832.hc11148087, hpExp := Block88832.hpExp1148087, ht := by decide },
  { original := ⟨89034, by norm_num⟩, p := 1148087, hp := Block88832.hp1148087, r := 721864, t := 515943, hrt := by decide, hc1 := Block88832.hc11148087, hpExp := Block88832.hpExp1148087, ht := by decide },
  { original := ⟨89035, by norm_num⟩, p := 1148087, hp := Block88832.hp1148087, r := 1112593, t := 522456, hrt := by decide, hc1 := Block88832.hc11148087, hpExp := Block88832.hpExp1148087, ht := by decide },
  { original := ⟨89036, by norm_num⟩, p := 1148089, hp := Block88832.hp1148089, r := 109205, t := 817895, hrt := by decide, hc1 := Block88832.hc11148089, hpExp := Block88832.hpExp1148089, ht := by decide },
  { original := ⟨89037, by norm_num⟩, p := 1148099, hp := Block88832.hp1148099, r := 547107, t := 835758, hrt := by decide, hc1 := Block88832.hc11148099, hpExp := Block88832.hpExp1148099, ht := by decide },
  { original := ⟨89038, by norm_num⟩, p := 1148111, hp := Block88832.hp1148111, r := 643062, t := 609205, hrt := by decide, hc1 := Block88832.hc11148111, hpExp := Block88832.hpExp1148111, ht := by decide },
  { original := ⟨89039, by norm_num⟩, p := 1148111, hp := Block88832.hp1148111, r := 711979, t := 486507, hrt := by decide, hc1 := Block88832.hc11148111, hpExp := Block88832.hpExp1148111, ht := by decide },
  { original := ⟨89040, by norm_num⟩, p := 1148111, hp := Block88832.hp1148111, r := 715160, t := 52399, hrt := by decide, hc1 := Block88832.hc11148111, hpExp := Block88832.hpExp1148111, ht := by decide },
  { original := ⟨89041, by norm_num⟩, p := 1148219, hp := Block88832.hp1148219, r := 376175, t := 157410, hrt := by decide, hc1 := Block88832.hc11148219, hpExp := Block88832.hpExp1148219, ht := by decide },
  { original := ⟨89042, by norm_num⟩, p := 1148219, hp := Block88832.hp1148219, r := 415658, t := 372092, hrt := by decide, hc1 := Block88832.hc11148219, hpExp := Block88832.hpExp1148219, ht := by decide },
  { original := ⟨89043, by norm_num⟩, p := 1148219, hp := Block88832.hp1148219, r := 1008522, t := 618717, hrt := by decide, hc1 := Block88832.hc11148219, hpExp := Block88832.hpExp1148219, ht := by decide },
  { original := ⟨89044, by norm_num⟩, p := 1148261, hp := Block88832.hp1148261, r := 189172, t := 878827, hrt := by decide, hc1 := Block88832.hc11148261, hpExp := Block88832.hpExp1148261, ht := by decide },
  { original := ⟨89045, by norm_num⟩, p := 1148261, hp := Block88832.hp1148261, r := 439486, t := 1059037, hrt := by decide, hc1 := Block88832.hc11148261, hpExp := Block88832.hpExp1148261, ht := by decide },
  { original := ⟨89046, by norm_num⟩, p := 1148261, hp := Block88832.hp1148261, r := 1009109, t := 358658, hrt := by decide, hc1 := Block88832.hc11148261, hpExp := Block88832.hpExp1148261, ht := by decide },
  { original := ⟨89047, by norm_num⟩, p := 1148297, hp := Block88832.hp1148297, r := 770062, t := 845385, hrt := by decide, hc1 := Block88832.hc11148297, hpExp := Block88832.hpExp1148297, ht := by decide },
  { original := ⟨89048, by norm_num⟩, p := 1148327, hp := Block88832.hp1148327, r := 606405, t := 1044184, hrt := by decide, hc1 := Block88832.hc11148327, hpExp := Block88832.hpExp1148327, ht := by decide },
  { original := ⟨89049, by norm_num⟩, p := 1148339, hp := Block88832.hp1148339, r := 468182, t := 592095, hrt := by decide, hc1 := Block88832.hc11148339, hpExp := Block88832.hpExp1148339, ht := by decide },
  { original := ⟨89050, by norm_num⟩, p := 1148359, hp := Block88832.hp1148359, r := 494323, t := 77006, hrt := by decide, hc1 := Block88832.hc11148359, hpExp := Block88832.hpExp1148359, ht := by decide },
  { original := ⟨89051, by norm_num⟩, p := 1148453, hp := Block88832.hp1148453, r := 366194, t := 35104, hrt := by decide, hc1 := Block88832.hc11148453, hpExp := Block88832.hpExp1148453, ht := by decide },
  { original := ⟨89052, by norm_num⟩, p := 1148453, hp := Block88832.hp1148453, r := 646836, t := 246819, hrt := by decide, hc1 := Block88832.hc11148453, hpExp := Block88832.hpExp1148453, ht := by decide },
  { original := ⟨89053, by norm_num⟩, p := 1148453, hp := Block88832.hp1148453, r := 677386, t := 866530, hrt := by decide, hc1 := Block88832.hc11148453, hpExp := Block88832.hpExp1148453, ht := by decide },
  { original := ⟨89054, by norm_num⟩, p := 1148489, hp := Block88832.hp1148489, r := 345066, t := 715579, hrt := by decide, hc1 := Block88832.hc11148489, hpExp := Block88832.hpExp1148489, ht := by decide },
  { original := ⟨89055, by norm_num⟩, p := 1148507, hp := Block88832.hp1148507, r := 952082, t := 514119, hrt := by decide, hc1 := Block88832.hc11148507, hpExp := Block88832.hpExp1148507, ht := by decide },
  { original := ⟨89056, by norm_num⟩, p := 1148527, hp := Block88832.hp1148527, r := 73295, t := 918707, hrt := by decide, hc1 := Block88832.hc11148527, hpExp := Block88832.hpExp1148527, ht := by decide },
  { original := ⟨89057, by norm_num⟩, p := 1148561, hp := Block88832.hp1148561, r := 746271, t := 928529, hrt := by decide, hc1 := Block88832.hc11148561, hpExp := Block88832.hpExp1148561, ht := by decide },
  { original := ⟨89058, by norm_num⟩, p := 1148593, hp := Block88832.hp1148593, r := 854061, t := 412403, hrt := by decide, hc1 := Block88832.hc11148593, hpExp := Block88832.hpExp1148593, ht := by decide },
  { original := ⟨89059, by norm_num⟩, p := 1148599, hp := Block88832.hp1148599, r := 340418, t := 474290, hrt := by decide, hc1 := Block88832.hc11148599, hpExp := Block88832.hpExp1148599, ht := by decide },
  { original := ⟨89060, by norm_num⟩, p := 1148677, hp := Block88832.hp1148677, r := 966280, t := 562640, hrt := by decide, hc1 := Block88832.hc11148677, hpExp := Block88832.hpExp1148677, ht := by decide },
  { original := ⟨89061, by norm_num⟩, p := 1148701, hp := Block88832.hp1148701, r := 75073, t := 81065, hrt := by decide, hc1 := Block88832.hc11148701, hpExp := Block88832.hpExp1148701, ht := by decide },
  { original := ⟨89062, by norm_num⟩, p := 1148713, hp := Block88832.hp1148713, r := 256393, t := 1041817, hrt := by decide, hc1 := Block88832.hc11148713, hpExp := Block88832.hpExp1148713, ht := by decide },
  { original := ⟨89063, by norm_num⟩, p := 1148729, hp := Block88832.hp1148729, r := 588201, t := 357455, hrt := by decide, hc1 := Block88832.hc11148729, hpExp := Block88832.hpExp1148729, ht := by decide },
  { original := ⟨89064, by norm_num⟩, p := 1148731, hp := Block88832.hp1148731, r := 764881, t := 981056, hrt := by decide, hc1 := Block88832.hc11148731, hpExp := Block88832.hpExp1148731, ht := by decide },
  { original := ⟨89065, by norm_num⟩, p := 1148737, hp := Block88832.hp1148737, r := 85892, t := 1058544, hrt := by decide, hc1 := Block88832.hc11148737, hpExp := Block88832.hpExp1148737, ht := by decide },
  { original := ⟨89066, by norm_num⟩, p := 1148773, hp := Block88832.hp1148773, r := 462558, t := 324800, hrt := by decide, hc1 := Block88832.hc11148773, hpExp := Block88832.hpExp1148773, ht := by decide },
  { original := ⟨89067, by norm_num⟩, p := 1148867, hp := Block88832.hp1148867, r := 731098, t := 121158, hrt := by decide, hc1 := Block88832.hc11148867, hpExp := Block88832.hpExp1148867, ht := by decide },
  { original := ⟨89068, by norm_num⟩, p := 1148879, hp := Block88832.hp1148879, r := 518038, t := 398030, hrt := by decide, hc1 := Block88832.hc11148879, hpExp := Block88832.hpExp1148879, ht := by decide },
  { original := ⟨89069, by norm_num⟩, p := 1148921, hp := Block88832.hp1148921, r := 1011159, t := 369386, hrt := by decide, hc1 := Block88832.hc11148921, hpExp := Block88832.hpExp1148921, ht := by decide },
  { original := ⟨89070, by norm_num⟩, p := 1148933, hp := Block88832.hp1148933, r := 266751, t := 343901, hrt := by decide, hc1 := Block88832.hc11148933, hpExp := Block88832.hpExp1148933, ht := by decide },
  { original := ⟨89071, by norm_num⟩, p := 1148933, hp := Block88832.hp1148933, r := 629461, t := 486327, hrt := by decide, hc1 := Block88832.hc11148933, hpExp := Block88832.hpExp1148933, ht := by decide },
  { original := ⟨89072, by norm_num⟩, p := 1148933, hp := Block88832.hp1148933, r := 926991, t := 318705, hrt := by decide, hc1 := Block88832.hc11148933, hpExp := Block88832.hpExp1148933, ht := by decide },
  { original := ⟨89073, by norm_num⟩, p := 1148941, hp := Block88832.hp1148941, r := 315851, t := 785222, hrt := by decide, hc1 := Block88832.hc11148941, hpExp := Block88832.hpExp1148941, ht := by decide },
  { original := ⟨89074, by norm_num⟩, p := 1148941, hp := Block88832.hp1148941, r := 528177, t := 52561, hrt := by decide, hc1 := Block88832.hc11148941, hpExp := Block88832.hpExp1148941, ht := by decide },
  { original := ⟨89075, by norm_num⟩, p := 1148941, hp := Block88832.hp1148941, r := 945622, t := 311158, hrt := by decide, hc1 := Block88832.hc11148941, hpExp := Block88832.hpExp1148941, ht := by decide },
  { original := ⟨89076, by norm_num⟩, p := 1148957, hp := Block88832.hp1148957, r := 17164, t := 222875, hrt := by decide, hc1 := Block88832.hc11148957, hpExp := Block88832.hpExp1148957, ht := by decide },
  { original := ⟨89077, by norm_num⟩, p := 1148963, hp := Block88832.hp1148963, r := 494761, t := 1101571, hrt := by decide, hc1 := Block88832.hc11148963, hpExp := Block88832.hpExp1148963, ht := by decide },
  { original := ⟨89078, by norm_num⟩, p := 1148971, hp := Block88832.hp1148971, r := 515605, t := 954881, hrt := by decide, hc1 := Block88832.hc11148971, hpExp := Block88832.hpExp1148971, ht := by decide },
  { original := ⟨89079, by norm_num⟩, p := 1148977, hp := Block88832.hp1148977, r := 357554, t := 836009, hrt := by decide, hc1 := Block88832.hc11148977, hpExp := Block88832.hpExp1148977, ht := by decide },
  { original := ⟨89080, by norm_num⟩, p := 1148977, hp := Block88832.hp1148977, r := 525176, t := 932136, hrt := by decide, hc1 := Block88832.hc11148977, hpExp := Block88832.hpExp1148977, ht := by decide },
  { original := ⟨89081, by norm_num⟩, p := 1148977, hp := Block88832.hp1148977, r := 932420, t := 529809, hrt := by decide, hc1 := Block88832.hc11148977, hpExp := Block88832.hpExp1148977, ht := by decide },
  { original := ⟨89082, by norm_num⟩, p := 1149007, hp := Block88832.hp1149007, r := 1089551, t := 295450, hrt := by decide, hc1 := Block88832.hc11149007, hpExp := Block88832.hpExp1149007, ht := by decide },
  { original := ⟨89083, by norm_num⟩, p := 1149017, hp := Block88832.hp1149017, r := 85959, t := 306333, hrt := by decide, hc1 := Block88832.hc11149017, hpExp := Block88832.hpExp1149017, ht := by decide },
  { original := ⟨89084, by norm_num⟩, p := 1149037, hp := Block88832.hp1149037, r := 697775, t := 352525, hrt := by decide, hc1 := Block88832.hc11149037, hpExp := Block88832.hpExp1149037, ht := by decide },
  { original := ⟨89085, by norm_num⟩, p := 1149053, hp := Block88832.hp1149053, r := 18693, t := 506911, hrt := by decide, hc1 := Block88832.hc11149053, hpExp := Block88832.hpExp1149053, ht := by decide },
  { original := ⟨89086, by norm_num⟩, p := 1149053, hp := Block88832.hp1149053, r := 1027283, t := 538630, hrt := by decide, hc1 := Block88832.hc11149053, hpExp := Block88832.hpExp1149053, ht := by decide },
  { original := ⟨89087, by norm_num⟩, p := 1149053, hp := Block88832.hp1149053, r := 1139108, t := 103512, hrt := by decide, hc1 := Block88832.hc11149053, hpExp := Block88832.hpExp1149053, ht := by decide },
  { original := ⟨89088, by norm_num⟩, p := 1149059, hp := Block88832.hp1149059, r := 635119, t := 168013, hrt := by decide, hc1 := Block88832.hc11149059, hpExp := Block88832.hpExp1149059, ht := by decide },
  { original := ⟨89089, by norm_num⟩, p := 1149059, hp := Block88832.hp1149059, r := 783930, t := 856408, hrt := by decide, hc1 := Block88832.hc11149059, hpExp := Block88832.hpExp1149059, ht := by decide },
  { original := ⟨89090, by norm_num⟩, p := 1149059, hp := Block88832.hp1149059, r := 1025162, t := 124638, hrt := by decide, hc1 := Block88832.hc11149059, hpExp := Block88832.hpExp1149059, ht := by decide },
  { original := ⟨89091, by norm_num⟩, p := 1149061, hp := Block88832.hp1149061, r := 267927, t := 768344, hrt := by decide, hc1 := Block88832.hc11149061, hpExp := Block88832.hpExp1149061, ht := by decide },
  { original := ⟨89092, by norm_num⟩, p := 1149061, hp := Block88832.hp1149061, r := 507586, t := 785979, hrt := by decide, hc1 := Block88832.hc11149061, hpExp := Block88832.hpExp1149061, ht := by decide },
  { original := ⟨89093, by norm_num⟩, p := 1149061, hp := Block88832.hp1149061, r := 856021, t := 743799, hrt := by decide, hc1 := Block88832.hc11149061, hpExp := Block88832.hpExp1149061, ht := by decide },
  { original := ⟨89094, by norm_num⟩, p := 1149131, hp := Block88832.hp1149131, r := 204093, t := 735366, hrt := by decide, hc1 := Block88832.hc11149131, hpExp := Block88832.hpExp1149131, ht := by decide },
  { original := ⟨89095, by norm_num⟩, p := 1149131, hp := Block88832.hp1149131, r := 426591, t := 534785, hrt := by decide, hc1 := Block88832.hc11149131, hpExp := Block88832.hpExp1149131, ht := by decide },
  { original := ⟨89096, by norm_num⟩, p := 1149131, hp := Block88832.hp1149131, r := 1112897, t := 1028111, hrt := by decide, hc1 := Block88832.hc11149131, hpExp := Block88832.hpExp1149131, ht := by decide },
  { original := ⟨89097, by norm_num⟩, p := 1149157, hp := Block88832.hp1149157, r := 931153, t := 848771, hrt := by decide, hc1 := Block88832.hc11149157, hpExp := Block88832.hpExp1149157, ht := by decide },
  { original := ⟨89098, by norm_num⟩, p := 1149163, hp := Block88832.hp1149163, r := 269417, t := 1050843, hrt := by decide, hc1 := Block88832.hc11149163, hpExp := Block88832.hpExp1149163, ht := by decide },
  { original := ⟨89099, by norm_num⟩, p := 1149167, hp := Block88832.hp1149167, r := 950134, t := 428457, hrt := by decide, hc1 := Block88832.hc11149167, hpExp := Block88832.hpExp1149167, ht := by decide },
  { original := ⟨89100, by norm_num⟩, p := 1149191, hp := Block88832.hp1149191, r := 65962, t := 395454, hrt := by decide, hc1 := Block88832.hc11149191, hpExp := Block88832.hpExp1149191, ht := by decide },
  { original := ⟨89101, by norm_num⟩, p := 1149191, hp := Block88832.hp1149191, r := 448683, t := 1143977, hrt := by decide, hc1 := Block88832.hc11149191, hpExp := Block88832.hpExp1149191, ht := by decide },
  { original := ⟨89102, by norm_num⟩, p := 1149191, hp := Block88832.hp1149191, r := 528227, t := 758951, hrt := by decide, hc1 := Block88832.hc11149191, hpExp := Block88832.hpExp1149191, ht := by decide },
  { original := ⟨89103, by norm_num⟩, p := 1149193, hp := Block88832.hp1149193, r := 922074, t := 79850, hrt := by decide, hc1 := Block88832.hc11149193, hpExp := Block88832.hpExp1149193, ht := by decide },
  { original := ⟨89104, by norm_num⟩, p := 1149209, hp := Block88832.hp1149209, r := 164360, t := 913915, hrt := by decide, hc1 := Block88832.hc11149209, hpExp := Block88832.hpExp1149209, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime88832 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert88832 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert88832_original : CertSeq 88832 cert88832 := by intro i; fin_cases i <;> rfl

theorem cert88832_rawRoot (i : Fin 256) : rawEval (cert88832 i).p (cert88832 i).r = 0 := by
  exact cert_rawRoot (cert88832 i)

@[simp] theorem prime88832_absNorm (i : Fin 256) :
    (prime88832 i).asIdeal.absNorm = (cert88832 i).p := by
  simp [prime88832]

@[simp] theorem prime88832_inertiaDeg (i : Fin 256) :
    (prime88832 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime88832]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert88832_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert88832_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88832_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88832_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
