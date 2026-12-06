import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block74496
theorem hp945473 : Nat.Prime 945473 := by norm_num
theorem hc1945473 : (K28Cubic.c1 : ZMod 945473) ≠ 0 := by decide
theorem hpExp945473 : ¬ 945473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945479 : Nat.Prime 945479 := by norm_num
theorem hc1945479 : (K28Cubic.c1 : ZMod 945479) ≠ 0 := by decide
theorem hpExp945479 : ¬ 945479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945547 : Nat.Prime 945547 := by norm_num
theorem hc1945547 : (K28Cubic.c1 : ZMod 945547) ≠ 0 := by decide
theorem hpExp945547 : ¬ 945547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945587 : Nat.Prime 945587 := by norm_num
theorem hc1945587 : (K28Cubic.c1 : ZMod 945587) ≠ 0 := by decide
theorem hpExp945587 : ¬ 945587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945589 : Nat.Prime 945589 := by norm_num
theorem hc1945589 : (K28Cubic.c1 : ZMod 945589) ≠ 0 := by decide
theorem hpExp945589 : ¬ 945589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945629 : Nat.Prime 945629 := by norm_num
theorem hc1945629 : (K28Cubic.c1 : ZMod 945629) ≠ 0 := by decide
theorem hpExp945629 : ¬ 945629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945631 : Nat.Prime 945631 := by norm_num
theorem hc1945631 : (K28Cubic.c1 : ZMod 945631) ≠ 0 := by decide
theorem hpExp945631 : ¬ 945631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945647 : Nat.Prime 945647 := by norm_num
theorem hc1945647 : (K28Cubic.c1 : ZMod 945647) ≠ 0 := by decide
theorem hpExp945647 : ¬ 945647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945671 : Nat.Prime 945671 := by norm_num
theorem hc1945671 : (K28Cubic.c1 : ZMod 945671) ≠ 0 := by decide
theorem hpExp945671 : ¬ 945671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945673 : Nat.Prime 945673 := by norm_num
theorem hc1945673 : (K28Cubic.c1 : ZMod 945673) ≠ 0 := by decide
theorem hpExp945673 : ¬ 945673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945677 : Nat.Prime 945677 := by norm_num
theorem hc1945677 : (K28Cubic.c1 : ZMod 945677) ≠ 0 := by decide
theorem hpExp945677 : ¬ 945677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945701 : Nat.Prime 945701 := by norm_num
theorem hc1945701 : (K28Cubic.c1 : ZMod 945701) ≠ 0 := by decide
theorem hpExp945701 : ¬ 945701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945733 : Nat.Prime 945733 := by norm_num
theorem hc1945733 : (K28Cubic.c1 : ZMod 945733) ≠ 0 := by decide
theorem hpExp945733 : ¬ 945733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945739 : Nat.Prime 945739 := by norm_num
theorem hc1945739 : (K28Cubic.c1 : ZMod 945739) ≠ 0 := by decide
theorem hpExp945739 : ¬ 945739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945767 : Nat.Prime 945767 := by norm_num
theorem hc1945767 : (K28Cubic.c1 : ZMod 945767) ≠ 0 := by decide
theorem hpExp945767 : ¬ 945767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945787 : Nat.Prime 945787 := by norm_num
theorem hc1945787 : (K28Cubic.c1 : ZMod 945787) ≠ 0 := by decide
theorem hpExp945787 : ¬ 945787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945799 : Nat.Prime 945799 := by norm_num
theorem hc1945799 : (K28Cubic.c1 : ZMod 945799) ≠ 0 := by decide
theorem hpExp945799 : ¬ 945799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945809 : Nat.Prime 945809 := by norm_num
theorem hc1945809 : (K28Cubic.c1 : ZMod 945809) ≠ 0 := by decide
theorem hpExp945809 : ¬ 945809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945817 : Nat.Prime 945817 := by norm_num
theorem hc1945817 : (K28Cubic.c1 : ZMod 945817) ≠ 0 := by decide
theorem hpExp945817 : ¬ 945817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945823 : Nat.Prime 945823 := by norm_num
theorem hc1945823 : (K28Cubic.c1 : ZMod 945823) ≠ 0 := by decide
theorem hpExp945823 : ¬ 945823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945851 : Nat.Prime 945851 := by norm_num
theorem hc1945851 : (K28Cubic.c1 : ZMod 945851) ≠ 0 := by decide
theorem hpExp945851 : ¬ 945851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945881 : Nat.Prime 945881 := by norm_num
theorem hc1945881 : (K28Cubic.c1 : ZMod 945881) ≠ 0 := by decide
theorem hpExp945881 : ¬ 945881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945887 : Nat.Prime 945887 := by norm_num
theorem hc1945887 : (K28Cubic.c1 : ZMod 945887) ≠ 0 := by decide
theorem hpExp945887 : ¬ 945887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945899 : Nat.Prime 945899 := by norm_num
theorem hc1945899 : (K28Cubic.c1 : ZMod 945899) ≠ 0 := by decide
theorem hpExp945899 : ¬ 945899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945907 : Nat.Prime 945907 := by norm_num
theorem hc1945907 : (K28Cubic.c1 : ZMod 945907) ≠ 0 := by decide
theorem hpExp945907 : ¬ 945907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945929 : Nat.Prime 945929 := by norm_num
theorem hc1945929 : (K28Cubic.c1 : ZMod 945929) ≠ 0 := by decide
theorem hpExp945929 : ¬ 945929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945937 : Nat.Prime 945937 := by norm_num
theorem hc1945937 : (K28Cubic.c1 : ZMod 945937) ≠ 0 := by decide
theorem hpExp945937 : ¬ 945937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945941 : Nat.Prime 945941 := by norm_num
theorem hc1945941 : (K28Cubic.c1 : ZMod 945941) ≠ 0 := by decide
theorem hpExp945941 : ¬ 945941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945943 : Nat.Prime 945943 := by norm_num
theorem hc1945943 : (K28Cubic.c1 : ZMod 945943) ≠ 0 := by decide
theorem hpExp945943 : ¬ 945943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945949 : Nat.Prime 945949 := by norm_num
theorem hc1945949 : (K28Cubic.c1 : ZMod 945949) ≠ 0 := by decide
theorem hpExp945949 : ¬ 945949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945983 : Nat.Prime 945983 := by norm_num
theorem hc1945983 : (K28Cubic.c1 : ZMod 945983) ≠ 0 := by decide
theorem hpExp945983 : ¬ 945983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946031 : Nat.Prime 946031 := by norm_num
theorem hc1946031 : (K28Cubic.c1 : ZMod 946031) ≠ 0 := by decide
theorem hpExp946031 : ¬ 946031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946037 : Nat.Prime 946037 := by norm_num
theorem hc1946037 : (K28Cubic.c1 : ZMod 946037) ≠ 0 := by decide
theorem hpExp946037 : ¬ 946037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946079 : Nat.Prime 946079 := by norm_num
theorem hc1946079 : (K28Cubic.c1 : ZMod 946079) ≠ 0 := by decide
theorem hpExp946079 : ¬ 946079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946081 : Nat.Prime 946081 := by norm_num
theorem hc1946081 : (K28Cubic.c1 : ZMod 946081) ≠ 0 := by decide
theorem hpExp946081 : ¬ 946081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946091 : Nat.Prime 946091 := by norm_num
theorem hc1946091 : (K28Cubic.c1 : ZMod 946091) ≠ 0 := by decide
theorem hpExp946091 : ¬ 946091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946109 : Nat.Prime 946109 := by norm_num
theorem hc1946109 : (K28Cubic.c1 : ZMod 946109) ≠ 0 := by decide
theorem hpExp946109 : ¬ 946109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946111 : Nat.Prime 946111 := by norm_num
theorem hc1946111 : (K28Cubic.c1 : ZMod 946111) ≠ 0 := by decide
theorem hpExp946111 : ¬ 946111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946123 : Nat.Prime 946123 := by norm_num
theorem hc1946123 : (K28Cubic.c1 : ZMod 946123) ≠ 0 := by decide
theorem hpExp946123 : ¬ 946123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946133 : Nat.Prime 946133 := by norm_num
theorem hc1946133 : (K28Cubic.c1 : ZMod 946133) ≠ 0 := by decide
theorem hpExp946133 : ¬ 946133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946193 : Nat.Prime 946193 := by norm_num
theorem hc1946193 : (K28Cubic.c1 : ZMod 946193) ≠ 0 := by decide
theorem hpExp946193 : ¬ 946193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946223 : Nat.Prime 946223 := by norm_num
theorem hc1946223 : (K28Cubic.c1 : ZMod 946223) ≠ 0 := by decide
theorem hpExp946223 : ¬ 946223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946273 : Nat.Prime 946273 := by norm_num
theorem hc1946273 : (K28Cubic.c1 : ZMod 946273) ≠ 0 := by decide
theorem hpExp946273 : ¬ 946273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946291 : Nat.Prime 946291 := by norm_num
theorem hc1946291 : (K28Cubic.c1 : ZMod 946291) ≠ 0 := by decide
theorem hpExp946291 : ¬ 946291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946307 : Nat.Prime 946307 := by norm_num
theorem hc1946307 : (K28Cubic.c1 : ZMod 946307) ≠ 0 := by decide
theorem hpExp946307 : ¬ 946307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946327 : Nat.Prime 946327 := by norm_num
theorem hc1946327 : (K28Cubic.c1 : ZMod 946327) ≠ 0 := by decide
theorem hpExp946327 : ¬ 946327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946367 : Nat.Prime 946367 := by norm_num
theorem hc1946367 : (K28Cubic.c1 : ZMod 946367) ≠ 0 := by decide
theorem hpExp946367 : ¬ 946367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946369 : Nat.Prime 946369 := by norm_num
theorem hc1946369 : (K28Cubic.c1 : ZMod 946369) ≠ 0 := by decide
theorem hpExp946369 : ¬ 946369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946397 : Nat.Prime 946397 := by norm_num
theorem hc1946397 : (K28Cubic.c1 : ZMod 946397) ≠ 0 := by decide
theorem hpExp946397 : ¬ 946397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946417 : Nat.Prime 946417 := by norm_num
theorem hc1946417 : (K28Cubic.c1 : ZMod 946417) ≠ 0 := by decide
theorem hpExp946417 : ¬ 946417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946453 : Nat.Prime 946453 := by norm_num
theorem hc1946453 : (K28Cubic.c1 : ZMod 946453) ≠ 0 := by decide
theorem hpExp946453 : ¬ 946453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946469 : Nat.Prime 946469 := by norm_num
theorem hc1946469 : (K28Cubic.c1 : ZMod 946469) ≠ 0 := by decide
theorem hpExp946469 : ¬ 946469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946487 : Nat.Prime 946487 := by norm_num
theorem hc1946487 : (K28Cubic.c1 : ZMod 946487) ≠ 0 := by decide
theorem hpExp946487 : ¬ 946487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946489 : Nat.Prime 946489 := by norm_num
theorem hc1946489 : (K28Cubic.c1 : ZMod 946489) ≠ 0 := by decide
theorem hpExp946489 : ¬ 946489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946511 : Nat.Prime 946511 := by norm_num
theorem hc1946511 : (K28Cubic.c1 : ZMod 946511) ≠ 0 := by decide
theorem hpExp946511 : ¬ 946511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946513 : Nat.Prime 946513 := by norm_num
theorem hc1946513 : (K28Cubic.c1 : ZMod 946513) ≠ 0 := by decide
theorem hpExp946513 : ¬ 946513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946669 : Nat.Prime 946669 := by norm_num
theorem hc1946669 : (K28Cubic.c1 : ZMod 946669) ≠ 0 := by decide
theorem hpExp946669 : ¬ 946669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946697 : Nat.Prime 946697 := by norm_num
theorem hc1946697 : (K28Cubic.c1 : ZMod 946697) ≠ 0 := by decide
theorem hpExp946697 : ¬ 946697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946727 : Nat.Prime 946727 := by norm_num
theorem hc1946727 : (K28Cubic.c1 : ZMod 946727) ≠ 0 := by decide
theorem hpExp946727 : ¬ 946727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946733 : Nat.Prime 946733 := by norm_num
theorem hc1946733 : (K28Cubic.c1 : ZMod 946733) ≠ 0 := by decide
theorem hpExp946733 : ¬ 946733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946753 : Nat.Prime 946753 := by norm_num
theorem hc1946753 : (K28Cubic.c1 : ZMod 946753) ≠ 0 := by decide
theorem hpExp946753 : ¬ 946753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946769 : Nat.Prime 946769 := by norm_num
theorem hc1946769 : (K28Cubic.c1 : ZMod 946769) ≠ 0 := by decide
theorem hpExp946769 : ¬ 946769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946783 : Nat.Prime 946783 := by norm_num
theorem hc1946783 : (K28Cubic.c1 : ZMod 946783) ≠ 0 := by decide
theorem hpExp946783 : ¬ 946783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946801 : Nat.Prime 946801 := by norm_num
theorem hc1946801 : (K28Cubic.c1 : ZMod 946801) ≠ 0 := by decide
theorem hpExp946801 : ¬ 946801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946819 : Nat.Prime 946819 := by norm_num
theorem hc1946819 : (K28Cubic.c1 : ZMod 946819) ≠ 0 := by decide
theorem hpExp946819 : ¬ 946819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946853 : Nat.Prime 946853 := by norm_num
theorem hc1946853 : (K28Cubic.c1 : ZMod 946853) ≠ 0 := by decide
theorem hpExp946853 : ¬ 946853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946859 : Nat.Prime 946859 := by norm_num
theorem hc1946859 : (K28Cubic.c1 : ZMod 946859) ≠ 0 := by decide
theorem hpExp946859 : ¬ 946859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946861 : Nat.Prime 946861 := by norm_num
theorem hc1946861 : (K28Cubic.c1 : ZMod 946861) ≠ 0 := by decide
theorem hpExp946861 : ¬ 946861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946877 : Nat.Prime 946877 := by norm_num
theorem hc1946877 : (K28Cubic.c1 : ZMod 946877) ≠ 0 := by decide
theorem hpExp946877 : ¬ 946877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946901 : Nat.Prime 946901 := by norm_num
theorem hc1946901 : (K28Cubic.c1 : ZMod 946901) ≠ 0 := by decide
theorem hpExp946901 : ¬ 946901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946943 : Nat.Prime 946943 := by norm_num
theorem hc1946943 : (K28Cubic.c1 : ZMod 946943) ≠ 0 := by decide
theorem hpExp946943 : ¬ 946943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946949 : Nat.Prime 946949 := by norm_num
theorem hc1946949 : (K28Cubic.c1 : ZMod 946949) ≠ 0 := by decide
theorem hpExp946949 : ¬ 946949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946969 : Nat.Prime 946969 := by norm_num
theorem hc1946969 : (K28Cubic.c1 : ZMod 946969) ≠ 0 := by decide
theorem hpExp946969 : ¬ 946969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946987 : Nat.Prime 946987 := by norm_num
theorem hc1946987 : (K28Cubic.c1 : ZMod 946987) ≠ 0 := by decide
theorem hpExp946987 : ¬ 946987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp946993 : Nat.Prime 946993 := by norm_num
theorem hc1946993 : (K28Cubic.c1 : ZMod 946993) ≠ 0 := by decide
theorem hpExp946993 : ¬ 946993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 946993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947033 : Nat.Prime 947033 := by norm_num
theorem hc1947033 : (K28Cubic.c1 : ZMod 947033) ≠ 0 := by decide
theorem hpExp947033 : ¬ 947033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947119 : Nat.Prime 947119 := by norm_num
theorem hc1947119 : (K28Cubic.c1 : ZMod 947119) ≠ 0 := by decide
theorem hpExp947119 : ¬ 947119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947129 : Nat.Prime 947129 := by norm_num
theorem hc1947129 : (K28Cubic.c1 : ZMod 947129) ≠ 0 := by decide
theorem hpExp947129 : ¬ 947129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947137 : Nat.Prime 947137 := by norm_num
theorem hc1947137 : (K28Cubic.c1 : ZMod 947137) ≠ 0 := by decide
theorem hpExp947137 : ¬ 947137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947171 : Nat.Prime 947171 := by norm_num
theorem hc1947171 : (K28Cubic.c1 : ZMod 947171) ≠ 0 := by decide
theorem hpExp947171 : ¬ 947171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947183 : Nat.Prime 947183 := by norm_num
theorem hc1947183 : (K28Cubic.c1 : ZMod 947183) ≠ 0 := by decide
theorem hpExp947183 : ¬ 947183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947197 : Nat.Prime 947197 := by norm_num
theorem hc1947197 : (K28Cubic.c1 : ZMod 947197) ≠ 0 := by decide
theorem hpExp947197 : ¬ 947197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947203 : Nat.Prime 947203 := by norm_num
theorem hc1947203 : (K28Cubic.c1 : ZMod 947203) ≠ 0 := by decide
theorem hpExp947203 : ¬ 947203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947239 : Nat.Prime 947239 := by norm_num
theorem hc1947239 : (K28Cubic.c1 : ZMod 947239) ≠ 0 := by decide
theorem hpExp947239 : ¬ 947239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947263 : Nat.Prime 947263 := by norm_num
theorem hc1947263 : (K28Cubic.c1 : ZMod 947263) ≠ 0 := by decide
theorem hpExp947263 : ¬ 947263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947299 : Nat.Prime 947299 := by norm_num
theorem hc1947299 : (K28Cubic.c1 : ZMod 947299) ≠ 0 := by decide
theorem hpExp947299 : ¬ 947299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947327 : Nat.Prime 947327 := by norm_num
theorem hc1947327 : (K28Cubic.c1 : ZMod 947327) ≠ 0 := by decide
theorem hpExp947327 : ¬ 947327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947351 : Nat.Prime 947351 := by norm_num
theorem hc1947351 : (K28Cubic.c1 : ZMod 947351) ≠ 0 := by decide
theorem hpExp947351 : ¬ 947351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947357 : Nat.Prime 947357 := by norm_num
theorem hc1947357 : (K28Cubic.c1 : ZMod 947357) ≠ 0 := by decide
theorem hpExp947357 : ¬ 947357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947369 : Nat.Prime 947369 := by norm_num
theorem hc1947369 : (K28Cubic.c1 : ZMod 947369) ≠ 0 := by decide
theorem hpExp947369 : ¬ 947369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947377 : Nat.Prime 947377 := by norm_num
theorem hc1947377 : (K28Cubic.c1 : ZMod 947377) ≠ 0 := by decide
theorem hpExp947377 : ¬ 947377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947381 : Nat.Prime 947381 := by norm_num
theorem hc1947381 : (K28Cubic.c1 : ZMod 947381) ≠ 0 := by decide
theorem hpExp947381 : ¬ 947381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947407 : Nat.Prime 947407 := by norm_num
theorem hc1947407 : (K28Cubic.c1 : ZMod 947407) ≠ 0 := by decide
theorem hpExp947407 : ¬ 947407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947423 : Nat.Prime 947423 := by norm_num
theorem hc1947423 : (K28Cubic.c1 : ZMod 947423) ≠ 0 := by decide
theorem hpExp947423 : ¬ 947423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947431 : Nat.Prime 947431 := by norm_num
theorem hc1947431 : (K28Cubic.c1 : ZMod 947431) ≠ 0 := by decide
theorem hpExp947431 : ¬ 947431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947483 : Nat.Prime 947483 := by norm_num
theorem hc1947483 : (K28Cubic.c1 : ZMod 947483) ≠ 0 := by decide
theorem hpExp947483 : ¬ 947483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947501 : Nat.Prime 947501 := by norm_num
theorem hc1947501 : (K28Cubic.c1 : ZMod 947501) ≠ 0 := by decide
theorem hpExp947501 : ¬ 947501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947509 : Nat.Prime 947509 := by norm_num
theorem hc1947509 : (K28Cubic.c1 : ZMod 947509) ≠ 0 := by decide
theorem hpExp947509 : ¬ 947509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947539 : Nat.Prime 947539 := by norm_num
theorem hc1947539 : (K28Cubic.c1 : ZMod 947539) ≠ 0 := by decide
theorem hpExp947539 : ¬ 947539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947579 : Nat.Prime 947579 := by norm_num
theorem hc1947579 : (K28Cubic.c1 : ZMod 947579) ≠ 0 := by decide
theorem hpExp947579 : ¬ 947579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947603 : Nat.Prime 947603 := by norm_num
theorem hc1947603 : (K28Cubic.c1 : ZMod 947603) ≠ 0 := by decide
theorem hpExp947603 : ¬ 947603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947621 : Nat.Prime 947621 := by norm_num
theorem hc1947621 : (K28Cubic.c1 : ZMod 947621) ≠ 0 := by decide
theorem hpExp947621 : ¬ 947621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947641 : Nat.Prime 947641 := by norm_num
theorem hc1947641 : (K28Cubic.c1 : ZMod 947641) ≠ 0 := by decide
theorem hpExp947641 : ¬ 947641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947647 : Nat.Prime 947647 := by norm_num
theorem hc1947647 : (K28Cubic.c1 : ZMod 947647) ≠ 0 := by decide
theorem hpExp947647 : ¬ 947647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947659 : Nat.Prime 947659 := by norm_num
theorem hc1947659 : (K28Cubic.c1 : ZMod 947659) ≠ 0 := by decide
theorem hpExp947659 : ¬ 947659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947707 : Nat.Prime 947707 := by norm_num
theorem hc1947707 : (K28Cubic.c1 : ZMod 947707) ≠ 0 := by decide
theorem hpExp947707 : ¬ 947707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947711 : Nat.Prime 947711 := by norm_num
theorem hc1947711 : (K28Cubic.c1 : ZMod 947711) ≠ 0 := by decide
theorem hpExp947711 : ¬ 947711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947719 : Nat.Prime 947719 := by norm_num
theorem hc1947719 : (K28Cubic.c1 : ZMod 947719) ≠ 0 := by decide
theorem hpExp947719 : ¬ 947719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947729 : Nat.Prime 947729 := by norm_num
theorem hc1947729 : (K28Cubic.c1 : ZMod 947729) ≠ 0 := by decide
theorem hpExp947729 : ¬ 947729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947741 : Nat.Prime 947741 := by norm_num
theorem hc1947741 : (K28Cubic.c1 : ZMod 947741) ≠ 0 := by decide
theorem hpExp947741 : ¬ 947741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947743 : Nat.Prime 947743 := by norm_num
theorem hc1947743 : (K28Cubic.c1 : ZMod 947743) ≠ 0 := by decide
theorem hpExp947743 : ¬ 947743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947747 : Nat.Prime 947747 := by norm_num
theorem hc1947747 : (K28Cubic.c1 : ZMod 947747) ≠ 0 := by decide
theorem hpExp947747 : ¬ 947747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947753 : Nat.Prime 947753 := by norm_num
theorem hc1947753 : (K28Cubic.c1 : ZMod 947753) ≠ 0 := by decide
theorem hpExp947753 : ¬ 947753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947773 : Nat.Prime 947773 := by norm_num
theorem hc1947773 : (K28Cubic.c1 : ZMod 947773) ≠ 0 := by decide
theorem hpExp947773 : ¬ 947773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947803 : Nat.Prime 947803 := by norm_num
theorem hc1947803 : (K28Cubic.c1 : ZMod 947803) ≠ 0 := by decide
theorem hpExp947803 : ¬ 947803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947851 : Nat.Prime 947851 := by norm_num
theorem hc1947851 : (K28Cubic.c1 : ZMod 947851) ≠ 0 := by decide
theorem hpExp947851 : ¬ 947851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947861 : Nat.Prime 947861 := by norm_num
theorem hc1947861 : (K28Cubic.c1 : ZMod 947861) ≠ 0 := by decide
theorem hpExp947861 : ¬ 947861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947927 : Nat.Prime 947927 := by norm_num
theorem hc1947927 : (K28Cubic.c1 : ZMod 947927) ≠ 0 := by decide
theorem hpExp947927 : ¬ 947927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947959 : Nat.Prime 947959 := by norm_num
theorem hc1947959 : (K28Cubic.c1 : ZMod 947959) ≠ 0 := by decide
theorem hpExp947959 : ¬ 947959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp947987 : Nat.Prime 947987 := by norm_num
theorem hc1947987 : (K28Cubic.c1 : ZMod 947987) ≠ 0 := by decide
theorem hpExp947987 : ¬ 947987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948007 : Nat.Prime 948007 := by norm_num
theorem hc1948007 : (K28Cubic.c1 : ZMod 948007) ≠ 0 := by decide
theorem hpExp948007 : ¬ 948007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948019 : Nat.Prime 948019 := by norm_num
theorem hc1948019 : (K28Cubic.c1 : ZMod 948019) ≠ 0 := by decide
theorem hpExp948019 : ¬ 948019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948049 : Nat.Prime 948049 := by norm_num
theorem hc1948049 : (K28Cubic.c1 : ZMod 948049) ≠ 0 := by decide
theorem hpExp948049 : ¬ 948049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948053 : Nat.Prime 948053 := by norm_num
theorem hc1948053 : (K28Cubic.c1 : ZMod 948053) ≠ 0 := by decide
theorem hpExp948053 : ¬ 948053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948067 : Nat.Prime 948067 := by norm_num
theorem hc1948067 : (K28Cubic.c1 : ZMod 948067) ≠ 0 := by decide
theorem hpExp948067 : ¬ 948067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948139 : Nat.Prime 948139 := by norm_num
theorem hc1948139 : (K28Cubic.c1 : ZMod 948139) ≠ 0 := by decide
theorem hpExp948139 : ¬ 948139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948169 : Nat.Prime 948169 := by norm_num
theorem hc1948169 : (K28Cubic.c1 : ZMod 948169) ≠ 0 := by decide
theorem hpExp948169 : ¬ 948169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948187 : Nat.Prime 948187 := by norm_num
theorem hc1948187 : (K28Cubic.c1 : ZMod 948187) ≠ 0 := by decide
theorem hpExp948187 : ¬ 948187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948247 : Nat.Prime 948247 := by norm_num
theorem hc1948247 : (K28Cubic.c1 : ZMod 948247) ≠ 0 := by decide
theorem hpExp948247 : ¬ 948247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948253 : Nat.Prime 948253 := by norm_num
theorem hc1948253 : (K28Cubic.c1 : ZMod 948253) ≠ 0 := by decide
theorem hpExp948253 : ¬ 948253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948263 : Nat.Prime 948263 := by norm_num
theorem hc1948263 : (K28Cubic.c1 : ZMod 948263) ≠ 0 := by decide
theorem hpExp948263 : ¬ 948263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948293 : Nat.Prime 948293 := by norm_num
theorem hc1948293 : (K28Cubic.c1 : ZMod 948293) ≠ 0 := by decide
theorem hpExp948293 : ¬ 948293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948317 : Nat.Prime 948317 := by norm_num
theorem hc1948317 : (K28Cubic.c1 : ZMod 948317) ≠ 0 := by decide
theorem hpExp948317 : ¬ 948317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948331 : Nat.Prime 948331 := by norm_num
theorem hc1948331 : (K28Cubic.c1 : ZMod 948331) ≠ 0 := by decide
theorem hpExp948331 : ¬ 948331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948349 : Nat.Prime 948349 := by norm_num
theorem hc1948349 : (K28Cubic.c1 : ZMod 948349) ≠ 0 := by decide
theorem hpExp948349 : ¬ 948349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948377 : Nat.Prime 948377 := by norm_num
theorem hc1948377 : (K28Cubic.c1 : ZMod 948377) ≠ 0 := by decide
theorem hpExp948377 : ¬ 948377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948403 : Nat.Prime 948403 := by norm_num
theorem hc1948403 : (K28Cubic.c1 : ZMod 948403) ≠ 0 := by decide
theorem hpExp948403 : ¬ 948403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948427 : Nat.Prime 948427 := by norm_num
theorem hc1948427 : (K28Cubic.c1 : ZMod 948427) ≠ 0 := by decide
theorem hpExp948427 : ¬ 948427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948443 : Nat.Prime 948443 := by norm_num
theorem hc1948443 : (K28Cubic.c1 : ZMod 948443) ≠ 0 := by decide
theorem hpExp948443 : ¬ 948443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948449 : Nat.Prime 948449 := by norm_num
theorem hc1948449 : (K28Cubic.c1 : ZMod 948449) ≠ 0 := by decide
theorem hpExp948449 : ¬ 948449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948547 : Nat.Prime 948547 := by norm_num
theorem hc1948547 : (K28Cubic.c1 : ZMod 948547) ≠ 0 := by decide
theorem hpExp948547 : ¬ 948547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948551 : Nat.Prime 948551 := by norm_num
theorem hc1948551 : (K28Cubic.c1 : ZMod 948551) ≠ 0 := by decide
theorem hpExp948551 : ¬ 948551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948557 : Nat.Prime 948557 := by norm_num
theorem hc1948557 : (K28Cubic.c1 : ZMod 948557) ≠ 0 := by decide
theorem hpExp948557 : ¬ 948557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948581 : Nat.Prime 948581 := by norm_num
theorem hc1948581 : (K28Cubic.c1 : ZMod 948581) ≠ 0 := by decide
theorem hpExp948581 : ¬ 948581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948593 : Nat.Prime 948593 := by norm_num
theorem hc1948593 : (K28Cubic.c1 : ZMod 948593) ≠ 0 := by decide
theorem hpExp948593 : ¬ 948593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948659 : Nat.Prime 948659 := by norm_num
theorem hc1948659 : (K28Cubic.c1 : ZMod 948659) ≠ 0 := by decide
theorem hpExp948659 : ¬ 948659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948671 : Nat.Prime 948671 := by norm_num
theorem hc1948671 : (K28Cubic.c1 : ZMod 948671) ≠ 0 := by decide
theorem hpExp948671 : ¬ 948671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948707 : Nat.Prime 948707 := by norm_num
theorem hc1948707 : (K28Cubic.c1 : ZMod 948707) ≠ 0 := by decide
theorem hpExp948707 : ¬ 948707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948721 : Nat.Prime 948721 := by norm_num
theorem hc1948721 : (K28Cubic.c1 : ZMod 948721) ≠ 0 := by decide
theorem hpExp948721 : ¬ 948721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948797 : Nat.Prime 948797 := by norm_num
theorem hc1948797 : (K28Cubic.c1 : ZMod 948797) ≠ 0 := by decide
theorem hpExp948797 : ¬ 948797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948799 : Nat.Prime 948799 := by norm_num
theorem hc1948799 : (K28Cubic.c1 : ZMod 948799) ≠ 0 := by decide
theorem hpExp948799 : ¬ 948799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948847 : Nat.Prime 948847 := by norm_num
theorem hc1948847 : (K28Cubic.c1 : ZMod 948847) ≠ 0 := by decide
theorem hpExp948847 : ¬ 948847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948887 : Nat.Prime 948887 := by norm_num
theorem hc1948887 : (K28Cubic.c1 : ZMod 948887) ≠ 0 := by decide
theorem hpExp948887 : ¬ 948887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948901 : Nat.Prime 948901 := by norm_num
theorem hc1948901 : (K28Cubic.c1 : ZMod 948901) ≠ 0 := by decide
theorem hpExp948901 : ¬ 948901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948907 : Nat.Prime 948907 := by norm_num
theorem hc1948907 : (K28Cubic.c1 : ZMod 948907) ≠ 0 := by decide
theorem hpExp948907 : ¬ 948907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948929 : Nat.Prime 948929 := by norm_num
theorem hc1948929 : (K28Cubic.c1 : ZMod 948929) ≠ 0 := by decide
theorem hpExp948929 : ¬ 948929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948943 : Nat.Prime 948943 := by norm_num
theorem hc1948943 : (K28Cubic.c1 : ZMod 948943) ≠ 0 := by decide
theorem hpExp948943 : ¬ 948943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948971 : Nat.Prime 948971 := by norm_num
theorem hc1948971 : (K28Cubic.c1 : ZMod 948971) ≠ 0 := by decide
theorem hpExp948971 : ¬ 948971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp948973 : Nat.Prime 948973 := by norm_num
theorem hc1948973 : (K28Cubic.c1 : ZMod 948973) ≠ 0 := by decide
theorem hpExp948973 : ¬ 948973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 948973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949001 : Nat.Prime 949001 := by norm_num
theorem hc1949001 : (K28Cubic.c1 : ZMod 949001) ≠ 0 := by decide
theorem hpExp949001 : ¬ 949001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949019 : Nat.Prime 949019 := by norm_num
theorem hc1949019 : (K28Cubic.c1 : ZMod 949019) ≠ 0 := by decide
theorem hpExp949019 : ¬ 949019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949021 : Nat.Prime 949021 := by norm_num
theorem hc1949021 : (K28Cubic.c1 : ZMod 949021) ≠ 0 := by decide
theorem hpExp949021 : ¬ 949021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949033 : Nat.Prime 949033 := by norm_num
theorem hc1949033 : (K28Cubic.c1 : ZMod 949033) ≠ 0 := by decide
theorem hpExp949033 : ¬ 949033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949037 : Nat.Prime 949037 := by norm_num
theorem hc1949037 : (K28Cubic.c1 : ZMod 949037) ≠ 0 := by decide
theorem hpExp949037 : ¬ 949037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949111 : Nat.Prime 949111 := by norm_num
theorem hc1949111 : (K28Cubic.c1 : ZMod 949111) ≠ 0 := by decide
theorem hpExp949111 : ¬ 949111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949121 : Nat.Prime 949121 := by norm_num
theorem hc1949121 : (K28Cubic.c1 : ZMod 949121) ≠ 0 := by decide
theorem hpExp949121 : ¬ 949121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949147 : Nat.Prime 949147 := by norm_num
theorem hc1949147 : (K28Cubic.c1 : ZMod 949147) ≠ 0 := by decide
theorem hpExp949147 : ¬ 949147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949153 : Nat.Prime 949153 := by norm_num
theorem hc1949153 : (K28Cubic.c1 : ZMod 949153) ≠ 0 := by decide
theorem hpExp949153 : ¬ 949153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949171 : Nat.Prime 949171 := by norm_num
theorem hc1949171 : (K28Cubic.c1 : ZMod 949171) ≠ 0 := by decide
theorem hpExp949171 : ¬ 949171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949211 : Nat.Prime 949211 := by norm_num
theorem hc1949211 : (K28Cubic.c1 : ZMod 949211) ≠ 0 := by decide
theorem hpExp949211 : ¬ 949211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949213 : Nat.Prime 949213 := by norm_num
theorem hc1949213 : (K28Cubic.c1 : ZMod 949213) ≠ 0 := by decide
theorem hpExp949213 : ¬ 949213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949241 : Nat.Prime 949241 := by norm_num
theorem hc1949241 : (K28Cubic.c1 : ZMod 949241) ≠ 0 := by decide
theorem hpExp949241 : ¬ 949241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949261 : Nat.Prime 949261 := by norm_num
theorem hc1949261 : (K28Cubic.c1 : ZMod 949261) ≠ 0 := by decide
theorem hpExp949261 : ¬ 949261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949381 : Nat.Prime 949381 := by norm_num
theorem hc1949381 : (K28Cubic.c1 : ZMod 949381) ≠ 0 := by decide
theorem hpExp949381 : ¬ 949381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949387 : Nat.Prime 949387 := by norm_num
theorem hc1949387 : (K28Cubic.c1 : ZMod 949387) ≠ 0 := by decide
theorem hpExp949387 : ¬ 949387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949391 : Nat.Prime 949391 := by norm_num
theorem hc1949391 : (K28Cubic.c1 : ZMod 949391) ≠ 0 := by decide
theorem hpExp949391 : ¬ 949391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949409 : Nat.Prime 949409 := by norm_num
theorem hc1949409 : (K28Cubic.c1 : ZMod 949409) ≠ 0 := by decide
theorem hpExp949409 : ¬ 949409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949423 : Nat.Prime 949423 := by norm_num
theorem hc1949423 : (K28Cubic.c1 : ZMod 949423) ≠ 0 := by decide
theorem hpExp949423 : ¬ 949423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block74496

/-- Raw-root certificates 74496 through 74751; original columns are stored explicitly. -/
def cert74496 : Fin 256 → RootCert := ![
  { original := ⟨74513, by norm_num⟩, p := 945473, hp := Block74496.hp945473, r := 395156, t := 793194, hrt := by decide, hc1 := Block74496.hc1945473, hpExp := Block74496.hpExp945473, ht := by decide },
  { original := ⟨74514, by norm_num⟩, p := 945479, hp := Block74496.hp945479, r := 913646, t := 315420, hrt := by decide, hc1 := Block74496.hc1945479, hpExp := Block74496.hpExp945479, ht := by decide },
  { original := ⟨74515, by norm_num⟩, p := 945547, hp := Block74496.hp945547, r := 506253, t := 419573, hrt := by decide, hc1 := Block74496.hc1945547, hpExp := Block74496.hpExp945547, ht := by decide },
  { original := ⟨74516, by norm_num⟩, p := 945587, hp := Block74496.hp945587, r := 402364, t := 311241, hrt := by decide, hc1 := Block74496.hc1945587, hpExp := Block74496.hpExp945587, ht := by decide },
  { original := ⟨74517, by norm_num⟩, p := 945589, hp := Block74496.hp945589, r := 140675, t := 568803, hrt := by decide, hc1 := Block74496.hc1945589, hpExp := Block74496.hpExp945589, ht := by decide },
  { original := ⟨74518, by norm_num⟩, p := 945629, hp := Block74496.hp945629, r := 793900, t := 413865, hrt := by decide, hc1 := Block74496.hc1945629, hpExp := Block74496.hpExp945629, ht := by decide },
  { original := ⟨74519, by norm_num⟩, p := 945631, hp := Block74496.hp945631, r := 184971, t := 754698, hrt := by decide, hc1 := Block74496.hc1945631, hpExp := Block74496.hpExp945631, ht := by decide },
  { original := ⟨74520, by norm_num⟩, p := 945647, hp := Block74496.hp945647, r := 624152, t := 515228, hrt := by decide, hc1 := Block74496.hc1945647, hpExp := Block74496.hpExp945647, ht := by decide },
  { original := ⟨74521, by norm_num⟩, p := 945671, hp := Block74496.hp945671, r := 765635, t := 806685, hrt := by decide, hc1 := Block74496.hc1945671, hpExp := Block74496.hpExp945671, ht := by decide },
  { original := ⟨74522, by norm_num⟩, p := 945673, hp := Block74496.hp945673, r := 314083, t := 252332, hrt := by decide, hc1 := Block74496.hc1945673, hpExp := Block74496.hpExp945673, ht := by decide },
  { original := ⟨74523, by norm_num⟩, p := 945673, hp := Block74496.hp945673, r := 869387, t := 406228, hrt := by decide, hc1 := Block74496.hc1945673, hpExp := Block74496.hpExp945673, ht := by decide },
  { original := ⟨74524, by norm_num⟩, p := 945673, hp := Block74496.hp945673, r := 887226, t := 287113, hrt := by decide, hc1 := Block74496.hc1945673, hpExp := Block74496.hpExp945673, ht := by decide },
  { original := ⟨74525, by norm_num⟩, p := 945677, hp := Block74496.hp945677, r := 21107, t := 852769, hrt := by decide, hc1 := Block74496.hc1945677, hpExp := Block74496.hpExp945677, ht := by decide },
  { original := ⟨74526, by norm_num⟩, p := 945677, hp := Block74496.hp945677, r := 276852, t := 366013, hrt := by decide, hc1 := Block74496.hc1945677, hpExp := Block74496.hpExp945677, ht := by decide },
  { original := ⟨74527, by norm_num⟩, p := 945677, hp := Block74496.hp945677, r := 763905, t := 672572, hrt := by decide, hc1 := Block74496.hc1945677, hpExp := Block74496.hpExp945677, ht := by decide },
  { original := ⟨74528, by norm_num⟩, p := 945701, hp := Block74496.hp945701, r := 574934, t := 105787, hrt := by decide, hc1 := Block74496.hc1945701, hpExp := Block74496.hpExp945701, ht := by decide },
  { original := ⟨74529, by norm_num⟩, p := 945733, hp := Block74496.hp945733, r := 710624, t := 142862, hrt := by decide, hc1 := Block74496.hc1945733, hpExp := Block74496.hpExp945733, ht := by decide },
  { original := ⟨74530, by norm_num⟩, p := 945739, hp := Block74496.hp945739, r := 611052, t := 72266, hrt := by decide, hc1 := Block74496.hc1945739, hpExp := Block74496.hpExp945739, ht := by decide },
  { original := ⟨74531, by norm_num⟩, p := 945767, hp := Block74496.hp945767, r := 689664, t := 600561, hrt := by decide, hc1 := Block74496.hc1945767, hpExp := Block74496.hpExp945767, ht := by decide },
  { original := ⟨74532, by norm_num⟩, p := 945787, hp := Block74496.hp945787, r := 505365, t := 283854, hrt := by decide, hc1 := Block74496.hc1945787, hpExp := Block74496.hpExp945787, ht := by decide },
  { original := ⟨74533, by norm_num⟩, p := 945799, hp := Block74496.hp945799, r := 530845, t := 908249, hrt := by decide, hc1 := Block74496.hc1945799, hpExp := Block74496.hpExp945799, ht := by decide },
  { original := ⟨74534, by norm_num⟩, p := 945809, hp := Block74496.hp945809, r := 498982, t := 71623, hrt := by decide, hc1 := Block74496.hc1945809, hpExp := Block74496.hpExp945809, ht := by decide },
  { original := ⟨74535, by norm_num⟩, p := 945817, hp := Block74496.hp945817, r := 116352, t := 85272, hrt := by decide, hc1 := Block74496.hc1945817, hpExp := Block74496.hpExp945817, ht := by decide },
  { original := ⟨74536, by norm_num⟩, p := 945817, hp := Block74496.hp945817, r := 289506, t := 258756, hrt := by decide, hc1 := Block74496.hc1945817, hpExp := Block74496.hpExp945817, ht := by decide },
  { original := ⟨74537, by norm_num⟩, p := 945817, hp := Block74496.hp945817, r := 854880, t := 601789, hrt := by decide, hc1 := Block74496.hc1945817, hpExp := Block74496.hpExp945817, ht := by decide },
  { original := ⟨74538, by norm_num⟩, p := 945823, hp := Block74496.hp945823, r := 534173, t := 610329, hrt := by decide, hc1 := Block74496.hc1945823, hpExp := Block74496.hpExp945823, ht := by decide },
  { original := ⟨74539, by norm_num⟩, p := 945851, hp := Block74496.hp945851, r := 134552, t := 751735, hrt := by decide, hc1 := Block74496.hc1945851, hpExp := Block74496.hpExp945851, ht := by decide },
  { original := ⟨74540, by norm_num⟩, p := 945881, hp := Block74496.hp945881, r := 142092, t := 15926, hrt := by decide, hc1 := Block74496.hc1945881, hpExp := Block74496.hpExp945881, ht := by decide },
  { original := ⟨74541, by norm_num⟩, p := 945881, hp := Block74496.hp945881, r := 478461, t := 396472, hrt := by decide, hc1 := Block74496.hc1945881, hpExp := Block74496.hpExp945881, ht := by decide },
  { original := ⟨74542, by norm_num⟩, p := 945881, hp := Block74496.hp945881, r := 534387, t := 533483, hrt := by decide, hc1 := Block74496.hc1945881, hpExp := Block74496.hpExp945881, ht := by decide },
  { original := ⟨74543, by norm_num⟩, p := 945887, hp := Block74496.hp945887, r := 492178, t := 390887, hrt := by decide, hc1 := Block74496.hc1945887, hpExp := Block74496.hpExp945887, ht := by decide },
  { original := ⟨74544, by norm_num⟩, p := 945899, hp := Block74496.hp945899, r := 356557, t := 787181, hrt := by decide, hc1 := Block74496.hc1945899, hpExp := Block74496.hpExp945899, ht := by decide },
  { original := ⟨74545, by norm_num⟩, p := 945907, hp := Block74496.hp945907, r := 24802, t := 939137, hrt := by decide, hc1 := Block74496.hc1945907, hpExp := Block74496.hpExp945907, ht := by decide },
  { original := ⟨74546, by norm_num⟩, p := 945929, hp := Block74496.hp945929, r := 929156, t := 545781, hrt := by decide, hc1 := Block74496.hc1945929, hpExp := Block74496.hpExp945929, ht := by decide },
  { original := ⟨74547, by norm_num⟩, p := 945937, hp := Block74496.hp945937, r := 380108, t := 823235, hrt := by decide, hc1 := Block74496.hc1945937, hpExp := Block74496.hpExp945937, ht := by decide },
  { original := ⟨74548, by norm_num⟩, p := 945941, hp := Block74496.hp945941, r := 690897, t := 814861, hrt := by decide, hc1 := Block74496.hc1945941, hpExp := Block74496.hpExp945941, ht := by decide },
  { original := ⟨74549, by norm_num⟩, p := 945943, hp := Block74496.hp945943, r := 502862, t := 359358, hrt := by decide, hc1 := Block74496.hc1945943, hpExp := Block74496.hpExp945943, ht := by decide },
  { original := ⟨74550, by norm_num⟩, p := 945949, hp := Block74496.hp945949, r := 160992, t := 315565, hrt := by decide, hc1 := Block74496.hc1945949, hpExp := Block74496.hpExp945949, ht := by decide },
  { original := ⟨74551, by norm_num⟩, p := 945983, hp := Block74496.hp945983, r := 444024, t := 212159, hrt := by decide, hc1 := Block74496.hc1945983, hpExp := Block74496.hpExp945983, ht := by decide },
  { original := ⟨74552, by norm_num⟩, p := 946031, hp := Block74496.hp946031, r := 760250, t := 699276, hrt := by decide, hc1 := Block74496.hc1946031, hpExp := Block74496.hpExp946031, ht := by decide },
  { original := ⟨74553, by norm_num⟩, p := 946037, hp := Block74496.hp946037, r := 662441, t := 651668, hrt := by decide, hc1 := Block74496.hc1946037, hpExp := Block74496.hpExp946037, ht := by decide },
  { original := ⟨74554, by norm_num⟩, p := 946079, hp := Block74496.hp946079, r := 728805, t := 523659, hrt := by decide, hc1 := Block74496.hc1946079, hpExp := Block74496.hpExp946079, ht := by decide },
  { original := ⟨74555, by norm_num⟩, p := 946081, hp := Block74496.hp946081, r := 830248, t := 144368, hrt := by decide, hc1 := Block74496.hc1946081, hpExp := Block74496.hpExp946081, ht := by decide },
  { original := ⟨74556, by norm_num⟩, p := 946091, hp := Block74496.hp946091, r := 102387, t := 453208, hrt := by decide, hc1 := Block74496.hc1946091, hpExp := Block74496.hpExp946091, ht := by decide },
  { original := ⟨74557, by norm_num⟩, p := 946091, hp := Block74496.hp946091, r := 287054, t := 927876, hrt := by decide, hc1 := Block74496.hc1946091, hpExp := Block74496.hpExp946091, ht := by decide },
  { original := ⟨74558, by norm_num⟩, p := 946091, hp := Block74496.hp946091, r := 635649, t := 511098, hrt := by decide, hc1 := Block74496.hc1946091, hpExp := Block74496.hpExp946091, ht := by decide },
  { original := ⟨74559, by norm_num⟩, p := 946109, hp := Block74496.hp946109, r := 741871, t := 859652, hrt := by decide, hc1 := Block74496.hc1946109, hpExp := Block74496.hpExp946109, ht := by decide },
  { original := ⟨74560, by norm_num⟩, p := 946111, hp := Block74496.hp946111, r := 560364, t := 917813, hrt := by decide, hc1 := Block74496.hc1946111, hpExp := Block74496.hpExp946111, ht := by decide },
  { original := ⟨74561, by norm_num⟩, p := 946111, hp := Block74496.hp946111, r := 626606, t := 259281, hrt := by decide, hc1 := Block74496.hc1946111, hpExp := Block74496.hpExp946111, ht := by decide },
  { original := ⟨74562, by norm_num⟩, p := 946111, hp := Block74496.hp946111, r := 929746, t := 715128, hrt := by decide, hc1 := Block74496.hc1946111, hpExp := Block74496.hpExp946111, ht := by decide },
  { original := ⟨74563, by norm_num⟩, p := 946123, hp := Block74496.hp946123, r := 907496, t := 30665, hrt := by decide, hc1 := Block74496.hc1946123, hpExp := Block74496.hpExp946123, ht := by decide },
  { original := ⟨74564, by norm_num⟩, p := 946133, hp := Block74496.hp946133, r := 125262, t := 838269, hrt := by decide, hc1 := Block74496.hc1946133, hpExp := Block74496.hpExp946133, ht := by decide },
  { original := ⟨74565, by norm_num⟩, p := 946133, hp := Block74496.hp946133, r := 355673, t := 261332, hrt := by decide, hc1 := Block74496.hc1946133, hpExp := Block74496.hpExp946133, ht := by decide },
  { original := ⟨74566, by norm_num⟩, p := 946133, hp := Block74496.hp946133, r := 827156, t := 792665, hrt := by decide, hc1 := Block74496.hc1946133, hpExp := Block74496.hpExp946133, ht := by decide },
  { original := ⟨74567, by norm_num⟩, p := 946193, hp := Block74496.hp946193, r := 57904, t := 489674, hrt := by decide, hc1 := Block74496.hc1946193, hpExp := Block74496.hpExp946193, ht := by decide },
  { original := ⟨74568, by norm_num⟩, p := 946223, hp := Block74496.hp946223, r := 788683, t := 745739, hrt := by decide, hc1 := Block74496.hc1946223, hpExp := Block74496.hpExp946223, ht := by decide },
  { original := ⟨74569, by norm_num⟩, p := 946273, hp := Block74496.hp946273, r := 187470, t := 878357, hrt := by decide, hc1 := Block74496.hc1946273, hpExp := Block74496.hpExp946273, ht := by decide },
  { original := ⟨74570, by norm_num⟩, p := 946273, hp := Block74496.hp946273, r := 416260, t := 646386, hrt := by decide, hc1 := Block74496.hc1946273, hpExp := Block74496.hpExp946273, ht := by decide },
  { original := ⟨74571, by norm_num⟩, p := 946273, hp := Block74496.hp946273, r := 524821, t := 367803, hrt := by decide, hc1 := Block74496.hc1946273, hpExp := Block74496.hpExp946273, ht := by decide },
  { original := ⟨74572, by norm_num⟩, p := 946291, hp := Block74496.hp946291, r := 636352, t := 496799, hrt := by decide, hc1 := Block74496.hc1946291, hpExp := Block74496.hpExp946291, ht := by decide },
  { original := ⟨74573, by norm_num⟩, p := 946307, hp := Block74496.hp946307, r := 390713, t := 462620, hrt := by decide, hc1 := Block74496.hc1946307, hpExp := Block74496.hpExp946307, ht := by decide },
  { original := ⟨74574, by norm_num⟩, p := 946327, hp := Block74496.hp946327, r := 110113, t := 223914, hrt := by decide, hc1 := Block74496.hc1946327, hpExp := Block74496.hpExp946327, ht := by decide },
  { original := ⟨74575, by norm_num⟩, p := 946367, hp := Block74496.hp946367, r := 150598, t := 343957, hrt := by decide, hc1 := Block74496.hc1946367, hpExp := Block74496.hpExp946367, ht := by decide },
  { original := ⟨74576, by norm_num⟩, p := 946369, hp := Block74496.hp946369, r := 207167, t := 766498, hrt := by decide, hc1 := Block74496.hc1946369, hpExp := Block74496.hpExp946369, ht := by decide },
  { original := ⟨74577, by norm_num⟩, p := 946397, hp := Block74496.hp946397, r := 856270, t := 124500, hrt := by decide, hc1 := Block74496.hc1946397, hpExp := Block74496.hpExp946397, ht := by decide },
  { original := ⟨74578, by norm_num⟩, p := 946417, hp := Block74496.hp946417, r := 674856, t := 248733, hrt := by decide, hc1 := Block74496.hc1946417, hpExp := Block74496.hpExp946417, ht := by decide },
  { original := ⟨74579, by norm_num⟩, p := 946417, hp := Block74496.hp946417, r := 682400, t := 327222, hrt := by decide, hc1 := Block74496.hc1946417, hpExp := Block74496.hpExp946417, ht := by decide },
  { original := ⟨74580, by norm_num⟩, p := 946417, hp := Block74496.hp946417, r := 762280, t := 370462, hrt := by decide, hc1 := Block74496.hc1946417, hpExp := Block74496.hpExp946417, ht := by decide },
  { original := ⟨74581, by norm_num⟩, p := 946453, hp := Block74496.hp946453, r := 142286, t := 576464, hrt := by decide, hc1 := Block74496.hc1946453, hpExp := Block74496.hpExp946453, ht := by decide },
  { original := ⟨74582, by norm_num⟩, p := 946453, hp := Block74496.hp946453, r := 210404, t := 368002, hrt := by decide, hc1 := Block74496.hc1946453, hpExp := Block74496.hpExp946453, ht := by decide },
  { original := ⟨74583, by norm_num⟩, p := 946453, hp := Block74496.hp946453, r := 637456, t := 1987, hrt := by decide, hc1 := Block74496.hc1946453, hpExp := Block74496.hpExp946453, ht := by decide },
  { original := ⟨74584, by norm_num⟩, p := 946469, hp := Block74496.hp946469, r := 218763, t := 888203, hrt := by decide, hc1 := Block74496.hc1946469, hpExp := Block74496.hpExp946469, ht := by decide },
  { original := ⟨74585, by norm_num⟩, p := 946487, hp := Block74496.hp946487, r := 895365, t := 35134, hrt := by decide, hc1 := Block74496.hc1946487, hpExp := Block74496.hpExp946487, ht := by decide },
  { original := ⟨74586, by norm_num⟩, p := 946489, hp := Block74496.hp946489, r := 229205, t := 118035, hrt := by decide, hc1 := Block74496.hc1946489, hpExp := Block74496.hpExp946489, ht := by decide },
  { original := ⟨74587, by norm_num⟩, p := 946511, hp := Block74496.hp946511, r := 750804, t := 96846, hrt := by decide, hc1 := Block74496.hc1946511, hpExp := Block74496.hpExp946511, ht := by decide },
  { original := ⟨74588, by norm_num⟩, p := 946513, hp := Block74496.hp946513, r := 463597, t := 481399, hrt := by decide, hc1 := Block74496.hc1946513, hpExp := Block74496.hpExp946513, ht := by decide },
  { original := ⟨74589, by norm_num⟩, p := 946669, hp := Block74496.hp946669, r := 353430, t := 228702, hrt := by decide, hc1 := Block74496.hc1946669, hpExp := Block74496.hpExp946669, ht := by decide },
  { original := ⟨74590, by norm_num⟩, p := 946697, hp := Block74496.hp946697, r := 288447, t := 206106, hrt := by decide, hc1 := Block74496.hc1946697, hpExp := Block74496.hpExp946697, ht := by decide },
  { original := ⟨74591, by norm_num⟩, p := 946697, hp := Block74496.hp946697, r := 411770, t := 543644, hrt := by decide, hc1 := Block74496.hc1946697, hpExp := Block74496.hpExp946697, ht := by decide },
  { original := ⟨74592, by norm_num⟩, p := 946697, hp := Block74496.hp946697, r := 914408, t := 196947, hrt := by decide, hc1 := Block74496.hc1946697, hpExp := Block74496.hpExp946697, ht := by decide },
  { original := ⟨74593, by norm_num⟩, p := 946727, hp := Block74496.hp946727, r := 560620, t := 50363, hrt := by decide, hc1 := Block74496.hc1946727, hpExp := Block74496.hpExp946727, ht := by decide },
  { original := ⟨74594, by norm_num⟩, p := 946733, hp := Block74496.hp946733, r := 463129, t := 641846, hrt := by decide, hc1 := Block74496.hc1946733, hpExp := Block74496.hpExp946733, ht := by decide },
  { original := ⟨74595, by norm_num⟩, p := 946753, hp := Block74496.hp946753, r := 47095, t := 629817, hrt := by decide, hc1 := Block74496.hc1946753, hpExp := Block74496.hpExp946753, ht := by decide },
  { original := ⟨74596, by norm_num⟩, p := 946753, hp := Block74496.hp946753, r := 380861, t := 186574, hrt := by decide, hc1 := Block74496.hc1946753, hpExp := Block74496.hpExp946753, ht := by decide },
  { original := ⟨74597, by norm_num⟩, p := 946753, hp := Block74496.hp946753, r := 599084, t := 130362, hrt := by decide, hc1 := Block74496.hc1946753, hpExp := Block74496.hpExp946753, ht := by decide },
  { original := ⟨74598, by norm_num⟩, p := 946769, hp := Block74496.hp946769, r := 109025, t := 21437, hrt := by decide, hc1 := Block74496.hc1946769, hpExp := Block74496.hpExp946769, ht := by decide },
  { original := ⟨74599, by norm_num⟩, p := 946783, hp := Block74496.hp946783, r := 115894, t := 182781, hrt := by decide, hc1 := Block74496.hc1946783, hpExp := Block74496.hpExp946783, ht := by decide },
  { original := ⟨74600, by norm_num⟩, p := 946783, hp := Block74496.hp946783, r := 632867, t := 178804, hrt := by decide, hc1 := Block74496.hc1946783, hpExp := Block74496.hpExp946783, ht := by decide },
  { original := ⟨74601, by norm_num⟩, p := 946783, hp := Block74496.hp946783, r := 648870, t := 585198, hrt := by decide, hc1 := Block74496.hc1946783, hpExp := Block74496.hpExp946783, ht := by decide },
  { original := ⟨74602, by norm_num⟩, p := 946801, hp := Block74496.hp946801, r := 490448, t := 769690, hrt := by decide, hc1 := Block74496.hc1946801, hpExp := Block74496.hpExp946801, ht := by decide },
  { original := ⟨74603, by norm_num⟩, p := 946819, hp := Block74496.hp946819, r := 74043, t := 85976, hrt := by decide, hc1 := Block74496.hc1946819, hpExp := Block74496.hpExp946819, ht := by decide },
  { original := ⟨74604, by norm_num⟩, p := 946819, hp := Block74496.hp946819, r := 364247, t := 139163, hrt := by decide, hc1 := Block74496.hc1946819, hpExp := Block74496.hpExp946819, ht := by decide },
  { original := ⟨74605, by norm_num⟩, p := 946819, hp := Block74496.hp946819, r := 834050, t := 721680, hrt := by decide, hc1 := Block74496.hc1946819, hpExp := Block74496.hpExp946819, ht := by decide },
  { original := ⟨74606, by norm_num⟩, p := 946853, hp := Block74496.hp946853, r := 407696, t := 46703, hrt := by decide, hc1 := Block74496.hc1946853, hpExp := Block74496.hpExp946853, ht := by decide },
  { original := ⟨74607, by norm_num⟩, p := 946859, hp := Block74496.hp946859, r := 68626, t := 657303, hrt := by decide, hc1 := Block74496.hc1946859, hpExp := Block74496.hpExp946859, ht := by decide },
  { original := ⟨74608, by norm_num⟩, p := 946861, hp := Block74496.hp946861, r := 655597, t := 626029, hrt := by decide, hc1 := Block74496.hc1946861, hpExp := Block74496.hpExp946861, ht := by decide },
  { original := ⟨74609, by norm_num⟩, p := 946877, hp := Block74496.hp946877, r := 569317, t := 427763, hrt := by decide, hc1 := Block74496.hc1946877, hpExp := Block74496.hpExp946877, ht := by decide },
  { original := ⟨74610, by norm_num⟩, p := 946877, hp := Block74496.hp946877, r := 601722, t := 934986, hrt := by decide, hc1 := Block74496.hc1946877, hpExp := Block74496.hpExp946877, ht := by decide },
  { original := ⟨74611, by norm_num⟩, p := 946877, hp := Block74496.hp946877, r := 654428, t := 531005, hrt := by decide, hc1 := Block74496.hc1946877, hpExp := Block74496.hpExp946877, ht := by decide },
  { original := ⟨74612, by norm_num⟩, p := 946901, hp := Block74496.hp946901, r := 177301, t := 255796, hrt := by decide, hc1 := Block74496.hc1946901, hpExp := Block74496.hpExp946901, ht := by decide },
  { original := ⟨74613, by norm_num⟩, p := 946943, hp := Block74496.hp946943, r := 807096, t := 443455, hrt := by decide, hc1 := Block74496.hc1946943, hpExp := Block74496.hpExp946943, ht := by decide },
  { original := ⟨74614, by norm_num⟩, p := 946949, hp := Block74496.hp946949, r := 751116, t := 579849, hrt := by decide, hc1 := Block74496.hc1946949, hpExp := Block74496.hpExp946949, ht := by decide },
  { original := ⟨74615, by norm_num⟩, p := 946969, hp := Block74496.hp946969, r := 405180, t := 898597, hrt := by decide, hc1 := Block74496.hc1946969, hpExp := Block74496.hpExp946969, ht := by decide },
  { original := ⟨74616, by norm_num⟩, p := 946987, hp := Block74496.hp946987, r := 824467, t := 188287, hrt := by decide, hc1 := Block74496.hc1946987, hpExp := Block74496.hpExp946987, ht := by decide },
  { original := ⟨74617, by norm_num⟩, p := 946993, hp := Block74496.hp946993, r := 694547, t := 271621, hrt := by decide, hc1 := Block74496.hc1946993, hpExp := Block74496.hpExp946993, ht := by decide },
  { original := ⟨74618, by norm_num⟩, p := 947033, hp := Block74496.hp947033, r := 105468, t := 473524, hrt := by decide, hc1 := Block74496.hc1947033, hpExp := Block74496.hpExp947033, ht := by decide },
  { original := ⟨74619, by norm_num⟩, p := 947119, hp := Block74496.hp947119, r := 601326, t := 211964, hrt := by decide, hc1 := Block74496.hc1947119, hpExp := Block74496.hpExp947119, ht := by decide },
  { original := ⟨74620, by norm_num⟩, p := 947129, hp := Block74496.hp947129, r := 306505, t := 405670, hrt := by decide, hc1 := Block74496.hc1947129, hpExp := Block74496.hpExp947129, ht := by decide },
  { original := ⟨74621, by norm_num⟩, p := 947137, hp := Block74496.hp947137, r := 666150, t := 690414, hrt := by decide, hc1 := Block74496.hc1947137, hpExp := Block74496.hpExp947137, ht := by decide },
  { original := ⟨74622, by norm_num⟩, p := 947171, hp := Block74496.hp947171, r := 335403, t := 548280, hrt := by decide, hc1 := Block74496.hc1947171, hpExp := Block74496.hpExp947171, ht := by decide },
  { original := ⟨74623, by norm_num⟩, p := 947183, hp := Block74496.hp947183, r := 262314, t := 543420, hrt := by decide, hc1 := Block74496.hc1947183, hpExp := Block74496.hpExp947183, ht := by decide },
  { original := ⟨74624, by norm_num⟩, p := 947183, hp := Block74496.hp947183, r := 738747, t := 217391, hrt := by decide, hc1 := Block74496.hc1947183, hpExp := Block74496.hpExp947183, ht := by decide },
  { original := ⟨74625, by norm_num⟩, p := 947183, hp := Block74496.hp947183, r := 931980, t := 186372, hrt := by decide, hc1 := Block74496.hc1947183, hpExp := Block74496.hpExp947183, ht := by decide },
  { original := ⟨74626, by norm_num⟩, p := 947197, hp := Block74496.hp947197, r := 273692, t := 851278, hrt := by decide, hc1 := Block74496.hc1947197, hpExp := Block74496.hpExp947197, ht := by decide },
  { original := ⟨74627, by norm_num⟩, p := 947203, hp := Block74496.hp947203, r := 141208, t := 501169, hrt := by decide, hc1 := Block74496.hc1947203, hpExp := Block74496.hpExp947203, ht := by decide },
  { original := ⟨74628, by norm_num⟩, p := 947203, hp := Block74496.hp947203, r := 179048, t := 229434, hrt := by decide, hc1 := Block74496.hc1947203, hpExp := Block74496.hpExp947203, ht := by decide },
  { original := ⟨74629, by norm_num⟩, p := 947203, hp := Block74496.hp947203, r := 733485, t := 216600, hrt := by decide, hc1 := Block74496.hc1947203, hpExp := Block74496.hpExp947203, ht := by decide },
  { original := ⟨74630, by norm_num⟩, p := 947239, hp := Block74496.hp947239, r := 355378, t := 542300, hrt := by decide, hc1 := Block74496.hc1947239, hpExp := Block74496.hpExp947239, ht := by decide },
  { original := ⟨74631, by norm_num⟩, p := 947263, hp := Block74496.hp947263, r := 591869, t := 151324, hrt := by decide, hc1 := Block74496.hc1947263, hpExp := Block74496.hpExp947263, ht := by decide },
  { original := ⟨74632, by norm_num⟩, p := 947299, hp := Block74496.hp947299, r := 442041, t := 163848, hrt := by decide, hc1 := Block74496.hc1947299, hpExp := Block74496.hpExp947299, ht := by decide },
  { original := ⟨74633, by norm_num⟩, p := 947327, hp := Block74496.hp947327, r := 576398, t := 345520, hrt := by decide, hc1 := Block74496.hc1947327, hpExp := Block74496.hpExp947327, ht := by decide },
  { original := ⟨74634, by norm_num⟩, p := 947351, hp := Block74496.hp947351, r := 779162, t := 902939, hrt := by decide, hc1 := Block74496.hc1947351, hpExp := Block74496.hpExp947351, ht := by decide },
  { original := ⟨74635, by norm_num⟩, p := 947357, hp := Block74496.hp947357, r := 219014, t := 63148, hrt := by decide, hc1 := Block74496.hc1947357, hpExp := Block74496.hpExp947357, ht := by decide },
  { original := ⟨74636, by norm_num⟩, p := 947369, hp := Block74496.hp947369, r := 188262, t := 397353, hrt := by decide, hc1 := Block74496.hc1947369, hpExp := Block74496.hpExp947369, ht := by decide },
  { original := ⟨74637, by norm_num⟩, p := 947377, hp := Block74496.hp947377, r := 547473, t := 793896, hrt := by decide, hc1 := Block74496.hc1947377, hpExp := Block74496.hpExp947377, ht := by decide },
  { original := ⟨74638, by norm_num⟩, p := 947381, hp := Block74496.hp947381, r := 301415, t := 776378, hrt := by decide, hc1 := Block74496.hc1947381, hpExp := Block74496.hpExp947381, ht := by decide },
  { original := ⟨74639, by norm_num⟩, p := 947407, hp := Block74496.hp947407, r := 723592, t := 71556, hrt := by decide, hc1 := Block74496.hc1947407, hpExp := Block74496.hpExp947407, ht := by decide },
  { original := ⟨74640, by norm_num⟩, p := 947423, hp := Block74496.hp947423, r := 311738, t := 900818, hrt := by decide, hc1 := Block74496.hc1947423, hpExp := Block74496.hpExp947423, ht := by decide },
  { original := ⟨74641, by norm_num⟩, p := 947431, hp := Block74496.hp947431, r := 791468, t := 413672, hrt := by decide, hc1 := Block74496.hc1947431, hpExp := Block74496.hpExp947431, ht := by decide },
  { original := ⟨74642, by norm_num⟩, p := 947483, hp := Block74496.hp947483, r := 362061, t := 103862, hrt := by decide, hc1 := Block74496.hc1947483, hpExp := Block74496.hpExp947483, ht := by decide },
  { original := ⟨74643, by norm_num⟩, p := 947483, hp := Block74496.hp947483, r := 747207, t := 747347, hrt := by decide, hc1 := Block74496.hc1947483, hpExp := Block74496.hpExp947483, ht := by decide },
  { original := ⟨74644, by norm_num⟩, p := 947483, hp := Block74496.hp947483, r := 798107, t := 96274, hrt := by decide, hc1 := Block74496.hc1947483, hpExp := Block74496.hpExp947483, ht := by decide },
  { original := ⟨74645, by norm_num⟩, p := 947501, hp := Block74496.hp947501, r := 594369, t := 643259, hrt := by decide, hc1 := Block74496.hc1947501, hpExp := Block74496.hpExp947501, ht := by decide },
  { original := ⟨74646, by norm_num⟩, p := 947509, hp := Block74496.hp947509, r := 4588, t := 153922, hrt := by decide, hc1 := Block74496.hc1947509, hpExp := Block74496.hpExp947509, ht := by decide },
  { original := ⟨74647, by norm_num⟩, p := 947509, hp := Block74496.hp947509, r := 181004, t := 527715, hrt := by decide, hc1 := Block74496.hc1947509, hpExp := Block74496.hpExp947509, ht := by decide },
  { original := ⟨74648, by norm_num⟩, p := 947509, hp := Block74496.hp947509, r := 321160, t := 265872, hrt := by decide, hc1 := Block74496.hc1947509, hpExp := Block74496.hpExp947509, ht := by decide },
  { original := ⟨74649, by norm_num⟩, p := 947539, hp := Block74496.hp947539, r := 114438, t := 569069, hrt := by decide, hc1 := Block74496.hc1947539, hpExp := Block74496.hpExp947539, ht := by decide },
  { original := ⟨74650, by norm_num⟩, p := 947579, hp := Block74496.hp947579, r := 136837, t := 89048, hrt := by decide, hc1 := Block74496.hc1947579, hpExp := Block74496.hpExp947579, ht := by decide },
  { original := ⟨74651, by norm_num⟩, p := 947603, hp := Block74496.hp947603, r := 639126, t := 791796, hrt := by decide, hc1 := Block74496.hc1947603, hpExp := Block74496.hpExp947603, ht := by decide },
  { original := ⟨74652, by norm_num⟩, p := 947603, hp := Block74496.hp947603, r := 721431, t := 76315, hrt := by decide, hc1 := Block74496.hc1947603, hpExp := Block74496.hpExp947603, ht := by decide },
  { original := ⟨74653, by norm_num⟩, p := 947603, hp := Block74496.hp947603, r := 897727, t := 79492, hrt := by decide, hc1 := Block74496.hc1947603, hpExp := Block74496.hpExp947603, ht := by decide },
  { original := ⟨74654, by norm_num⟩, p := 947621, hp := Block74496.hp947621, r := 236875, t := 27186, hrt := by decide, hc1 := Block74496.hc1947621, hpExp := Block74496.hpExp947621, ht := by decide },
  { original := ⟨74655, by norm_num⟩, p := 947641, hp := Block74496.hp947641, r := 508986, t := 858358, hrt := by decide, hc1 := Block74496.hc1947641, hpExp := Block74496.hpExp947641, ht := by decide },
  { original := ⟨74656, by norm_num⟩, p := 947647, hp := Block74496.hp947647, r := 485311, t := 942054, hrt := by decide, hc1 := Block74496.hc1947647, hpExp := Block74496.hpExp947647, ht := by decide },
  { original := ⟨74657, by norm_num⟩, p := 947659, hp := Block74496.hp947659, r := 311068, t := 584383, hrt := by decide, hc1 := Block74496.hc1947659, hpExp := Block74496.hpExp947659, ht := by decide },
  { original := ⟨74658, by norm_num⟩, p := 947707, hp := Block74496.hp947707, r := 514973, t := 89758, hrt := by decide, hc1 := Block74496.hc1947707, hpExp := Block74496.hpExp947707, ht := by decide },
  { original := ⟨74659, by norm_num⟩, p := 947707, hp := Block74496.hp947707, r := 541268, t := 555245, hrt := by decide, hc1 := Block74496.hc1947707, hpExp := Block74496.hpExp947707, ht := by decide },
  { original := ⟨74660, by norm_num⟩, p := 947707, hp := Block74496.hp947707, r := 579949, t := 302704, hrt := by decide, hc1 := Block74496.hc1947707, hpExp := Block74496.hpExp947707, ht := by decide },
  { original := ⟨74661, by norm_num⟩, p := 947711, hp := Block74496.hp947711, r := 339294, t := 186902, hrt := by decide, hc1 := Block74496.hc1947711, hpExp := Block74496.hpExp947711, ht := by decide },
  { original := ⟨74662, by norm_num⟩, p := 947719, hp := Block74496.hp947719, r := 27127, t := 785236, hrt := by decide, hc1 := Block74496.hc1947719, hpExp := Block74496.hpExp947719, ht := by decide },
  { original := ⟨74663, by norm_num⟩, p := 947729, hp := Block74496.hp947729, r := 443209, t := 462257, hrt := by decide, hc1 := Block74496.hc1947729, hpExp := Block74496.hpExp947729, ht := by decide },
  { original := ⟨74664, by norm_num⟩, p := 947729, hp := Block74496.hp947729, r := 735743, t := 296845, hrt := by decide, hc1 := Block74496.hc1947729, hpExp := Block74496.hpExp947729, ht := by decide },
  { original := ⟨74665, by norm_num⟩, p := 947729, hp := Block74496.hp947729, r := 903202, t := 188627, hrt := by decide, hc1 := Block74496.hc1947729, hpExp := Block74496.hpExp947729, ht := by decide },
  { original := ⟨74666, by norm_num⟩, p := 947741, hp := Block74496.hp947741, r := 37362, t := 297721, hrt := by decide, hc1 := Block74496.hc1947741, hpExp := Block74496.hpExp947741, ht := by decide },
  { original := ⟨74667, by norm_num⟩, p := 947741, hp := Block74496.hp947741, r := 692936, t := 857130, hrt := by decide, hc1 := Block74496.hc1947741, hpExp := Block74496.hpExp947741, ht := by decide },
  { original := ⟨74668, by norm_num⟩, p := 947741, hp := Block74496.hp947741, r := 927050, t := 740631, hrt := by decide, hc1 := Block74496.hc1947741, hpExp := Block74496.hpExp947741, ht := by decide },
  { original := ⟨74669, by norm_num⟩, p := 947743, hp := Block74496.hp947743, r := 202189, t := 908187, hrt := by decide, hc1 := Block74496.hc1947743, hpExp := Block74496.hpExp947743, ht := by decide },
  { original := ⟨74670, by norm_num⟩, p := 947747, hp := Block74496.hp947747, r := 452119, t := 793059, hrt := by decide, hc1 := Block74496.hc1947747, hpExp := Block74496.hpExp947747, ht := by decide },
  { original := ⟨74671, by norm_num⟩, p := 947753, hp := Block74496.hp947753, r := 177492, t := 509650, hrt := by decide, hc1 := Block74496.hc1947753, hpExp := Block74496.hpExp947753, ht := by decide },
  { original := ⟨74672, by norm_num⟩, p := 947773, hp := Block74496.hp947773, r := 424889, t := 31367, hrt := by decide, hc1 := Block74496.hc1947773, hpExp := Block74496.hpExp947773, ht := by decide },
  { original := ⟨74673, by norm_num⟩, p := 947803, hp := Block74496.hp947803, r := 939392, t := 95086, hrt := by decide, hc1 := Block74496.hc1947803, hpExp := Block74496.hpExp947803, ht := by decide },
  { original := ⟨74674, by norm_num⟩, p := 947851, hp := Block74496.hp947851, r := 231309, t := 880028, hrt := by decide, hc1 := Block74496.hc1947851, hpExp := Block74496.hpExp947851, ht := by decide },
  { original := ⟨74675, by norm_num⟩, p := 947861, hp := Block74496.hp947861, r := 2466, t := 449276, hrt := by decide, hc1 := Block74496.hc1947861, hpExp := Block74496.hpExp947861, ht := by decide },
  { original := ⟨74676, by norm_num⟩, p := 947927, hp := Block74496.hp947927, r := 70272, t := 766832, hrt := by decide, hc1 := Block74496.hc1947927, hpExp := Block74496.hpExp947927, ht := by decide },
  { original := ⟨74677, by norm_num⟩, p := 947959, hp := Block74496.hp947959, r := 915460, t := 424135, hrt := by decide, hc1 := Block74496.hc1947959, hpExp := Block74496.hpExp947959, ht := by decide },
  { original := ⟨74678, by norm_num⟩, p := 947987, hp := Block74496.hp947987, r := 110425, t := 195125, hrt := by decide, hc1 := Block74496.hc1947987, hpExp := Block74496.hpExp947987, ht := by decide },
  { original := ⟨74679, by norm_num⟩, p := 947987, hp := Block74496.hp947987, r := 225617, t := 918313, hrt := by decide, hc1 := Block74496.hc1947987, hpExp := Block74496.hpExp947987, ht := by decide },
  { original := ⟨74680, by norm_num⟩, p := 947987, hp := Block74496.hp947987, r := 555312, t := 782536, hrt := by decide, hc1 := Block74496.hc1947987, hpExp := Block74496.hpExp947987, ht := by decide },
  { original := ⟨74681, by norm_num⟩, p := 948007, hp := Block74496.hp948007, r := 593559, t := 290610, hrt := by decide, hc1 := Block74496.hc1948007, hpExp := Block74496.hpExp948007, ht := by decide },
  { original := ⟨74682, by norm_num⟩, p := 948019, hp := Block74496.hp948019, r := 889532, t := 373047, hrt := by decide, hc1 := Block74496.hc1948019, hpExp := Block74496.hpExp948019, ht := by decide },
  { original := ⟨74683, by norm_num⟩, p := 948049, hp := Block74496.hp948049, r := 154548, t := 774022, hrt := by decide, hc1 := Block74496.hc1948049, hpExp := Block74496.hpExp948049, ht := by decide },
  { original := ⟨74684, by norm_num⟩, p := 948049, hp := Block74496.hp948049, r := 197683, t := 156851, hrt := by decide, hc1 := Block74496.hc1948049, hpExp := Block74496.hpExp948049, ht := by decide },
  { original := ⟨74685, by norm_num⟩, p := 948049, hp := Block74496.hp948049, r := 268277, t := 17176, hrt := by decide, hc1 := Block74496.hc1948049, hpExp := Block74496.hpExp948049, ht := by decide },
  { original := ⟨74686, by norm_num⟩, p := 948053, hp := Block74496.hp948053, r := 738300, t := 765214, hrt := by decide, hc1 := Block74496.hc1948053, hpExp := Block74496.hpExp948053, ht := by decide },
  { original := ⟨74687, by norm_num⟩, p := 948067, hp := Block74496.hp948067, r := 938323, t := 833591, hrt := by decide, hc1 := Block74496.hc1948067, hpExp := Block74496.hpExp948067, ht := by decide },
  { original := ⟨74688, by norm_num⟩, p := 948139, hp := Block74496.hp948139, r := 886599, t := 417603, hrt := by decide, hc1 := Block74496.hc1948139, hpExp := Block74496.hpExp948139, ht := by decide },
  { original := ⟨74689, by norm_num⟩, p := 948169, hp := Block74496.hp948169, r := 347539, t := 35712, hrt := by decide, hc1 := Block74496.hc1948169, hpExp := Block74496.hpExp948169, ht := by decide },
  { original := ⟨74690, by norm_num⟩, p := 948187, hp := Block74496.hp948187, r := 128109, t := 778464, hrt := by decide, hc1 := Block74496.hc1948187, hpExp := Block74496.hpExp948187, ht := by decide },
  { original := ⟨74691, by norm_num⟩, p := 948247, hp := Block74496.hp948247, r := 217426, t := 758462, hrt := by decide, hc1 := Block74496.hc1948247, hpExp := Block74496.hpExp948247, ht := by decide },
  { original := ⟨74692, by norm_num⟩, p := 948253, hp := Block74496.hp948253, r := 598046, t := 944604, hrt := by decide, hc1 := Block74496.hc1948253, hpExp := Block74496.hpExp948253, ht := by decide },
  { original := ⟨74693, by norm_num⟩, p := 948253, hp := Block74496.hp948253, r := 770858, t := 659849, hrt := by decide, hc1 := Block74496.hc1948253, hpExp := Block74496.hpExp948253, ht := by decide },
  { original := ⟨74694, by norm_num⟩, p := 948253, hp := Block74496.hp948253, r := 864846, t := 292053, hrt := by decide, hc1 := Block74496.hc1948253, hpExp := Block74496.hpExp948253, ht := by decide },
  { original := ⟨74695, by norm_num⟩, p := 948263, hp := Block74496.hp948263, r := 300837, t := 107860, hrt := by decide, hc1 := Block74496.hc1948263, hpExp := Block74496.hpExp948263, ht := by decide },
  { original := ⟨74696, by norm_num⟩, p := 948293, hp := Block74496.hp948293, r := 793138, t := 251893, hrt := by decide, hc1 := Block74496.hc1948293, hpExp := Block74496.hpExp948293, ht := by decide },
  { original := ⟨74697, by norm_num⟩, p := 948317, hp := Block74496.hp948317, r := 434253, t := 131075, hrt := by decide, hc1 := Block74496.hc1948317, hpExp := Block74496.hpExp948317, ht := by decide },
  { original := ⟨74698, by norm_num⟩, p := 948317, hp := Block74496.hp948317, r := 558989, t := 286121, hrt := by decide, hc1 := Block74496.hc1948317, hpExp := Block74496.hpExp948317, ht := by decide },
  { original := ⟨74699, by norm_num⟩, p := 948317, hp := Block74496.hp948317, r := 752632, t := 531121, hrt := by decide, hc1 := Block74496.hc1948317, hpExp := Block74496.hpExp948317, ht := by decide },
  { original := ⟨74700, by norm_num⟩, p := 948331, hp := Block74496.hp948331, r := 439428, t := 546345, hrt := by decide, hc1 := Block74496.hc1948331, hpExp := Block74496.hpExp948331, ht := by decide },
  { original := ⟨74701, by norm_num⟩, p := 948331, hp := Block74496.hp948331, r := 783788, t := 201851, hrt := by decide, hc1 := Block74496.hc1948331, hpExp := Block74496.hpExp948331, ht := by decide },
  { original := ⟨74702, by norm_num⟩, p := 948331, hp := Block74496.hp948331, r := 916824, t := 200135, hrt := by decide, hc1 := Block74496.hc1948331, hpExp := Block74496.hpExp948331, ht := by decide },
  { original := ⟨74703, by norm_num⟩, p := 948349, hp := Block74496.hp948349, r := 531148, t := 234164, hrt := by decide, hc1 := Block74496.hc1948349, hpExp := Block74496.hpExp948349, ht := by decide },
  { original := ⟨74704, by norm_num⟩, p := 948377, hp := Block74496.hp948377, r := 43399, t := 106836, hrt := by decide, hc1 := Block74496.hc1948377, hpExp := Block74496.hpExp948377, ht := by decide },
  { original := ⟨74705, by norm_num⟩, p := 948377, hp := Block74496.hp948377, r := 615828, t := 434362, hrt := by decide, hc1 := Block74496.hc1948377, hpExp := Block74496.hpExp948377, ht := by decide },
  { original := ⟨74706, by norm_num⟩, p := 948377, hp := Block74496.hp948377, r := 907487, t := 407179, hrt := by decide, hc1 := Block74496.hc1948377, hpExp := Block74496.hpExp948377, ht := by decide },
  { original := ⟨74707, by norm_num⟩, p := 948403, hp := Block74496.hp948403, r := 535546, t := 520735, hrt := by decide, hc1 := Block74496.hc1948403, hpExp := Block74496.hpExp948403, ht := by decide },
  { original := ⟨74708, by norm_num⟩, p := 948427, hp := Block74496.hp948427, r := 436832, t := 51534, hrt := by decide, hc1 := Block74496.hc1948427, hpExp := Block74496.hpExp948427, ht := by decide },
  { original := ⟨74709, by norm_num⟩, p := 948443, hp := Block74496.hp948443, r := 680245, t := 350963, hrt := by decide, hc1 := Block74496.hc1948443, hpExp := Block74496.hpExp948443, ht := by decide },
  { original := ⟨74710, by norm_num⟩, p := 948449, hp := Block74496.hp948449, r := 927714, t := 495857, hrt := by decide, hc1 := Block74496.hc1948449, hpExp := Block74496.hpExp948449, ht := by decide },
  { original := ⟨74711, by norm_num⟩, p := 948547, hp := Block74496.hp948547, r := 203856, t := 149801, hrt := by decide, hc1 := Block74496.hc1948547, hpExp := Block74496.hpExp948547, ht := by decide },
  { original := ⟨74712, by norm_num⟩, p := 948547, hp := Block74496.hp948547, r := 804088, t := 53390, hrt := by decide, hc1 := Block74496.hc1948547, hpExp := Block74496.hpExp948547, ht := by decide },
  { original := ⟨74713, by norm_num⟩, p := 948547, hp := Block74496.hp948547, r := 877072, t := 745356, hrt := by decide, hc1 := Block74496.hc1948547, hpExp := Block74496.hpExp948547, ht := by decide },
  { original := ⟨74714, by norm_num⟩, p := 948551, hp := Block74496.hp948551, r := 31833, t := 895624, hrt := by decide, hc1 := Block74496.hc1948551, hpExp := Block74496.hpExp948551, ht := by decide },
  { original := ⟨74715, by norm_num⟩, p := 948551, hp := Block74496.hp948551, r := 511401, t := 648048, hrt := by decide, hc1 := Block74496.hc1948551, hpExp := Block74496.hpExp948551, ht := by decide },
  { original := ⟨74716, by norm_num⟩, p := 948551, hp := Block74496.hp948551, r := 652398, t := 353430, hrt := by decide, hc1 := Block74496.hc1948551, hpExp := Block74496.hpExp948551, ht := by decide },
  { original := ⟨74717, by norm_num⟩, p := 948557, hp := Block74496.hp948557, r := 456497, t := 319698, hrt := by decide, hc1 := Block74496.hc1948557, hpExp := Block74496.hpExp948557, ht := by decide },
  { original := ⟨74718, by norm_num⟩, p := 948581, hp := Block74496.hp948581, r := 181779, t := 89650, hrt := by decide, hc1 := Block74496.hc1948581, hpExp := Block74496.hpExp948581, ht := by decide },
  { original := ⟨74719, by norm_num⟩, p := 948581, hp := Block74496.hp948581, r := 279125, t := 286313, hrt := by decide, hc1 := Block74496.hc1948581, hpExp := Block74496.hpExp948581, ht := by decide },
  { original := ⟨74720, by norm_num⟩, p := 948581, hp := Block74496.hp948581, r := 761282, t := 572618, hrt := by decide, hc1 := Block74496.hc1948581, hpExp := Block74496.hpExp948581, ht := by decide },
  { original := ⟨74721, by norm_num⟩, p := 948593, hp := Block74496.hp948593, r := 22345, t := 389634, hrt := by decide, hc1 := Block74496.hc1948593, hpExp := Block74496.hpExp948593, ht := by decide },
  { original := ⟨74722, by norm_num⟩, p := 948659, hp := Block74496.hp948659, r := 883345, t := 816872, hrt := by decide, hc1 := Block74496.hc1948659, hpExp := Block74496.hpExp948659, ht := by decide },
  { original := ⟨74723, by norm_num⟩, p := 948671, hp := Block74496.hp948671, r := 7580, t := 743786, hrt := by decide, hc1 := Block74496.hc1948671, hpExp := Block74496.hpExp948671, ht := by decide },
  { original := ⟨74724, by norm_num⟩, p := 948707, hp := Block74496.hp948707, r := 686260, t := 468026, hrt := by decide, hc1 := Block74496.hc1948707, hpExp := Block74496.hpExp948707, ht := by decide },
  { original := ⟨74725, by norm_num⟩, p := 948721, hp := Block74496.hp948721, r := 270958, t := 921107, hrt := by decide, hc1 := Block74496.hc1948721, hpExp := Block74496.hpExp948721, ht := by decide },
  { original := ⟨74726, by norm_num⟩, p := 948797, hp := Block74496.hp948797, r := 416843, t := 712342, hrt := by decide, hc1 := Block74496.hc1948797, hpExp := Block74496.hpExp948797, ht := by decide },
  { original := ⟨74727, by norm_num⟩, p := 948797, hp := Block74496.hp948797, r := 728723, t := 392152, hrt := by decide, hc1 := Block74496.hc1948797, hpExp := Block74496.hpExp948797, ht := by decide },
  { original := ⟨74728, by norm_num⟩, p := 948797, hp := Block74496.hp948797, r := 902232, t := 793100, hrt := by decide, hc1 := Block74496.hc1948797, hpExp := Block74496.hpExp948797, ht := by decide },
  { original := ⟨74729, by norm_num⟩, p := 948799, hp := Block74496.hp948799, r := 58767, t := 807017, hrt := by decide, hc1 := Block74496.hc1948799, hpExp := Block74496.hpExp948799, ht := by decide },
  { original := ⟨74730, by norm_num⟩, p := 948847, hp := Block74496.hp948847, r := 234919, t := 684207, hrt := by decide, hc1 := Block74496.hc1948847, hpExp := Block74496.hpExp948847, ht := by decide },
  { original := ⟨74731, by norm_num⟩, p := 948887, hp := Block74496.hp948887, r := 643441, t := 557459, hrt := by decide, hc1 := Block74496.hc1948887, hpExp := Block74496.hpExp948887, ht := by decide },
  { original := ⟨74732, by norm_num⟩, p := 948901, hp := Block74496.hp948901, r := 899565, t := 841013, hrt := by decide, hc1 := Block74496.hc1948901, hpExp := Block74496.hpExp948901, ht := by decide },
  { original := ⟨74733, by norm_num⟩, p := 948907, hp := Block74496.hp948907, r := 127202, t := 206735, hrt := by decide, hc1 := Block74496.hc1948907, hpExp := Block74496.hpExp948907, ht := by decide },
  { original := ⟨74734, by norm_num⟩, p := 948929, hp := Block74496.hp948929, r := 101746, t := 795392, hrt := by decide, hc1 := Block74496.hc1948929, hpExp := Block74496.hpExp948929, ht := by decide },
  { original := ⟨74735, by norm_num⟩, p := 948943, hp := Block74496.hp948943, r := 114931, t := 49066, hrt := by decide, hc1 := Block74496.hc1948943, hpExp := Block74496.hpExp948943, ht := by decide },
  { original := ⟨74736, by norm_num⟩, p := 948971, hp := Block74496.hp948971, r := 469431, t := 59141, hrt := by decide, hc1 := Block74496.hc1948971, hpExp := Block74496.hpExp948971, ht := by decide },
  { original := ⟨74737, by norm_num⟩, p := 948973, hp := Block74496.hp948973, r := 68202, t := 578527, hrt := by decide, hc1 := Block74496.hc1948973, hpExp := Block74496.hpExp948973, ht := by decide },
  { original := ⟨74738, by norm_num⟩, p := 949001, hp := Block74496.hp949001, r := 183849, t := 543912, hrt := by decide, hc1 := Block74496.hc1949001, hpExp := Block74496.hpExp949001, ht := by decide },
  { original := ⟨74739, by norm_num⟩, p := 949019, hp := Block74496.hp949019, r := 933088, t := 227532, hrt := by decide, hc1 := Block74496.hc1949019, hpExp := Block74496.hpExp949019, ht := by decide },
  { original := ⟨74740, by norm_num⟩, p := 949021, hp := Block74496.hp949021, r := 198159, t := 371515, hrt := by decide, hc1 := Block74496.hc1949021, hpExp := Block74496.hpExp949021, ht := by decide },
  { original := ⟨74741, by norm_num⟩, p := 949033, hp := Block74496.hp949033, r := 624885, t := 880723, hrt := by decide, hc1 := Block74496.hc1949033, hpExp := Block74496.hpExp949033, ht := by decide },
  { original := ⟨74742, by norm_num⟩, p := 949037, hp := Block74496.hp949037, r := 46070, t := 497806, hrt := by decide, hc1 := Block74496.hc1949037, hpExp := Block74496.hpExp949037, ht := by decide },
  { original := ⟨74743, by norm_num⟩, p := 949111, hp := Block74496.hp949111, r := 356137, t := 25214, hrt := by decide, hc1 := Block74496.hc1949111, hpExp := Block74496.hpExp949111, ht := by decide },
  { original := ⟨74744, by norm_num⟩, p := 949121, hp := Block74496.hp949121, r := 155984, t := 948985, hrt := by decide, hc1 := Block74496.hc1949121, hpExp := Block74496.hpExp949121, ht := by decide },
  { original := ⟨74745, by norm_num⟩, p := 949121, hp := Block74496.hp949121, r := 193949, t := 306293, hrt := by decide, hc1 := Block74496.hc1949121, hpExp := Block74496.hpExp949121, ht := by decide },
  { original := ⟨74746, by norm_num⟩, p := 949121, hp := Block74496.hp949121, r := 671478, t := 642964, hrt := by decide, hc1 := Block74496.hc1949121, hpExp := Block74496.hpExp949121, ht := by decide },
  { original := ⟨74747, by norm_num⟩, p := 949147, hp := Block74496.hp949147, r := 336302, t := 426482, hrt := by decide, hc1 := Block74496.hc1949147, hpExp := Block74496.hpExp949147, ht := by decide },
  { original := ⟨74748, by norm_num⟩, p := 949147, hp := Block74496.hp949147, r := 519336, t := 505706, hrt := by decide, hc1 := Block74496.hc1949147, hpExp := Block74496.hpExp949147, ht := by decide },
  { original := ⟨74749, by norm_num⟩, p := 949147, hp := Block74496.hp949147, r := 703067, t := 16959, hrt := by decide, hc1 := Block74496.hc1949147, hpExp := Block74496.hpExp949147, ht := by decide },
  { original := ⟨74750, by norm_num⟩, p := 949153, hp := Block74496.hp949153, r := 455023, t := 135764, hrt := by decide, hc1 := Block74496.hc1949153, hpExp := Block74496.hpExp949153, ht := by decide },
  { original := ⟨74751, by norm_num⟩, p := 949171, hp := Block74496.hp949171, r := 89860, t := 87911, hrt := by decide, hc1 := Block74496.hc1949171, hpExp := Block74496.hpExp949171, ht := by decide },
  { original := ⟨74752, by norm_num⟩, p := 949171, hp := Block74496.hp949171, r := 120695, t := 705787, hrt := by decide, hc1 := Block74496.hc1949171, hpExp := Block74496.hpExp949171, ht := by decide },
  { original := ⟨74753, by norm_num⟩, p := 949171, hp := Block74496.hp949171, r := 390517, t := 155473, hrt := by decide, hc1 := Block74496.hc1949171, hpExp := Block74496.hpExp949171, ht := by decide },
  { original := ⟨74754, by norm_num⟩, p := 949211, hp := Block74496.hp949211, r := 563203, t := 795934, hrt := by decide, hc1 := Block74496.hc1949211, hpExp := Block74496.hpExp949211, ht := by decide },
  { original := ⟨74755, by norm_num⟩, p := 949213, hp := Block74496.hp949213, r := 700928, t := 396362, hrt := by decide, hc1 := Block74496.hc1949213, hpExp := Block74496.hpExp949213, ht := by decide },
  { original := ⟨74756, by norm_num⟩, p := 949241, hp := Block74496.hp949241, r := 271614, t := 129305, hrt := by decide, hc1 := Block74496.hc1949241, hpExp := Block74496.hpExp949241, ht := by decide },
  { original := ⟨74757, by norm_num⟩, p := 949261, hp := Block74496.hp949261, r := 39856, t := 815555, hrt := by decide, hc1 := Block74496.hc1949261, hpExp := Block74496.hpExp949261, ht := by decide },
  { original := ⟨74758, by norm_num⟩, p := 949261, hp := Block74496.hp949261, r := 328144, t := 705428, hrt := by decide, hc1 := Block74496.hc1949261, hpExp := Block74496.hpExp949261, ht := by decide },
  { original := ⟨74759, by norm_num⟩, p := 949261, hp := Block74496.hp949261, r := 794797, t := 377539, hrt := by decide, hc1 := Block74496.hc1949261, hpExp := Block74496.hpExp949261, ht := by decide },
  { original := ⟨74760, by norm_num⟩, p := 949381, hp := Block74496.hp949381, r := 135269, t := 522565, hrt := by decide, hc1 := Block74496.hc1949381, hpExp := Block74496.hpExp949381, ht := by decide },
  { original := ⟨74761, by norm_num⟩, p := 949387, hp := Block74496.hp949387, r := 113816, t := 305062, hrt := by decide, hc1 := Block74496.hc1949387, hpExp := Block74496.hpExp949387, ht := by decide },
  { original := ⟨74762, by norm_num⟩, p := 949387, hp := Block74496.hp949387, r := 695613, t := 717541, hrt := by decide, hc1 := Block74496.hc1949387, hpExp := Block74496.hpExp949387, ht := by decide },
  { original := ⟨74763, by norm_num⟩, p := 949387, hp := Block74496.hp949387, r := 759856, t := 876171, hrt := by decide, hc1 := Block74496.hc1949387, hpExp := Block74496.hpExp949387, ht := by decide },
  { original := ⟨74764, by norm_num⟩, p := 949391, hp := Block74496.hp949391, r := 506412, t := 217594, hrt := by decide, hc1 := Block74496.hc1949391, hpExp := Block74496.hpExp949391, ht := by decide },
  { original := ⟨74765, by norm_num⟩, p := 949409, hp := Block74496.hp949409, r := 145327, t := 225444, hrt := by decide, hc1 := Block74496.hc1949409, hpExp := Block74496.hpExp949409, ht := by decide },
  { original := ⟨74766, by norm_num⟩, p := 949423, hp := Block74496.hp949423, r := 110417, t := 29193, hrt := by decide, hc1 := Block74496.hc1949423, hpExp := Block74496.hpExp949423, ht := by decide },
  { original := ⟨74767, by norm_num⟩, p := 949423, hp := Block74496.hp949423, r := 248509, t := 242626, hrt := by decide, hc1 := Block74496.hc1949423, hpExp := Block74496.hpExp949423, ht := by decide },
  { original := ⟨74768, by norm_num⟩, p := 949423, hp := Block74496.hp949423, r := 357675, t := 677604, hrt := by decide, hc1 := Block74496.hc1949423, hpExp := Block74496.hpExp949423, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime74496 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert74496 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert74496_original : CertSeq 74496 cert74496 := by intro i; fin_cases i <;> rfl

theorem cert74496_rawRoot (i : Fin 256) : rawEval (cert74496 i).p (cert74496 i).r = 0 := by
  exact cert_rawRoot (cert74496 i)

@[simp] theorem prime74496_absNorm (i : Fin 256) :
    (prime74496 i).asIdeal.absNorm = (cert74496 i).p := by
  simp [prime74496]

@[simp] theorem prime74496_inertiaDeg (i : Fin 256) :
    (prime74496 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime74496]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert74496_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert74496_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime74496_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime74496_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
