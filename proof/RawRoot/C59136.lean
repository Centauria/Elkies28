import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block59136
theorem hp737717 : Nat.Prime 737717 := by norm_num
theorem hc1737717 : (K28Cubic.c1 : ZMod 737717) ≠ 0 := by decide
theorem hpExp737717 : ¬ 737717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737719 : Nat.Prime 737719 := by norm_num
theorem hc1737719 : (K28Cubic.c1 : ZMod 737719) ≠ 0 := by decide
theorem hpExp737719 : ¬ 737719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737729 : Nat.Prime 737729 := by norm_num
theorem hc1737729 : (K28Cubic.c1 : ZMod 737729) ≠ 0 := by decide
theorem hpExp737729 : ¬ 737729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737747 : Nat.Prime 737747 := by norm_num
theorem hc1737747 : (K28Cubic.c1 : ZMod 737747) ≠ 0 := by decide
theorem hpExp737747 : ¬ 737747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737753 : Nat.Prime 737753 := by norm_num
theorem hc1737753 : (K28Cubic.c1 : ZMod 737753) ≠ 0 := by decide
theorem hpExp737753 : ¬ 737753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737767 : Nat.Prime 737767 := by norm_num
theorem hc1737767 : (K28Cubic.c1 : ZMod 737767) ≠ 0 := by decide
theorem hpExp737767 : ¬ 737767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737773 : Nat.Prime 737773 := by norm_num
theorem hc1737773 : (K28Cubic.c1 : ZMod 737773) ≠ 0 := by decide
theorem hpExp737773 : ¬ 737773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737797 : Nat.Prime 737797 := by norm_num
theorem hc1737797 : (K28Cubic.c1 : ZMod 737797) ≠ 0 := by decide
theorem hpExp737797 : ¬ 737797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737801 : Nat.Prime 737801 := by norm_num
theorem hc1737801 : (K28Cubic.c1 : ZMod 737801) ≠ 0 := by decide
theorem hpExp737801 : ¬ 737801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737843 : Nat.Prime 737843 := by norm_num
theorem hc1737843 : (K28Cubic.c1 : ZMod 737843) ≠ 0 := by decide
theorem hpExp737843 : ¬ 737843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737857 : Nat.Prime 737857 := by norm_num
theorem hc1737857 : (K28Cubic.c1 : ZMod 737857) ≠ 0 := by decide
theorem hpExp737857 : ¬ 737857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737861 : Nat.Prime 737861 := by norm_num
theorem hc1737861 : (K28Cubic.c1 : ZMod 737861) ≠ 0 := by decide
theorem hpExp737861 : ¬ 737861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737873 : Nat.Prime 737873 := by norm_num
theorem hc1737873 : (K28Cubic.c1 : ZMod 737873) ≠ 0 := by decide
theorem hpExp737873 : ¬ 737873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737887 : Nat.Prime 737887 := by norm_num
theorem hc1737887 : (K28Cubic.c1 : ZMod 737887) ≠ 0 := by decide
theorem hpExp737887 : ¬ 737887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737897 : Nat.Prime 737897 := by norm_num
theorem hc1737897 : (K28Cubic.c1 : ZMod 737897) ≠ 0 := by decide
theorem hpExp737897 : ¬ 737897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737921 : Nat.Prime 737921 := by norm_num
theorem hc1737921 : (K28Cubic.c1 : ZMod 737921) ≠ 0 := by decide
theorem hpExp737921 : ¬ 737921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737927 : Nat.Prime 737927 := by norm_num
theorem hc1737927 : (K28Cubic.c1 : ZMod 737927) ≠ 0 := by decide
theorem hpExp737927 : ¬ 737927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737969 : Nat.Prime 737969 := by norm_num
theorem hc1737969 : (K28Cubic.c1 : ZMod 737969) ≠ 0 := by decide
theorem hpExp737969 : ¬ 737969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737981 : Nat.Prime 737981 := by norm_num
theorem hc1737981 : (K28Cubic.c1 : ZMod 737981) ≠ 0 := by decide
theorem hpExp737981 : ¬ 737981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737999 : Nat.Prime 737999 := by norm_num
theorem hc1737999 : (K28Cubic.c1 : ZMod 737999) ≠ 0 := by decide
theorem hpExp737999 : ¬ 737999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738011 : Nat.Prime 738011 := by norm_num
theorem hc1738011 : (K28Cubic.c1 : ZMod 738011) ≠ 0 := by decide
theorem hpExp738011 : ¬ 738011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738043 : Nat.Prime 738043 := by norm_num
theorem hc1738043 : (K28Cubic.c1 : ZMod 738043) ≠ 0 := by decide
theorem hpExp738043 : ¬ 738043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738053 : Nat.Prime 738053 := by norm_num
theorem hc1738053 : (K28Cubic.c1 : ZMod 738053) ≠ 0 := by decide
theorem hpExp738053 : ¬ 738053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738071 : Nat.Prime 738071 := by norm_num
theorem hc1738071 : (K28Cubic.c1 : ZMod 738071) ≠ 0 := by decide
theorem hpExp738071 : ¬ 738071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738083 : Nat.Prime 738083 := by norm_num
theorem hc1738083 : (K28Cubic.c1 : ZMod 738083) ≠ 0 := by decide
theorem hpExp738083 : ¬ 738083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738151 : Nat.Prime 738151 := by norm_num
theorem hc1738151 : (K28Cubic.c1 : ZMod 738151) ≠ 0 := by decide
theorem hpExp738151 : ¬ 738151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738211 : Nat.Prime 738211 := by norm_num
theorem hc1738211 : (K28Cubic.c1 : ZMod 738211) ≠ 0 := by decide
theorem hpExp738211 : ¬ 738211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738217 : Nat.Prime 738217 := by norm_num
theorem hc1738217 : (K28Cubic.c1 : ZMod 738217) ≠ 0 := by decide
theorem hpExp738217 : ¬ 738217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738223 : Nat.Prime 738223 := by norm_num
theorem hc1738223 : (K28Cubic.c1 : ZMod 738223) ≠ 0 := by decide
theorem hpExp738223 : ¬ 738223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738247 : Nat.Prime 738247 := by norm_num
theorem hc1738247 : (K28Cubic.c1 : ZMod 738247) ≠ 0 := by decide
theorem hpExp738247 : ¬ 738247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738301 : Nat.Prime 738301 := by norm_num
theorem hc1738301 : (K28Cubic.c1 : ZMod 738301) ≠ 0 := by decide
theorem hpExp738301 : ¬ 738301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738317 : Nat.Prime 738317 := by norm_num
theorem hc1738317 : (K28Cubic.c1 : ZMod 738317) ≠ 0 := by decide
theorem hpExp738317 : ¬ 738317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738319 : Nat.Prime 738319 := by norm_num
theorem hc1738319 : (K28Cubic.c1 : ZMod 738319) ≠ 0 := by decide
theorem hpExp738319 : ¬ 738319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738341 : Nat.Prime 738341 := by norm_num
theorem hc1738341 : (K28Cubic.c1 : ZMod 738341) ≠ 0 := by decide
theorem hpExp738341 : ¬ 738341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738349 : Nat.Prime 738349 := by norm_num
theorem hc1738349 : (K28Cubic.c1 : ZMod 738349) ≠ 0 := by decide
theorem hpExp738349 : ¬ 738349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738379 : Nat.Prime 738379 := by norm_num
theorem hc1738379 : (K28Cubic.c1 : ZMod 738379) ≠ 0 := by decide
theorem hpExp738379 : ¬ 738379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738383 : Nat.Prime 738383 := by norm_num
theorem hc1738383 : (K28Cubic.c1 : ZMod 738383) ≠ 0 := by decide
theorem hpExp738383 : ¬ 738383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738391 : Nat.Prime 738391 := by norm_num
theorem hc1738391 : (K28Cubic.c1 : ZMod 738391) ≠ 0 := by decide
theorem hpExp738391 : ¬ 738391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738401 : Nat.Prime 738401 := by norm_num
theorem hc1738401 : (K28Cubic.c1 : ZMod 738401) ≠ 0 := by decide
theorem hpExp738401 : ¬ 738401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738421 : Nat.Prime 738421 := by norm_num
theorem hc1738421 : (K28Cubic.c1 : ZMod 738421) ≠ 0 := by decide
theorem hpExp738421 : ¬ 738421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738457 : Nat.Prime 738457 := by norm_num
theorem hc1738457 : (K28Cubic.c1 : ZMod 738457) ≠ 0 := by decide
theorem hpExp738457 : ¬ 738457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738469 : Nat.Prime 738469 := by norm_num
theorem hc1738469 : (K28Cubic.c1 : ZMod 738469) ≠ 0 := by decide
theorem hpExp738469 : ¬ 738469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738509 : Nat.Prime 738509 := by norm_num
theorem hc1738509 : (K28Cubic.c1 : ZMod 738509) ≠ 0 := by decide
theorem hpExp738509 : ¬ 738509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738523 : Nat.Prime 738523 := by norm_num
theorem hc1738523 : (K28Cubic.c1 : ZMod 738523) ≠ 0 := by decide
theorem hpExp738523 : ¬ 738523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738539 : Nat.Prime 738539 := by norm_num
theorem hc1738539 : (K28Cubic.c1 : ZMod 738539) ≠ 0 := by decide
theorem hpExp738539 : ¬ 738539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738547 : Nat.Prime 738547 := by norm_num
theorem hc1738547 : (K28Cubic.c1 : ZMod 738547) ≠ 0 := by decide
theorem hpExp738547 : ¬ 738547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738583 : Nat.Prime 738583 := by norm_num
theorem hc1738583 : (K28Cubic.c1 : ZMod 738583) ≠ 0 := by decide
theorem hpExp738583 : ¬ 738583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738623 : Nat.Prime 738623 := by norm_num
theorem hc1738623 : (K28Cubic.c1 : ZMod 738623) ≠ 0 := by decide
theorem hpExp738623 : ¬ 738623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738707 : Nat.Prime 738707 := by norm_num
theorem hc1738707 : (K28Cubic.c1 : ZMod 738707) ≠ 0 := by decide
theorem hpExp738707 : ¬ 738707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738713 : Nat.Prime 738713 := by norm_num
theorem hc1738713 : (K28Cubic.c1 : ZMod 738713) ≠ 0 := by decide
theorem hpExp738713 : ¬ 738713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738721 : Nat.Prime 738721 := by norm_num
theorem hc1738721 : (K28Cubic.c1 : ZMod 738721) ≠ 0 := by decide
theorem hpExp738721 : ¬ 738721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738797 : Nat.Prime 738797 := by norm_num
theorem hc1738797 : (K28Cubic.c1 : ZMod 738797) ≠ 0 := by decide
theorem hpExp738797 : ¬ 738797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738827 : Nat.Prime 738827 := by norm_num
theorem hc1738827 : (K28Cubic.c1 : ZMod 738827) ≠ 0 := by decide
theorem hpExp738827 : ¬ 738827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738839 : Nat.Prime 738839 := by norm_num
theorem hc1738839 : (K28Cubic.c1 : ZMod 738839) ≠ 0 := by decide
theorem hpExp738839 : ¬ 738839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738847 : Nat.Prime 738847 := by norm_num
theorem hc1738847 : (K28Cubic.c1 : ZMod 738847) ≠ 0 := by decide
theorem hpExp738847 : ¬ 738847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738851 : Nat.Prime 738851 := by norm_num
theorem hc1738851 : (K28Cubic.c1 : ZMod 738851) ≠ 0 := by decide
theorem hpExp738851 : ¬ 738851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738863 : Nat.Prime 738863 := by norm_num
theorem hc1738863 : (K28Cubic.c1 : ZMod 738863) ≠ 0 := by decide
theorem hpExp738863 : ¬ 738863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738917 : Nat.Prime 738917 := by norm_num
theorem hc1738917 : (K28Cubic.c1 : ZMod 738917) ≠ 0 := by decide
theorem hpExp738917 : ¬ 738917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738923 : Nat.Prime 738923 := by norm_num
theorem hc1738923 : (K28Cubic.c1 : ZMod 738923) ≠ 0 := by decide
theorem hpExp738923 : ¬ 738923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738937 : Nat.Prime 738937 := by norm_num
theorem hc1738937 : (K28Cubic.c1 : ZMod 738937) ≠ 0 := by decide
theorem hpExp738937 : ¬ 738937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738953 : Nat.Prime 738953 := by norm_num
theorem hc1738953 : (K28Cubic.c1 : ZMod 738953) ≠ 0 := by decide
theorem hpExp738953 : ¬ 738953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738961 : Nat.Prime 738961 := by norm_num
theorem hc1738961 : (K28Cubic.c1 : ZMod 738961) ≠ 0 := by decide
theorem hpExp738961 : ¬ 738961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp738977 : Nat.Prime 738977 := by norm_num
theorem hc1738977 : (K28Cubic.c1 : ZMod 738977) ≠ 0 := by decide
theorem hpExp738977 : ¬ 738977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 738977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739031 : Nat.Prime 739031 := by norm_num
theorem hc1739031 : (K28Cubic.c1 : ZMod 739031) ≠ 0 := by decide
theorem hpExp739031 : ¬ 739031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739051 : Nat.Prime 739051 := by norm_num
theorem hc1739051 : (K28Cubic.c1 : ZMod 739051) ≠ 0 := by decide
theorem hpExp739051 : ¬ 739051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739061 : Nat.Prime 739061 := by norm_num
theorem hc1739061 : (K28Cubic.c1 : ZMod 739061) ≠ 0 := by decide
theorem hpExp739061 : ¬ 739061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739087 : Nat.Prime 739087 := by norm_num
theorem hc1739087 : (K28Cubic.c1 : ZMod 739087) ≠ 0 := by decide
theorem hpExp739087 : ¬ 739087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739099 : Nat.Prime 739099 := by norm_num
theorem hc1739099 : (K28Cubic.c1 : ZMod 739099) ≠ 0 := by decide
theorem hpExp739099 : ¬ 739099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739111 : Nat.Prime 739111 := by norm_num
theorem hc1739111 : (K28Cubic.c1 : ZMod 739111) ≠ 0 := by decide
theorem hpExp739111 : ¬ 739111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739117 : Nat.Prime 739117 := by norm_num
theorem hc1739117 : (K28Cubic.c1 : ZMod 739117) ≠ 0 := by decide
theorem hpExp739117 : ¬ 739117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739153 : Nat.Prime 739153 := by norm_num
theorem hc1739153 : (K28Cubic.c1 : ZMod 739153) ≠ 0 := by decide
theorem hpExp739153 : ¬ 739153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739163 : Nat.Prime 739163 := by norm_num
theorem hc1739163 : (K28Cubic.c1 : ZMod 739163) ≠ 0 := by decide
theorem hpExp739163 : ¬ 739163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739217 : Nat.Prime 739217 := by norm_num
theorem hc1739217 : (K28Cubic.c1 : ZMod 739217) ≠ 0 := by decide
theorem hpExp739217 : ¬ 739217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739241 : Nat.Prime 739241 := by norm_num
theorem hc1739241 : (K28Cubic.c1 : ZMod 739241) ≠ 0 := by decide
theorem hpExp739241 : ¬ 739241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739253 : Nat.Prime 739253 := by norm_num
theorem hc1739253 : (K28Cubic.c1 : ZMod 739253) ≠ 0 := by decide
theorem hpExp739253 : ¬ 739253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739273 : Nat.Prime 739273 := by norm_num
theorem hc1739273 : (K28Cubic.c1 : ZMod 739273) ≠ 0 := by decide
theorem hpExp739273 : ¬ 739273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739301 : Nat.Prime 739301 := by norm_num
theorem hc1739301 : (K28Cubic.c1 : ZMod 739301) ≠ 0 := by decide
theorem hpExp739301 : ¬ 739301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739303 : Nat.Prime 739303 := by norm_num
theorem hc1739303 : (K28Cubic.c1 : ZMod 739303) ≠ 0 := by decide
theorem hpExp739303 : ¬ 739303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739307 : Nat.Prime 739307 := by norm_num
theorem hc1739307 : (K28Cubic.c1 : ZMod 739307) ≠ 0 := by decide
theorem hpExp739307 : ¬ 739307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739337 : Nat.Prime 739337 := by norm_num
theorem hc1739337 : (K28Cubic.c1 : ZMod 739337) ≠ 0 := by decide
theorem hpExp739337 : ¬ 739337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739351 : Nat.Prime 739351 := by norm_num
theorem hc1739351 : (K28Cubic.c1 : ZMod 739351) ≠ 0 := by decide
theorem hpExp739351 : ¬ 739351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739363 : Nat.Prime 739363 := by norm_num
theorem hc1739363 : (K28Cubic.c1 : ZMod 739363) ≠ 0 := by decide
theorem hpExp739363 : ¬ 739363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739369 : Nat.Prime 739369 := by norm_num
theorem hc1739369 : (K28Cubic.c1 : ZMod 739369) ≠ 0 := by decide
theorem hpExp739369 : ¬ 739369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739373 : Nat.Prime 739373 := by norm_num
theorem hc1739373 : (K28Cubic.c1 : ZMod 739373) ≠ 0 := by decide
theorem hpExp739373 : ¬ 739373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739379 : Nat.Prime 739379 := by norm_num
theorem hc1739379 : (K28Cubic.c1 : ZMod 739379) ≠ 0 := by decide
theorem hpExp739379 : ¬ 739379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739393 : Nat.Prime 739393 := by norm_num
theorem hc1739393 : (K28Cubic.c1 : ZMod 739393) ≠ 0 := by decide
theorem hpExp739393 : ¬ 739393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739399 : Nat.Prime 739399 := by norm_num
theorem hc1739399 : (K28Cubic.c1 : ZMod 739399) ≠ 0 := by decide
theorem hpExp739399 : ¬ 739399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739433 : Nat.Prime 739433 := by norm_num
theorem hc1739433 : (K28Cubic.c1 : ZMod 739433) ≠ 0 := by decide
theorem hpExp739433 : ¬ 739433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739469 : Nat.Prime 739469 := by norm_num
theorem hc1739469 : (K28Cubic.c1 : ZMod 739469) ≠ 0 := by decide
theorem hpExp739469 : ¬ 739469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739493 : Nat.Prime 739493 := by norm_num
theorem hc1739493 : (K28Cubic.c1 : ZMod 739493) ≠ 0 := by decide
theorem hpExp739493 : ¬ 739493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739507 : Nat.Prime 739507 := by norm_num
theorem hc1739507 : (K28Cubic.c1 : ZMod 739507) ≠ 0 := by decide
theorem hpExp739507 : ¬ 739507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739511 : Nat.Prime 739511 := by norm_num
theorem hc1739511 : (K28Cubic.c1 : ZMod 739511) ≠ 0 := by decide
theorem hpExp739511 : ¬ 739511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739513 : Nat.Prime 739513 := by norm_num
theorem hc1739513 : (K28Cubic.c1 : ZMod 739513) ≠ 0 := by decide
theorem hpExp739513 : ¬ 739513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739549 : Nat.Prime 739549 := by norm_num
theorem hc1739549 : (K28Cubic.c1 : ZMod 739549) ≠ 0 := by decide
theorem hpExp739549 : ¬ 739549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739553 : Nat.Prime 739553 := by norm_num
theorem hc1739553 : (K28Cubic.c1 : ZMod 739553) ≠ 0 := by decide
theorem hpExp739553 : ¬ 739553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739579 : Nat.Prime 739579 := by norm_num
theorem hc1739579 : (K28Cubic.c1 : ZMod 739579) ≠ 0 := by decide
theorem hpExp739579 : ¬ 739579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739621 : Nat.Prime 739621 := by norm_num
theorem hc1739621 : (K28Cubic.c1 : ZMod 739621) ≠ 0 := by decide
theorem hpExp739621 : ¬ 739621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739633 : Nat.Prime 739633 := by norm_num
theorem hc1739633 : (K28Cubic.c1 : ZMod 739633) ≠ 0 := by decide
theorem hpExp739633 : ¬ 739633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739693 : Nat.Prime 739693 := by norm_num
theorem hc1739693 : (K28Cubic.c1 : ZMod 739693) ≠ 0 := by decide
theorem hpExp739693 : ¬ 739693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739699 : Nat.Prime 739699 := by norm_num
theorem hc1739699 : (K28Cubic.c1 : ZMod 739699) ≠ 0 := by decide
theorem hpExp739699 : ¬ 739699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739723 : Nat.Prime 739723 := by norm_num
theorem hc1739723 : (K28Cubic.c1 : ZMod 739723) ≠ 0 := by decide
theorem hpExp739723 : ¬ 739723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739751 : Nat.Prime 739751 := by norm_num
theorem hc1739751 : (K28Cubic.c1 : ZMod 739751) ≠ 0 := by decide
theorem hpExp739751 : ¬ 739751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739759 : Nat.Prime 739759 := by norm_num
theorem hc1739759 : (K28Cubic.c1 : ZMod 739759) ≠ 0 := by decide
theorem hpExp739759 : ¬ 739759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739771 : Nat.Prime 739771 := by norm_num
theorem hc1739771 : (K28Cubic.c1 : ZMod 739771) ≠ 0 := by decide
theorem hpExp739771 : ¬ 739771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739777 : Nat.Prime 739777 := by norm_num
theorem hc1739777 : (K28Cubic.c1 : ZMod 739777) ≠ 0 := by decide
theorem hpExp739777 : ¬ 739777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739799 : Nat.Prime 739799 := by norm_num
theorem hc1739799 : (K28Cubic.c1 : ZMod 739799) ≠ 0 := by decide
theorem hpExp739799 : ¬ 739799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739813 : Nat.Prime 739813 := by norm_num
theorem hc1739813 : (K28Cubic.c1 : ZMod 739813) ≠ 0 := by decide
theorem hpExp739813 : ¬ 739813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739861 : Nat.Prime 739861 := by norm_num
theorem hc1739861 : (K28Cubic.c1 : ZMod 739861) ≠ 0 := by decide
theorem hpExp739861 : ¬ 739861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739951 : Nat.Prime 739951 := by norm_num
theorem hc1739951 : (K28Cubic.c1 : ZMod 739951) ≠ 0 := by decide
theorem hpExp739951 : ¬ 739951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739957 : Nat.Prime 739957 := by norm_num
theorem hc1739957 : (K28Cubic.c1 : ZMod 739957) ≠ 0 := by decide
theorem hpExp739957 : ¬ 739957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp739967 : Nat.Prime 739967 := by norm_num
theorem hc1739967 : (K28Cubic.c1 : ZMod 739967) ≠ 0 := by decide
theorem hpExp739967 : ¬ 739967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740011 : Nat.Prime 740011 := by norm_num
theorem hc1740011 : (K28Cubic.c1 : ZMod 740011) ≠ 0 := by decide
theorem hpExp740011 : ¬ 740011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740023 : Nat.Prime 740023 := by norm_num
theorem hc1740023 : (K28Cubic.c1 : ZMod 740023) ≠ 0 := by decide
theorem hpExp740023 : ¬ 740023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740041 : Nat.Prime 740041 := by norm_num
theorem hc1740041 : (K28Cubic.c1 : ZMod 740041) ≠ 0 := by decide
theorem hpExp740041 : ¬ 740041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740099 : Nat.Prime 740099 := by norm_num
theorem hc1740099 : (K28Cubic.c1 : ZMod 740099) ≠ 0 := by decide
theorem hpExp740099 : ¬ 740099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740123 : Nat.Prime 740123 := by norm_num
theorem hc1740123 : (K28Cubic.c1 : ZMod 740123) ≠ 0 := by decide
theorem hpExp740123 : ¬ 740123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740141 : Nat.Prime 740141 := by norm_num
theorem hc1740141 : (K28Cubic.c1 : ZMod 740141) ≠ 0 := by decide
theorem hpExp740141 : ¬ 740141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740143 : Nat.Prime 740143 := by norm_num
theorem hc1740143 : (K28Cubic.c1 : ZMod 740143) ≠ 0 := by decide
theorem hpExp740143 : ¬ 740143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740153 : Nat.Prime 740153 := by norm_num
theorem hc1740153 : (K28Cubic.c1 : ZMod 740153) ≠ 0 := by decide
theorem hpExp740153 : ¬ 740153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740171 : Nat.Prime 740171 := by norm_num
theorem hc1740171 : (K28Cubic.c1 : ZMod 740171) ≠ 0 := by decide
theorem hpExp740171 : ¬ 740171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740189 : Nat.Prime 740189 := by norm_num
theorem hc1740189 : (K28Cubic.c1 : ZMod 740189) ≠ 0 := by decide
theorem hpExp740189 : ¬ 740189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740191 : Nat.Prime 740191 := by norm_num
theorem hc1740191 : (K28Cubic.c1 : ZMod 740191) ≠ 0 := by decide
theorem hpExp740191 : ¬ 740191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740227 : Nat.Prime 740227 := by norm_num
theorem hc1740227 : (K28Cubic.c1 : ZMod 740227) ≠ 0 := by decide
theorem hpExp740227 : ¬ 740227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740237 : Nat.Prime 740237 := by norm_num
theorem hc1740237 : (K28Cubic.c1 : ZMod 740237) ≠ 0 := by decide
theorem hpExp740237 : ¬ 740237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740279 : Nat.Prime 740279 := by norm_num
theorem hc1740279 : (K28Cubic.c1 : ZMod 740279) ≠ 0 := by decide
theorem hpExp740279 : ¬ 740279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740287 : Nat.Prime 740287 := by norm_num
theorem hc1740287 : (K28Cubic.c1 : ZMod 740287) ≠ 0 := by decide
theorem hpExp740287 : ¬ 740287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740303 : Nat.Prime 740303 := by norm_num
theorem hc1740303 : (K28Cubic.c1 : ZMod 740303) ≠ 0 := by decide
theorem hpExp740303 : ¬ 740303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740321 : Nat.Prime 740321 := by norm_num
theorem hc1740321 : (K28Cubic.c1 : ZMod 740321) ≠ 0 := by decide
theorem hpExp740321 : ¬ 740321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740323 : Nat.Prime 740323 := by norm_num
theorem hc1740323 : (K28Cubic.c1 : ZMod 740323) ≠ 0 := by decide
theorem hpExp740323 : ¬ 740323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740329 : Nat.Prime 740329 := by norm_num
theorem hc1740329 : (K28Cubic.c1 : ZMod 740329) ≠ 0 := by decide
theorem hpExp740329 : ¬ 740329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740351 : Nat.Prime 740351 := by norm_num
theorem hc1740351 : (K28Cubic.c1 : ZMod 740351) ≠ 0 := by decide
theorem hpExp740351 : ¬ 740351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740371 : Nat.Prime 740371 := by norm_num
theorem hc1740371 : (K28Cubic.c1 : ZMod 740371) ≠ 0 := by decide
theorem hpExp740371 : ¬ 740371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740387 : Nat.Prime 740387 := by norm_num
theorem hc1740387 : (K28Cubic.c1 : ZMod 740387) ≠ 0 := by decide
theorem hpExp740387 : ¬ 740387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740429 : Nat.Prime 740429 := by norm_num
theorem hc1740429 : (K28Cubic.c1 : ZMod 740429) ≠ 0 := by decide
theorem hpExp740429 : ¬ 740429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740483 : Nat.Prime 740483 := by norm_num
theorem hc1740483 : (K28Cubic.c1 : ZMod 740483) ≠ 0 := by decide
theorem hpExp740483 : ¬ 740483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740513 : Nat.Prime 740513 := by norm_num
theorem hc1740513 : (K28Cubic.c1 : ZMod 740513) ≠ 0 := by decide
theorem hpExp740513 : ¬ 740513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740521 : Nat.Prime 740521 := by norm_num
theorem hc1740521 : (K28Cubic.c1 : ZMod 740521) ≠ 0 := by decide
theorem hpExp740521 : ¬ 740521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740527 : Nat.Prime 740527 := by norm_num
theorem hc1740527 : (K28Cubic.c1 : ZMod 740527) ≠ 0 := by decide
theorem hpExp740527 : ¬ 740527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740549 : Nat.Prime 740549 := by norm_num
theorem hc1740549 : (K28Cubic.c1 : ZMod 740549) ≠ 0 := by decide
theorem hpExp740549 : ¬ 740549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740561 : Nat.Prime 740561 := by norm_num
theorem hc1740561 : (K28Cubic.c1 : ZMod 740561) ≠ 0 := by decide
theorem hpExp740561 : ¬ 740561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740581 : Nat.Prime 740581 := by norm_num
theorem hc1740581 : (K28Cubic.c1 : ZMod 740581) ≠ 0 := by decide
theorem hpExp740581 : ¬ 740581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740599 : Nat.Prime 740599 := by norm_num
theorem hc1740599 : (K28Cubic.c1 : ZMod 740599) ≠ 0 := by decide
theorem hpExp740599 : ¬ 740599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740651 : Nat.Prime 740651 := by norm_num
theorem hc1740651 : (K28Cubic.c1 : ZMod 740651) ≠ 0 := by decide
theorem hpExp740651 : ¬ 740651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740653 : Nat.Prime 740653 := by norm_num
theorem hc1740653 : (K28Cubic.c1 : ZMod 740653) ≠ 0 := by decide
theorem hpExp740653 : ¬ 740653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740659 : Nat.Prime 740659 := by norm_num
theorem hc1740659 : (K28Cubic.c1 : ZMod 740659) ≠ 0 := by decide
theorem hpExp740659 : ¬ 740659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740717 : Nat.Prime 740717 := by norm_num
theorem hc1740717 : (K28Cubic.c1 : ZMod 740717) ≠ 0 := by decide
theorem hpExp740717 : ¬ 740717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740737 : Nat.Prime 740737 := by norm_num
theorem hc1740737 : (K28Cubic.c1 : ZMod 740737) ≠ 0 := by decide
theorem hpExp740737 : ¬ 740737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740801 : Nat.Prime 740801 := by norm_num
theorem hc1740801 : (K28Cubic.c1 : ZMod 740801) ≠ 0 := by decide
theorem hpExp740801 : ¬ 740801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740849 : Nat.Prime 740849 := by norm_num
theorem hc1740849 : (K28Cubic.c1 : ZMod 740849) ≠ 0 := by decide
theorem hpExp740849 : ¬ 740849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740891 : Nat.Prime 740891 := by norm_num
theorem hc1740891 : (K28Cubic.c1 : ZMod 740891) ≠ 0 := by decide
theorem hpExp740891 : ¬ 740891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740893 : Nat.Prime 740893 := by norm_num
theorem hc1740893 : (K28Cubic.c1 : ZMod 740893) ≠ 0 := by decide
theorem hpExp740893 : ¬ 740893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740897 : Nat.Prime 740897 := by norm_num
theorem hc1740897 : (K28Cubic.c1 : ZMod 740897) ≠ 0 := by decide
theorem hpExp740897 : ¬ 740897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740903 : Nat.Prime 740903 := by norm_num
theorem hc1740903 : (K28Cubic.c1 : ZMod 740903) ≠ 0 := by decide
theorem hpExp740903 : ¬ 740903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740939 : Nat.Prime 740939 := by norm_num
theorem hc1740939 : (K28Cubic.c1 : ZMod 740939) ≠ 0 := by decide
theorem hpExp740939 : ¬ 740939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740951 : Nat.Prime 740951 := by norm_num
theorem hc1740951 : (K28Cubic.c1 : ZMod 740951) ≠ 0 := by decide
theorem hpExp740951 : ¬ 740951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp740989 : Nat.Prime 740989 := by norm_num
theorem hc1740989 : (K28Cubic.c1 : ZMod 740989) ≠ 0 := by decide
theorem hpExp740989 : ¬ 740989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 740989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741001 : Nat.Prime 741001 := by norm_num
theorem hc1741001 : (K28Cubic.c1 : ZMod 741001) ≠ 0 := by decide
theorem hpExp741001 : ¬ 741001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741007 : Nat.Prime 741007 := by norm_num
theorem hc1741007 : (K28Cubic.c1 : ZMod 741007) ≠ 0 := by decide
theorem hpExp741007 : ¬ 741007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741011 : Nat.Prime 741011 := by norm_num
theorem hc1741011 : (K28Cubic.c1 : ZMod 741011) ≠ 0 := by decide
theorem hpExp741011 : ¬ 741011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741031 : Nat.Prime 741031 := by norm_num
theorem hc1741031 : (K28Cubic.c1 : ZMod 741031) ≠ 0 := by decide
theorem hpExp741031 : ¬ 741031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741071 : Nat.Prime 741071 := by norm_num
theorem hc1741071 : (K28Cubic.c1 : ZMod 741071) ≠ 0 := by decide
theorem hpExp741071 : ¬ 741071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741077 : Nat.Prime 741077 := by norm_num
theorem hc1741077 : (K28Cubic.c1 : ZMod 741077) ≠ 0 := by decide
theorem hpExp741077 : ¬ 741077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741079 : Nat.Prime 741079 := by norm_num
theorem hc1741079 : (K28Cubic.c1 : ZMod 741079) ≠ 0 := by decide
theorem hpExp741079 : ¬ 741079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741101 : Nat.Prime 741101 := by norm_num
theorem hc1741101 : (K28Cubic.c1 : ZMod 741101) ≠ 0 := by decide
theorem hpExp741101 : ¬ 741101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741121 : Nat.Prime 741121 := by norm_num
theorem hc1741121 : (K28Cubic.c1 : ZMod 741121) ≠ 0 := by decide
theorem hpExp741121 : ¬ 741121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741127 : Nat.Prime 741127 := by norm_num
theorem hc1741127 : (K28Cubic.c1 : ZMod 741127) ≠ 0 := by decide
theorem hpExp741127 : ¬ 741127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741131 : Nat.Prime 741131 := by norm_num
theorem hc1741131 : (K28Cubic.c1 : ZMod 741131) ≠ 0 := by decide
theorem hpExp741131 : ¬ 741131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741137 : Nat.Prime 741137 := by norm_num
theorem hc1741137 : (K28Cubic.c1 : ZMod 741137) ≠ 0 := by decide
theorem hpExp741137 : ¬ 741137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741163 : Nat.Prime 741163 := by norm_num
theorem hc1741163 : (K28Cubic.c1 : ZMod 741163) ≠ 0 := by decide
theorem hpExp741163 : ¬ 741163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741227 : Nat.Prime 741227 := by norm_num
theorem hc1741227 : (K28Cubic.c1 : ZMod 741227) ≠ 0 := by decide
theorem hpExp741227 : ¬ 741227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741229 : Nat.Prime 741229 := by norm_num
theorem hc1741229 : (K28Cubic.c1 : ZMod 741229) ≠ 0 := by decide
theorem hpExp741229 : ¬ 741229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741253 : Nat.Prime 741253 := by norm_num
theorem hc1741253 : (K28Cubic.c1 : ZMod 741253) ≠ 0 := by decide
theorem hpExp741253 : ¬ 741253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741283 : Nat.Prime 741283 := by norm_num
theorem hc1741283 : (K28Cubic.c1 : ZMod 741283) ≠ 0 := by decide
theorem hpExp741283 : ¬ 741283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741337 : Nat.Prime 741337 := by norm_num
theorem hc1741337 : (K28Cubic.c1 : ZMod 741337) ≠ 0 := by decide
theorem hpExp741337 : ¬ 741337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block59136

/-- Raw-root certificates 59136 through 59391; original columns are stored explicitly. -/
def cert59136 : Fin 256 → RootCert := ![
  { original := ⟨59153, by norm_num⟩, p := 737717, hp := Block59136.hp737717, r := 142534, t := 687449, hrt := by decide, hc1 := Block59136.hc1737717, hpExp := Block59136.hpExp737717, ht := by decide },
  { original := ⟨59154, by norm_num⟩, p := 737719, hp := Block59136.hp737719, r := 490264, t := 229773, hrt := by decide, hc1 := Block59136.hc1737719, hpExp := Block59136.hpExp737719, ht := by decide },
  { original := ⟨59155, by norm_num⟩, p := 737729, hp := Block59136.hp737729, r := 166868, t := 321651, hrt := by decide, hc1 := Block59136.hc1737729, hpExp := Block59136.hpExp737729, ht := by decide },
  { original := ⟨59156, by norm_num⟩, p := 737747, hp := Block59136.hp737747, r := 126186, t := 515067, hrt := by decide, hc1 := Block59136.hc1737747, hpExp := Block59136.hpExp737747, ht := by decide },
  { original := ⟨59157, by norm_num⟩, p := 737753, hp := Block59136.hp737753, r := 426579, t := 43251, hrt := by decide, hc1 := Block59136.hc1737753, hpExp := Block59136.hpExp737753, ht := by decide },
  { original := ⟨59158, by norm_num⟩, p := 737753, hp := Block59136.hp737753, r := 626635, t := 239245, hrt := by decide, hc1 := Block59136.hc1737753, hpExp := Block59136.hpExp737753, ht := by decide },
  { original := ⟨59159, by norm_num⟩, p := 737753, hp := Block59136.hp737753, r := 719037, t := 455257, hrt := by decide, hc1 := Block59136.hc1737753, hpExp := Block59136.hpExp737753, ht := by decide },
  { original := ⟨59160, by norm_num⟩, p := 737767, hp := Block59136.hp737767, r := 135620, t := 449712, hrt := by decide, hc1 := Block59136.hc1737767, hpExp := Block59136.hpExp737767, ht := by decide },
  { original := ⟨59161, by norm_num⟩, p := 737773, hp := Block59136.hp737773, r := 24719, t := 523532, hrt := by decide, hc1 := Block59136.hc1737773, hpExp := Block59136.hpExp737773, ht := by decide },
  { original := ⟨59162, by norm_num⟩, p := 737797, hp := Block59136.hp737797, r := 251412, t := 41610, hrt := by decide, hc1 := Block59136.hc1737797, hpExp := Block59136.hpExp737797, ht := by decide },
  { original := ⟨59163, by norm_num⟩, p := 737801, hp := Block59136.hp737801, r := 90580, t := 645060, hrt := by decide, hc1 := Block59136.hc1737801, hpExp := Block59136.hpExp737801, ht := by decide },
  { original := ⟨59164, by norm_num⟩, p := 737843, hp := Block59136.hp737843, r := 488571, t := 690384, hrt := by decide, hc1 := Block59136.hc1737843, hpExp := Block59136.hpExp737843, ht := by decide },
  { original := ⟨59165, by norm_num⟩, p := 737857, hp := Block59136.hp737857, r := 113933, t := 230176, hrt := by decide, hc1 := Block59136.hc1737857, hpExp := Block59136.hpExp737857, ht := by decide },
  { original := ⟨59166, by norm_num⟩, p := 737861, hp := Block59136.hp737861, r := 660596, t := 197553, hrt := by decide, hc1 := Block59136.hc1737861, hpExp := Block59136.hpExp737861, ht := by decide },
  { original := ⟨59167, by norm_num⟩, p := 737873, hp := Block59136.hp737873, r := 623852, t := 80100, hrt := by decide, hc1 := Block59136.hc1737873, hpExp := Block59136.hpExp737873, ht := by decide },
  { original := ⟨59168, by norm_num⟩, p := 737887, hp := Block59136.hp737887, r := 163170, t := 437217, hrt := by decide, hc1 := Block59136.hc1737887, hpExp := Block59136.hpExp737887, ht := by decide },
  { original := ⟨59169, by norm_num⟩, p := 737897, hp := Block59136.hp737897, r := 612654, t := 611297, hrt := by decide, hc1 := Block59136.hc1737897, hpExp := Block59136.hpExp737897, ht := by decide },
  { original := ⟨59170, by norm_num⟩, p := 737921, hp := Block59136.hp737921, r := 73760, t := 364073, hrt := by decide, hc1 := Block59136.hc1737921, hpExp := Block59136.hpExp737921, ht := by decide },
  { original := ⟨59171, by norm_num⟩, p := 737927, hp := Block59136.hp737927, r := 678022, t := 346533, hrt := by decide, hc1 := Block59136.hc1737927, hpExp := Block59136.hpExp737927, ht := by decide },
  { original := ⟨59172, by norm_num⟩, p := 737969, hp := Block59136.hp737969, r := 642941, t := 284962, hrt := by decide, hc1 := Block59136.hc1737969, hpExp := Block59136.hpExp737969, ht := by decide },
  { original := ⟨59173, by norm_num⟩, p := 737981, hp := Block59136.hp737981, r := 604808, t := 522484, hrt := by decide, hc1 := Block59136.hc1737981, hpExp := Block59136.hpExp737981, ht := by decide },
  { original := ⟨59174, by norm_num⟩, p := 737999, hp := Block59136.hp737999, r := 332346, t := 409540, hrt := by decide, hc1 := Block59136.hc1737999, hpExp := Block59136.hpExp737999, ht := by decide },
  { original := ⟨59175, by norm_num⟩, p := 738011, hp := Block59136.hp738011, r := 171218, t := 276127, hrt := by decide, hc1 := Block59136.hc1738011, hpExp := Block59136.hpExp738011, ht := by decide },
  { original := ⟨59176, by norm_num⟩, p := 738043, hp := Block59136.hp738043, r := 386663, t := 511198, hrt := by decide, hc1 := Block59136.hc1738043, hpExp := Block59136.hpExp738043, ht := by decide },
  { original := ⟨59177, by norm_num⟩, p := 738053, hp := Block59136.hp738053, r := 147180, t := 472664, hrt := by decide, hc1 := Block59136.hc1738053, hpExp := Block59136.hpExp738053, ht := by decide },
  { original := ⟨59178, by norm_num⟩, p := 738053, hp := Block59136.hp738053, r := 298254, t := 9852, hrt := by decide, hc1 := Block59136.hc1738053, hpExp := Block59136.hpExp738053, ht := by decide },
  { original := ⟨59179, by norm_num⟩, p := 738053, hp := Block59136.hp738053, r := 305239, t := 255537, hrt := by decide, hc1 := Block59136.hc1738053, hpExp := Block59136.hpExp738053, ht := by decide },
  { original := ⟨59180, by norm_num⟩, p := 738071, hp := Block59136.hp738071, r := 251340, t := 545799, hrt := by decide, hc1 := Block59136.hc1738071, hpExp := Block59136.hpExp738071, ht := by decide },
  { original := ⟨59181, by norm_num⟩, p := 738083, hp := Block59136.hp738083, r := 167289, t := 75731, hrt := by decide, hc1 := Block59136.hc1738083, hpExp := Block59136.hpExp738083, ht := by decide },
  { original := ⟨59182, by norm_num⟩, p := 738151, hp := Block59136.hp738151, r := 385342, t := 714485, hrt := by decide, hc1 := Block59136.hc1738151, hpExp := Block59136.hpExp738151, ht := by decide },
  { original := ⟨59183, by norm_num⟩, p := 738151, hp := Block59136.hp738151, r := 491315, t := 45716, hrt := by decide, hc1 := Block59136.hc1738151, hpExp := Block59136.hpExp738151, ht := by decide },
  { original := ⟨59184, by norm_num⟩, p := 738151, hp := Block59136.hp738151, r := 653954, t := 716101, hrt := by decide, hc1 := Block59136.hc1738151, hpExp := Block59136.hpExp738151, ht := by decide },
  { original := ⟨59185, by norm_num⟩, p := 738211, hp := Block59136.hp738211, r := 335575, t := 86753, hrt := by decide, hc1 := Block59136.hc1738211, hpExp := Block59136.hpExp738211, ht := by decide },
  { original := ⟨59186, by norm_num⟩, p := 738217, hp := Block59136.hp738217, r := 562756, t := 353636, hrt := by decide, hc1 := Block59136.hc1738217, hpExp := Block59136.hpExp738217, ht := by decide },
  { original := ⟨59187, by norm_num⟩, p := 738217, hp := Block59136.hp738217, r := 580606, t := 59051, hrt := by decide, hc1 := Block59136.hc1738217, hpExp := Block59136.hpExp738217, ht := by decide },
  { original := ⟨59188, by norm_num⟩, p := 738217, hp := Block59136.hp738217, r := 621031, t := 325530, hrt := by decide, hc1 := Block59136.hc1738217, hpExp := Block59136.hpExp738217, ht := by decide },
  { original := ⟨59189, by norm_num⟩, p := 738223, hp := Block59136.hp738223, r := 134621, t := 383282, hrt := by decide, hc1 := Block59136.hc1738223, hpExp := Block59136.hpExp738223, ht := by decide },
  { original := ⟨59190, by norm_num⟩, p := 738247, hp := Block59136.hp738247, r := 389692, t := 376099, hrt := by decide, hc1 := Block59136.hc1738247, hpExp := Block59136.hpExp738247, ht := by decide },
  { original := ⟨59191, by norm_num⟩, p := 738301, hp := Block59136.hp738301, r := 227490, t := 296962, hrt := by decide, hc1 := Block59136.hc1738301, hpExp := Block59136.hpExp738301, ht := by decide },
  { original := ⟨59192, by norm_num⟩, p := 738301, hp := Block59136.hp738301, r := 387940, t := 470025, hrt := by decide, hc1 := Block59136.hc1738301, hpExp := Block59136.hpExp738301, ht := by decide },
  { original := ⟨59193, by norm_num⟩, p := 738301, hp := Block59136.hp738301, r := 491177, t := 709615, hrt := by decide, hc1 := Block59136.hc1738301, hpExp := Block59136.hpExp738301, ht := by decide },
  { original := ⟨59194, by norm_num⟩, p := 738317, hp := Block59136.hp738317, r := 527248, t := 577132, hrt := by decide, hc1 := Block59136.hc1738317, hpExp := Block59136.hpExp738317, ht := by decide },
  { original := ⟨59195, by norm_num⟩, p := 738319, hp := Block59136.hp738319, r := 732765, t := 246654, hrt := by decide, hc1 := Block59136.hc1738319, hpExp := Block59136.hpExp738319, ht := by decide },
  { original := ⟨59196, by norm_num⟩, p := 738341, hp := Block59136.hp738341, r := 197265, t := 430951, hrt := by decide, hc1 := Block59136.hc1738341, hpExp := Block59136.hpExp738341, ht := by decide },
  { original := ⟨59197, by norm_num⟩, p := 738341, hp := Block59136.hp738341, r := 264837, t := 242048, hrt := by decide, hc1 := Block59136.hc1738341, hpExp := Block59136.hpExp738341, ht := by decide },
  { original := ⟨59198, by norm_num⟩, p := 738341, hp := Block59136.hp738341, r := 729046, t := 65342, hrt := by decide, hc1 := Block59136.hc1738341, hpExp := Block59136.hpExp738341, ht := by decide },
  { original := ⟨59199, by norm_num⟩, p := 738349, hp := Block59136.hp738349, r := 286567, t := 459026, hrt := by decide, hc1 := Block59136.hc1738349, hpExp := Block59136.hpExp738349, ht := by decide },
  { original := ⟨59200, by norm_num⟩, p := 738379, hp := Block59136.hp738379, r := 711563, t := 309744, hrt := by decide, hc1 := Block59136.hc1738379, hpExp := Block59136.hpExp738379, ht := by decide },
  { original := ⟨59201, by norm_num⟩, p := 738383, hp := Block59136.hp738383, r := 88048, t := 494352, hrt := by decide, hc1 := Block59136.hc1738383, hpExp := Block59136.hpExp738383, ht := by decide },
  { original := ⟨59202, by norm_num⟩, p := 738383, hp := Block59136.hp738383, r := 188930, t := 423415, hrt := by decide, hc1 := Block59136.hc1738383, hpExp := Block59136.hpExp738383, ht := by decide },
  { original := ⟨59203, by norm_num⟩, p := 738383, hp := Block59136.hp738383, r := 433414, t := 558999, hrt := by decide, hc1 := Block59136.hc1738383, hpExp := Block59136.hpExp738383, ht := by decide },
  { original := ⟨59204, by norm_num⟩, p := 738391, hp := Block59136.hp738391, r := 201024, t := 696497, hrt := by decide, hc1 := Block59136.hc1738391, hpExp := Block59136.hpExp738391, ht := by decide },
  { original := ⟨59205, by norm_num⟩, p := 738391, hp := Block59136.hp738391, r := 363951, t := 576510, hrt := by decide, hc1 := Block59136.hc1738391, hpExp := Block59136.hpExp738391, ht := by decide },
  { original := ⟨59206, by norm_num⟩, p := 738391, hp := Block59136.hp738391, r := 408090, t := 203775, hrt := by decide, hc1 := Block59136.hc1738391, hpExp := Block59136.hpExp738391, ht := by decide },
  { original := ⟨59207, by norm_num⟩, p := 738401, hp := Block59136.hp738401, r := 399415, t := 631226, hrt := by decide, hc1 := Block59136.hc1738401, hpExp := Block59136.hpExp738401, ht := by decide },
  { original := ⟨59208, by norm_num⟩, p := 738421, hp := Block59136.hp738421, r := 83264, t := 252050, hrt := by decide, hc1 := Block59136.hc1738421, hpExp := Block59136.hpExp738421, ht := by decide },
  { original := ⟨59209, by norm_num⟩, p := 738457, hp := Block59136.hp738457, r := 298704, t := 261074, hrt := by decide, hc1 := Block59136.hc1738457, hpExp := Block59136.hpExp738457, ht := by decide },
  { original := ⟨59210, by norm_num⟩, p := 738469, hp := Block59136.hp738469, r := 201043, t := 421461, hrt := by decide, hc1 := Block59136.hc1738469, hpExp := Block59136.hpExp738469, ht := by decide },
  { original := ⟨59211, by norm_num⟩, p := 738509, hp := Block59136.hp738509, r := 592456, t := 334093, hrt := by decide, hc1 := Block59136.hc1738509, hpExp := Block59136.hpExp738509, ht := by decide },
  { original := ⟨59212, by norm_num⟩, p := 738523, hp := Block59136.hp738523, r := 148807, t := 330001, hrt := by decide, hc1 := Block59136.hc1738523, hpExp := Block59136.hpExp738523, ht := by decide },
  { original := ⟨59213, by norm_num⟩, p := 738523, hp := Block59136.hp738523, r := 315463, t := 258338, hrt := by decide, hc1 := Block59136.hc1738523, hpExp := Block59136.hpExp738523, ht := by decide },
  { original := ⟨59214, by norm_num⟩, p := 738523, hp := Block59136.hp738523, r := 435802, t := 150184, hrt := by decide, hc1 := Block59136.hc1738523, hpExp := Block59136.hpExp738523, ht := by decide },
  { original := ⟨59215, by norm_num⟩, p := 738539, hp := Block59136.hp738539, r := 41235, t := 123468, hrt := by decide, hc1 := Block59136.hc1738539, hpExp := Block59136.hpExp738539, ht := by decide },
  { original := ⟨59216, by norm_num⟩, p := 738547, hp := Block59136.hp738547, r := 224283, t := 75262, hrt := by decide, hc1 := Block59136.hc1738547, hpExp := Block59136.hpExp738547, ht := by decide },
  { original := ⟨59217, by norm_num⟩, p := 738583, hp := Block59136.hp738583, r := 479612, t := 537584, hrt := by decide, hc1 := Block59136.hc1738583, hpExp := Block59136.hpExp738583, ht := by decide },
  { original := ⟨59218, by norm_num⟩, p := 738623, hp := Block59136.hp738623, r := 664454, t := 542194, hrt := by decide, hc1 := Block59136.hc1738623, hpExp := Block59136.hpExp738623, ht := by decide },
  { original := ⟨59219, by norm_num⟩, p := 738707, hp := Block59136.hp738707, r := 691172, t := 154822, hrt := by decide, hc1 := Block59136.hc1738707, hpExp := Block59136.hpExp738707, ht := by decide },
  { original := ⟨59220, by norm_num⟩, p := 738713, hp := Block59136.hp738713, r := 140426, t := 349198, hrt := by decide, hc1 := Block59136.hc1738713, hpExp := Block59136.hpExp738713, ht := by decide },
  { original := ⟨59221, by norm_num⟩, p := 738713, hp := Block59136.hp738713, r := 286334, t := 624470, hrt := by decide, hc1 := Block59136.hc1738713, hpExp := Block59136.hpExp738713, ht := by decide },
  { original := ⟨59222, by norm_num⟩, p := 738713, hp := Block59136.hp738713, r := 396053, t := 503758, hrt := by decide, hc1 := Block59136.hc1738713, hpExp := Block59136.hpExp738713, ht := by decide },
  { original := ⟨59223, by norm_num⟩, p := 738721, hp := Block59136.hp738721, r := 608515, t := 507431, hrt := by decide, hc1 := Block59136.hc1738721, hpExp := Block59136.hpExp738721, ht := by decide },
  { original := ⟨59224, by norm_num⟩, p := 738797, hp := Block59136.hp738797, r := 111489, t := 143343, hrt := by decide, hc1 := Block59136.hc1738797, hpExp := Block59136.hpExp738797, ht := by decide },
  { original := ⟨59225, by norm_num⟩, p := 738827, hp := Block59136.hp738827, r := 180255, t := 568637, hrt := by decide, hc1 := Block59136.hc1738827, hpExp := Block59136.hpExp738827, ht := by decide },
  { original := ⟨59226, by norm_num⟩, p := 738839, hp := Block59136.hp738839, r := 594045, t := 563878, hrt := by decide, hc1 := Block59136.hc1738839, hpExp := Block59136.hpExp738839, ht := by decide },
  { original := ⟨59227, by norm_num⟩, p := 738847, hp := Block59136.hp738847, r := 476316, t := 122889, hrt := by decide, hc1 := Block59136.hc1738847, hpExp := Block59136.hpExp738847, ht := by decide },
  { original := ⟨59228, by norm_num⟩, p := 738851, hp := Block59136.hp738851, r := 7327, t := 179065, hrt := by decide, hc1 := Block59136.hc1738851, hpExp := Block59136.hpExp738851, ht := by decide },
  { original := ⟨59229, by norm_num⟩, p := 738863, hp := Block59136.hp738863, r := 467657, t := 581878, hrt := by decide, hc1 := Block59136.hc1738863, hpExp := Block59136.hpExp738863, ht := by decide },
  { original := ⟨59230, by norm_num⟩, p := 738863, hp := Block59136.hp738863, r := 540883, t := 24556, hrt := by decide, hc1 := Block59136.hc1738863, hpExp := Block59136.hpExp738863, ht := by decide },
  { original := ⟨59231, by norm_num⟩, p := 738863, hp := Block59136.hp738863, r := 721739, t := 132429, hrt := by decide, hc1 := Block59136.hc1738863, hpExp := Block59136.hpExp738863, ht := by decide },
  { original := ⟨59232, by norm_num⟩, p := 738917, hp := Block59136.hp738917, r := 8337, t := 55586, hrt := by decide, hc1 := Block59136.hc1738917, hpExp := Block59136.hpExp738917, ht := by decide },
  { original := ⟨59233, by norm_num⟩, p := 738923, hp := Block59136.hp738923, r := 327586, t := 251184, hrt := by decide, hc1 := Block59136.hc1738923, hpExp := Block59136.hpExp738923, ht := by decide },
  { original := ⟨59234, by norm_num⟩, p := 738937, hp := Block59136.hp738937, r := 216402, t := 332518, hrt := by decide, hc1 := Block59136.hc1738937, hpExp := Block59136.hpExp738937, ht := by decide },
  { original := ⟨59235, by norm_num⟩, p := 738953, hp := Block59136.hp738953, r := 221489, t := 604788, hrt := by decide, hc1 := Block59136.hc1738953, hpExp := Block59136.hpExp738953, ht := by decide },
  { original := ⟨59236, by norm_num⟩, p := 738961, hp := Block59136.hp738961, r := 726538, t := 601429, hrt := by decide, hc1 := Block59136.hc1738961, hpExp := Block59136.hpExp738961, ht := by decide },
  { original := ⟨59237, by norm_num⟩, p := 738977, hp := Block59136.hp738977, r := 9381, t := 640613, hrt := by decide, hc1 := Block59136.hc1738977, hpExp := Block59136.hpExp738977, ht := by decide },
  { original := ⟨59238, by norm_num⟩, p := 738977, hp := Block59136.hp738977, r := 593953, t := 547431, hrt := by decide, hc1 := Block59136.hc1738977, hpExp := Block59136.hpExp738977, ht := by decide },
  { original := ⟨59239, by norm_num⟩, p := 738977, hp := Block59136.hp738977, r := 669542, t := 289910, hrt := by decide, hc1 := Block59136.hc1738977, hpExp := Block59136.hpExp738977, ht := by decide },
  { original := ⟨59240, by norm_num⟩, p := 739031, hp := Block59136.hp739031, r := 533015, t := 62566, hrt := by decide, hc1 := Block59136.hc1739031, hpExp := Block59136.hpExp739031, ht := by decide },
  { original := ⟨59241, by norm_num⟩, p := 739051, hp := Block59136.hp739051, r := 146410, t := 72805, hrt := by decide, hc1 := Block59136.hc1739051, hpExp := Block59136.hpExp739051, ht := by decide },
  { original := ⟨59242, by norm_num⟩, p := 739051, hp := Block59136.hp739051, r := 146597, t := 662659, hrt := by decide, hc1 := Block59136.hc1739051, hpExp := Block59136.hpExp739051, ht := by decide },
  { original := ⟨59243, by norm_num⟩, p := 739051, hp := Block59136.hp739051, r := 195819, t := 3587, hrt := by decide, hc1 := Block59136.hc1739051, hpExp := Block59136.hpExp739051, ht := by decide },
  { original := ⟨59244, by norm_num⟩, p := 739061, hp := Block59136.hp739061, r := 263254, t := 97305, hrt := by decide, hc1 := Block59136.hc1739061, hpExp := Block59136.hpExp739061, ht := by decide },
  { original := ⟨59245, by norm_num⟩, p := 739061, hp := Block59136.hp739061, r := 425269, t := 564773, hrt := by decide, hc1 := Block59136.hc1739061, hpExp := Block59136.hpExp739061, ht := by decide },
  { original := ⟨59246, by norm_num⟩, p := 739061, hp := Block59136.hp739061, r := 647736, t := 76983, hrt := by decide, hc1 := Block59136.hc1739061, hpExp := Block59136.hpExp739061, ht := by decide },
  { original := ⟨59247, by norm_num⟩, p := 739087, hp := Block59136.hp739087, r := 215213, t := 439936, hrt := by decide, hc1 := Block59136.hc1739087, hpExp := Block59136.hpExp739087, ht := by decide },
  { original := ⟨59248, by norm_num⟩, p := 739099, hp := Block59136.hp739099, r := 330256, t := 146688, hrt := by decide, hc1 := Block59136.hc1739099, hpExp := Block59136.hpExp739099, ht := by decide },
  { original := ⟨59249, by norm_num⟩, p := 739111, hp := Block59136.hp739111, r := 611185, t := 599425, hrt := by decide, hc1 := Block59136.hc1739111, hpExp := Block59136.hpExp739111, ht := by decide },
  { original := ⟨59250, by norm_num⟩, p := 739117, hp := Block59136.hp739117, r := 84698, t := 502378, hrt := by decide, hc1 := Block59136.hc1739117, hpExp := Block59136.hpExp739117, ht := by decide },
  { original := ⟨59251, by norm_num⟩, p := 739153, hp := Block59136.hp739153, r := 148679, t := 455586, hrt := by decide, hc1 := Block59136.hc1739153, hpExp := Block59136.hpExp739153, ht := by decide },
  { original := ⟨59252, by norm_num⟩, p := 739153, hp := Block59136.hp739153, r := 322290, t := 480985, hrt := by decide, hc1 := Block59136.hc1739153, hpExp := Block59136.hpExp739153, ht := by decide },
  { original := ⟨59253, by norm_num⟩, p := 739153, hp := Block59136.hp739153, r := 546485, t := 541735, hrt := by decide, hc1 := Block59136.hc1739153, hpExp := Block59136.hpExp739153, ht := by decide },
  { original := ⟨59254, by norm_num⟩, p := 739163, hp := Block59136.hp739163, r := 200078, t := 551985, hrt := by decide, hc1 := Block59136.hc1739163, hpExp := Block59136.hpExp739163, ht := by decide },
  { original := ⟨59255, by norm_num⟩, p := 739217, hp := Block59136.hp739217, r := 234173, t := 403003, hrt := by decide, hc1 := Block59136.hc1739217, hpExp := Block59136.hpExp739217, ht := by decide },
  { original := ⟨59256, by norm_num⟩, p := 739217, hp := Block59136.hp739217, r := 441398, t := 560246, hrt := by decide, hc1 := Block59136.hc1739217, hpExp := Block59136.hpExp739217, ht := by decide },
  { original := ⟨59257, by norm_num⟩, p := 739217, hp := Block59136.hp739217, r := 450067, t := 515185, hrt := by decide, hc1 := Block59136.hc1739217, hpExp := Block59136.hpExp739217, ht := by decide },
  { original := ⟨59258, by norm_num⟩, p := 739241, hp := Block59136.hp739241, r := 195054, t := 62883, hrt := by decide, hc1 := Block59136.hc1739241, hpExp := Block59136.hpExp739241, ht := by decide },
  { original := ⟨59259, by norm_num⟩, p := 739241, hp := Block59136.hp739241, r := 539806, t := 513493, hrt := by decide, hc1 := Block59136.hc1739241, hpExp := Block59136.hpExp739241, ht := by decide },
  { original := ⟨59260, by norm_num⟩, p := 739241, hp := Block59136.hp739241, r := 660791, t := 162865, hrt := by decide, hc1 := Block59136.hc1739241, hpExp := Block59136.hpExp739241, ht := by decide },
  { original := ⟨59261, by norm_num⟩, p := 739253, hp := Block59136.hp739253, r := 283752, t := 270434, hrt := by decide, hc1 := Block59136.hc1739253, hpExp := Block59136.hpExp739253, ht := by decide },
  { original := ⟨59262, by norm_num⟩, p := 739253, hp := Block59136.hp739253, r := 440273, t := 124338, hrt := by decide, hc1 := Block59136.hc1739253, hpExp := Block59136.hpExp739253, ht := by decide },
  { original := ⟨59263, by norm_num⟩, p := 739253, hp := Block59136.hp739253, r := 646118, t := 344481, hrt := by decide, hc1 := Block59136.hc1739253, hpExp := Block59136.hpExp739253, ht := by decide },
  { original := ⟨59264, by norm_num⟩, p := 739273, hp := Block59136.hp739273, r := 114481, t := 240364, hrt := by decide, hc1 := Block59136.hc1739273, hpExp := Block59136.hpExp739273, ht := by decide },
  { original := ⟨59265, by norm_num⟩, p := 739273, hp := Block59136.hp739273, r := 137299, t := 111411, hrt := by decide, hc1 := Block59136.hc1739273, hpExp := Block59136.hpExp739273, ht := by decide },
  { original := ⟨59266, by norm_num⟩, p := 739273, hp := Block59136.hp739273, r := 572078, t := 387498, hrt := by decide, hc1 := Block59136.hc1739273, hpExp := Block59136.hpExp739273, ht := by decide },
  { original := ⟨59267, by norm_num⟩, p := 739301, hp := Block59136.hp739301, r := 402315, t := 280587, hrt := by decide, hc1 := Block59136.hc1739301, hpExp := Block59136.hpExp739301, ht := by decide },
  { original := ⟨59268, by norm_num⟩, p := 739303, hp := Block59136.hp739303, r := 673442, t := 37221, hrt := by decide, hc1 := Block59136.hc1739303, hpExp := Block59136.hpExp739303, ht := by decide },
  { original := ⟨59269, by norm_num⟩, p := 739303, hp := Block59136.hp739303, r := 701339, t := 317062, hrt := by decide, hc1 := Block59136.hc1739303, hpExp := Block59136.hpExp739303, ht := by decide },
  { original := ⟨59270, by norm_num⟩, p := 739303, hp := Block59136.hp739303, r := 735029, t := 385020, hrt := by decide, hc1 := Block59136.hc1739303, hpExp := Block59136.hpExp739303, ht := by decide },
  { original := ⟨59271, by norm_num⟩, p := 739307, hp := Block59136.hp739307, r := 58331, t := 426400, hrt := by decide, hc1 := Block59136.hc1739307, hpExp := Block59136.hpExp739307, ht := by decide },
  { original := ⟨59272, by norm_num⟩, p := 739307, hp := Block59136.hp739307, r := 350317, t := 720222, hrt := by decide, hc1 := Block59136.hc1739307, hpExp := Block59136.hpExp739307, ht := by decide },
  { original := ⟨59273, by norm_num⟩, p := 739307, hp := Block59136.hp739307, r := 477621, t := 331992, hrt := by decide, hc1 := Block59136.hc1739307, hpExp := Block59136.hpExp739307, ht := by decide },
  { original := ⟨59274, by norm_num⟩, p := 739337, hp := Block59136.hp739337, r := 494471, t := 392372, hrt := by decide, hc1 := Block59136.hc1739337, hpExp := Block59136.hpExp739337, ht := by decide },
  { original := ⟨59275, by norm_num⟩, p := 739351, hp := Block59136.hp739351, r := 274405, t := 460026, hrt := by decide, hc1 := Block59136.hc1739351, hpExp := Block59136.hpExp739351, ht := by decide },
  { original := ⟨59276, by norm_num⟩, p := 739363, hp := Block59136.hp739363, r := 618039, t := 645726, hrt := by decide, hc1 := Block59136.hc1739363, hpExp := Block59136.hpExp739363, ht := by decide },
  { original := ⟨59277, by norm_num⟩, p := 739369, hp := Block59136.hp739369, r := 547073, t := 552823, hrt := by decide, hc1 := Block59136.hc1739369, hpExp := Block59136.hpExp739369, ht := by decide },
  { original := ⟨59278, by norm_num⟩, p := 739373, hp := Block59136.hp739373, r := 696403, t := 196212, hrt := by decide, hc1 := Block59136.hc1739373, hpExp := Block59136.hpExp739373, ht := by decide },
  { original := ⟨59279, by norm_num⟩, p := 739379, hp := Block59136.hp739379, r := 708874, t := 421564, hrt := by decide, hc1 := Block59136.hc1739379, hpExp := Block59136.hpExp739379, ht := by decide },
  { original := ⟨59280, by norm_num⟩, p := 739393, hp := Block59136.hp739393, r := 497638, t := 641397, hrt := by decide, hc1 := Block59136.hc1739393, hpExp := Block59136.hpExp739393, ht := by decide },
  { original := ⟨59281, by norm_num⟩, p := 739399, hp := Block59136.hp739399, r := 56151, t := 688771, hrt := by decide, hc1 := Block59136.hc1739399, hpExp := Block59136.hpExp739399, ht := by decide },
  { original := ⟨59282, by norm_num⟩, p := 739433, hp := Block59136.hp739433, r := 274035, t := 586444, hrt := by decide, hc1 := Block59136.hc1739433, hpExp := Block59136.hpExp739433, ht := by decide },
  { original := ⟨59283, by norm_num⟩, p := 739433, hp := Block59136.hp739433, r := 459035, t := 734491, hrt := by decide, hc1 := Block59136.hc1739433, hpExp := Block59136.hpExp739433, ht := by decide },
  { original := ⟨59284, by norm_num⟩, p := 739433, hp := Block59136.hp739433, r := 465825, t := 157931, hrt := by decide, hc1 := Block59136.hc1739433, hpExp := Block59136.hpExp739433, ht := by decide },
  { original := ⟨59285, by norm_num⟩, p := 739469, hp := Block59136.hp739469, r := 428106, t := 452973, hrt := by decide, hc1 := Block59136.hc1739469, hpExp := Block59136.hpExp739469, ht := by decide },
  { original := ⟨59286, by norm_num⟩, p := 739493, hp := Block59136.hp739493, r := 278446, t := 417194, hrt := by decide, hc1 := Block59136.hc1739493, hpExp := Block59136.hpExp739493, ht := by decide },
  { original := ⟨59287, by norm_num⟩, p := 739493, hp := Block59136.hp739493, r := 377360, t := 120829, hrt := by decide, hc1 := Block59136.hc1739493, hpExp := Block59136.hpExp739493, ht := by decide },
  { original := ⟨59288, by norm_num⟩, p := 739493, hp := Block59136.hp739493, r := 620285, t := 201470, hrt := by decide, hc1 := Block59136.hc1739493, hpExp := Block59136.hpExp739493, ht := by decide },
  { original := ⟨59289, by norm_num⟩, p := 739507, hp := Block59136.hp739507, r := 397271, t := 679445, hrt := by decide, hc1 := Block59136.hc1739507, hpExp := Block59136.hpExp739507, ht := by decide },
  { original := ⟨59290, by norm_num⟩, p := 739507, hp := Block59136.hp739507, r := 498602, t := 434748, hrt := by decide, hc1 := Block59136.hc1739507, hpExp := Block59136.hpExp739507, ht := by decide },
  { original := ⟨59291, by norm_num⟩, p := 739507, hp := Block59136.hp739507, r := 717579, t := 364821, hrt := by decide, hc1 := Block59136.hc1739507, hpExp := Block59136.hpExp739507, ht := by decide },
  { original := ⟨59292, by norm_num⟩, p := 739511, hp := Block59136.hp739511, r := 499007, t := 620224, hrt := by decide, hc1 := Block59136.hc1739511, hpExp := Block59136.hpExp739511, ht := by decide },
  { original := ⟨59293, by norm_num⟩, p := 739513, hp := Block59136.hp739513, r := 208109, t := 33598, hrt := by decide, hc1 := Block59136.hc1739513, hpExp := Block59136.hpExp739513, ht := by decide },
  { original := ⟨59294, by norm_num⟩, p := 739513, hp := Block59136.hp739513, r := 248381, t := 683929, hrt := by decide, hc1 := Block59136.hc1739513, hpExp := Block59136.hpExp739513, ht := by decide },
  { original := ⟨59295, by norm_num⟩, p := 739513, hp := Block59136.hp739513, r := 473329, t := 21986, hrt := by decide, hc1 := Block59136.hc1739513, hpExp := Block59136.hpExp739513, ht := by decide },
  { original := ⟨59296, by norm_num⟩, p := 739549, hp := Block59136.hp739549, r := 706293, t := 319053, hrt := by decide, hc1 := Block59136.hc1739549, hpExp := Block59136.hpExp739549, ht := by decide },
  { original := ⟨59297, by norm_num⟩, p := 739553, hp := Block59136.hp739553, r := 212791, t := 147226, hrt := by decide, hc1 := Block59136.hc1739553, hpExp := Block59136.hpExp739553, ht := by decide },
  { original := ⟨59298, by norm_num⟩, p := 739553, hp := Block59136.hp739553, r := 262387, t := 495501, hrt := by decide, hc1 := Block59136.hc1739553, hpExp := Block59136.hpExp739553, ht := by decide },
  { original := ⟨59299, by norm_num⟩, p := 739553, hp := Block59136.hp739553, r := 493610, t := 96826, hrt := by decide, hc1 := Block59136.hc1739553, hpExp := Block59136.hpExp739553, ht := by decide },
  { original := ⟨59300, by norm_num⟩, p := 739579, hp := Block59136.hp739579, r := 476880, t := 217, hrt := by decide, hc1 := Block59136.hc1739579, hpExp := Block59136.hpExp739579, ht := by decide },
  { original := ⟨59301, by norm_num⟩, p := 739621, hp := Block59136.hp739621, r := 240941, t := 330684, hrt := by decide, hc1 := Block59136.hc1739621, hpExp := Block59136.hpExp739621, ht := by decide },
  { original := ⟨59302, by norm_num⟩, p := 739633, hp := Block59136.hp739633, r := 237496, t := 251469, hrt := by decide, hc1 := Block59136.hc1739633, hpExp := Block59136.hpExp739633, ht := by decide },
  { original := ⟨59303, by norm_num⟩, p := 739693, hp := Block59136.hp739693, r := 102307, t := 503161, hrt := by decide, hc1 := Block59136.hc1739693, hpExp := Block59136.hpExp739693, ht := by decide },
  { original := ⟨59304, by norm_num⟩, p := 739699, hp := Block59136.hp739699, r := 675713, t := 544794, hrt := by decide, hc1 := Block59136.hc1739699, hpExp := Block59136.hpExp739699, ht := by decide },
  { original := ⟨59305, by norm_num⟩, p := 739723, hp := Block59136.hp739723, r := 57288, t := 616673, hrt := by decide, hc1 := Block59136.hc1739723, hpExp := Block59136.hpExp739723, ht := by decide },
  { original := ⟨59306, by norm_num⟩, p := 739723, hp := Block59136.hp739723, r := 239665, t := 9917, hrt := by decide, hc1 := Block59136.hc1739723, hpExp := Block59136.hpExp739723, ht := by decide },
  { original := ⟨59307, by norm_num⟩, p := 739723, hp := Block59136.hp739723, r := 401202, t := 113133, hrt := by decide, hc1 := Block59136.hc1739723, hpExp := Block59136.hpExp739723, ht := by decide },
  { original := ⟨59308, by norm_num⟩, p := 739751, hp := Block59136.hp739751, r := 435749, t := 594183, hrt := by decide, hc1 := Block59136.hc1739751, hpExp := Block59136.hpExp739751, ht := by decide },
  { original := ⟨59309, by norm_num⟩, p := 739759, hp := Block59136.hp739759, r := 245788, t := 245866, hrt := by decide, hc1 := Block59136.hc1739759, hpExp := Block59136.hpExp739759, ht := by decide },
  { original := ⟨59310, by norm_num⟩, p := 739771, hp := Block59136.hp739771, r := 630535, t := 664686, hrt := by decide, hc1 := Block59136.hc1739771, hpExp := Block59136.hpExp739771, ht := by decide },
  { original := ⟨59311, by norm_num⟩, p := 739777, hp := Block59136.hp739777, r := 598634, t := 4269, hrt := by decide, hc1 := Block59136.hc1739777, hpExp := Block59136.hpExp739777, ht := by decide },
  { original := ⟨59312, by norm_num⟩, p := 739799, hp := Block59136.hp739799, r := 109711, t := 561883, hrt := by decide, hc1 := Block59136.hc1739799, hpExp := Block59136.hpExp739799, ht := by decide },
  { original := ⟨59313, by norm_num⟩, p := 739813, hp := Block59136.hp739813, r := 98727, t := 48753, hrt := by decide, hc1 := Block59136.hc1739813, hpExp := Block59136.hpExp739813, ht := by decide },
  { original := ⟨59314, by norm_num⟩, p := 739861, hp := Block59136.hp739861, r := 229998, t := 576041, hrt := by decide, hc1 := Block59136.hc1739861, hpExp := Block59136.hpExp739861, ht := by decide },
  { original := ⟨59315, by norm_num⟩, p := 739951, hp := Block59136.hp739951, r := 350314, t := 391821, hrt := by decide, hc1 := Block59136.hc1739951, hpExp := Block59136.hpExp739951, ht := by decide },
  { original := ⟨59316, by norm_num⟩, p := 739957, hp := Block59136.hp739957, r := 263729, t := 145831, hrt := by decide, hc1 := Block59136.hc1739957, hpExp := Block59136.hpExp739957, ht := by decide },
  { original := ⟨59317, by norm_num⟩, p := 739957, hp := Block59136.hp739957, r := 652187, t := 688481, hrt := by decide, hc1 := Block59136.hc1739957, hpExp := Block59136.hpExp739957, ht := by decide },
  { original := ⟨59318, by norm_num⟩, p := 739957, hp := Block59136.hp739957, r := 681253, t := 645602, hrt := by decide, hc1 := Block59136.hc1739957, hpExp := Block59136.hpExp739957, ht := by decide },
  { original := ⟨59319, by norm_num⟩, p := 739967, hp := Block59136.hp739967, r := 155389, t := 673946, hrt := by decide, hc1 := Block59136.hc1739967, hpExp := Block59136.hpExp739967, ht := by decide },
  { original := ⟨59320, by norm_num⟩, p := 740011, hp := Block59136.hp740011, r := 722382, t := 189162, hrt := by decide, hc1 := Block59136.hc1740011, hpExp := Block59136.hpExp740011, ht := by decide },
  { original := ⟨59321, by norm_num⟩, p := 740023, hp := Block59136.hp740023, r := 292920, t := 719171, hrt := by decide, hc1 := Block59136.hc1740023, hpExp := Block59136.hpExp740023, ht := by decide },
  { original := ⟨59322, by norm_num⟩, p := 740041, hp := Block59136.hp740041, r := 537481, t := 560664, hrt := by decide, hc1 := Block59136.hc1740041, hpExp := Block59136.hpExp740041, ht := by decide },
  { original := ⟨59323, by norm_num⟩, p := 740099, hp := Block59136.hp740099, r := 105339, t := 739089, hrt := by decide, hc1 := Block59136.hc1740099, hpExp := Block59136.hpExp740099, ht := by decide },
  { original := ⟨59324, by norm_num⟩, p := 740099, hp := Block59136.hp740099, r := 451359, t := 681950, hrt := by decide, hc1 := Block59136.hc1740099, hpExp := Block59136.hpExp740099, ht := by decide },
  { original := ⟨59325, by norm_num⟩, p := 740099, hp := Block59136.hp740099, r := 573732, t := 59159, hrt := by decide, hc1 := Block59136.hc1740099, hpExp := Block59136.hpExp740099, ht := by decide },
  { original := ⟨59326, by norm_num⟩, p := 740123, hp := Block59136.hp740123, r := 541746, t := 705913, hrt := by decide, hc1 := Block59136.hc1740123, hpExp := Block59136.hpExp740123, ht := by decide },
  { original := ⟨59327, by norm_num⟩, p := 740141, hp := Block59136.hp740141, r := 555603, t := 400279, hrt := by decide, hc1 := Block59136.hc1740141, hpExp := Block59136.hpExp740141, ht := by decide },
  { original := ⟨59328, by norm_num⟩, p := 740143, hp := Block59136.hp740143, r := 128128, t := 184304, hrt := by decide, hc1 := Block59136.hc1740143, hpExp := Block59136.hpExp740143, ht := by decide },
  { original := ⟨59329, by norm_num⟩, p := 740153, hp := Block59136.hp740153, r := 394221, t := 109904, hrt := by decide, hc1 := Block59136.hc1740153, hpExp := Block59136.hpExp740153, ht := by decide },
  { original := ⟨59330, by norm_num⟩, p := 740171, hp := Block59136.hp740171, r := 555774, t := 197545, hrt := by decide, hc1 := Block59136.hc1740171, hpExp := Block59136.hpExp740171, ht := by decide },
  { original := ⟨59331, by norm_num⟩, p := 740171, hp := Block59136.hp740171, r := 675337, t := 28700, hrt := by decide, hc1 := Block59136.hc1740171, hpExp := Block59136.hpExp740171, ht := by decide },
  { original := ⟨59332, by norm_num⟩, p := 740171, hp := Block59136.hp740171, r := 701847, t := 513926, hrt := by decide, hc1 := Block59136.hc1740171, hpExp := Block59136.hpExp740171, ht := by decide },
  { original := ⟨59333, by norm_num⟩, p := 740189, hp := Block59136.hp740189, r := 285617, t := 334562, hrt := by decide, hc1 := Block59136.hc1740189, hpExp := Block59136.hpExp740189, ht := by decide },
  { original := ⟨59334, by norm_num⟩, p := 740191, hp := Block59136.hp740191, r := 698250, t := 508227, hrt := by decide, hc1 := Block59136.hc1740191, hpExp := Block59136.hpExp740191, ht := by decide },
  { original := ⟨59335, by norm_num⟩, p := 740227, hp := Block59136.hp740227, r := 527682, t := 699391, hrt := by decide, hc1 := Block59136.hc1740227, hpExp := Block59136.hpExp740227, ht := by decide },
  { original := ⟨59336, by norm_num⟩, p := 740237, hp := Block59136.hp740237, r := 498110, t := 248138, hrt := by decide, hc1 := Block59136.hc1740237, hpExp := Block59136.hpExp740237, ht := by decide },
  { original := ⟨59337, by norm_num⟩, p := 740279, hp := Block59136.hp740279, r := 113016, t := 380429, hrt := by decide, hc1 := Block59136.hc1740279, hpExp := Block59136.hpExp740279, ht := by decide },
  { original := ⟨59338, by norm_num⟩, p := 740287, hp := Block59136.hp740287, r := 573592, t := 367502, hrt := by decide, hc1 := Block59136.hc1740287, hpExp := Block59136.hpExp740287, ht := by decide },
  { original := ⟨59339, by norm_num⟩, p := 740303, hp := Block59136.hp740303, r := 120052, t := 496876, hrt := by decide, hc1 := Block59136.hc1740303, hpExp := Block59136.hpExp740303, ht := by decide },
  { original := ⟨59340, by norm_num⟩, p := 740303, hp := Block59136.hp740303, r := 677503, t := 489973, hrt := by decide, hc1 := Block59136.hc1740303, hpExp := Block59136.hpExp740303, ht := by decide },
  { original := ⟨59341, by norm_num⟩, p := 740303, hp := Block59136.hp740303, r := 714570, t := 493757, hrt := by decide, hc1 := Block59136.hc1740303, hpExp := Block59136.hpExp740303, ht := by decide },
  { original := ⟨59342, by norm_num⟩, p := 740321, hp := Block59136.hp740321, r := 458530, t := 702062, hrt := by decide, hc1 := Block59136.hc1740321, hpExp := Block59136.hpExp740321, ht := by decide },
  { original := ⟨59343, by norm_num⟩, p := 740323, hp := Block59136.hp740323, r := 539263, t := 233929, hrt := by decide, hc1 := Block59136.hc1740323, hpExp := Block59136.hpExp740323, ht := by decide },
  { original := ⟨59344, by norm_num⟩, p := 740329, hp := Block59136.hp740329, r := 565485, t := 299477, hrt := by decide, hc1 := Block59136.hc1740329, hpExp := Block59136.hpExp740329, ht := by decide },
  { original := ⟨59345, by norm_num⟩, p := 740351, hp := Block59136.hp740351, r := 485065, t := 191071, hrt := by decide, hc1 := Block59136.hc1740351, hpExp := Block59136.hpExp740351, ht := by decide },
  { original := ⟨59346, by norm_num⟩, p := 740351, hp := Block59136.hp740351, r := 599235, t := 167539, hrt := by decide, hc1 := Block59136.hc1740351, hpExp := Block59136.hpExp740351, ht := by decide },
  { original := ⟨59347, by norm_num⟩, p := 740351, hp := Block59136.hp740351, r := 721550, t := 381741, hrt := by decide, hc1 := Block59136.hc1740351, hpExp := Block59136.hpExp740351, ht := by decide },
  { original := ⟨59348, by norm_num⟩, p := 740371, hp := Block59136.hp740371, r := 665214, t := 463604, hrt := by decide, hc1 := Block59136.hc1740371, hpExp := Block59136.hpExp740371, ht := by decide },
  { original := ⟨59349, by norm_num⟩, p := 740387, hp := Block59136.hp740387, r := 415196, t := 524925, hrt := by decide, hc1 := Block59136.hc1740387, hpExp := Block59136.hpExp740387, ht := by decide },
  { original := ⟨59350, by norm_num⟩, p := 740429, hp := Block59136.hp740429, r := 387939, t := 78046, hrt := by decide, hc1 := Block59136.hc1740429, hpExp := Block59136.hpExp740429, ht := by decide },
  { original := ⟨59351, by norm_num⟩, p := 740483, hp := Block59136.hp740483, r := 171733, t := 313276, hrt := by decide, hc1 := Block59136.hc1740483, hpExp := Block59136.hpExp740483, ht := by decide },
  { original := ⟨59352, by norm_num⟩, p := 740513, hp := Block59136.hp740513, r := 653822, t := 354554, hrt := by decide, hc1 := Block59136.hc1740513, hpExp := Block59136.hpExp740513, ht := by decide },
  { original := ⟨59353, by norm_num⟩, p := 740521, hp := Block59136.hp740521, r := 282842, t := 700045, hrt := by decide, hc1 := Block59136.hc1740521, hpExp := Block59136.hpExp740521, ht := by decide },
  { original := ⟨59354, by norm_num⟩, p := 740527, hp := Block59136.hp740527, r := 333196, t := 399923, hrt := by decide, hc1 := Block59136.hc1740527, hpExp := Block59136.hpExp740527, ht := by decide },
  { original := ⟨59355, by norm_num⟩, p := 740549, hp := Block59136.hp740549, r := 140655, t := 289904, hrt := by decide, hc1 := Block59136.hc1740549, hpExp := Block59136.hpExp740549, ht := by decide },
  { original := ⟨59356, by norm_num⟩, p := 740561, hp := Block59136.hp740561, r := 210557, t := 2833, hrt := by decide, hc1 := Block59136.hc1740561, hpExp := Block59136.hpExp740561, ht := by decide },
  { original := ⟨59357, by norm_num⟩, p := 740561, hp := Block59136.hp740561, r := 463966, t := 736398, hrt := by decide, hc1 := Block59136.hc1740561, hpExp := Block59136.hpExp740561, ht := by decide },
  { original := ⟨59358, by norm_num⟩, p := 740561, hp := Block59136.hp740561, r := 465382, t := 1330, hrt := by decide, hc1 := Block59136.hc1740561, hpExp := Block59136.hpExp740561, ht := by decide },
  { original := ⟨59359, by norm_num⟩, p := 740581, hp := Block59136.hp740581, r := 377274, t := 387355, hrt := by decide, hc1 := Block59136.hc1740581, hpExp := Block59136.hpExp740581, ht := by decide },
  { original := ⟨59360, by norm_num⟩, p := 740581, hp := Block59136.hp740581, r := 410954, t := 735850, hrt := by decide, hc1 := Block59136.hc1740581, hpExp := Block59136.hpExp740581, ht := by decide },
  { original := ⟨59361, by norm_num⟩, p := 740581, hp := Block59136.hp740581, r := 708666, t := 357957, hrt := by decide, hc1 := Block59136.hc1740581, hpExp := Block59136.hpExp740581, ht := by decide },
  { original := ⟨59362, by norm_num⟩, p := 740599, hp := Block59136.hp740599, r := 498383, t := 543723, hrt := by decide, hc1 := Block59136.hc1740599, hpExp := Block59136.hpExp740599, ht := by decide },
  { original := ⟨59363, by norm_num⟩, p := 740651, hp := Block59136.hp740651, r := 400682, t := 274085, hrt := by decide, hc1 := Block59136.hc1740651, hpExp := Block59136.hpExp740651, ht := by decide },
  { original := ⟨59364, by norm_num⟩, p := 740651, hp := Block59136.hp740651, r := 405526, t := 674198, hrt := by decide, hc1 := Block59136.hc1740651, hpExp := Block59136.hpExp740651, ht := by decide },
  { original := ⟨59365, by norm_num⟩, p := 740651, hp := Block59136.hp740651, r := 405903, t := 533019, hrt := by decide, hc1 := Block59136.hc1740651, hpExp := Block59136.hpExp740651, ht := by decide },
  { original := ⟨59366, by norm_num⟩, p := 740653, hp := Block59136.hp740653, r := 652829, t := 679691, hrt := by decide, hc1 := Block59136.hc1740653, hpExp := Block59136.hpExp740653, ht := by decide },
  { original := ⟨59367, by norm_num⟩, p := 740659, hp := Block59136.hp740659, r := 358091, t := 130554, hrt := by decide, hc1 := Block59136.hc1740659, hpExp := Block59136.hpExp740659, ht := by decide },
  { original := ⟨59368, by norm_num⟩, p := 740717, hp := Block59136.hp740717, r := 229371, t := 117967, hrt := by decide, hc1 := Block59136.hc1740717, hpExp := Block59136.hpExp740717, ht := by decide },
  { original := ⟨59369, by norm_num⟩, p := 740737, hp := Block59136.hp740737, r := 111567, t := 156751, hrt := by decide, hc1 := Block59136.hc1740737, hpExp := Block59136.hpExp740737, ht := by decide },
  { original := ⟨59370, by norm_num⟩, p := 740737, hp := Block59136.hp740737, r := 373176, t := 714021, hrt := by decide, hc1 := Block59136.hc1740737, hpExp := Block59136.hpExp740737, ht := by decide },
  { original := ⟨59371, by norm_num⟩, p := 740737, hp := Block59136.hp740737, r := 588063, t := 610702, hrt := by decide, hc1 := Block59136.hc1740737, hpExp := Block59136.hpExp740737, ht := by decide },
  { original := ⟨59372, by norm_num⟩, p := 740801, hp := Block59136.hp740801, r := 688416, t := 419271, hrt := by decide, hc1 := Block59136.hc1740801, hpExp := Block59136.hpExp740801, ht := by decide },
  { original := ⟨59373, by norm_num⟩, p := 740849, hp := Block59136.hp740849, r := 596614, t := 599036, hrt := by decide, hc1 := Block59136.hc1740849, hpExp := Block59136.hpExp740849, ht := by decide },
  { original := ⟨59374, by norm_num⟩, p := 740891, hp := Block59136.hp740891, r := 105538, t := 204715, hrt := by decide, hc1 := Block59136.hc1740891, hpExp := Block59136.hpExp740891, ht := by decide },
  { original := ⟨59375, by norm_num⟩, p := 740893, hp := Block59136.hp740893, r := 379975, t := 286445, hrt := by decide, hc1 := Block59136.hc1740893, hpExp := Block59136.hpExp740893, ht := by decide },
  { original := ⟨59376, by norm_num⟩, p := 740897, hp := Block59136.hp740897, r := 267572, t := 153741, hrt := by decide, hc1 := Block59136.hc1740897, hpExp := Block59136.hpExp740897, ht := by decide },
  { original := ⟨59377, by norm_num⟩, p := 740897, hp := Block59136.hp740897, r := 298986, t := 128310, hrt := by decide, hc1 := Block59136.hc1740897, hpExp := Block59136.hpExp740897, ht := by decide },
  { original := ⟨59378, by norm_num⟩, p := 740897, hp := Block59136.hp740897, r := 333576, t := 458846, hrt := by decide, hc1 := Block59136.hc1740897, hpExp := Block59136.hpExp740897, ht := by decide },
  { original := ⟨59379, by norm_num⟩, p := 740903, hp := Block59136.hp740903, r := 667952, t := 129996, hrt := by decide, hc1 := Block59136.hc1740903, hpExp := Block59136.hpExp740903, ht := by decide },
  { original := ⟨59380, by norm_num⟩, p := 740939, hp := Block59136.hp740939, r := 177746, t := 595542, hrt := by decide, hc1 := Block59136.hc1740939, hpExp := Block59136.hpExp740939, ht := by decide },
  { original := ⟨59381, by norm_num⟩, p := 740951, hp := Block59136.hp740951, r := 128724, t := 294483, hrt := by decide, hc1 := Block59136.hc1740951, hpExp := Block59136.hpExp740951, ht := by decide },
  { original := ⟨59382, by norm_num⟩, p := 740989, hp := Block59136.hp740989, r := 639156, t := 422983, hrt := by decide, hc1 := Block59136.hc1740989, hpExp := Block59136.hpExp740989, ht := by decide },
  { original := ⟨59383, by norm_num⟩, p := 741001, hp := Block59136.hp741001, r := 627613, t := 613228, hrt := by decide, hc1 := Block59136.hc1741001, hpExp := Block59136.hpExp741001, ht := by decide },
  { original := ⟨59384, by norm_num⟩, p := 741007, hp := Block59136.hp741007, r := 492973, t := 379605, hrt := by decide, hc1 := Block59136.hc1741007, hpExp := Block59136.hpExp741007, ht := by decide },
  { original := ⟨59385, by norm_num⟩, p := 741011, hp := Block59136.hp741011, r := 225468, t := 125281, hrt := by decide, hc1 := Block59136.hc1741011, hpExp := Block59136.hpExp741011, ht := by decide },
  { original := ⟨59386, by norm_num⟩, p := 741031, hp := Block59136.hp741031, r := 329996, t := 140865, hrt := by decide, hc1 := Block59136.hc1741031, hpExp := Block59136.hpExp741031, ht := by decide },
  { original := ⟨59387, by norm_num⟩, p := 741031, hp := Block59136.hp741031, r := 571186, t := 262981, hrt := by decide, hc1 := Block59136.hc1741031, hpExp := Block59136.hpExp741031, ht := by decide },
  { original := ⟨59388, by norm_num⟩, p := 741031, hp := Block59136.hp741031, r := 696895, t := 337185, hrt := by decide, hc1 := Block59136.hc1741031, hpExp := Block59136.hpExp741031, ht := by decide },
  { original := ⟨59389, by norm_num⟩, p := 741071, hp := Block59136.hp741071, r := 209397, t := 111755, hrt := by decide, hc1 := Block59136.hc1741071, hpExp := Block59136.hpExp741071, ht := by decide },
  { original := ⟨59390, by norm_num⟩, p := 741077, hp := Block59136.hp741077, r := 503692, t := 18354, hrt := by decide, hc1 := Block59136.hc1741077, hpExp := Block59136.hpExp741077, ht := by decide },
  { original := ⟨59391, by norm_num⟩, p := 741079, hp := Block59136.hp741079, r := 341800, t := 437433, hrt := by decide, hc1 := Block59136.hc1741079, hpExp := Block59136.hpExp741079, ht := by decide },
  { original := ⟨59392, by norm_num⟩, p := 741101, hp := Block59136.hp741101, r := 193206, t := 469621, hrt := by decide, hc1 := Block59136.hc1741101, hpExp := Block59136.hpExp741101, ht := by decide },
  { original := ⟨59393, by norm_num⟩, p := 741101, hp := Block59136.hp741101, r := 409941, t := 366687, hrt := by decide, hc1 := Block59136.hc1741101, hpExp := Block59136.hpExp741101, ht := by decide },
  { original := ⟨59394, by norm_num⟩, p := 741101, hp := Block59136.hp741101, r := 414253, t := 645894, hrt := by decide, hc1 := Block59136.hc1741101, hpExp := Block59136.hpExp741101, ht := by decide },
  { original := ⟨59395, by norm_num⟩, p := 741121, hp := Block59136.hp741121, r := 25957, t := 400940, hrt := by decide, hc1 := Block59136.hc1741121, hpExp := Block59136.hpExp741121, ht := by decide },
  { original := ⟨59396, by norm_num⟩, p := 741127, hp := Block59136.hp741127, r := 4609, t := 649784, hrt := by decide, hc1 := Block59136.hc1741127, hpExp := Block59136.hpExp741127, ht := by decide },
  { original := ⟨59397, by norm_num⟩, p := 741131, hp := Block59136.hp741131, r := 344219, t := 564779, hrt := by decide, hc1 := Block59136.hc1741131, hpExp := Block59136.hpExp741131, ht := by decide },
  { original := ⟨59398, by norm_num⟩, p := 741137, hp := Block59136.hp741137, r := 133507, t := 598455, hrt := by decide, hc1 := Block59136.hc1741137, hpExp := Block59136.hpExp741137, ht := by decide },
  { original := ⟨59399, by norm_num⟩, p := 741163, hp := Block59136.hp741163, r := 153624, t := 261958, hrt := by decide, hc1 := Block59136.hc1741163, hpExp := Block59136.hpExp741163, ht := by decide },
  { original := ⟨59400, by norm_num⟩, p := 741227, hp := Block59136.hp741227, r := 702511, t := 557473, hrt := by decide, hc1 := Block59136.hc1741227, hpExp := Block59136.hpExp741227, ht := by decide },
  { original := ⟨59401, by norm_num⟩, p := 741229, hp := Block59136.hp741229, r := 234328, t := 629150, hrt := by decide, hc1 := Block59136.hc1741229, hpExp := Block59136.hpExp741229, ht := by decide },
  { original := ⟨59402, by norm_num⟩, p := 741229, hp := Block59136.hp741229, r := 287861, t := 540196, hrt := by decide, hc1 := Block59136.hc1741229, hpExp := Block59136.hpExp741229, ht := by decide },
  { original := ⟨59403, by norm_num⟩, p := 741229, hp := Block59136.hp741229, r := 702601, t := 313112, hrt := by decide, hc1 := Block59136.hc1741229, hpExp := Block59136.hpExp741229, ht := by decide },
  { original := ⟨59404, by norm_num⟩, p := 741253, hp := Block59136.hp741253, r := 268691, t := 97801, hrt := by decide, hc1 := Block59136.hc1741253, hpExp := Block59136.hpExp741253, ht := by decide },
  { original := ⟨59405, by norm_num⟩, p := 741283, hp := Block59136.hp741283, r := 387385, t := 306205, hrt := by decide, hc1 := Block59136.hc1741283, hpExp := Block59136.hpExp741283, ht := by decide },
  { original := ⟨59406, by norm_num⟩, p := 741337, hp := Block59136.hp741337, r := 47688, t := 314533, hrt := by decide, hc1 := Block59136.hc1741337, hpExp := Block59136.hpExp741337, ht := by decide },
  { original := ⟨59407, by norm_num⟩, p := 741337, hp := Block59136.hp741337, r := 92193, t := 683995, hrt := by decide, hc1 := Block59136.hc1741337, hpExp := Block59136.hpExp741337, ht := by decide },
  { original := ⟨59408, by norm_num⟩, p := 741337, hp := Block59136.hp741337, r := 112851, t := 484146, hrt := by decide, hc1 := Block59136.hc1741337, hpExp := Block59136.hpExp741337, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime59136 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert59136 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert59136_original : CertSeq 59136 cert59136 := by intro i; fin_cases i <;> rfl

theorem cert59136_rawRoot (i : Fin 256) : rawEval (cert59136 i).p (cert59136 i).r = 0 := by
  exact cert_rawRoot (cert59136 i)

@[simp] theorem prime59136_absNorm (i : Fin 256) :
    (prime59136 i).asIdeal.absNorm = (cert59136 i).p := by
  simp [prime59136]

@[simp] theorem prime59136_inertiaDeg (i : Fin 256) :
    (prime59136 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime59136]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert59136_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert59136_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59136_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59136_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
