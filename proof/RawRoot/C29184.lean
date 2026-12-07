import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block29184
theorem hp340481 : Nat.Prime 340481 := by norm_num
theorem hc1340481 : (K28Cubic.c1 : ZMod 340481) ≠ 0 := by decide
theorem hpExp340481 : ¬ 340481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340519 : Nat.Prime 340519 := by norm_num
theorem hc1340519 : (K28Cubic.c1 : ZMod 340519) ≠ 0 := by decide
theorem hpExp340519 : ¬ 340519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340541 : Nat.Prime 340541 := by norm_num
theorem hc1340541 : (K28Cubic.c1 : ZMod 340541) ≠ 0 := by decide
theorem hpExp340541 : ¬ 340541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340577 : Nat.Prime 340577 := by norm_num
theorem hc1340577 : (K28Cubic.c1 : ZMod 340577) ≠ 0 := by decide
theorem hpExp340577 : ¬ 340577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340591 : Nat.Prime 340591 := by norm_num
theorem hc1340591 : (K28Cubic.c1 : ZMod 340591) ≠ 0 := by decide
theorem hpExp340591 : ¬ 340591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340601 : Nat.Prime 340601 := by norm_num
theorem hc1340601 : (K28Cubic.c1 : ZMod 340601) ≠ 0 := by decide
theorem hpExp340601 : ¬ 340601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340649 : Nat.Prime 340649 := by norm_num
theorem hc1340649 : (K28Cubic.c1 : ZMod 340649) ≠ 0 := by decide
theorem hpExp340649 : ¬ 340649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340661 : Nat.Prime 340661 := by norm_num
theorem hc1340661 : (K28Cubic.c1 : ZMod 340661) ≠ 0 := by decide
theorem hpExp340661 : ¬ 340661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340687 : Nat.Prime 340687 := by norm_num
theorem hc1340687 : (K28Cubic.c1 : ZMod 340687) ≠ 0 := by decide
theorem hpExp340687 : ¬ 340687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340693 : Nat.Prime 340693 := by norm_num
theorem hc1340693 : (K28Cubic.c1 : ZMod 340693) ≠ 0 := by decide
theorem hpExp340693 : ¬ 340693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340709 : Nat.Prime 340709 := by norm_num
theorem hc1340709 : (K28Cubic.c1 : ZMod 340709) ≠ 0 := by decide
theorem hpExp340709 : ¬ 340709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340757 : Nat.Prime 340757 := by norm_num
theorem hc1340757 : (K28Cubic.c1 : ZMod 340757) ≠ 0 := by decide
theorem hpExp340757 : ¬ 340757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340777 : Nat.Prime 340777 := by norm_num
theorem hc1340777 : (K28Cubic.c1 : ZMod 340777) ≠ 0 := by decide
theorem hpExp340777 : ¬ 340777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340787 : Nat.Prime 340787 := by norm_num
theorem hc1340787 : (K28Cubic.c1 : ZMod 340787) ≠ 0 := by decide
theorem hpExp340787 : ¬ 340787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340789 : Nat.Prime 340789 := by norm_num
theorem hc1340789 : (K28Cubic.c1 : ZMod 340789) ≠ 0 := by decide
theorem hpExp340789 : ¬ 340789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340793 : Nat.Prime 340793 := by norm_num
theorem hc1340793 : (K28Cubic.c1 : ZMod 340793) ≠ 0 := by decide
theorem hpExp340793 : ¬ 340793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340811 : Nat.Prime 340811 := by norm_num
theorem hc1340811 : (K28Cubic.c1 : ZMod 340811) ≠ 0 := by decide
theorem hpExp340811 : ¬ 340811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340859 : Nat.Prime 340859 := by norm_num
theorem hc1340859 : (K28Cubic.c1 : ZMod 340859) ≠ 0 := by decide
theorem hpExp340859 : ¬ 340859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340877 : Nat.Prime 340877 := by norm_num
theorem hc1340877 : (K28Cubic.c1 : ZMod 340877) ≠ 0 := by decide
theorem hpExp340877 : ¬ 340877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340897 : Nat.Prime 340897 := by norm_num
theorem hc1340897 : (K28Cubic.c1 : ZMod 340897) ≠ 0 := by decide
theorem hpExp340897 : ¬ 340897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340903 : Nat.Prime 340903 := by norm_num
theorem hc1340903 : (K28Cubic.c1 : ZMod 340903) ≠ 0 := by decide
theorem hpExp340903 : ¬ 340903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340909 : Nat.Prime 340909 := by norm_num
theorem hc1340909 : (K28Cubic.c1 : ZMod 340909) ≠ 0 := by decide
theorem hpExp340909 : ¬ 340909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340913 : Nat.Prime 340913 := by norm_num
theorem hc1340913 : (K28Cubic.c1 : ZMod 340913) ≠ 0 := by decide
theorem hpExp340913 : ¬ 340913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340931 : Nat.Prime 340931 := by norm_num
theorem hc1340931 : (K28Cubic.c1 : ZMod 340931) ≠ 0 := by decide
theorem hpExp340931 : ¬ 340931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340937 : Nat.Prime 340937 := by norm_num
theorem hc1340937 : (K28Cubic.c1 : ZMod 340937) ≠ 0 := by decide
theorem hpExp340937 : ¬ 340937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340979 : Nat.Prime 340979 := by norm_num
theorem hc1340979 : (K28Cubic.c1 : ZMod 340979) ≠ 0 := by decide
theorem hpExp340979 : ¬ 340979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341027 : Nat.Prime 341027 := by norm_num
theorem hc1341027 : (K28Cubic.c1 : ZMod 341027) ≠ 0 := by decide
theorem hpExp341027 : ¬ 341027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341041 : Nat.Prime 341041 := by norm_num
theorem hc1341041 : (K28Cubic.c1 : ZMod 341041) ≠ 0 := by decide
theorem hpExp341041 : ¬ 341041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341057 : Nat.Prime 341057 := by norm_num
theorem hc1341057 : (K28Cubic.c1 : ZMod 341057) ≠ 0 := by decide
theorem hpExp341057 : ¬ 341057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341059 : Nat.Prime 341059 := by norm_num
theorem hc1341059 : (K28Cubic.c1 : ZMod 341059) ≠ 0 := by decide
theorem hpExp341059 : ¬ 341059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341083 : Nat.Prime 341083 := by norm_num
theorem hc1341083 : (K28Cubic.c1 : ZMod 341083) ≠ 0 := by decide
theorem hpExp341083 : ¬ 341083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341087 : Nat.Prime 341087 := by norm_num
theorem hc1341087 : (K28Cubic.c1 : ZMod 341087) ≠ 0 := by decide
theorem hpExp341087 : ¬ 341087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341123 : Nat.Prime 341123 := by norm_num
theorem hc1341123 : (K28Cubic.c1 : ZMod 341123) ≠ 0 := by decide
theorem hpExp341123 : ¬ 341123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341141 : Nat.Prime 341141 := by norm_num
theorem hc1341141 : (K28Cubic.c1 : ZMod 341141) ≠ 0 := by decide
theorem hpExp341141 : ¬ 341141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341191 : Nat.Prime 341191 := by norm_num
theorem hc1341191 : (K28Cubic.c1 : ZMod 341191) ≠ 0 := by decide
theorem hpExp341191 : ¬ 341191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341219 : Nat.Prime 341219 := by norm_num
theorem hc1341219 : (K28Cubic.c1 : ZMod 341219) ≠ 0 := by decide
theorem hpExp341219 : ¬ 341219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341227 : Nat.Prime 341227 := by norm_num
theorem hc1341227 : (K28Cubic.c1 : ZMod 341227) ≠ 0 := by decide
theorem hpExp341227 : ¬ 341227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341281 : Nat.Prime 341281 := by norm_num
theorem hc1341281 : (K28Cubic.c1 : ZMod 341281) ≠ 0 := by decide
theorem hpExp341281 : ¬ 341281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341303 : Nat.Prime 341303 := by norm_num
theorem hc1341303 : (K28Cubic.c1 : ZMod 341303) ≠ 0 := by decide
theorem hpExp341303 : ¬ 341303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341311 : Nat.Prime 341311 := by norm_num
theorem hc1341311 : (K28Cubic.c1 : ZMod 341311) ≠ 0 := by decide
theorem hpExp341311 : ¬ 341311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341321 : Nat.Prime 341321 := by norm_num
theorem hc1341321 : (K28Cubic.c1 : ZMod 341321) ≠ 0 := by decide
theorem hpExp341321 : ¬ 341321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341333 : Nat.Prime 341333 := by norm_num
theorem hc1341333 : (K28Cubic.c1 : ZMod 341333) ≠ 0 := by decide
theorem hpExp341333 : ¬ 341333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341357 : Nat.Prime 341357 := by norm_num
theorem hc1341357 : (K28Cubic.c1 : ZMod 341357) ≠ 0 := by decide
theorem hpExp341357 : ¬ 341357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341423 : Nat.Prime 341423 := by norm_num
theorem hc1341423 : (K28Cubic.c1 : ZMod 341423) ≠ 0 := by decide
theorem hpExp341423 : ¬ 341423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341443 : Nat.Prime 341443 := by norm_num
theorem hc1341443 : (K28Cubic.c1 : ZMod 341443) ≠ 0 := by decide
theorem hpExp341443 : ¬ 341443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341447 : Nat.Prime 341447 := by norm_num
theorem hc1341447 : (K28Cubic.c1 : ZMod 341447) ≠ 0 := by decide
theorem hpExp341447 : ¬ 341447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341461 : Nat.Prime 341461 := by norm_num
theorem hc1341461 : (K28Cubic.c1 : ZMod 341461) ≠ 0 := by decide
theorem hpExp341461 : ¬ 341461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341491 : Nat.Prime 341491 := by norm_num
theorem hc1341491 : (K28Cubic.c1 : ZMod 341491) ≠ 0 := by decide
theorem hpExp341491 : ¬ 341491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341507 : Nat.Prime 341507 := by norm_num
theorem hc1341507 : (K28Cubic.c1 : ZMod 341507) ≠ 0 := by decide
theorem hpExp341507 : ¬ 341507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341521 : Nat.Prime 341521 := by norm_num
theorem hc1341521 : (K28Cubic.c1 : ZMod 341521) ≠ 0 := by decide
theorem hpExp341521 : ¬ 341521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341569 : Nat.Prime 341569 := by norm_num
theorem hc1341569 : (K28Cubic.c1 : ZMod 341569) ≠ 0 := by decide
theorem hpExp341569 : ¬ 341569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341587 : Nat.Prime 341587 := by norm_num
theorem hc1341587 : (K28Cubic.c1 : ZMod 341587) ≠ 0 := by decide
theorem hpExp341587 : ¬ 341587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341597 : Nat.Prime 341597 := by norm_num
theorem hc1341597 : (K28Cubic.c1 : ZMod 341597) ≠ 0 := by decide
theorem hpExp341597 : ¬ 341597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341603 : Nat.Prime 341603 := by norm_num
theorem hc1341603 : (K28Cubic.c1 : ZMod 341603) ≠ 0 := by decide
theorem hpExp341603 : ¬ 341603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341641 : Nat.Prime 341641 := by norm_num
theorem hc1341641 : (K28Cubic.c1 : ZMod 341641) ≠ 0 := by decide
theorem hpExp341641 : ¬ 341641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341687 : Nat.Prime 341687 := by norm_num
theorem hc1341687 : (K28Cubic.c1 : ZMod 341687) ≠ 0 := by decide
theorem hpExp341687 : ¬ 341687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341729 : Nat.Prime 341729 := by norm_num
theorem hc1341729 : (K28Cubic.c1 : ZMod 341729) ≠ 0 := by decide
theorem hpExp341729 : ¬ 341729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341743 : Nat.Prime 341743 := by norm_num
theorem hc1341743 : (K28Cubic.c1 : ZMod 341743) ≠ 0 := by decide
theorem hpExp341743 : ¬ 341743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341749 : Nat.Prime 341749 := by norm_num
theorem hc1341749 : (K28Cubic.c1 : ZMod 341749) ≠ 0 := by decide
theorem hpExp341749 : ¬ 341749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341771 : Nat.Prime 341771 := by norm_num
theorem hc1341771 : (K28Cubic.c1 : ZMod 341771) ≠ 0 := by decide
theorem hpExp341771 : ¬ 341771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341813 : Nat.Prime 341813 := by norm_num
theorem hc1341813 : (K28Cubic.c1 : ZMod 341813) ≠ 0 := by decide
theorem hpExp341813 : ¬ 341813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341839 : Nat.Prime 341839 := by norm_num
theorem hc1341839 : (K28Cubic.c1 : ZMod 341839) ≠ 0 := by decide
theorem hpExp341839 : ¬ 341839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341851 : Nat.Prime 341851 := by norm_num
theorem hc1341851 : (K28Cubic.c1 : ZMod 341851) ≠ 0 := by decide
theorem hpExp341851 : ¬ 341851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341863 : Nat.Prime 341863 := by norm_num
theorem hc1341863 : (K28Cubic.c1 : ZMod 341863) ≠ 0 := by decide
theorem hpExp341863 : ¬ 341863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341879 : Nat.Prime 341879 := by norm_num
theorem hc1341879 : (K28Cubic.c1 : ZMod 341879) ≠ 0 := by decide
theorem hpExp341879 : ¬ 341879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341947 : Nat.Prime 341947 := by norm_num
theorem hc1341947 : (K28Cubic.c1 : ZMod 341947) ≠ 0 := by decide
theorem hpExp341947 : ¬ 341947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341953 : Nat.Prime 341953 := by norm_num
theorem hc1341953 : (K28Cubic.c1 : ZMod 341953) ≠ 0 := by decide
theorem hpExp341953 : ¬ 341953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341959 : Nat.Prime 341959 := by norm_num
theorem hc1341959 : (K28Cubic.c1 : ZMod 341959) ≠ 0 := by decide
theorem hpExp341959 : ¬ 341959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341963 : Nat.Prime 341963 := by norm_num
theorem hc1341963 : (K28Cubic.c1 : ZMod 341963) ≠ 0 := by decide
theorem hpExp341963 : ¬ 341963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp341993 : Nat.Prime 341993 := by norm_num
theorem hc1341993 : (K28Cubic.c1 : ZMod 341993) ≠ 0 := by decide
theorem hpExp341993 : ¬ 341993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 341993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342037 : Nat.Prime 342037 := by norm_num
theorem hc1342037 : (K28Cubic.c1 : ZMod 342037) ≠ 0 := by decide
theorem hpExp342037 : ¬ 342037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342047 : Nat.Prime 342047 := by norm_num
theorem hc1342047 : (K28Cubic.c1 : ZMod 342047) ≠ 0 := by decide
theorem hpExp342047 : ¬ 342047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342049 : Nat.Prime 342049 := by norm_num
theorem hc1342049 : (K28Cubic.c1 : ZMod 342049) ≠ 0 := by decide
theorem hpExp342049 : ¬ 342049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342061 : Nat.Prime 342061 := by norm_num
theorem hc1342061 : (K28Cubic.c1 : ZMod 342061) ≠ 0 := by decide
theorem hpExp342061 : ¬ 342061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342071 : Nat.Prime 342071 := by norm_num
theorem hc1342071 : (K28Cubic.c1 : ZMod 342071) ≠ 0 := by decide
theorem hpExp342071 : ¬ 342071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342073 : Nat.Prime 342073 := by norm_num
theorem hc1342073 : (K28Cubic.c1 : ZMod 342073) ≠ 0 := by decide
theorem hpExp342073 : ¬ 342073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342101 : Nat.Prime 342101 := by norm_num
theorem hc1342101 : (K28Cubic.c1 : ZMod 342101) ≠ 0 := by decide
theorem hpExp342101 : ¬ 342101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342179 : Nat.Prime 342179 := by norm_num
theorem hc1342179 : (K28Cubic.c1 : ZMod 342179) ≠ 0 := by decide
theorem hpExp342179 : ¬ 342179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342197 : Nat.Prime 342197 := by norm_num
theorem hc1342197 : (K28Cubic.c1 : ZMod 342197) ≠ 0 := by decide
theorem hpExp342197 : ¬ 342197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342211 : Nat.Prime 342211 := by norm_num
theorem hc1342211 : (K28Cubic.c1 : ZMod 342211) ≠ 0 := by decide
theorem hpExp342211 : ¬ 342211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342239 : Nat.Prime 342239 := by norm_num
theorem hc1342239 : (K28Cubic.c1 : ZMod 342239) ≠ 0 := by decide
theorem hpExp342239 : ¬ 342239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342257 : Nat.Prime 342257 := by norm_num
theorem hc1342257 : (K28Cubic.c1 : ZMod 342257) ≠ 0 := by decide
theorem hpExp342257 : ¬ 342257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342283 : Nat.Prime 342283 := by norm_num
theorem hc1342283 : (K28Cubic.c1 : ZMod 342283) ≠ 0 := by decide
theorem hpExp342283 : ¬ 342283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342299 : Nat.Prime 342299 := by norm_num
theorem hc1342299 : (K28Cubic.c1 : ZMod 342299) ≠ 0 := by decide
theorem hpExp342299 : ¬ 342299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342319 : Nat.Prime 342319 := by norm_num
theorem hc1342319 : (K28Cubic.c1 : ZMod 342319) ≠ 0 := by decide
theorem hpExp342319 : ¬ 342319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342337 : Nat.Prime 342337 := by norm_num
theorem hc1342337 : (K28Cubic.c1 : ZMod 342337) ≠ 0 := by decide
theorem hpExp342337 : ¬ 342337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342341 : Nat.Prime 342341 := by norm_num
theorem hc1342341 : (K28Cubic.c1 : ZMod 342341) ≠ 0 := by decide
theorem hpExp342341 : ¬ 342341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342343 : Nat.Prime 342343 := by norm_num
theorem hc1342343 : (K28Cubic.c1 : ZMod 342343) ≠ 0 := by decide
theorem hpExp342343 : ¬ 342343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342347 : Nat.Prime 342347 := by norm_num
theorem hc1342347 : (K28Cubic.c1 : ZMod 342347) ≠ 0 := by decide
theorem hpExp342347 : ¬ 342347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342359 : Nat.Prime 342359 := by norm_num
theorem hc1342359 : (K28Cubic.c1 : ZMod 342359) ≠ 0 := by decide
theorem hpExp342359 : ¬ 342359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342371 : Nat.Prime 342371 := by norm_num
theorem hc1342371 : (K28Cubic.c1 : ZMod 342371) ≠ 0 := by decide
theorem hpExp342371 : ¬ 342371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342373 : Nat.Prime 342373 := by norm_num
theorem hc1342373 : (K28Cubic.c1 : ZMod 342373) ≠ 0 := by decide
theorem hpExp342373 : ¬ 342373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342379 : Nat.Prime 342379 := by norm_num
theorem hc1342379 : (K28Cubic.c1 : ZMod 342379) ≠ 0 := by decide
theorem hpExp342379 : ¬ 342379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342389 : Nat.Prime 342389 := by norm_num
theorem hc1342389 : (K28Cubic.c1 : ZMod 342389) ≠ 0 := by decide
theorem hpExp342389 : ¬ 342389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342413 : Nat.Prime 342413 := by norm_num
theorem hc1342413 : (K28Cubic.c1 : ZMod 342413) ≠ 0 := by decide
theorem hpExp342413 : ¬ 342413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342421 : Nat.Prime 342421 := by norm_num
theorem hc1342421 : (K28Cubic.c1 : ZMod 342421) ≠ 0 := by decide
theorem hpExp342421 : ¬ 342421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342451 : Nat.Prime 342451 := by norm_num
theorem hc1342451 : (K28Cubic.c1 : ZMod 342451) ≠ 0 := by decide
theorem hpExp342451 : ¬ 342451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342469 : Nat.Prime 342469 := by norm_num
theorem hc1342469 : (K28Cubic.c1 : ZMod 342469) ≠ 0 := by decide
theorem hpExp342469 : ¬ 342469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342481 : Nat.Prime 342481 := by norm_num
theorem hc1342481 : (K28Cubic.c1 : ZMod 342481) ≠ 0 := by decide
theorem hpExp342481 : ¬ 342481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342497 : Nat.Prime 342497 := by norm_num
theorem hc1342497 : (K28Cubic.c1 : ZMod 342497) ≠ 0 := by decide
theorem hpExp342497 : ¬ 342497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342521 : Nat.Prime 342521 := by norm_num
theorem hc1342521 : (K28Cubic.c1 : ZMod 342521) ≠ 0 := by decide
theorem hpExp342521 : ¬ 342521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342547 : Nat.Prime 342547 := by norm_num
theorem hc1342547 : (K28Cubic.c1 : ZMod 342547) ≠ 0 := by decide
theorem hpExp342547 : ¬ 342547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342553 : Nat.Prime 342553 := by norm_num
theorem hc1342553 : (K28Cubic.c1 : ZMod 342553) ≠ 0 := by decide
theorem hpExp342553 : ¬ 342553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342569 : Nat.Prime 342569 := by norm_num
theorem hc1342569 : (K28Cubic.c1 : ZMod 342569) ≠ 0 := by decide
theorem hpExp342569 : ¬ 342569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342593 : Nat.Prime 342593 := by norm_num
theorem hc1342593 : (K28Cubic.c1 : ZMod 342593) ≠ 0 := by decide
theorem hpExp342593 : ¬ 342593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342647 : Nat.Prime 342647 := by norm_num
theorem hc1342647 : (K28Cubic.c1 : ZMod 342647) ≠ 0 := by decide
theorem hpExp342647 : ¬ 342647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342653 : Nat.Prime 342653 := by norm_num
theorem hc1342653 : (K28Cubic.c1 : ZMod 342653) ≠ 0 := by decide
theorem hpExp342653 : ¬ 342653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342659 : Nat.Prime 342659 := by norm_num
theorem hc1342659 : (K28Cubic.c1 : ZMod 342659) ≠ 0 := by decide
theorem hpExp342659 : ¬ 342659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342673 : Nat.Prime 342673 := by norm_num
theorem hc1342673 : (K28Cubic.c1 : ZMod 342673) ≠ 0 := by decide
theorem hpExp342673 : ¬ 342673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342679 : Nat.Prime 342679 := by norm_num
theorem hc1342679 : (K28Cubic.c1 : ZMod 342679) ≠ 0 := by decide
theorem hpExp342679 : ¬ 342679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342691 : Nat.Prime 342691 := by norm_num
theorem hc1342691 : (K28Cubic.c1 : ZMod 342691) ≠ 0 := by decide
theorem hpExp342691 : ¬ 342691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342697 : Nat.Prime 342697 := by norm_num
theorem hc1342697 : (K28Cubic.c1 : ZMod 342697) ≠ 0 := by decide
theorem hpExp342697 : ¬ 342697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342733 : Nat.Prime 342733 := by norm_num
theorem hc1342733 : (K28Cubic.c1 : ZMod 342733) ≠ 0 := by decide
theorem hpExp342733 : ¬ 342733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342791 : Nat.Prime 342791 := by norm_num
theorem hc1342791 : (K28Cubic.c1 : ZMod 342791) ≠ 0 := by decide
theorem hpExp342791 : ¬ 342791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342847 : Nat.Prime 342847 := by norm_num
theorem hc1342847 : (K28Cubic.c1 : ZMod 342847) ≠ 0 := by decide
theorem hpExp342847 : ¬ 342847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342863 : Nat.Prime 342863 := by norm_num
theorem hc1342863 : (K28Cubic.c1 : ZMod 342863) ≠ 0 := by decide
theorem hpExp342863 : ¬ 342863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342889 : Nat.Prime 342889 := by norm_num
theorem hc1342889 : (K28Cubic.c1 : ZMod 342889) ≠ 0 := by decide
theorem hpExp342889 : ¬ 342889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342899 : Nat.Prime 342899 := by norm_num
theorem hc1342899 : (K28Cubic.c1 : ZMod 342899) ≠ 0 := by decide
theorem hpExp342899 : ¬ 342899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342929 : Nat.Prime 342929 := by norm_num
theorem hc1342929 : (K28Cubic.c1 : ZMod 342929) ≠ 0 := by decide
theorem hpExp342929 : ¬ 342929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342971 : Nat.Prime 342971 := by norm_num
theorem hc1342971 : (K28Cubic.c1 : ZMod 342971) ≠ 0 := by decide
theorem hpExp342971 : ¬ 342971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp342989 : Nat.Prime 342989 := by norm_num
theorem hc1342989 : (K28Cubic.c1 : ZMod 342989) ≠ 0 := by decide
theorem hpExp342989 : ¬ 342989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 342989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343019 : Nat.Prime 343019 := by norm_num
theorem hc1343019 : (K28Cubic.c1 : ZMod 343019) ≠ 0 := by decide
theorem hpExp343019 : ¬ 343019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343037 : Nat.Prime 343037 := by norm_num
theorem hc1343037 : (K28Cubic.c1 : ZMod 343037) ≠ 0 := by decide
theorem hpExp343037 : ¬ 343037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343051 : Nat.Prime 343051 := by norm_num
theorem hc1343051 : (K28Cubic.c1 : ZMod 343051) ≠ 0 := by decide
theorem hpExp343051 : ¬ 343051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343073 : Nat.Prime 343073 := by norm_num
theorem hc1343073 : (K28Cubic.c1 : ZMod 343073) ≠ 0 := by decide
theorem hpExp343073 : ¬ 343073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343081 : Nat.Prime 343081 := by norm_num
theorem hc1343081 : (K28Cubic.c1 : ZMod 343081) ≠ 0 := by decide
theorem hpExp343081 : ¬ 343081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343087 : Nat.Prime 343087 := by norm_num
theorem hc1343087 : (K28Cubic.c1 : ZMod 343087) ≠ 0 := by decide
theorem hpExp343087 : ¬ 343087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343127 : Nat.Prime 343127 := by norm_num
theorem hc1343127 : (K28Cubic.c1 : ZMod 343127) ≠ 0 := by decide
theorem hpExp343127 : ¬ 343127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343153 : Nat.Prime 343153 := by norm_num
theorem hc1343153 : (K28Cubic.c1 : ZMod 343153) ≠ 0 := by decide
theorem hpExp343153 : ¬ 343153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343169 : Nat.Prime 343169 := by norm_num
theorem hc1343169 : (K28Cubic.c1 : ZMod 343169) ≠ 0 := by decide
theorem hpExp343169 : ¬ 343169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343199 : Nat.Prime 343199 := by norm_num
theorem hc1343199 : (K28Cubic.c1 : ZMod 343199) ≠ 0 := by decide
theorem hpExp343199 : ¬ 343199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343237 : Nat.Prime 343237 := by norm_num
theorem hc1343237 : (K28Cubic.c1 : ZMod 343237) ≠ 0 := by decide
theorem hpExp343237 : ¬ 343237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343243 : Nat.Prime 343243 := by norm_num
theorem hc1343243 : (K28Cubic.c1 : ZMod 343243) ≠ 0 := by decide
theorem hpExp343243 : ¬ 343243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343253 : Nat.Prime 343253 := by norm_num
theorem hc1343253 : (K28Cubic.c1 : ZMod 343253) ≠ 0 := by decide
theorem hpExp343253 : ¬ 343253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343261 : Nat.Prime 343261 := by norm_num
theorem hc1343261 : (K28Cubic.c1 : ZMod 343261) ≠ 0 := by decide
theorem hpExp343261 : ¬ 343261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343289 : Nat.Prime 343289 := by norm_num
theorem hc1343289 : (K28Cubic.c1 : ZMod 343289) ≠ 0 := by decide
theorem hpExp343289 : ¬ 343289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343303 : Nat.Prime 343303 := by norm_num
theorem hc1343303 : (K28Cubic.c1 : ZMod 343303) ≠ 0 := by decide
theorem hpExp343303 : ¬ 343303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343307 : Nat.Prime 343307 := by norm_num
theorem hc1343307 : (K28Cubic.c1 : ZMod 343307) ≠ 0 := by decide
theorem hpExp343307 : ¬ 343307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343309 : Nat.Prime 343309 := by norm_num
theorem hc1343309 : (K28Cubic.c1 : ZMod 343309) ≠ 0 := by decide
theorem hpExp343309 : ¬ 343309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343313 : Nat.Prime 343313 := by norm_num
theorem hc1343313 : (K28Cubic.c1 : ZMod 343313) ≠ 0 := by decide
theorem hpExp343313 : ¬ 343313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343333 : Nat.Prime 343333 := by norm_num
theorem hc1343333 : (K28Cubic.c1 : ZMod 343333) ≠ 0 := by decide
theorem hpExp343333 : ¬ 343333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343337 : Nat.Prime 343337 := by norm_num
theorem hc1343337 : (K28Cubic.c1 : ZMod 343337) ≠ 0 := by decide
theorem hpExp343337 : ¬ 343337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343373 : Nat.Prime 343373 := by norm_num
theorem hc1343373 : (K28Cubic.c1 : ZMod 343373) ≠ 0 := by decide
theorem hpExp343373 : ¬ 343373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343379 : Nat.Prime 343379 := by norm_num
theorem hc1343379 : (K28Cubic.c1 : ZMod 343379) ≠ 0 := by decide
theorem hpExp343379 : ¬ 343379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343381 : Nat.Prime 343381 := by norm_num
theorem hc1343381 : (K28Cubic.c1 : ZMod 343381) ≠ 0 := by decide
theorem hpExp343381 : ¬ 343381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343391 : Nat.Prime 343391 := by norm_num
theorem hc1343391 : (K28Cubic.c1 : ZMod 343391) ≠ 0 := by decide
theorem hpExp343391 : ¬ 343391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343393 : Nat.Prime 343393 := by norm_num
theorem hc1343393 : (K28Cubic.c1 : ZMod 343393) ≠ 0 := by decide
theorem hpExp343393 : ¬ 343393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343411 : Nat.Prime 343411 := by norm_num
theorem hc1343411 : (K28Cubic.c1 : ZMod 343411) ≠ 0 := by decide
theorem hpExp343411 : ¬ 343411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343423 : Nat.Prime 343423 := by norm_num
theorem hc1343423 : (K28Cubic.c1 : ZMod 343423) ≠ 0 := by decide
theorem hpExp343423 : ¬ 343423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343433 : Nat.Prime 343433 := by norm_num
theorem hc1343433 : (K28Cubic.c1 : ZMod 343433) ≠ 0 := by decide
theorem hpExp343433 : ¬ 343433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343481 : Nat.Prime 343481 := by norm_num
theorem hc1343481 : (K28Cubic.c1 : ZMod 343481) ≠ 0 := by decide
theorem hpExp343481 : ¬ 343481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343489 : Nat.Prime 343489 := by norm_num
theorem hc1343489 : (K28Cubic.c1 : ZMod 343489) ≠ 0 := by decide
theorem hpExp343489 : ¬ 343489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343529 : Nat.Prime 343529 := by norm_num
theorem hc1343529 : (K28Cubic.c1 : ZMod 343529) ≠ 0 := by decide
theorem hpExp343529 : ¬ 343529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343547 : Nat.Prime 343547 := by norm_num
theorem hc1343547 : (K28Cubic.c1 : ZMod 343547) ≠ 0 := by decide
theorem hpExp343547 : ¬ 343547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343559 : Nat.Prime 343559 := by norm_num
theorem hc1343559 : (K28Cubic.c1 : ZMod 343559) ≠ 0 := by decide
theorem hpExp343559 : ¬ 343559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343579 : Nat.Prime 343579 := by norm_num
theorem hc1343579 : (K28Cubic.c1 : ZMod 343579) ≠ 0 := by decide
theorem hpExp343579 : ¬ 343579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343583 : Nat.Prime 343583 := by norm_num
theorem hc1343583 : (K28Cubic.c1 : ZMod 343583) ≠ 0 := by decide
theorem hpExp343583 : ¬ 343583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343601 : Nat.Prime 343601 := by norm_num
theorem hc1343601 : (K28Cubic.c1 : ZMod 343601) ≠ 0 := by decide
theorem hpExp343601 : ¬ 343601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343627 : Nat.Prime 343627 := by norm_num
theorem hc1343627 : (K28Cubic.c1 : ZMod 343627) ≠ 0 := by decide
theorem hpExp343627 : ¬ 343627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp343639 : Nat.Prime 343639 := by norm_num
theorem hc1343639 : (K28Cubic.c1 : ZMod 343639) ≠ 0 := by decide
theorem hpExp343639 : ¬ 343639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 343639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block29184

/-- Raw-root certificates 29184 through 29439; original columns are stored explicitly. -/
def cert29184 : Fin 256 → RootCert := ![
  { original := ⟨29201, by norm_num⟩, p := 340481, hp := Block29184.hp340481, r := 18730, t := 111406, hrt := by decide, hc1 := Block29184.hc1340481, hpExp := Block29184.hpExp340481, ht := by decide },
  { original := ⟨29202, by norm_num⟩, p := 340481, hp := Block29184.hp340481, r := 93385, t := 226470, hrt := by decide, hc1 := Block29184.hc1340481, hpExp := Block29184.hpExp340481, ht := by decide },
  { original := ⟨29203, by norm_num⟩, p := 340481, hp := Block29184.hp340481, r := 304051, t := 2605, hrt := by decide, hc1 := Block29184.hc1340481, hpExp := Block29184.hpExp340481, ht := by decide },
  { original := ⟨29204, by norm_num⟩, p := 340519, hp := Block29184.hp340519, r := 32887, t := 89594, hrt := by decide, hc1 := Block29184.hc1340519, hpExp := Block29184.hpExp340519, ht := by decide },
  { original := ⟨29205, by norm_num⟩, p := 340541, hp := Block29184.hp340541, r := 253003, t := 100215, hrt := by decide, hc1 := Block29184.hc1340541, hpExp := Block29184.hpExp340541, ht := by decide },
  { original := ⟨29206, by norm_num⟩, p := 340577, hp := Block29184.hp340577, r := 86565, t := 158386, hrt := by decide, hc1 := Block29184.hc1340577, hpExp := Block29184.hpExp340577, ht := by decide },
  { original := ⟨29207, by norm_num⟩, p := 340591, hp := Block29184.hp340591, r := 300914, t := 247665, hrt := by decide, hc1 := Block29184.hc1340591, hpExp := Block29184.hpExp340591, ht := by decide },
  { original := ⟨29208, by norm_num⟩, p := 340601, hp := Block29184.hp340601, r := 124407, t := 205539, hrt := by decide, hc1 := Block29184.hc1340601, hpExp := Block29184.hpExp340601, ht := by decide },
  { original := ⟨29209, by norm_num⟩, p := 340649, hp := Block29184.hp340649, r := 256721, t := 181747, hrt := by decide, hc1 := Block29184.hc1340649, hpExp := Block29184.hpExp340649, ht := by decide },
  { original := ⟨29210, by norm_num⟩, p := 340661, hp := Block29184.hp340661, r := 190967, t := 253737, hrt := by decide, hc1 := Block29184.hc1340661, hpExp := Block29184.hpExp340661, ht := by decide },
  { original := ⟨29211, by norm_num⟩, p := 340687, hp := Block29184.hp340687, r := 243996, t := 170005, hrt := by decide, hc1 := Block29184.hc1340687, hpExp := Block29184.hpExp340687, ht := by decide },
  { original := ⟨29212, by norm_num⟩, p := 340693, hp := Block29184.hp340693, r := 7679, t := 259471, hrt := by decide, hc1 := Block29184.hc1340693, hpExp := Block29184.hpExp340693, ht := by decide },
  { original := ⟨29213, by norm_num⟩, p := 340709, hp := Block29184.hp340709, r := 292131, t := 53357, hrt := by decide, hc1 := Block29184.hc1340709, hpExp := Block29184.hpExp340709, ht := by decide },
  { original := ⟨29214, by norm_num⟩, p := 340757, hp := Block29184.hp340757, r := 51531, t := 62510, hrt := by decide, hc1 := Block29184.hc1340757, hpExp := Block29184.hpExp340757, ht := by decide },
  { original := ⟨29215, by norm_num⟩, p := 340757, hp := Block29184.hp340757, r := 105223, t := 149538, hrt := by decide, hc1 := Block29184.hc1340757, hpExp := Block29184.hpExp340757, ht := by decide },
  { original := ⟨29216, by norm_num⟩, p := 340757, hp := Block29184.hp340757, r := 328680, t := 128709, hrt := by decide, hc1 := Block29184.hc1340757, hpExp := Block29184.hpExp340757, ht := by decide },
  { original := ⟨29217, by norm_num⟩, p := 340777, hp := Block29184.hp340777, r := 231254, t := 8638, hrt := by decide, hc1 := Block29184.hc1340777, hpExp := Block29184.hpExp340777, ht := by decide },
  { original := ⟨29218, by norm_num⟩, p := 340787, hp := Block29184.hp340787, r := 31057, t := 8551, hrt := by decide, hc1 := Block29184.hc1340787, hpExp := Block29184.hpExp340787, ht := by decide },
  { original := ⟨29219, by norm_num⟩, p := 340789, hp := Block29184.hp340789, r := 322171, t := 214724, hrt := by decide, hc1 := Block29184.hc1340789, hpExp := Block29184.hpExp340789, ht := by decide },
  { original := ⟨29220, by norm_num⟩, p := 340793, hp := Block29184.hp340793, r := 91941, t := 122284, hrt := by decide, hc1 := Block29184.hc1340793, hpExp := Block29184.hpExp340793, ht := by decide },
  { original := ⟨29221, by norm_num⟩, p := 340793, hp := Block29184.hp340793, r := 111864, t := 78380, hrt := by decide, hc1 := Block29184.hc1340793, hpExp := Block29184.hpExp340793, ht := by decide },
  { original := ⟨29222, by norm_num⟩, p := 340793, hp := Block29184.hp340793, r := 168599, t := 140129, hrt := by decide, hc1 := Block29184.hc1340793, hpExp := Block29184.hpExp340793, ht := by decide },
  { original := ⟨29223, by norm_num⟩, p := 340811, hp := Block29184.hp340811, r := 67486, t := 7445, hrt := by decide, hc1 := Block29184.hc1340811, hpExp := Block29184.hpExp340811, ht := by decide },
  { original := ⟨29224, by norm_num⟩, p := 340811, hp := Block29184.hp340811, r := 105203, t := 153652, hrt := by decide, hc1 := Block29184.hc1340811, hpExp := Block29184.hpExp340811, ht := by decide },
  { original := ⟨29225, by norm_num⟩, p := 340811, hp := Block29184.hp340811, r := 139980, t := 179714, hrt := by decide, hc1 := Block29184.hc1340811, hpExp := Block29184.hpExp340811, ht := by decide },
  { original := ⟨29226, by norm_num⟩, p := 340859, hp := Block29184.hp340859, r := 313474, t := 3211, hrt := by decide, hc1 := Block29184.hc1340859, hpExp := Block29184.hpExp340859, ht := by decide },
  { original := ⟨29227, by norm_num⟩, p := 340877, hp := Block29184.hp340877, r := 305130, t := 278441, hrt := by decide, hc1 := Block29184.hc1340877, hpExp := Block29184.hpExp340877, ht := by decide },
  { original := ⟨29228, by norm_num⟩, p := 340897, hp := Block29184.hp340897, r := 190234, t := 282057, hrt := by decide, hc1 := Block29184.hc1340897, hpExp := Block29184.hpExp340897, ht := by decide },
  { original := ⟨29229, by norm_num⟩, p := 340903, hp := Block29184.hp340903, r := 25303, t := 53364, hrt := by decide, hc1 := Block29184.hc1340903, hpExp := Block29184.hpExp340903, ht := by decide },
  { original := ⟨29230, by norm_num⟩, p := 340903, hp := Block29184.hp340903, r := 213977, t := 165237, hrt := by decide, hc1 := Block29184.hc1340903, hpExp := Block29184.hpExp340903, ht := by decide },
  { original := ⟨29231, by norm_num⟩, p := 340903, hp := Block29184.hp340903, r := 335112, t := 122302, hrt := by decide, hc1 := Block29184.hc1340903, hpExp := Block29184.hpExp340903, ht := by decide },
  { original := ⟨29232, by norm_num⟩, p := 340909, hp := Block29184.hp340909, r := 138756, t := 19591, hrt := by decide, hc1 := Block29184.hc1340909, hpExp := Block29184.hpExp340909, ht := by decide },
  { original := ⟨29233, by norm_num⟩, p := 340913, hp := Block29184.hp340913, r := 120084, t := 53984, hrt := by decide, hc1 := Block29184.hc1340913, hpExp := Block29184.hpExp340913, ht := by decide },
  { original := ⟨29234, by norm_num⟩, p := 340931, hp := Block29184.hp340931, r := 34901, t := 272239, hrt := by decide, hc1 := Block29184.hc1340931, hpExp := Block29184.hpExp340931, ht := by decide },
  { original := ⟨29235, by norm_num⟩, p := 340931, hp := Block29184.hp340931, r := 61898, t := 195317, hrt := by decide, hc1 := Block29184.hc1340931, hpExp := Block29184.hpExp340931, ht := by decide },
  { original := ⟨29236, by norm_num⟩, p := 340931, hp := Block29184.hp340931, r := 332461, t := 214306, hrt := by decide, hc1 := Block29184.hc1340931, hpExp := Block29184.hpExp340931, ht := by decide },
  { original := ⟨29237, by norm_num⟩, p := 340937, hp := Block29184.hp340937, r := 24445, t := 107276, hrt := by decide, hc1 := Block29184.hc1340937, hpExp := Block29184.hpExp340937, ht := by decide },
  { original := ⟨29238, by norm_num⟩, p := 340937, hp := Block29184.hp340937, r := 107085, t := 338494, hrt := by decide, hc1 := Block29184.hc1340937, hpExp := Block29184.hpExp340937, ht := by decide },
  { original := ⟨29239, by norm_num⟩, p := 340937, hp := Block29184.hp340937, r := 224150, t := 236104, hrt := by decide, hc1 := Block29184.hc1340937, hpExp := Block29184.hpExp340937, ht := by decide },
  { original := ⟨29240, by norm_num⟩, p := 340979, hp := Block29184.hp340979, r := 277676, t := 260904, hrt := by decide, hc1 := Block29184.hc1340979, hpExp := Block29184.hpExp340979, ht := by decide },
  { original := ⟨29241, by norm_num⟩, p := 341027, hp := Block29184.hp341027, r := 261801, t := 6996, hrt := by decide, hc1 := Block29184.hc1341027, hpExp := Block29184.hpExp341027, ht := by decide },
  { original := ⟨29242, by norm_num⟩, p := 341041, hp := Block29184.hp341041, r := 307482, t := 262794, hrt := by decide, hc1 := Block29184.hc1341041, hpExp := Block29184.hpExp341041, ht := by decide },
  { original := ⟨29243, by norm_num⟩, p := 341057, hp := Block29184.hp341057, r := 13109, t := 309356, hrt := by decide, hc1 := Block29184.hc1341057, hpExp := Block29184.hpExp341057, ht := by decide },
  { original := ⟨29244, by norm_num⟩, p := 341057, hp := Block29184.hp341057, r := 48972, t := 315088, hrt := by decide, hc1 := Block29184.hc1341057, hpExp := Block29184.hpExp341057, ht := by decide },
  { original := ⟨29245, by norm_num⟩, p := 341057, hp := Block29184.hp341057, r := 261856, t := 57670, hrt := by decide, hc1 := Block29184.hc1341057, hpExp := Block29184.hpExp341057, ht := by decide },
  { original := ⟨29246, by norm_num⟩, p := 341059, hp := Block29184.hp341059, r := 203705, t := 109563, hrt := by decide, hc1 := Block29184.hc1341059, hpExp := Block29184.hpExp341059, ht := by decide },
  { original := ⟨29247, by norm_num⟩, p := 341083, hp := Block29184.hp341083, r := 67677, t := 124396, hrt := by decide, hc1 := Block29184.hc1341083, hpExp := Block29184.hpExp341083, ht := by decide },
  { original := ⟨29248, by norm_num⟩, p := 341083, hp := Block29184.hp341083, r := 94571, t := 112388, hrt := by decide, hc1 := Block29184.hc1341083, hpExp := Block29184.hpExp341083, ht := by decide },
  { original := ⟨29249, by norm_num⟩, p := 341083, hp := Block29184.hp341083, r := 102178, t := 104299, hrt := by decide, hc1 := Block29184.hc1341083, hpExp := Block29184.hpExp341083, ht := by decide },
  { original := ⟨29250, by norm_num⟩, p := 341087, hp := Block29184.hp341087, r := 321667, t := 118826, hrt := by decide, hc1 := Block29184.hc1341087, hpExp := Block29184.hpExp341087, ht := by decide },
  { original := ⟨29251, by norm_num⟩, p := 341123, hp := Block29184.hp341123, r := 276561, t := 270863, hrt := by decide, hc1 := Block29184.hc1341123, hpExp := Block29184.hpExp341123, ht := by decide },
  { original := ⟨29252, by norm_num⟩, p := 341141, hp := Block29184.hp341141, r := 314134, t := 183194, hrt := by decide, hc1 := Block29184.hc1341141, hpExp := Block29184.hpExp341141, ht := by decide },
  { original := ⟨29253, by norm_num⟩, p := 341191, hp := Block29184.hp341191, r := 255307, t := 310120, hrt := by decide, hc1 := Block29184.hc1341191, hpExp := Block29184.hpExp341191, ht := by decide },
  { original := ⟨29254, by norm_num⟩, p := 341219, hp := Block29184.hp341219, r := 16827, t := 170792, hrt := by decide, hc1 := Block29184.hc1341219, hpExp := Block29184.hpExp341219, ht := by decide },
  { original := ⟨29255, by norm_num⟩, p := 341227, hp := Block29184.hp341227, r := 246816, t := 325940, hrt := by decide, hc1 := Block29184.hc1341227, hpExp := Block29184.hpExp341227, ht := by decide },
  { original := ⟨29256, by norm_num⟩, p := 341281, hp := Block29184.hp341281, r := 14484, t := 226201, hrt := by decide, hc1 := Block29184.hc1341281, hpExp := Block29184.hpExp341281, ht := by decide },
  { original := ⟨29257, by norm_num⟩, p := 341281, hp := Block29184.hp341281, r := 54662, t := 175626, hrt := by decide, hc1 := Block29184.hc1341281, hpExp := Block29184.hpExp341281, ht := by decide },
  { original := ⟨29258, by norm_num⟩, p := 341281, hp := Block29184.hp341281, r := 277973, t := 280735, hrt := by decide, hc1 := Block29184.hc1341281, hpExp := Block29184.hpExp341281, ht := by decide },
  { original := ⟨29259, by norm_num⟩, p := 341303, hp := Block29184.hp341303, r := 14885, t := 10991, hrt := by decide, hc1 := Block29184.hc1341303, hpExp := Block29184.hpExp341303, ht := by decide },
  { original := ⟨29260, by norm_num⟩, p := 341311, hp := Block29184.hp341311, r := 284600, t := 217412, hrt := by decide, hc1 := Block29184.hc1341311, hpExp := Block29184.hpExp341311, ht := by decide },
  { original := ⟨29261, by norm_num⟩, p := 341321, hp := Block29184.hp341321, r := 853, t := 23568, hrt := by decide, hc1 := Block29184.hc1341321, hpExp := Block29184.hpExp341321, ht := by decide },
  { original := ⟨29262, by norm_num⟩, p := 341321, hp := Block29184.hp341321, r := 7164, t := 234785, hrt := by decide, hc1 := Block29184.hc1341321, hpExp := Block29184.hpExp341321, ht := by decide },
  { original := ⟨29263, by norm_num⟩, p := 341321, hp := Block29184.hp341321, r := 183271, t := 82968, hrt := by decide, hc1 := Block29184.hc1341321, hpExp := Block29184.hpExp341321, ht := by decide },
  { original := ⟨29264, by norm_num⟩, p := 341333, hp := Block29184.hp341333, r := 6803, t := 46144, hrt := by decide, hc1 := Block29184.hc1341333, hpExp := Block29184.hpExp341333, ht := by decide },
  { original := ⟨29265, by norm_num⟩, p := 341333, hp := Block29184.hp341333, r := 196541, t := 188812, hrt := by decide, hc1 := Block29184.hc1341333, hpExp := Block29184.hpExp341333, ht := by decide },
  { original := ⟨29266, by norm_num⟩, p := 341333, hp := Block29184.hp341333, r := 207878, t := 106377, hrt := by decide, hc1 := Block29184.hc1341333, hpExp := Block29184.hpExp341333, ht := by decide },
  { original := ⟨29267, by norm_num⟩, p := 341357, hp := Block29184.hp341357, r := 303934, t := 70709, hrt := by decide, hc1 := Block29184.hc1341357, hpExp := Block29184.hpExp341357, ht := by decide },
  { original := ⟨29268, by norm_num⟩, p := 341423, hp := Block29184.hp341423, r := 47316, t := 70854, hrt := by decide, hc1 := Block29184.hc1341423, hpExp := Block29184.hpExp341423, ht := by decide },
  { original := ⟨29269, by norm_num⟩, p := 341423, hp := Block29184.hp341423, r := 106176, t := 264296, hrt := by decide, hc1 := Block29184.hc1341423, hpExp := Block29184.hpExp341423, ht := by decide },
  { original := ⟨29270, by norm_num⟩, p := 341423, hp := Block29184.hp341423, r := 125580, t := 6273, hrt := by decide, hc1 := Block29184.hc1341423, hpExp := Block29184.hpExp341423, ht := by decide },
  { original := ⟨29271, by norm_num⟩, p := 341443, hp := Block29184.hp341443, r := 71884, t := 175381, hrt := by decide, hc1 := Block29184.hc1341443, hpExp := Block29184.hpExp341443, ht := by decide },
  { original := ⟨29272, by norm_num⟩, p := 341443, hp := Block29184.hp341443, r := 191718, t := 244471, hrt := by decide, hc1 := Block29184.hc1341443, hpExp := Block29184.hpExp341443, ht := by decide },
  { original := ⟨29273, by norm_num⟩, p := 341443, hp := Block29184.hp341443, r := 292836, t := 263034, hrt := by decide, hc1 := Block29184.hc1341443, hpExp := Block29184.hpExp341443, ht := by decide },
  { original := ⟨29274, by norm_num⟩, p := 341447, hp := Block29184.hp341447, r := 17486, t := 32322, hrt := by decide, hc1 := Block29184.hc1341447, hpExp := Block29184.hpExp341447, ht := by decide },
  { original := ⟨29275, by norm_num⟩, p := 341447, hp := Block29184.hp341447, r := 126398, t := 150045, hrt := by decide, hc1 := Block29184.hc1341447, hpExp := Block29184.hpExp341447, ht := by decide },
  { original := ⟨29276, by norm_num⟩, p := 341447, hp := Block29184.hp341447, r := 305998, t := 159080, hrt := by decide, hc1 := Block29184.hc1341447, hpExp := Block29184.hpExp341447, ht := by decide },
  { original := ⟨29277, by norm_num⟩, p := 341461, hp := Block29184.hp341461, r := 275200, t := 39024, hrt := by decide, hc1 := Block29184.hc1341461, hpExp := Block29184.hpExp341461, ht := by decide },
  { original := ⟨29278, by norm_num⟩, p := 341491, hp := Block29184.hp341491, r := 299448, t := 94487, hrt := by decide, hc1 := Block29184.hc1341491, hpExp := Block29184.hpExp341491, ht := by decide },
  { original := ⟨29279, by norm_num⟩, p := 341507, hp := Block29184.hp341507, r := 182579, t := 75159, hrt := by decide, hc1 := Block29184.hc1341507, hpExp := Block29184.hpExp341507, ht := by decide },
  { original := ⟨29280, by norm_num⟩, p := 341521, hp := Block29184.hp341521, r := 96905, t := 72389, hrt := by decide, hc1 := Block29184.hc1341521, hpExp := Block29184.hpExp341521, ht := by decide },
  { original := ⟨29281, by norm_num⟩, p := 341521, hp := Block29184.hp341521, r := 138872, t := 222308, hrt := by decide, hc1 := Block29184.hc1341521, hpExp := Block29184.hpExp341521, ht := by decide },
  { original := ⟨29282, by norm_num⟩, p := 341521, hp := Block29184.hp341521, r := 307620, t := 46824, hrt := by decide, hc1 := Block29184.hc1341521, hpExp := Block29184.hpExp341521, ht := by decide },
  { original := ⟨29283, by norm_num⟩, p := 341569, hp := Block29184.hp341569, r := 311641, t := 125605, hrt := by decide, hc1 := Block29184.hc1341569, hpExp := Block29184.hpExp341569, ht := by decide },
  { original := ⟨29284, by norm_num⟩, p := 341587, hp := Block29184.hp341587, r := 147647, t := 139491, hrt := by decide, hc1 := Block29184.hc1341587, hpExp := Block29184.hpExp341587, ht := by decide },
  { original := ⟨29285, by norm_num⟩, p := 341597, hp := Block29184.hp341597, r := 70451, t := 334388, hrt := by decide, hc1 := Block29184.hc1341597, hpExp := Block29184.hpExp341597, ht := by decide },
  { original := ⟨29286, by norm_num⟩, p := 341597, hp := Block29184.hp341597, r := 82238, t := 173583, hrt := by decide, hc1 := Block29184.hc1341597, hpExp := Block29184.hpExp341597, ht := by decide },
  { original := ⟨29287, by norm_num⟩, p := 341597, hp := Block29184.hp341597, r := 97264, t := 175223, hrt := by decide, hc1 := Block29184.hc1341597, hpExp := Block29184.hpExp341597, ht := by decide },
  { original := ⟨29288, by norm_num⟩, p := 341603, hp := Block29184.hp341603, r := 221803, t := 29311, hrt := by decide, hc1 := Block29184.hc1341603, hpExp := Block29184.hpExp341603, ht := by decide },
  { original := ⟨29289, by norm_num⟩, p := 341603, hp := Block29184.hp341603, r := 226999, t := 295300, hrt := by decide, hc1 := Block29184.hc1341603, hpExp := Block29184.hpExp341603, ht := by decide },
  { original := ⟨29290, by norm_num⟩, p := 341603, hp := Block29184.hp341603, r := 329584, t := 16992, hrt := by decide, hc1 := Block29184.hc1341603, hpExp := Block29184.hpExp341603, ht := by decide },
  { original := ⟨29291, by norm_num⟩, p := 341641, hp := Block29184.hp341641, r := 121404, t := 223423, hrt := by decide, hc1 := Block29184.hc1341641, hpExp := Block29184.hpExp341641, ht := by decide },
  { original := ⟨29292, by norm_num⟩, p := 341687, hp := Block29184.hp341687, r := 127387, t := 234513, hrt := by decide, hc1 := Block29184.hc1341687, hpExp := Block29184.hpExp341687, ht := by decide },
  { original := ⟨29293, by norm_num⟩, p := 341729, hp := Block29184.hp341729, r := 265257, t := 14072, hrt := by decide, hc1 := Block29184.hc1341729, hpExp := Block29184.hpExp341729, ht := by decide },
  { original := ⟨29294, by norm_num⟩, p := 341743, hp := Block29184.hp341743, r := 159915, t := 130970, hrt := by decide, hc1 := Block29184.hc1341743, hpExp := Block29184.hpExp341743, ht := by decide },
  { original := ⟨29295, by norm_num⟩, p := 341743, hp := Block29184.hp341743, r := 201434, t := 230858, hrt := by decide, hc1 := Block29184.hc1341743, hpExp := Block29184.hpExp341743, ht := by decide },
  { original := ⟨29296, by norm_num⟩, p := 341743, hp := Block29184.hp341743, r := 261619, t := 321658, hrt := by decide, hc1 := Block29184.hc1341743, hpExp := Block29184.hpExp341743, ht := by decide },
  { original := ⟨29297, by norm_num⟩, p := 341749, hp := Block29184.hp341749, r := 45658, t := 175264, hrt := by decide, hc1 := Block29184.hc1341749, hpExp := Block29184.hpExp341749, ht := by decide },
  { original := ⟨29298, by norm_num⟩, p := 341749, hp := Block29184.hp341749, r := 143447, t := 257604, hrt := by decide, hc1 := Block29184.hc1341749, hpExp := Block29184.hpExp341749, ht := by decide },
  { original := ⟨29299, by norm_num⟩, p := 341749, hp := Block29184.hp341749, r := 246621, t := 250630, hrt := by decide, hc1 := Block29184.hc1341749, hpExp := Block29184.hpExp341749, ht := by decide },
  { original := ⟨29300, by norm_num⟩, p := 341771, hp := Block29184.hp341771, r := 60317, t := 236910, hrt := by decide, hc1 := Block29184.hc1341771, hpExp := Block29184.hpExp341771, ht := by decide },
  { original := ⟨29301, by norm_num⟩, p := 341813, hp := Block29184.hp341813, r := 13042, t := 14588, hrt := by decide, hc1 := Block29184.hc1341813, hpExp := Block29184.hpExp341813, ht := by decide },
  { original := ⟨29302, by norm_num⟩, p := 341813, hp := Block29184.hp341813, r := 109611, t := 158696, hrt := by decide, hc1 := Block29184.hc1341813, hpExp := Block29184.hpExp341813, ht := by decide },
  { original := ⟨29303, by norm_num⟩, p := 341813, hp := Block29184.hp341813, r := 334984, t := 168529, hrt := by decide, hc1 := Block29184.hc1341813, hpExp := Block29184.hpExp341813, ht := by decide },
  { original := ⟨29304, by norm_num⟩, p := 341839, hp := Block29184.hp341839, r := 238472, t := 334767, hrt := by decide, hc1 := Block29184.hc1341839, hpExp := Block29184.hpExp341839, ht := by decide },
  { original := ⟨29305, by norm_num⟩, p := 341851, hp := Block29184.hp341851, r := 173145, t := 119204, hrt := by decide, hc1 := Block29184.hc1341851, hpExp := Block29184.hpExp341851, ht := by decide },
  { original := ⟨29306, by norm_num⟩, p := 341863, hp := Block29184.hp341863, r := 111178, t := 5542, hrt := by decide, hc1 := Block29184.hc1341863, hpExp := Block29184.hpExp341863, ht := by decide },
  { original := ⟨29307, by norm_num⟩, p := 341879, hp := Block29184.hp341879, r := 290568, t := 305273, hrt := by decide, hc1 := Block29184.hc1341879, hpExp := Block29184.hpExp341879, ht := by decide },
  { original := ⟨29308, by norm_num⟩, p := 341947, hp := Block29184.hp341947, r := 145419, t := 160512, hrt := by decide, hc1 := Block29184.hc1341947, hpExp := Block29184.hpExp341947, ht := by decide },
  { original := ⟨29309, by norm_num⟩, p := 341947, hp := Block29184.hp341947, r := 184933, t := 291078, hrt := by decide, hc1 := Block29184.hc1341947, hpExp := Block29184.hpExp341947, ht := by decide },
  { original := ⟨29310, by norm_num⟩, p := 341947, hp := Block29184.hp341947, r := 261486, t := 232304, hrt := by decide, hc1 := Block29184.hc1341947, hpExp := Block29184.hpExp341947, ht := by decide },
  { original := ⟨29311, by norm_num⟩, p := 341953, hp := Block29184.hp341953, r := 61352, t := 209084, hrt := by decide, hc1 := Block29184.hc1341953, hpExp := Block29184.hpExp341953, ht := by decide },
  { original := ⟨29312, by norm_num⟩, p := 341959, hp := Block29184.hp341959, r := 216804, t := 95956, hrt := by decide, hc1 := Block29184.hc1341959, hpExp := Block29184.hpExp341959, ht := by decide },
  { original := ⟨29313, by norm_num⟩, p := 341963, hp := Block29184.hp341963, r := 20494, t := 180418, hrt := by decide, hc1 := Block29184.hc1341963, hpExp := Block29184.hpExp341963, ht := by decide },
  { original := ⟨29314, by norm_num⟩, p := 341993, hp := Block29184.hp341993, r := 336460, t := 335371, hrt := by decide, hc1 := Block29184.hc1341993, hpExp := Block29184.hpExp341993, ht := by decide },
  { original := ⟨29315, by norm_num⟩, p := 342037, hp := Block29184.hp342037, r := 64330, t := 20483, hrt := by decide, hc1 := Block29184.hc1342037, hpExp := Block29184.hpExp342037, ht := by decide },
  { original := ⟨29316, by norm_num⟩, p := 342047, hp := Block29184.hp342047, r := 229588, t := 36632, hrt := by decide, hc1 := Block29184.hc1342047, hpExp := Block29184.hpExp342047, ht := by decide },
  { original := ⟨29317, by norm_num⟩, p := 342049, hp := Block29184.hp342049, r := 181710, t := 98663, hrt := by decide, hc1 := Block29184.hc1342049, hpExp := Block29184.hpExp342049, ht := by decide },
  { original := ⟨29318, by norm_num⟩, p := 342061, hp := Block29184.hp342061, r := 180954, t := 267138, hrt := by decide, hc1 := Block29184.hc1342061, hpExp := Block29184.hpExp342061, ht := by decide },
  { original := ⟨29319, by norm_num⟩, p := 342061, hp := Block29184.hp342061, r := 328458, t := 66058, hrt := by decide, hc1 := Block29184.hc1342061, hpExp := Block29184.hpExp342061, ht := by decide },
  { original := ⟨29320, by norm_num⟩, p := 342061, hp := Block29184.hp342061, r := 338445, t := 8865, hrt := by decide, hc1 := Block29184.hc1342061, hpExp := Block29184.hpExp342061, ht := by decide },
  { original := ⟨29321, by norm_num⟩, p := 342071, hp := Block29184.hp342071, r := 111159, t := 238351, hrt := by decide, hc1 := Block29184.hc1342071, hpExp := Block29184.hpExp342071, ht := by decide },
  { original := ⟨29322, by norm_num⟩, p := 342071, hp := Block29184.hp342071, r := 113125, t := 102776, hrt := by decide, hc1 := Block29184.hc1342071, hpExp := Block29184.hpExp342071, ht := by decide },
  { original := ⟨29323, by norm_num⟩, p := 342071, hp := Block29184.hp342071, r := 150879, t := 944, hrt := by decide, hc1 := Block29184.hc1342071, hpExp := Block29184.hpExp342071, ht := by decide },
  { original := ⟨29324, by norm_num⟩, p := 342073, hp := Block29184.hp342073, r := 70062, t := 192150, hrt := by decide, hc1 := Block29184.hc1342073, hpExp := Block29184.hpExp342073, ht := by decide },
  { original := ⟨29325, by norm_num⟩, p := 342101, hp := Block29184.hp342101, r := 98567, t := 185766, hrt := by decide, hc1 := Block29184.hc1342101, hpExp := Block29184.hpExp342101, ht := by decide },
  { original := ⟨29326, by norm_num⟩, p := 342101, hp := Block29184.hp342101, r := 141495, t := 154659, hrt := by decide, hc1 := Block29184.hc1342101, hpExp := Block29184.hpExp342101, ht := by decide },
  { original := ⟨29327, by norm_num⟩, p := 342101, hp := Block29184.hp342101, r := 326560, t := 1676, hrt := by decide, hc1 := Block29184.hc1342101, hpExp := Block29184.hpExp342101, ht := by decide },
  { original := ⟨29328, by norm_num⟩, p := 342179, hp := Block29184.hp342179, r := 23888, t := 190431, hrt := by decide, hc1 := Block29184.hc1342179, hpExp := Block29184.hpExp342179, ht := by decide },
  { original := ⟨29329, by norm_num⟩, p := 342179, hp := Block29184.hp342179, r := 37805, t := 68697, hrt := by decide, hc1 := Block29184.hc1342179, hpExp := Block29184.hpExp342179, ht := by decide },
  { original := ⟨29330, by norm_num⟩, p := 342179, hp := Block29184.hp342179, r := 265953, t := 83051, hrt := by decide, hc1 := Block29184.hc1342179, hpExp := Block29184.hpExp342179, ht := by decide },
  { original := ⟨29331, by norm_num⟩, p := 342197, hp := Block29184.hp342197, r := 267228, t := 134450, hrt := by decide, hc1 := Block29184.hc1342197, hpExp := Block29184.hpExp342197, ht := by decide },
  { original := ⟨29332, by norm_num⟩, p := 342211, hp := Block29184.hp342211, r := 520, t := 74903, hrt := by decide, hc1 := Block29184.hc1342211, hpExp := Block29184.hpExp342211, ht := by decide },
  { original := ⟨29333, by norm_num⟩, p := 342211, hp := Block29184.hp342211, r := 87813, t := 87260, hrt := by decide, hc1 := Block29184.hc1342211, hpExp := Block29184.hpExp342211, ht := by decide },
  { original := ⟨29334, by norm_num⟩, p := 342211, hp := Block29184.hp342211, r := 273246, t := 180048, hrt := by decide, hc1 := Block29184.hc1342211, hpExp := Block29184.hpExp342211, ht := by decide },
  { original := ⟨29335, by norm_num⟩, p := 342239, hp := Block29184.hp342239, r := 290011, t := 237496, hrt := by decide, hc1 := Block29184.hc1342239, hpExp := Block29184.hpExp342239, ht := by decide },
  { original := ⟨29336, by norm_num⟩, p := 342257, hp := Block29184.hp342257, r := 289531, t := 127081, hrt := by decide, hc1 := Block29184.hc1342257, hpExp := Block29184.hpExp342257, ht := by decide },
  { original := ⟨29337, by norm_num⟩, p := 342283, hp := Block29184.hp342283, r := 295823, t := 341151, hrt := by decide, hc1 := Block29184.hc1342283, hpExp := Block29184.hpExp342283, ht := by decide },
  { original := ⟨29338, by norm_num⟩, p := 342299, hp := Block29184.hp342299, r := 15489, t := 146225, hrt := by decide, hc1 := Block29184.hc1342299, hpExp := Block29184.hpExp342299, ht := by decide },
  { original := ⟨29339, by norm_num⟩, p := 342299, hp := Block29184.hp342299, r := 77754, t := 172323, hrt := by decide, hc1 := Block29184.hc1342299, hpExp := Block29184.hpExp342299, ht := by decide },
  { original := ⟨29340, by norm_num⟩, p := 342299, hp := Block29184.hp342299, r := 244410, t := 23751, hrt := by decide, hc1 := Block29184.hc1342299, hpExp := Block29184.hpExp342299, ht := by decide },
  { original := ⟨29341, by norm_num⟩, p := 342319, hp := Block29184.hp342319, r := 149110, t := 289967, hrt := by decide, hc1 := Block29184.hc1342319, hpExp := Block29184.hpExp342319, ht := by decide },
  { original := ⟨29342, by norm_num⟩, p := 342337, hp := Block29184.hp342337, r := 75061, t := 109458, hrt := by decide, hc1 := Block29184.hc1342337, hpExp := Block29184.hpExp342337, ht := by decide },
  { original := ⟨29343, by norm_num⟩, p := 342337, hp := Block29184.hp342337, r := 273416, t := 214435, hrt := by decide, hc1 := Block29184.hc1342337, hpExp := Block29184.hpExp342337, ht := by decide },
  { original := ⟨29344, by norm_num⟩, p := 342337, hp := Block29184.hp342337, r := 306581, t := 18444, hrt := by decide, hc1 := Block29184.hc1342337, hpExp := Block29184.hpExp342337, ht := by decide },
  { original := ⟨29345, by norm_num⟩, p := 342341, hp := Block29184.hp342341, r := 54144, t := 183119, hrt := by decide, hc1 := Block29184.hc1342341, hpExp := Block29184.hpExp342341, ht := by decide },
  { original := ⟨29346, by norm_num⟩, p := 342341, hp := Block29184.hp342341, r := 106441, t := 67505, hrt := by decide, hc1 := Block29184.hc1342341, hpExp := Block29184.hpExp342341, ht := by decide },
  { original := ⟨29347, by norm_num⟩, p := 342341, hp := Block29184.hp342341, r := 287911, t := 91717, hrt := by decide, hc1 := Block29184.hc1342341, hpExp := Block29184.hpExp342341, ht := by decide },
  { original := ⟨29348, by norm_num⟩, p := 342343, hp := Block29184.hp342343, r := 323018, t := 291476, hrt := by decide, hc1 := Block29184.hc1342343, hpExp := Block29184.hpExp342343, ht := by decide },
  { original := ⟨29349, by norm_num⟩, p := 342347, hp := Block29184.hp342347, r := 788, t := 32035, hrt := by decide, hc1 := Block29184.hc1342347, hpExp := Block29184.hpExp342347, ht := by decide },
  { original := ⟨29350, by norm_num⟩, p := 342347, hp := Block29184.hp342347, r := 241370, t := 35734, hrt := by decide, hc1 := Block29184.hc1342347, hpExp := Block29184.hpExp342347, ht := by decide },
  { original := ⟨29351, by norm_num⟩, p := 342347, hp := Block29184.hp342347, r := 308190, t := 274578, hrt := by decide, hc1 := Block29184.hc1342347, hpExp := Block29184.hpExp342347, ht := by decide },
  { original := ⟨29352, by norm_num⟩, p := 342359, hp := Block29184.hp342359, r := 59185, t := 31101, hrt := by decide, hc1 := Block29184.hc1342359, hpExp := Block29184.hpExp342359, ht := by decide },
  { original := ⟨29353, by norm_num⟩, p := 342371, hp := Block29184.hp342371, r := 114325, t := 102135, hrt := by decide, hc1 := Block29184.hc1342371, hpExp := Block29184.hpExp342371, ht := by decide },
  { original := ⟨29354, by norm_num⟩, p := 342373, hp := Block29184.hp342373, r := 256499, t := 245625, hrt := by decide, hc1 := Block29184.hc1342373, hpExp := Block29184.hpExp342373, ht := by decide },
  { original := ⟨29355, by norm_num⟩, p := 342373, hp := Block29184.hp342373, r := 298166, t := 97335, hrt := by decide, hc1 := Block29184.hc1342373, hpExp := Block29184.hpExp342373, ht := by decide },
  { original := ⟨29356, by norm_num⟩, p := 342373, hp := Block29184.hp342373, r := 312825, t := 341786, hrt := by decide, hc1 := Block29184.hc1342373, hpExp := Block29184.hpExp342373, ht := by decide },
  { original := ⟨29357, by norm_num⟩, p := 342379, hp := Block29184.hp342379, r := 65472, t := 243560, hrt := by decide, hc1 := Block29184.hc1342379, hpExp := Block29184.hpExp342379, ht := by decide },
  { original := ⟨29358, by norm_num⟩, p := 342389, hp := Block29184.hp342389, r := 332889, t := 34698, hrt := by decide, hc1 := Block29184.hc1342389, hpExp := Block29184.hpExp342389, ht := by decide },
  { original := ⟨29359, by norm_num⟩, p := 342413, hp := Block29184.hp342413, r := 244500, t := 327286, hrt := by decide, hc1 := Block29184.hc1342413, hpExp := Block29184.hpExp342413, ht := by decide },
  { original := ⟨29360, by norm_num⟩, p := 342413, hp := Block29184.hp342413, r := 273122, t := 203684, hrt := by decide, hc1 := Block29184.hc1342413, hpExp := Block29184.hpExp342413, ht := by decide },
  { original := ⟨29361, by norm_num⟩, p := 342413, hp := Block29184.hp342413, r := 288694, t := 153856, hrt := by decide, hc1 := Block29184.hc1342413, hpExp := Block29184.hpExp342413, ht := by decide },
  { original := ⟨29362, by norm_num⟩, p := 342421, hp := Block29184.hp342421, r := 282905, t := 328360, hrt := by decide, hc1 := Block29184.hc1342421, hpExp := Block29184.hpExp342421, ht := by decide },
  { original := ⟨29363, by norm_num⟩, p := 342451, hp := Block29184.hp342451, r := 246904, t := 129711, hrt := by decide, hc1 := Block29184.hc1342451, hpExp := Block29184.hpExp342451, ht := by decide },
  { original := ⟨29364, by norm_num⟩, p := 342469, hp := Block29184.hp342469, r := 92950, t := 6835, hrt := by decide, hc1 := Block29184.hc1342469, hpExp := Block29184.hpExp342469, ht := by decide },
  { original := ⟨29365, by norm_num⟩, p := 342469, hp := Block29184.hp342469, r := 124353, t := 61626, hrt := by decide, hc1 := Block29184.hc1342469, hpExp := Block29184.hpExp342469, ht := by decide },
  { original := ⟨29366, by norm_num⟩, p := 342469, hp := Block29184.hp342469, r := 168716, t := 274008, hrt := by decide, hc1 := Block29184.hc1342469, hpExp := Block29184.hpExp342469, ht := by decide },
  { original := ⟨29367, by norm_num⟩, p := 342481, hp := Block29184.hp342481, r := 147413, t := 49462, hrt := by decide, hc1 := Block29184.hc1342481, hpExp := Block29184.hpExp342481, ht := by decide },
  { original := ⟨29368, by norm_num⟩, p := 342497, hp := Block29184.hp342497, r := 56616, t := 59081, hrt := by decide, hc1 := Block29184.hc1342497, hpExp := Block29184.hpExp342497, ht := by decide },
  { original := ⟨29369, by norm_num⟩, p := 342497, hp := Block29184.hp342497, r := 127103, t := 41217, hrt := by decide, hc1 := Block29184.hc1342497, hpExp := Block29184.hpExp342497, ht := by decide },
  { original := ⟨29370, by norm_num⟩, p := 342497, hp := Block29184.hp342497, r := 289211, t := 242199, hrt := by decide, hc1 := Block29184.hc1342497, hpExp := Block29184.hpExp342497, ht := by decide },
  { original := ⟨29371, by norm_num⟩, p := 342521, hp := Block29184.hp342521, r := 213863, t := 200329, hrt := by decide, hc1 := Block29184.hc1342521, hpExp := Block29184.hpExp342521, ht := by decide },
  { original := ⟨29372, by norm_num⟩, p := 342547, hp := Block29184.hp342547, r := 329502, t := 244616, hrt := by decide, hc1 := Block29184.hc1342547, hpExp := Block29184.hpExp342547, ht := by decide },
  { original := ⟨29373, by norm_num⟩, p := 342553, hp := Block29184.hp342553, r := 336233, t := 61369, hrt := by decide, hc1 := Block29184.hc1342553, hpExp := Block29184.hpExp342553, ht := by decide },
  { original := ⟨29374, by norm_num⟩, p := 342569, hp := Block29184.hp342569, r := 130199, t := 321891, hrt := by decide, hc1 := Block29184.hc1342569, hpExp := Block29184.hpExp342569, ht := by decide },
  { original := ⟨29375, by norm_num⟩, p := 342593, hp := Block29184.hp342593, r := 43429, t := 126451, hrt := by decide, hc1 := Block29184.hc1342593, hpExp := Block29184.hpExp342593, ht := by decide },
  { original := ⟨29376, by norm_num⟩, p := 342647, hp := Block29184.hp342647, r := 135583, t := 65124, hrt := by decide, hc1 := Block29184.hc1342647, hpExp := Block29184.hpExp342647, ht := by decide },
  { original := ⟨29377, by norm_num⟩, p := 342653, hp := Block29184.hp342653, r := 172612, t := 178727, hrt := by decide, hc1 := Block29184.hc1342653, hpExp := Block29184.hpExp342653, ht := by decide },
  { original := ⟨29378, by norm_num⟩, p := 342653, hp := Block29184.hp342653, r := 264184, t := 198501, hrt := by decide, hc1 := Block29184.hc1342653, hpExp := Block29184.hpExp342653, ht := by decide },
  { original := ⟨29379, by norm_num⟩, p := 342653, hp := Block29184.hp342653, r := 283242, t := 308078, hrt := by decide, hc1 := Block29184.hc1342653, hpExp := Block29184.hpExp342653, ht := by decide },
  { original := ⟨29380, by norm_num⟩, p := 342659, hp := Block29184.hp342659, r := 22043, t := 234532, hrt := by decide, hc1 := Block29184.hc1342659, hpExp := Block29184.hpExp342659, ht := by decide },
  { original := ⟨29381, by norm_num⟩, p := 342673, hp := Block29184.hp342673, r := 79471, t := 257014, hrt := by decide, hc1 := Block29184.hc1342673, hpExp := Block29184.hpExp342673, ht := by decide },
  { original := ⟨29382, by norm_num⟩, p := 342679, hp := Block29184.hp342679, r := 207877, t := 92237, hrt := by decide, hc1 := Block29184.hc1342679, hpExp := Block29184.hpExp342679, ht := by decide },
  { original := ⟨29383, by norm_num⟩, p := 342691, hp := Block29184.hp342691, r := 118033, t := 259967, hrt := by decide, hc1 := Block29184.hc1342691, hpExp := Block29184.hpExp342691, ht := by decide },
  { original := ⟨29384, by norm_num⟩, p := 342697, hp := Block29184.hp342697, r := 196772, t := 6376, hrt := by decide, hc1 := Block29184.hc1342697, hpExp := Block29184.hpExp342697, ht := by decide },
  { original := ⟨29385, by norm_num⟩, p := 342733, hp := Block29184.hp342733, r := 109120, t := 221697, hrt := by decide, hc1 := Block29184.hc1342733, hpExp := Block29184.hpExp342733, ht := by decide },
  { original := ⟨29386, by norm_num⟩, p := 342733, hp := Block29184.hp342733, r := 256026, t := 292740, hrt := by decide, hc1 := Block29184.hc1342733, hpExp := Block29184.hpExp342733, ht := by decide },
  { original := ⟨29387, by norm_num⟩, p := 342733, hp := Block29184.hp342733, r := 262683, t := 171029, hrt := by decide, hc1 := Block29184.hc1342733, hpExp := Block29184.hpExp342733, ht := by decide },
  { original := ⟨29388, by norm_num⟩, p := 342791, hp := Block29184.hp342791, r := 179721, t := 95555, hrt := by decide, hc1 := Block29184.hc1342791, hpExp := Block29184.hpExp342791, ht := by decide },
  { original := ⟨29389, by norm_num⟩, p := 342847, hp := Block29184.hp342847, r := 234200, t := 217376, hrt := by decide, hc1 := Block29184.hc1342847, hpExp := Block29184.hpExp342847, ht := by decide },
  { original := ⟨29390, by norm_num⟩, p := 342863, hp := Block29184.hp342863, r := 83029, t := 22431, hrt := by decide, hc1 := Block29184.hc1342863, hpExp := Block29184.hpExp342863, ht := by decide },
  { original := ⟨29391, by norm_num⟩, p := 342889, hp := Block29184.hp342889, r := 267127, t := 300081, hrt := by decide, hc1 := Block29184.hc1342889, hpExp := Block29184.hpExp342889, ht := by decide },
  { original := ⟨29392, by norm_num⟩, p := 342899, hp := Block29184.hp342899, r := 81454, t := 78128, hrt := by decide, hc1 := Block29184.hc1342899, hpExp := Block29184.hpExp342899, ht := by decide },
  { original := ⟨29393, by norm_num⟩, p := 342899, hp := Block29184.hp342899, r := 194201, t := 115242, hrt := by decide, hc1 := Block29184.hc1342899, hpExp := Block29184.hpExp342899, ht := by decide },
  { original := ⟨29394, by norm_num⟩, p := 342899, hp := Block29184.hp342899, r := 248663, t := 149529, hrt := by decide, hc1 := Block29184.hc1342899, hpExp := Block29184.hpExp342899, ht := by decide },
  { original := ⟨29395, by norm_num⟩, p := 342929, hp := Block29184.hp342929, r := 12326, t := 53133, hrt := by decide, hc1 := Block29184.hc1342929, hpExp := Block29184.hpExp342929, ht := by decide },
  { original := ⟨29396, by norm_num⟩, p := 342971, hp := Block29184.hp342971, r := 261112, t := 24201, hrt := by decide, hc1 := Block29184.hc1342971, hpExp := Block29184.hpExp342971, ht := by decide },
  { original := ⟨29397, by norm_num⟩, p := 342989, hp := Block29184.hp342989, r := 184854, t := 50177, hrt := by decide, hc1 := Block29184.hc1342989, hpExp := Block29184.hpExp342989, ht := by decide },
  { original := ⟨29398, by norm_num⟩, p := 343019, hp := Block29184.hp343019, r := 259952, t := 54887, hrt := by decide, hc1 := Block29184.hc1343019, hpExp := Block29184.hpExp343019, ht := by decide },
  { original := ⟨29399, by norm_num⟩, p := 343037, hp := Block29184.hp343037, r := 230162, t := 253833, hrt := by decide, hc1 := Block29184.hc1343037, hpExp := Block29184.hpExp343037, ht := by decide },
  { original := ⟨29400, by norm_num⟩, p := 343051, hp := Block29184.hp343051, r := 195066, t := 313835, hrt := by decide, hc1 := Block29184.hc1343051, hpExp := Block29184.hpExp343051, ht := by decide },
  { original := ⟨29401, by norm_num⟩, p := 343073, hp := Block29184.hp343073, r := 328994, t := 301512, hrt := by decide, hc1 := Block29184.hc1343073, hpExp := Block29184.hpExp343073, ht := by decide },
  { original := ⟨29402, by norm_num⟩, p := 343081, hp := Block29184.hp343081, r := 291324, t := 174979, hrt := by decide, hc1 := Block29184.hc1343081, hpExp := Block29184.hpExp343081, ht := by decide },
  { original := ⟨29403, by norm_num⟩, p := 343087, hp := Block29184.hp343087, r := 76075, t := 266347, hrt := by decide, hc1 := Block29184.hc1343087, hpExp := Block29184.hpExp343087, ht := by decide },
  { original := ⟨29404, by norm_num⟩, p := 343127, hp := Block29184.hp343127, r := 262363, t := 165366, hrt := by decide, hc1 := Block29184.hc1343127, hpExp := Block29184.hpExp343127, ht := by decide },
  { original := ⟨29405, by norm_num⟩, p := 343153, hp := Block29184.hp343153, r := 41872, t := 342472, hrt := by decide, hc1 := Block29184.hc1343153, hpExp := Block29184.hpExp343153, ht := by decide },
  { original := ⟨29406, by norm_num⟩, p := 343153, hp := Block29184.hp343153, r := 85992, t := 55613, hrt := by decide, hc1 := Block29184.hc1343153, hpExp := Block29184.hpExp343153, ht := by decide },
  { original := ⟨29407, by norm_num⟩, p := 343153, hp := Block29184.hp343153, r := 305944, t := 288221, hrt := by decide, hc1 := Block29184.hc1343153, hpExp := Block29184.hpExp343153, ht := by decide },
  { original := ⟨29408, by norm_num⟩, p := 343169, hp := Block29184.hp343169, r := 5064, t := 240334, hrt := by decide, hc1 := Block29184.hc1343169, hpExp := Block29184.hpExp343169, ht := by decide },
  { original := ⟨29409, by norm_num⟩, p := 343199, hp := Block29184.hp343199, r := 201481, t := 116526, hrt := by decide, hc1 := Block29184.hc1343199, hpExp := Block29184.hpExp343199, ht := by decide },
  { original := ⟨29410, by norm_num⟩, p := 343199, hp := Block29184.hp343199, r := 245150, t := 174524, hrt := by decide, hc1 := Block29184.hc1343199, hpExp := Block29184.hpExp343199, ht := by decide },
  { original := ⟨29411, by norm_num⟩, p := 343199, hp := Block29184.hp343199, r := 274121, t := 52149, hrt := by decide, hc1 := Block29184.hc1343199, hpExp := Block29184.hpExp343199, ht := by decide },
  { original := ⟨29412, by norm_num⟩, p := 343237, hp := Block29184.hp343237, r := 292975, t := 36970, hrt := by decide, hc1 := Block29184.hc1343237, hpExp := Block29184.hpExp343237, ht := by decide },
  { original := ⟨29413, by norm_num⟩, p := 343243, hp := Block29184.hp343243, r := 44527, t := 82128, hrt := by decide, hc1 := Block29184.hc1343243, hpExp := Block29184.hpExp343243, ht := by decide },
  { original := ⟨29414, by norm_num⟩, p := 343243, hp := Block29184.hp343243, r := 299191, t := 207210, hrt := by decide, hc1 := Block29184.hc1343243, hpExp := Block29184.hpExp343243, ht := by decide },
  { original := ⟨29415, by norm_num⟩, p := 343243, hp := Block29184.hp343243, r := 332482, t := 53905, hrt := by decide, hc1 := Block29184.hc1343243, hpExp := Block29184.hpExp343243, ht := by decide },
  { original := ⟨29416, by norm_num⟩, p := 343253, hp := Block29184.hp343253, r := 182088, t := 322200, hrt := by decide, hc1 := Block29184.hc1343253, hpExp := Block29184.hpExp343253, ht := by decide },
  { original := ⟨29417, by norm_num⟩, p := 343261, hp := Block29184.hp343261, r := 138057, t := 263560, hrt := by decide, hc1 := Block29184.hc1343261, hpExp := Block29184.hpExp343261, ht := by decide },
  { original := ⟨29418, by norm_num⟩, p := 343289, hp := Block29184.hp343289, r := 174901, t := 169229, hrt := by decide, hc1 := Block29184.hc1343289, hpExp := Block29184.hpExp343289, ht := by decide },
  { original := ⟨29419, by norm_num⟩, p := 343289, hp := Block29184.hp343289, r := 241878, t := 317372, hrt := by decide, hc1 := Block29184.hc1343289, hpExp := Block29184.hpExp343289, ht := by decide },
  { original := ⟨29420, by norm_num⟩, p := 343289, hp := Block29184.hp343289, r := 269956, t := 199977, hrt := by decide, hc1 := Block29184.hc1343289, hpExp := Block29184.hpExp343289, ht := by decide },
  { original := ⟨29421, by norm_num⟩, p := 343303, hp := Block29184.hp343303, r := 137861, t := 118642, hrt := by decide, hc1 := Block29184.hc1343303, hpExp := Block29184.hpExp343303, ht := by decide },
  { original := ⟨29422, by norm_num⟩, p := 343307, hp := Block29184.hp343307, r := 12005, t := 251531, hrt := by decide, hc1 := Block29184.hc1343307, hpExp := Block29184.hpExp343307, ht := by decide },
  { original := ⟨29423, by norm_num⟩, p := 343307, hp := Block29184.hp343307, r := 84353, t := 156991, hrt := by decide, hc1 := Block29184.hc1343307, hpExp := Block29184.hpExp343307, ht := by decide },
  { original := ⟨29424, by norm_num⟩, p := 343307, hp := Block29184.hp343307, r := 240876, t := 278092, hrt := by decide, hc1 := Block29184.hc1343307, hpExp := Block29184.hpExp343307, ht := by decide },
  { original := ⟨29425, by norm_num⟩, p := 343309, hp := Block29184.hp343309, r := 130136, t := 15460, hrt := by decide, hc1 := Block29184.hc1343309, hpExp := Block29184.hpExp343309, ht := by decide },
  { original := ⟨29426, by norm_num⟩, p := 343313, hp := Block29184.hp343313, r := 133186, t := 287803, hrt := by decide, hc1 := Block29184.hc1343313, hpExp := Block29184.hpExp343313, ht := by decide },
  { original := ⟨29427, by norm_num⟩, p := 343333, hp := Block29184.hp343333, r := 310316, t := 238210, hrt := by decide, hc1 := Block29184.hc1343333, hpExp := Block29184.hpExp343333, ht := by decide },
  { original := ⟨29428, by norm_num⟩, p := 343337, hp := Block29184.hp343337, r := 195022, t := 24313, hrt := by decide, hc1 := Block29184.hc1343337, hpExp := Block29184.hpExp343337, ht := by decide },
  { original := ⟨29429, by norm_num⟩, p := 343373, hp := Block29184.hp343373, r := 35870, t := 16552, hrt := by decide, hc1 := Block29184.hc1343373, hpExp := Block29184.hpExp343373, ht := by decide },
  { original := ⟨29430, by norm_num⟩, p := 343373, hp := Block29184.hp343373, r := 220020, t := 27981, hrt := by decide, hc1 := Block29184.hc1343373, hpExp := Block29184.hpExp343373, ht := by decide },
  { original := ⟨29431, by norm_num⟩, p := 343373, hp := Block29184.hp343373, r := 269711, t := 298840, hrt := by decide, hc1 := Block29184.hc1343373, hpExp := Block29184.hpExp343373, ht := by decide },
  { original := ⟨29432, by norm_num⟩, p := 343379, hp := Block29184.hp343379, r := 278803, t := 233406, hrt := by decide, hc1 := Block29184.hc1343379, hpExp := Block29184.hpExp343379, ht := by decide },
  { original := ⟨29433, by norm_num⟩, p := 343381, hp := Block29184.hp343381, r := 223013, t := 306772, hrt := by decide, hc1 := Block29184.hc1343381, hpExp := Block29184.hpExp343381, ht := by decide },
  { original := ⟨29434, by norm_num⟩, p := 343391, hp := Block29184.hp343391, r := 182109, t := 104085, hrt := by decide, hc1 := Block29184.hc1343391, hpExp := Block29184.hpExp343391, ht := by decide },
  { original := ⟨29435, by norm_num⟩, p := 343393, hp := Block29184.hp343393, r := 30659, t := 336151, hrt := by decide, hc1 := Block29184.hc1343393, hpExp := Block29184.hpExp343393, ht := by decide },
  { original := ⟨29436, by norm_num⟩, p := 343393, hp := Block29184.hp343393, r := 92684, t := 71874, hrt := by decide, hc1 := Block29184.hc1343393, hpExp := Block29184.hpExp343393, ht := by decide },
  { original := ⟨29437, by norm_num⟩, p := 343393, hp := Block29184.hp343393, r := 146790, t := 278761, hrt := by decide, hc1 := Block29184.hc1343393, hpExp := Block29184.hpExp343393, ht := by decide },
  { original := ⟨29438, by norm_num⟩, p := 343411, hp := Block29184.hp343411, r := 148844, t := 137402, hrt := by decide, hc1 := Block29184.hc1343411, hpExp := Block29184.hpExp343411, ht := by decide },
  { original := ⟨29439, by norm_num⟩, p := 343423, hp := Block29184.hp343423, r := 28461, t := 78404, hrt := by decide, hc1 := Block29184.hc1343423, hpExp := Block29184.hpExp343423, ht := by decide },
  { original := ⟨29440, by norm_num⟩, p := 343433, hp := Block29184.hp343433, r := 204968, t := 136990, hrt := by decide, hc1 := Block29184.hc1343433, hpExp := Block29184.hpExp343433, ht := by decide },
  { original := ⟨29441, by norm_num⟩, p := 343481, hp := Block29184.hp343481, r := 152263, t := 103269, hrt := by decide, hc1 := Block29184.hc1343481, hpExp := Block29184.hpExp343481, ht := by decide },
  { original := ⟨29442, by norm_num⟩, p := 343481, hp := Block29184.hp343481, r := 168628, t := 201608, hrt := by decide, hc1 := Block29184.hc1343481, hpExp := Block29184.hpExp343481, ht := by decide },
  { original := ⟨29443, by norm_num⟩, p := 343481, hp := Block29184.hp343481, r := 313768, t := 38604, hrt := by decide, hc1 := Block29184.hc1343481, hpExp := Block29184.hpExp343481, ht := by decide },
  { original := ⟨29444, by norm_num⟩, p := 343489, hp := Block29184.hp343489, r := 160812, t := 142340, hrt := by decide, hc1 := Block29184.hc1343489, hpExp := Block29184.hpExp343489, ht := by decide },
  { original := ⟨29445, by norm_num⟩, p := 343529, hp := Block29184.hp343529, r := 80979, t := 34756, hrt := by decide, hc1 := Block29184.hc1343529, hpExp := Block29184.hpExp343529, ht := by decide },
  { original := ⟨29446, by norm_num⟩, p := 343547, hp := Block29184.hp343547, r := 32398, t := 8622, hrt := by decide, hc1 := Block29184.hc1343547, hpExp := Block29184.hpExp343547, ht := by decide },
  { original := ⟨29447, by norm_num⟩, p := 343547, hp := Block29184.hp343547, r := 258392, t := 272194, hrt := by decide, hc1 := Block29184.hc1343547, hpExp := Block29184.hpExp343547, ht := by decide },
  { original := ⟨29448, by norm_num⟩, p := 343547, hp := Block29184.hp343547, r := 293892, t := 62731, hrt := by decide, hc1 := Block29184.hc1343547, hpExp := Block29184.hpExp343547, ht := by decide },
  { original := ⟨29449, by norm_num⟩, p := 343559, hp := Block29184.hp343559, r := 108498, t := 227060, hrt := by decide, hc1 := Block29184.hc1343559, hpExp := Block29184.hpExp343559, ht := by decide },
  { original := ⟨29450, by norm_num⟩, p := 343579, hp := Block29184.hp343579, r := 321575, t := 249861, hrt := by decide, hc1 := Block29184.hc1343579, hpExp := Block29184.hpExp343579, ht := by decide },
  { original := ⟨29451, by norm_num⟩, p := 343583, hp := Block29184.hp343583, r := 125554, t := 141576, hrt := by decide, hc1 := Block29184.hc1343583, hpExp := Block29184.hpExp343583, ht := by decide },
  { original := ⟨29452, by norm_num⟩, p := 343601, hp := Block29184.hp343601, r := 68174, t := 229993, hrt := by decide, hc1 := Block29184.hc1343601, hpExp := Block29184.hpExp343601, ht := by decide },
  { original := ⟨29453, by norm_num⟩, p := 343601, hp := Block29184.hp343601, r := 75243, t := 260516, hrt := by decide, hc1 := Block29184.hc1343601, hpExp := Block29184.hpExp343601, ht := by decide },
  { original := ⟨29454, by norm_num⟩, p := 343601, hp := Block29184.hp343601, r := 213705, t := 196693, hrt := by decide, hc1 := Block29184.hc1343601, hpExp := Block29184.hpExp343601, ht := by decide },
  { original := ⟨29455, by norm_num⟩, p := 343627, hp := Block29184.hp343627, r := 8997, t := 108341, hrt := by decide, hc1 := Block29184.hc1343627, hpExp := Block29184.hpExp343627, ht := by decide },
  { original := ⟨29456, by norm_num⟩, p := 343639, hp := Block29184.hp343639, r := 104970, t := 271356, hrt := by decide, hc1 := Block29184.hc1343639, hpExp := Block29184.hpExp343639, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime29184 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert29184 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert29184_original : CertSeq 29184 cert29184 := by intro i; fin_cases i <;> rfl

theorem cert29184_rawRoot (i : Fin 256) : rawEval (cert29184 i).p (cert29184 i).r = 0 := by
  exact cert_rawRoot (cert29184 i)

@[simp] theorem prime29184_absNorm (i : Fin 256) :
    (prime29184 i).asIdeal.absNorm = (cert29184 i).p := by
  simp [prime29184]

@[simp] theorem prime29184_inertiaDeg (i : Fin 256) :
    (prime29184 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime29184]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert29184_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert29184_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29184_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29184_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
