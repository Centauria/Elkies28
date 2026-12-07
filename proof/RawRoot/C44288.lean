import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block44288
theorem hp537583 : Nat.Prime 537583 := by norm_num
theorem hc1537583 : (K28Cubic.c1 : ZMod 537583) ≠ 0 := by decide
theorem hpExp537583 : ¬ 537583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537611 : Nat.Prime 537611 := by norm_num
theorem hc1537611 : (K28Cubic.c1 : ZMod 537611) ≠ 0 := by decide
theorem hpExp537611 : ¬ 537611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537637 : Nat.Prime 537637 := by norm_num
theorem hc1537637 : (K28Cubic.c1 : ZMod 537637) ≠ 0 := by decide
theorem hpExp537637 : ¬ 537637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537661 : Nat.Prime 537661 := by norm_num
theorem hc1537661 : (K28Cubic.c1 : ZMod 537661) ≠ 0 := by decide
theorem hpExp537661 : ¬ 537661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537673 : Nat.Prime 537673 := by norm_num
theorem hc1537673 : (K28Cubic.c1 : ZMod 537673) ≠ 0 := by decide
theorem hpExp537673 : ¬ 537673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537679 : Nat.Prime 537679 := by norm_num
theorem hc1537679 : (K28Cubic.c1 : ZMod 537679) ≠ 0 := by decide
theorem hpExp537679 : ¬ 537679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537703 : Nat.Prime 537703 := by norm_num
theorem hc1537703 : (K28Cubic.c1 : ZMod 537703) ≠ 0 := by decide
theorem hpExp537703 : ¬ 537703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537709 : Nat.Prime 537709 := by norm_num
theorem hc1537709 : (K28Cubic.c1 : ZMod 537709) ≠ 0 := by decide
theorem hpExp537709 : ¬ 537709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537743 : Nat.Prime 537743 := by norm_num
theorem hc1537743 : (K28Cubic.c1 : ZMod 537743) ≠ 0 := by decide
theorem hpExp537743 : ¬ 537743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537749 : Nat.Prime 537749 := by norm_num
theorem hc1537749 : (K28Cubic.c1 : ZMod 537749) ≠ 0 := by decide
theorem hpExp537749 : ¬ 537749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537769 : Nat.Prime 537769 := by norm_num
theorem hc1537769 : (K28Cubic.c1 : ZMod 537769) ≠ 0 := by decide
theorem hpExp537769 : ¬ 537769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537773 : Nat.Prime 537773 := by norm_num
theorem hc1537773 : (K28Cubic.c1 : ZMod 537773) ≠ 0 := by decide
theorem hpExp537773 : ¬ 537773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537781 : Nat.Prime 537781 := by norm_num
theorem hc1537781 : (K28Cubic.c1 : ZMod 537781) ≠ 0 := by decide
theorem hpExp537781 : ¬ 537781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537811 : Nat.Prime 537811 := by norm_num
theorem hc1537811 : (K28Cubic.c1 : ZMod 537811) ≠ 0 := by decide
theorem hpExp537811 : ¬ 537811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537841 : Nat.Prime 537841 := by norm_num
theorem hc1537841 : (K28Cubic.c1 : ZMod 537841) ≠ 0 := by decide
theorem hpExp537841 : ¬ 537841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537847 : Nat.Prime 537847 := by norm_num
theorem hc1537847 : (K28Cubic.c1 : ZMod 537847) ≠ 0 := by decide
theorem hpExp537847 : ¬ 537847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537883 : Nat.Prime 537883 := by norm_num
theorem hc1537883 : (K28Cubic.c1 : ZMod 537883) ≠ 0 := by decide
theorem hpExp537883 : ¬ 537883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537899 : Nat.Prime 537899 := by norm_num
theorem hc1537899 : (K28Cubic.c1 : ZMod 537899) ≠ 0 := by decide
theorem hpExp537899 : ¬ 537899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537913 : Nat.Prime 537913 := by norm_num
theorem hc1537913 : (K28Cubic.c1 : ZMod 537913) ≠ 0 := by decide
theorem hpExp537913 : ¬ 537913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537919 : Nat.Prime 537919 := by norm_num
theorem hc1537919 : (K28Cubic.c1 : ZMod 537919) ≠ 0 := by decide
theorem hpExp537919 : ¬ 537919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp537941 : Nat.Prime 537941 := by norm_num
theorem hc1537941 : (K28Cubic.c1 : ZMod 537941) ≠ 0 := by decide
theorem hpExp537941 : ¬ 537941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 537941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538001 : Nat.Prime 538001 := by norm_num
theorem hc1538001 : (K28Cubic.c1 : ZMod 538001) ≠ 0 := by decide
theorem hpExp538001 : ¬ 538001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538073 : Nat.Prime 538073 := by norm_num
theorem hc1538073 : (K28Cubic.c1 : ZMod 538073) ≠ 0 := by decide
theorem hpExp538073 : ¬ 538073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538079 : Nat.Prime 538079 := by norm_num
theorem hc1538079 : (K28Cubic.c1 : ZMod 538079) ≠ 0 := by decide
theorem hpExp538079 : ¬ 538079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538123 : Nat.Prime 538123 := by norm_num
theorem hc1538123 : (K28Cubic.c1 : ZMod 538123) ≠ 0 := by decide
theorem hpExp538123 : ¬ 538123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538127 : Nat.Prime 538127 := by norm_num
theorem hc1538127 : (K28Cubic.c1 : ZMod 538127) ≠ 0 := by decide
theorem hpExp538127 : ¬ 538127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538151 : Nat.Prime 538151 := by norm_num
theorem hc1538151 : (K28Cubic.c1 : ZMod 538151) ≠ 0 := by decide
theorem hpExp538151 : ¬ 538151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538157 : Nat.Prime 538157 := by norm_num
theorem hc1538157 : (K28Cubic.c1 : ZMod 538157) ≠ 0 := by decide
theorem hpExp538157 : ¬ 538157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538159 : Nat.Prime 538159 := by norm_num
theorem hc1538159 : (K28Cubic.c1 : ZMod 538159) ≠ 0 := by decide
theorem hpExp538159 : ¬ 538159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538163 : Nat.Prime 538163 := by norm_num
theorem hc1538163 : (K28Cubic.c1 : ZMod 538163) ≠ 0 := by decide
theorem hpExp538163 : ¬ 538163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538201 : Nat.Prime 538201 := by norm_num
theorem hc1538201 : (K28Cubic.c1 : ZMod 538201) ≠ 0 := by decide
theorem hpExp538201 : ¬ 538201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538259 : Nat.Prime 538259 := by norm_num
theorem hc1538259 : (K28Cubic.c1 : ZMod 538259) ≠ 0 := by decide
theorem hpExp538259 : ¬ 538259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538267 : Nat.Prime 538267 := by norm_num
theorem hc1538267 : (K28Cubic.c1 : ZMod 538267) ≠ 0 := by decide
theorem hpExp538267 : ¬ 538267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538297 : Nat.Prime 538297 := by norm_num
theorem hc1538297 : (K28Cubic.c1 : ZMod 538297) ≠ 0 := by decide
theorem hpExp538297 : ¬ 538297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538301 : Nat.Prime 538301 := by norm_num
theorem hc1538301 : (K28Cubic.c1 : ZMod 538301) ≠ 0 := by decide
theorem hpExp538301 : ¬ 538301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538357 : Nat.Prime 538357 := by norm_num
theorem hc1538357 : (K28Cubic.c1 : ZMod 538357) ≠ 0 := by decide
theorem hpExp538357 : ¬ 538357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538399 : Nat.Prime 538399 := by norm_num
theorem hc1538399 : (K28Cubic.c1 : ZMod 538399) ≠ 0 := by decide
theorem hpExp538399 : ¬ 538399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538411 : Nat.Prime 538411 := by norm_num
theorem hc1538411 : (K28Cubic.c1 : ZMod 538411) ≠ 0 := by decide
theorem hpExp538411 : ¬ 538411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538457 : Nat.Prime 538457 := by norm_num
theorem hc1538457 : (K28Cubic.c1 : ZMod 538457) ≠ 0 := by decide
theorem hpExp538457 : ¬ 538457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538471 : Nat.Prime 538471 := by norm_num
theorem hc1538471 : (K28Cubic.c1 : ZMod 538471) ≠ 0 := by decide
theorem hpExp538471 : ¬ 538471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538481 : Nat.Prime 538481 := by norm_num
theorem hc1538481 : (K28Cubic.c1 : ZMod 538481) ≠ 0 := by decide
theorem hpExp538481 : ¬ 538481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538487 : Nat.Prime 538487 := by norm_num
theorem hc1538487 : (K28Cubic.c1 : ZMod 538487) ≠ 0 := by decide
theorem hpExp538487 : ¬ 538487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538513 : Nat.Prime 538513 := by norm_num
theorem hc1538513 : (K28Cubic.c1 : ZMod 538513) ≠ 0 := by decide
theorem hpExp538513 : ¬ 538513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538519 : Nat.Prime 538519 := by norm_num
theorem hc1538519 : (K28Cubic.c1 : ZMod 538519) ≠ 0 := by decide
theorem hpExp538519 : ¬ 538519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538523 : Nat.Prime 538523 := by norm_num
theorem hc1538523 : (K28Cubic.c1 : ZMod 538523) ≠ 0 := by decide
theorem hpExp538523 : ¬ 538523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538529 : Nat.Prime 538529 := by norm_num
theorem hc1538529 : (K28Cubic.c1 : ZMod 538529) ≠ 0 := by decide
theorem hpExp538529 : ¬ 538529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538561 : Nat.Prime 538561 := by norm_num
theorem hc1538561 : (K28Cubic.c1 : ZMod 538561) ≠ 0 := by decide
theorem hpExp538561 : ¬ 538561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538567 : Nat.Prime 538567 := by norm_num
theorem hc1538567 : (K28Cubic.c1 : ZMod 538567) ≠ 0 := by decide
theorem hpExp538567 : ¬ 538567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538579 : Nat.Prime 538579 := by norm_num
theorem hc1538579 : (K28Cubic.c1 : ZMod 538579) ≠ 0 := by decide
theorem hpExp538579 : ¬ 538579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538589 : Nat.Prime 538589 := by norm_num
theorem hc1538589 : (K28Cubic.c1 : ZMod 538589) ≠ 0 := by decide
theorem hpExp538589 : ¬ 538589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538649 : Nat.Prime 538649 := by norm_num
theorem hc1538649 : (K28Cubic.c1 : ZMod 538649) ≠ 0 := by decide
theorem hpExp538649 : ¬ 538649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538711 : Nat.Prime 538711 := by norm_num
theorem hc1538711 : (K28Cubic.c1 : ZMod 538711) ≠ 0 := by decide
theorem hpExp538711 : ¬ 538711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538721 : Nat.Prime 538721 := by norm_num
theorem hc1538721 : (K28Cubic.c1 : ZMod 538721) ≠ 0 := by decide
theorem hpExp538721 : ¬ 538721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538739 : Nat.Prime 538739 := by norm_num
theorem hc1538739 : (K28Cubic.c1 : ZMod 538739) ≠ 0 := by decide
theorem hpExp538739 : ¬ 538739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538763 : Nat.Prime 538763 := by norm_num
theorem hc1538763 : (K28Cubic.c1 : ZMod 538763) ≠ 0 := by decide
theorem hpExp538763 : ¬ 538763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538771 : Nat.Prime 538771 := by norm_num
theorem hc1538771 : (K28Cubic.c1 : ZMod 538771) ≠ 0 := by decide
theorem hpExp538771 : ¬ 538771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538777 : Nat.Prime 538777 := by norm_num
theorem hc1538777 : (K28Cubic.c1 : ZMod 538777) ≠ 0 := by decide
theorem hpExp538777 : ¬ 538777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538789 : Nat.Prime 538789 := by norm_num
theorem hc1538789 : (K28Cubic.c1 : ZMod 538789) ≠ 0 := by decide
theorem hpExp538789 : ¬ 538789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538799 : Nat.Prime 538799 := by norm_num
theorem hc1538799 : (K28Cubic.c1 : ZMod 538799) ≠ 0 := by decide
theorem hpExp538799 : ¬ 538799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538817 : Nat.Prime 538817 := by norm_num
theorem hc1538817 : (K28Cubic.c1 : ZMod 538817) ≠ 0 := by decide
theorem hpExp538817 : ¬ 538817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538823 : Nat.Prime 538823 := by norm_num
theorem hc1538823 : (K28Cubic.c1 : ZMod 538823) ≠ 0 := by decide
theorem hpExp538823 : ¬ 538823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538841 : Nat.Prime 538841 := by norm_num
theorem hc1538841 : (K28Cubic.c1 : ZMod 538841) ≠ 0 := by decide
theorem hpExp538841 : ¬ 538841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538871 : Nat.Prime 538871 := by norm_num
theorem hc1538871 : (K28Cubic.c1 : ZMod 538871) ≠ 0 := by decide
theorem hpExp538871 : ¬ 538871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538877 : Nat.Prime 538877 := by norm_num
theorem hc1538877 : (K28Cubic.c1 : ZMod 538877) ≠ 0 := by decide
theorem hpExp538877 : ¬ 538877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538921 : Nat.Prime 538921 := by norm_num
theorem hc1538921 : (K28Cubic.c1 : ZMod 538921) ≠ 0 := by decide
theorem hpExp538921 : ¬ 538921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538927 : Nat.Prime 538927 := by norm_num
theorem hc1538927 : (K28Cubic.c1 : ZMod 538927) ≠ 0 := by decide
theorem hpExp538927 : ¬ 538927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538931 : Nat.Prime 538931 := by norm_num
theorem hc1538931 : (K28Cubic.c1 : ZMod 538931) ≠ 0 := by decide
theorem hpExp538931 : ¬ 538931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538939 : Nat.Prime 538939 := by norm_num
theorem hc1538939 : (K28Cubic.c1 : ZMod 538939) ≠ 0 := by decide
theorem hpExp538939 : ¬ 538939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538943 : Nat.Prime 538943 := by norm_num
theorem hc1538943 : (K28Cubic.c1 : ZMod 538943) ≠ 0 := by decide
theorem hpExp538943 : ¬ 538943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp538987 : Nat.Prime 538987 := by norm_num
theorem hc1538987 : (K28Cubic.c1 : ZMod 538987) ≠ 0 := by decide
theorem hpExp538987 : ¬ 538987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 538987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539039 : Nat.Prime 539039 := by norm_num
theorem hc1539039 : (K28Cubic.c1 : ZMod 539039) ≠ 0 := by decide
theorem hpExp539039 : ¬ 539039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539047 : Nat.Prime 539047 := by norm_num
theorem hc1539047 : (K28Cubic.c1 : ZMod 539047) ≠ 0 := by decide
theorem hpExp539047 : ¬ 539047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539089 : Nat.Prime 539089 := by norm_num
theorem hc1539089 : (K28Cubic.c1 : ZMod 539089) ≠ 0 := by decide
theorem hpExp539089 : ¬ 539089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539093 : Nat.Prime 539093 := by norm_num
theorem hc1539093 : (K28Cubic.c1 : ZMod 539093) ≠ 0 := by decide
theorem hpExp539093 : ¬ 539093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539101 : Nat.Prime 539101 := by norm_num
theorem hc1539101 : (K28Cubic.c1 : ZMod 539101) ≠ 0 := by decide
theorem hpExp539101 : ¬ 539101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539107 : Nat.Prime 539107 := by norm_num
theorem hc1539107 : (K28Cubic.c1 : ZMod 539107) ≠ 0 := by decide
theorem hpExp539107 : ¬ 539107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539111 : Nat.Prime 539111 := by norm_num
theorem hc1539111 : (K28Cubic.c1 : ZMod 539111) ≠ 0 := by decide
theorem hpExp539111 : ¬ 539111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539113 : Nat.Prime 539113 := by norm_num
theorem hc1539113 : (K28Cubic.c1 : ZMod 539113) ≠ 0 := by decide
theorem hpExp539113 : ¬ 539113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539141 : Nat.Prime 539141 := by norm_num
theorem hc1539141 : (K28Cubic.c1 : ZMod 539141) ≠ 0 := by decide
theorem hpExp539141 : ¬ 539141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539153 : Nat.Prime 539153 := by norm_num
theorem hc1539153 : (K28Cubic.c1 : ZMod 539153) ≠ 0 := by decide
theorem hpExp539153 : ¬ 539153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539159 : Nat.Prime 539159 := by norm_num
theorem hc1539159 : (K28Cubic.c1 : ZMod 539159) ≠ 0 := by decide
theorem hpExp539159 : ¬ 539159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539167 : Nat.Prime 539167 := by norm_num
theorem hc1539167 : (K28Cubic.c1 : ZMod 539167) ≠ 0 := by decide
theorem hpExp539167 : ¬ 539167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539171 : Nat.Prime 539171 := by norm_num
theorem hc1539171 : (K28Cubic.c1 : ZMod 539171) ≠ 0 := by decide
theorem hpExp539171 : ¬ 539171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539207 : Nat.Prime 539207 := by norm_num
theorem hc1539207 : (K28Cubic.c1 : ZMod 539207) ≠ 0 := by decide
theorem hpExp539207 : ¬ 539207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539219 : Nat.Prime 539219 := by norm_num
theorem hc1539219 : (K28Cubic.c1 : ZMod 539219) ≠ 0 := by decide
theorem hpExp539219 : ¬ 539219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539233 : Nat.Prime 539233 := by norm_num
theorem hc1539233 : (K28Cubic.c1 : ZMod 539233) ≠ 0 := by decide
theorem hpExp539233 : ¬ 539233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539237 : Nat.Prime 539237 := by norm_num
theorem hc1539237 : (K28Cubic.c1 : ZMod 539237) ≠ 0 := by decide
theorem hpExp539237 : ¬ 539237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539267 : Nat.Prime 539267 := by norm_num
theorem hc1539267 : (K28Cubic.c1 : ZMod 539267) ≠ 0 := by decide
theorem hpExp539267 : ¬ 539267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539269 : Nat.Prime 539269 := by norm_num
theorem hc1539269 : (K28Cubic.c1 : ZMod 539269) ≠ 0 := by decide
theorem hpExp539269 : ¬ 539269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539293 : Nat.Prime 539293 := by norm_num
theorem hc1539293 : (K28Cubic.c1 : ZMod 539293) ≠ 0 := by decide
theorem hpExp539293 : ¬ 539293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539303 : Nat.Prime 539303 := by norm_num
theorem hc1539303 : (K28Cubic.c1 : ZMod 539303) ≠ 0 := by decide
theorem hpExp539303 : ¬ 539303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539309 : Nat.Prime 539309 := by norm_num
theorem hc1539309 : (K28Cubic.c1 : ZMod 539309) ≠ 0 := by decide
theorem hpExp539309 : ¬ 539309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539321 : Nat.Prime 539321 := by norm_num
theorem hc1539321 : (K28Cubic.c1 : ZMod 539321) ≠ 0 := by decide
theorem hpExp539321 : ¬ 539321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539339 : Nat.Prime 539339 := by norm_num
theorem hc1539339 : (K28Cubic.c1 : ZMod 539339) ≠ 0 := by decide
theorem hpExp539339 : ¬ 539339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539347 : Nat.Prime 539347 := by norm_num
theorem hc1539347 : (K28Cubic.c1 : ZMod 539347) ≠ 0 := by decide
theorem hpExp539347 : ¬ 539347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539351 : Nat.Prime 539351 := by norm_num
theorem hc1539351 : (K28Cubic.c1 : ZMod 539351) ≠ 0 := by decide
theorem hpExp539351 : ¬ 539351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539389 : Nat.Prime 539389 := by norm_num
theorem hc1539389 : (K28Cubic.c1 : ZMod 539389) ≠ 0 := by decide
theorem hpExp539389 : ¬ 539389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539401 : Nat.Prime 539401 := by norm_num
theorem hc1539401 : (K28Cubic.c1 : ZMod 539401) ≠ 0 := by decide
theorem hpExp539401 : ¬ 539401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539447 : Nat.Prime 539447 := by norm_num
theorem hc1539447 : (K28Cubic.c1 : ZMod 539447) ≠ 0 := by decide
theorem hpExp539447 : ¬ 539447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539449 : Nat.Prime 539449 := by norm_num
theorem hc1539449 : (K28Cubic.c1 : ZMod 539449) ≠ 0 := by decide
theorem hpExp539449 : ¬ 539449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539479 : Nat.Prime 539479 := by norm_num
theorem hc1539479 : (K28Cubic.c1 : ZMod 539479) ≠ 0 := by decide
theorem hpExp539479 : ¬ 539479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539501 : Nat.Prime 539501 := by norm_num
theorem hc1539501 : (K28Cubic.c1 : ZMod 539501) ≠ 0 := by decide
theorem hpExp539501 : ¬ 539501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539507 : Nat.Prime 539507 := by norm_num
theorem hc1539507 : (K28Cubic.c1 : ZMod 539507) ≠ 0 := by decide
theorem hpExp539507 : ¬ 539507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539509 : Nat.Prime 539509 := by norm_num
theorem hc1539509 : (K28Cubic.c1 : ZMod 539509) ≠ 0 := by decide
theorem hpExp539509 : ¬ 539509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539573 : Nat.Prime 539573 := by norm_num
theorem hc1539573 : (K28Cubic.c1 : ZMod 539573) ≠ 0 := by decide
theorem hpExp539573 : ¬ 539573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539621 : Nat.Prime 539621 := by norm_num
theorem hc1539621 : (K28Cubic.c1 : ZMod 539621) ≠ 0 := by decide
theorem hpExp539621 : ¬ 539621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539633 : Nat.Prime 539633 := by norm_num
theorem hc1539633 : (K28Cubic.c1 : ZMod 539633) ≠ 0 := by decide
theorem hpExp539633 : ¬ 539633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539639 : Nat.Prime 539639 := by norm_num
theorem hc1539639 : (K28Cubic.c1 : ZMod 539639) ≠ 0 := by decide
theorem hpExp539639 : ¬ 539639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539641 : Nat.Prime 539641 := by norm_num
theorem hc1539641 : (K28Cubic.c1 : ZMod 539641) ≠ 0 := by decide
theorem hpExp539641 : ¬ 539641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539653 : Nat.Prime 539653 := by norm_num
theorem hc1539653 : (K28Cubic.c1 : ZMod 539653) ≠ 0 := by decide
theorem hpExp539653 : ¬ 539653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539687 : Nat.Prime 539687 := by norm_num
theorem hc1539687 : (K28Cubic.c1 : ZMod 539687) ≠ 0 := by decide
theorem hpExp539687 : ¬ 539687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539711 : Nat.Prime 539711 := by norm_num
theorem hc1539711 : (K28Cubic.c1 : ZMod 539711) ≠ 0 := by decide
theorem hpExp539711 : ¬ 539711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539713 : Nat.Prime 539713 := by norm_num
theorem hc1539713 : (K28Cubic.c1 : ZMod 539713) ≠ 0 := by decide
theorem hpExp539713 : ¬ 539713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539729 : Nat.Prime 539729 := by norm_num
theorem hc1539729 : (K28Cubic.c1 : ZMod 539729) ≠ 0 := by decide
theorem hpExp539729 : ¬ 539729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539743 : Nat.Prime 539743 := by norm_num
theorem hc1539743 : (K28Cubic.c1 : ZMod 539743) ≠ 0 := by decide
theorem hpExp539743 : ¬ 539743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539761 : Nat.Prime 539761 := by norm_num
theorem hc1539761 : (K28Cubic.c1 : ZMod 539761) ≠ 0 := by decide
theorem hpExp539761 : ¬ 539761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539797 : Nat.Prime 539797 := by norm_num
theorem hc1539797 : (K28Cubic.c1 : ZMod 539797) ≠ 0 := by decide
theorem hpExp539797 : ¬ 539797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539837 : Nat.Prime 539837 := by norm_num
theorem hc1539837 : (K28Cubic.c1 : ZMod 539837) ≠ 0 := by decide
theorem hpExp539837 : ¬ 539837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539843 : Nat.Prime 539843 := by norm_num
theorem hc1539843 : (K28Cubic.c1 : ZMod 539843) ≠ 0 := by decide
theorem hpExp539843 : ¬ 539843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539849 : Nat.Prime 539849 := by norm_num
theorem hc1539849 : (K28Cubic.c1 : ZMod 539849) ≠ 0 := by decide
theorem hpExp539849 : ¬ 539849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539863 : Nat.Prime 539863 := by norm_num
theorem hc1539863 : (K28Cubic.c1 : ZMod 539863) ≠ 0 := by decide
theorem hpExp539863 : ¬ 539863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539897 : Nat.Prime 539897 := by norm_num
theorem hc1539897 : (K28Cubic.c1 : ZMod 539897) ≠ 0 := by decide
theorem hpExp539897 : ¬ 539897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539899 : Nat.Prime 539899 := by norm_num
theorem hc1539899 : (K28Cubic.c1 : ZMod 539899) ≠ 0 := by decide
theorem hpExp539899 : ¬ 539899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539921 : Nat.Prime 539921 := by norm_num
theorem hc1539921 : (K28Cubic.c1 : ZMod 539921) ≠ 0 := by decide
theorem hpExp539921 : ¬ 539921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539947 : Nat.Prime 539947 := by norm_num
theorem hc1539947 : (K28Cubic.c1 : ZMod 539947) ≠ 0 := by decide
theorem hpExp539947 : ¬ 539947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp539993 : Nat.Prime 539993 := by norm_num
theorem hc1539993 : (K28Cubic.c1 : ZMod 539993) ≠ 0 := by decide
theorem hpExp539993 : ¬ 539993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 539993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540041 : Nat.Prime 540041 := by norm_num
theorem hc1540041 : (K28Cubic.c1 : ZMod 540041) ≠ 0 := by decide
theorem hpExp540041 : ¬ 540041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540061 : Nat.Prime 540061 := by norm_num
theorem hc1540061 : (K28Cubic.c1 : ZMod 540061) ≠ 0 := by decide
theorem hpExp540061 : ¬ 540061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540119 : Nat.Prime 540119 := by norm_num
theorem hc1540119 : (K28Cubic.c1 : ZMod 540119) ≠ 0 := by decide
theorem hpExp540119 : ¬ 540119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540121 : Nat.Prime 540121 := by norm_num
theorem hc1540121 : (K28Cubic.c1 : ZMod 540121) ≠ 0 := by decide
theorem hpExp540121 : ¬ 540121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540139 : Nat.Prime 540139 := by norm_num
theorem hc1540139 : (K28Cubic.c1 : ZMod 540139) ≠ 0 := by decide
theorem hpExp540139 : ¬ 540139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540149 : Nat.Prime 540149 := by norm_num
theorem hc1540149 : (K28Cubic.c1 : ZMod 540149) ≠ 0 := by decide
theorem hpExp540149 : ¬ 540149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540157 : Nat.Prime 540157 := by norm_num
theorem hc1540157 : (K28Cubic.c1 : ZMod 540157) ≠ 0 := by decide
theorem hpExp540157 : ¬ 540157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540167 : Nat.Prime 540167 := by norm_num
theorem hc1540167 : (K28Cubic.c1 : ZMod 540167) ≠ 0 := by decide
theorem hpExp540167 : ¬ 540167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540173 : Nat.Prime 540173 := by norm_num
theorem hc1540173 : (K28Cubic.c1 : ZMod 540173) ≠ 0 := by decide
theorem hpExp540173 : ¬ 540173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540179 : Nat.Prime 540179 := by norm_num
theorem hc1540179 : (K28Cubic.c1 : ZMod 540179) ≠ 0 := by decide
theorem hpExp540179 : ¬ 540179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540187 : Nat.Prime 540187 := by norm_num
theorem hc1540187 : (K28Cubic.c1 : ZMod 540187) ≠ 0 := by decide
theorem hpExp540187 : ¬ 540187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540203 : Nat.Prime 540203 := by norm_num
theorem hc1540203 : (K28Cubic.c1 : ZMod 540203) ≠ 0 := by decide
theorem hpExp540203 : ¬ 540203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540233 : Nat.Prime 540233 := by norm_num
theorem hc1540233 : (K28Cubic.c1 : ZMod 540233) ≠ 0 := by decide
theorem hpExp540233 : ¬ 540233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540269 : Nat.Prime 540269 := by norm_num
theorem hc1540269 : (K28Cubic.c1 : ZMod 540269) ≠ 0 := by decide
theorem hpExp540269 : ¬ 540269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540271 : Nat.Prime 540271 := by norm_num
theorem hc1540271 : (K28Cubic.c1 : ZMod 540271) ≠ 0 := by decide
theorem hpExp540271 : ¬ 540271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540307 : Nat.Prime 540307 := by norm_num
theorem hc1540307 : (K28Cubic.c1 : ZMod 540307) ≠ 0 := by decide
theorem hpExp540307 : ¬ 540307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540367 : Nat.Prime 540367 := by norm_num
theorem hc1540367 : (K28Cubic.c1 : ZMod 540367) ≠ 0 := by decide
theorem hpExp540367 : ¬ 540367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540373 : Nat.Prime 540373 := by norm_num
theorem hc1540373 : (K28Cubic.c1 : ZMod 540373) ≠ 0 := by decide
theorem hpExp540373 : ¬ 540373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540383 : Nat.Prime 540383 := by norm_num
theorem hc1540383 : (K28Cubic.c1 : ZMod 540383) ≠ 0 := by decide
theorem hpExp540383 : ¬ 540383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540391 : Nat.Prime 540391 := by norm_num
theorem hc1540391 : (K28Cubic.c1 : ZMod 540391) ≠ 0 := by decide
theorem hpExp540391 : ¬ 540391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540433 : Nat.Prime 540433 := by norm_num
theorem hc1540433 : (K28Cubic.c1 : ZMod 540433) ≠ 0 := by decide
theorem hpExp540433 : ¬ 540433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540437 : Nat.Prime 540437 := by norm_num
theorem hc1540437 : (K28Cubic.c1 : ZMod 540437) ≠ 0 := by decide
theorem hpExp540437 : ¬ 540437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540461 : Nat.Prime 540461 := by norm_num
theorem hc1540461 : (K28Cubic.c1 : ZMod 540461) ≠ 0 := by decide
theorem hpExp540461 : ¬ 540461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540509 : Nat.Prime 540509 := by norm_num
theorem hc1540509 : (K28Cubic.c1 : ZMod 540509) ≠ 0 := by decide
theorem hpExp540509 : ¬ 540509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540539 : Nat.Prime 540539 := by norm_num
theorem hc1540539 : (K28Cubic.c1 : ZMod 540539) ≠ 0 := by decide
theorem hpExp540539 : ¬ 540539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540541 : Nat.Prime 540541 := by norm_num
theorem hc1540541 : (K28Cubic.c1 : ZMod 540541) ≠ 0 := by decide
theorem hpExp540541 : ¬ 540541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540557 : Nat.Prime 540557 := by norm_num
theorem hc1540557 : (K28Cubic.c1 : ZMod 540557) ≠ 0 := by decide
theorem hpExp540557 : ¬ 540557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540559 : Nat.Prime 540559 := by norm_num
theorem hc1540559 : (K28Cubic.c1 : ZMod 540559) ≠ 0 := by decide
theorem hpExp540559 : ¬ 540559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540587 : Nat.Prime 540587 := by norm_num
theorem hc1540587 : (K28Cubic.c1 : ZMod 540587) ≠ 0 := by decide
theorem hpExp540587 : ¬ 540587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540611 : Nat.Prime 540611 := by norm_num
theorem hc1540611 : (K28Cubic.c1 : ZMod 540611) ≠ 0 := by decide
theorem hpExp540611 : ¬ 540611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540613 : Nat.Prime 540613 := by norm_num
theorem hc1540613 : (K28Cubic.c1 : ZMod 540613) ≠ 0 := by decide
theorem hpExp540613 : ¬ 540613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540619 : Nat.Prime 540619 := by norm_num
theorem hc1540619 : (K28Cubic.c1 : ZMod 540619) ≠ 0 := by decide
theorem hpExp540619 : ¬ 540619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540629 : Nat.Prime 540629 := by norm_num
theorem hc1540629 : (K28Cubic.c1 : ZMod 540629) ≠ 0 := by decide
theorem hpExp540629 : ¬ 540629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540677 : Nat.Prime 540677 := by norm_num
theorem hc1540677 : (K28Cubic.c1 : ZMod 540677) ≠ 0 := by decide
theorem hpExp540677 : ¬ 540677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block44288

/-- Raw-root certificates 44288 through 44543; original columns are stored explicitly. -/
def cert44288 : Fin 256 → RootCert := ![
  { original := ⟨44305, by norm_num⟩, p := 537583, hp := Block44288.hp537583, r := 193116, t := 294902, hrt := by decide, hc1 := Block44288.hc1537583, hpExp := Block44288.hpExp537583, ht := by decide },
  { original := ⟨44306, by norm_num⟩, p := 537611, hp := Block44288.hp537611, r := 507077, t := 159459, hrt := by decide, hc1 := Block44288.hc1537611, hpExp := Block44288.hpExp537611, ht := by decide },
  { original := ⟨44307, by norm_num⟩, p := 537637, hp := Block44288.hp537637, r := 231829, t := 305549, hrt := by decide, hc1 := Block44288.hc1537637, hpExp := Block44288.hpExp537637, ht := by decide },
  { original := ⟨44308, by norm_num⟩, p := 537661, hp := Block44288.hp537661, r := 118495, t := 246357, hrt := by decide, hc1 := Block44288.hc1537661, hpExp := Block44288.hpExp537661, ht := by decide },
  { original := ⟨44309, by norm_num⟩, p := 537673, hp := Block44288.hp537673, r := 45220, t := 282107, hrt := by decide, hc1 := Block44288.hc1537673, hpExp := Block44288.hpExp537673, ht := by decide },
  { original := ⟨44310, by norm_num⟩, p := 537673, hp := Block44288.hp537673, r := 134967, t := 106585, hrt := by decide, hc1 := Block44288.hc1537673, hpExp := Block44288.hpExp537673, ht := by decide },
  { original := ⟨44311, by norm_num⟩, p := 537673, hp := Block44288.hp537673, r := 453877, t := 148981, hrt := by decide, hc1 := Block44288.hc1537673, hpExp := Block44288.hpExp537673, ht := by decide },
  { original := ⟨44312, by norm_num⟩, p := 537679, hp := Block44288.hp537679, r := 30046, t := 199069, hrt := by decide, hc1 := Block44288.hc1537679, hpExp := Block44288.hpExp537679, ht := by decide },
  { original := ⟨44313, by norm_num⟩, p := 537703, hp := Block44288.hp537703, r := 7707, t := 425665, hrt := by decide, hc1 := Block44288.hc1537703, hpExp := Block44288.hpExp537703, ht := by decide },
  { original := ⟨44314, by norm_num⟩, p := 537703, hp := Block44288.hp537703, r := 321519, t := 361800, hrt := by decide, hc1 := Block44288.hc1537703, hpExp := Block44288.hpExp537703, ht := by decide },
  { original := ⟨44315, by norm_num⟩, p := 537703, hp := Block44288.hp537703, r := 338478, t := 287941, hrt := by decide, hc1 := Block44288.hc1537703, hpExp := Block44288.hpExp537703, ht := by decide },
  { original := ⟨44316, by norm_num⟩, p := 537709, hp := Block44288.hp537709, r := 451839, t := 367262, hrt := by decide, hc1 := Block44288.hc1537709, hpExp := Block44288.hpExp537709, ht := by decide },
  { original := ⟨44317, by norm_num⟩, p := 537743, hp := Block44288.hp537743, r := 83114, t := 90696, hrt := by decide, hc1 := Block44288.hc1537743, hpExp := Block44288.hpExp537743, ht := by decide },
  { original := ⟨44318, by norm_num⟩, p := 537743, hp := Block44288.hp537743, r := 120291, t := 404351, hrt := by decide, hc1 := Block44288.hc1537743, hpExp := Block44288.hpExp537743, ht := by decide },
  { original := ⟨44319, by norm_num⟩, p := 537743, hp := Block44288.hp537743, r := 317935, t := 42696, hrt := by decide, hc1 := Block44288.hc1537743, hpExp := Block44288.hpExp537743, ht := by decide },
  { original := ⟨44320, by norm_num⟩, p := 537749, hp := Block44288.hp537749, r := 91972, t := 441066, hrt := by decide, hc1 := Block44288.hc1537749, hpExp := Block44288.hpExp537749, ht := by decide },
  { original := ⟨44321, by norm_num⟩, p := 537769, hp := Block44288.hp537769, r := 85293, t := 65591, hrt := by decide, hc1 := Block44288.hc1537769, hpExp := Block44288.hpExp537769, ht := by decide },
  { original := ⟨44322, by norm_num⟩, p := 537769, hp := Block44288.hp537769, r := 179263, t := 468230, hrt := by decide, hc1 := Block44288.hc1537769, hpExp := Block44288.hpExp537769, ht := by decide },
  { original := ⟨44323, by norm_num⟩, p := 537769, hp := Block44288.hp537769, r := 254991, t := 3948, hrt := by decide, hc1 := Block44288.hc1537769, hpExp := Block44288.hpExp537769, ht := by decide },
  { original := ⟨44324, by norm_num⟩, p := 537773, hp := Block44288.hp537773, r := 84335, t := 185228, hrt := by decide, hc1 := Block44288.hc1537773, hpExp := Block44288.hpExp537773, ht := by decide },
  { original := ⟨44325, by norm_num⟩, p := 537781, hp := Block44288.hp537781, r := 129112, t := 2669, hrt := by decide, hc1 := Block44288.hc1537781, hpExp := Block44288.hpExp537781, ht := by decide },
  { original := ⟨44326, by norm_num⟩, p := 537781, hp := Block44288.hp537781, r := 439228, t := 183495, hrt := by decide, hc1 := Block44288.hc1537781, hpExp := Block44288.hpExp537781, ht := by decide },
  { original := ⟨44327, by norm_num⟩, p := 537781, hp := Block44288.hp537781, r := 457771, t := 351617, hrt := by decide, hc1 := Block44288.hc1537781, hpExp := Block44288.hpExp537781, ht := by decide },
  { original := ⟨44328, by norm_num⟩, p := 537811, hp := Block44288.hp537811, r := 286762, t := 36120, hrt := by decide, hc1 := Block44288.hc1537811, hpExp := Block44288.hpExp537811, ht := by decide },
  { original := ⟨44329, by norm_num⟩, p := 537841, hp := Block44288.hp537841, r := 63147, t := 57914, hrt := by decide, hc1 := Block44288.hc1537841, hpExp := Block44288.hpExp537841, ht := by decide },
  { original := ⟨44330, by norm_num⟩, p := 537841, hp := Block44288.hp537841, r := 131945, t := 317797, hrt := by decide, hc1 := Block44288.hc1537841, hpExp := Block44288.hpExp537841, ht := by decide },
  { original := ⟨44331, by norm_num⟩, p := 537841, hp := Block44288.hp537841, r := 173524, t := 162130, hrt := by decide, hc1 := Block44288.hc1537841, hpExp := Block44288.hpExp537841, ht := by decide },
  { original := ⟨44332, by norm_num⟩, p := 537847, hp := Block44288.hp537847, r := 126804, t := 520345, hrt := by decide, hc1 := Block44288.hc1537847, hpExp := Block44288.hpExp537847, ht := by decide },
  { original := ⟨44333, by norm_num⟩, p := 537883, hp := Block44288.hp537883, r := 8524, t := 465092, hrt := by decide, hc1 := Block44288.hc1537883, hpExp := Block44288.hpExp537883, ht := by decide },
  { original := ⟨44334, by norm_num⟩, p := 537883, hp := Block44288.hp537883, r := 348667, t := 219404, hrt := by decide, hc1 := Block44288.hc1537883, hpExp := Block44288.hpExp537883, ht := by decide },
  { original := ⟨44335, by norm_num⟩, p := 537883, hp := Block44288.hp537883, r := 429650, t := 391270, hrt := by decide, hc1 := Block44288.hc1537883, hpExp := Block44288.hpExp537883, ht := by decide },
  { original := ⟨44336, by norm_num⟩, p := 537899, hp := Block44288.hp537899, r := 219419, t := 206085, hrt := by decide, hc1 := Block44288.hc1537899, hpExp := Block44288.hpExp537899, ht := by decide },
  { original := ⟨44337, by norm_num⟩, p := 537913, hp := Block44288.hp537913, r := 26765, t := 52848, hrt := by decide, hc1 := Block44288.hc1537913, hpExp := Block44288.hpExp537913, ht := by decide },
  { original := ⟨44338, by norm_num⟩, p := 537913, hp := Block44288.hp537913, r := 219102, t := 416216, hrt := by decide, hc1 := Block44288.hc1537913, hpExp := Block44288.hpExp537913, ht := by decide },
  { original := ⟨44339, by norm_num⟩, p := 537913, hp := Block44288.hp537913, r := 442200, t := 68849, hrt := by decide, hc1 := Block44288.hc1537913, hpExp := Block44288.hpExp537913, ht := by decide },
  { original := ⟨44340, by norm_num⟩, p := 537919, hp := Block44288.hp537919, r := 326213, t := 321387, hrt := by decide, hc1 := Block44288.hc1537919, hpExp := Block44288.hpExp537919, ht := by decide },
  { original := ⟨44341, by norm_num⟩, p := 537941, hp := Block44288.hp537941, r := 455931, t := 510843, hrt := by decide, hc1 := Block44288.hc1537941, hpExp := Block44288.hpExp537941, ht := by decide },
  { original := ⟨44342, by norm_num⟩, p := 538001, hp := Block44288.hp538001, r := 107123, t := 423794, hrt := by decide, hc1 := Block44288.hc1538001, hpExp := Block44288.hpExp538001, ht := by decide },
  { original := ⟨44343, by norm_num⟩, p := 538001, hp := Block44288.hp538001, r := 179111, t := 13167, hrt := by decide, hc1 := Block44288.hc1538001, hpExp := Block44288.hpExp538001, ht := by decide },
  { original := ⟨44344, by norm_num⟩, p := 538001, hp := Block44288.hp538001, r := 536283, t := 101040, hrt := by decide, hc1 := Block44288.hc1538001, hpExp := Block44288.hpExp538001, ht := by decide },
  { original := ⟨44345, by norm_num⟩, p := 538073, hp := Block44288.hp538073, r := 198958, t := 364440, hrt := by decide, hc1 := Block44288.hc1538073, hpExp := Block44288.hpExp538073, ht := by decide },
  { original := ⟨44346, by norm_num⟩, p := 538079, hp := Block44288.hp538079, r := 264529, t := 522938, hrt := by decide, hc1 := Block44288.hc1538079, hpExp := Block44288.hpExp538079, ht := by decide },
  { original := ⟨44347, by norm_num⟩, p := 538123, hp := Block44288.hp538123, r := 475624, t := 5031, hrt := by decide, hc1 := Block44288.hc1538123, hpExp := Block44288.hpExp538123, ht := by decide },
  { original := ⟨44348, by norm_num⟩, p := 538127, hp := Block44288.hp538127, r := 401115, t := 455752, hrt := by decide, hc1 := Block44288.hc1538127, hpExp := Block44288.hpExp538127, ht := by decide },
  { original := ⟨44349, by norm_num⟩, p := 538151, hp := Block44288.hp538151, r := 365282, t := 84946, hrt := by decide, hc1 := Block44288.hc1538151, hpExp := Block44288.hpExp538151, ht := by decide },
  { original := ⟨44350, by norm_num⟩, p := 538157, hp := Block44288.hp538157, r := 350122, t := 182625, hrt := by decide, hc1 := Block44288.hc1538157, hpExp := Block44288.hpExp538157, ht := by decide },
  { original := ⟨44351, by norm_num⟩, p := 538159, hp := Block44288.hp538159, r := 397303, t := 396011, hrt := by decide, hc1 := Block44288.hc1538159, hpExp := Block44288.hpExp538159, ht := by decide },
  { original := ⟨44352, by norm_num⟩, p := 538163, hp := Block44288.hp538163, r := 490065, t := 375976, hrt := by decide, hc1 := Block44288.hc1538163, hpExp := Block44288.hpExp538163, ht := by decide },
  { original := ⟨44353, by norm_num⟩, p := 538201, hp := Block44288.hp538201, r := 133308, t := 463074, hrt := by decide, hc1 := Block44288.hc1538201, hpExp := Block44288.hpExp538201, ht := by decide },
  { original := ⟨44354, by norm_num⟩, p := 538259, hp := Block44288.hp538259, r := 210886, t := 508402, hrt := by decide, hc1 := Block44288.hc1538259, hpExp := Block44288.hpExp538259, ht := by decide },
  { original := ⟨44355, by norm_num⟩, p := 538259, hp := Block44288.hp538259, r := 256109, t := 270029, hrt := by decide, hc1 := Block44288.hc1538259, hpExp := Block44288.hpExp538259, ht := by decide },
  { original := ⟨44356, by norm_num⟩, p := 538259, hp := Block44288.hp538259, r := 344021, t := 298087, hrt := by decide, hc1 := Block44288.hc1538259, hpExp := Block44288.hpExp538259, ht := by decide },
  { original := ⟨44357, by norm_num⟩, p := 538267, hp := Block44288.hp538267, r := 279103, t := 438288, hrt := by decide, hc1 := Block44288.hc1538267, hpExp := Block44288.hpExp538267, ht := by decide },
  { original := ⟨44358, by norm_num⟩, p := 538267, hp := Block44288.hp538267, r := 376778, t := 235753, hrt := by decide, hc1 := Block44288.hc1538267, hpExp := Block44288.hpExp538267, ht := by decide },
  { original := ⟨44359, by norm_num⟩, p := 538267, hp := Block44288.hp538267, r := 494985, t := 402493, hrt := by decide, hc1 := Block44288.hc1538267, hpExp := Block44288.hpExp538267, ht := by decide },
  { original := ⟨44360, by norm_num⟩, p := 538297, hp := Block44288.hp538297, r := 31369, t := 502560, hrt := by decide, hc1 := Block44288.hc1538297, hpExp := Block44288.hpExp538297, ht := by decide },
  { original := ⟨44361, by norm_num⟩, p := 538297, hp := Block44288.hp538297, r := 63768, t := 275468, hrt := by decide, hc1 := Block44288.hc1538297, hpExp := Block44288.hpExp538297, ht := by decide },
  { original := ⟨44362, by norm_num⟩, p := 538297, hp := Block44288.hp538297, r := 232985, t := 298566, hrt := by decide, hc1 := Block44288.hc1538297, hpExp := Block44288.hpExp538297, ht := by decide },
  { original := ⟨44363, by norm_num⟩, p := 538301, hp := Block44288.hp538301, r := 134557, t := 388570, hrt := by decide, hc1 := Block44288.hc1538301, hpExp := Block44288.hpExp538301, ht := by decide },
  { original := ⟨44364, by norm_num⟩, p := 538357, hp := Block44288.hp538357, r := 96974, t := 421815, hrt := by decide, hc1 := Block44288.hc1538357, hpExp := Block44288.hpExp538357, ht := by decide },
  { original := ⟨44365, by norm_num⟩, p := 538399, hp := Block44288.hp538399, r := 337195, t := 45896, hrt := by decide, hc1 := Block44288.hc1538399, hpExp := Block44288.hpExp538399, ht := by decide },
  { original := ⟨44366, by norm_num⟩, p := 538411, hp := Block44288.hp538411, r := 214907, t := 526060, hrt := by decide, hc1 := Block44288.hc1538411, hpExp := Block44288.hpExp538411, ht := by decide },
  { original := ⟨44367, by norm_num⟩, p := 538457, hp := Block44288.hp538457, r := 369743, t := 170978, hrt := by decide, hc1 := Block44288.hc1538457, hpExp := Block44288.hpExp538457, ht := by decide },
  { original := ⟨44368, by norm_num⟩, p := 538471, hp := Block44288.hp538471, r := 15375, t := 413008, hrt := by decide, hc1 := Block44288.hc1538471, hpExp := Block44288.hpExp538471, ht := by decide },
  { original := ⟨44369, by norm_num⟩, p := 538481, hp := Block44288.hp538481, r := 31233, t := 58705, hrt := by decide, hc1 := Block44288.hc1538481, hpExp := Block44288.hpExp538481, ht := by decide },
  { original := ⟨44370, by norm_num⟩, p := 538481, hp := Block44288.hp538481, r := 195667, t := 460473, hrt := by decide, hc1 := Block44288.hc1538481, hpExp := Block44288.hpExp538481, ht := by decide },
  { original := ⟨44371, by norm_num⟩, p := 538481, hp := Block44288.hp538481, r := 313769, t := 19303, hrt := by decide, hc1 := Block44288.hc1538481, hpExp := Block44288.hpExp538481, ht := by decide },
  { original := ⟨44372, by norm_num⟩, p := 538487, hp := Block44288.hp538487, r := 477690, t := 455068, hrt := by decide, hc1 := Block44288.hc1538487, hpExp := Block44288.hpExp538487, ht := by decide },
  { original := ⟨44373, by norm_num⟩, p := 538513, hp := Block44288.hp538513, r := 200, t := 192092, hrt := by decide, hc1 := Block44288.hc1538513, hpExp := Block44288.hpExp538513, ht := by decide },
  { original := ⟨44374, by norm_num⟩, p := 538513, hp := Block44288.hp538513, r := 91194, t := 38861, hrt := by decide, hc1 := Block44288.hc1538513, hpExp := Block44288.hpExp538513, ht := by decide },
  { original := ⟨44375, by norm_num⟩, p := 538513, hp := Block44288.hp538513, r := 103235, t := 307560, hrt := by decide, hc1 := Block44288.hc1538513, hpExp := Block44288.hpExp538513, ht := by decide },
  { original := ⟨44376, by norm_num⟩, p := 538519, hp := Block44288.hp538519, r := 69019, t := 51089, hrt := by decide, hc1 := Block44288.hc1538519, hpExp := Block44288.hpExp538519, ht := by decide },
  { original := ⟨44377, by norm_num⟩, p := 538519, hp := Block44288.hp538519, r := 302766, t := 124289, hrt := by decide, hc1 := Block44288.hc1538519, hpExp := Block44288.hpExp538519, ht := by decide },
  { original := ⟨44378, by norm_num⟩, p := 538519, hp := Block44288.hp538519, r := 430767, t := 363141, hrt := by decide, hc1 := Block44288.hc1538519, hpExp := Block44288.hpExp538519, ht := by decide },
  { original := ⟨44379, by norm_num⟩, p := 538523, hp := Block44288.hp538523, r := 46827, t := 30045, hrt := by decide, hc1 := Block44288.hc1538523, hpExp := Block44288.hpExp538523, ht := by decide },
  { original := ⟨44380, by norm_num⟩, p := 538529, hp := Block44288.hp538529, r := 182141, t := 405290, hrt := by decide, hc1 := Block44288.hc1538529, hpExp := Block44288.hpExp538529, ht := by decide },
  { original := ⟨44381, by norm_num⟩, p := 538561, hp := Block44288.hp538561, r := 245559, t := 266582, hrt := by decide, hc1 := Block44288.hc1538561, hpExp := Block44288.hpExp538561, ht := by decide },
  { original := ⟨44382, by norm_num⟩, p := 538567, hp := Block44288.hp538567, r := 263039, t := 115006, hrt := by decide, hc1 := Block44288.hc1538567, hpExp := Block44288.hpExp538567, ht := by decide },
  { original := ⟨44383, by norm_num⟩, p := 538579, hp := Block44288.hp538579, r := 35362, t := 368089, hrt := by decide, hc1 := Block44288.hc1538579, hpExp := Block44288.hpExp538579, ht := by decide },
  { original := ⟨44384, by norm_num⟩, p := 538589, hp := Block44288.hp538589, r := 136013, t := 298848, hrt := by decide, hc1 := Block44288.hc1538589, hpExp := Block44288.hpExp538589, ht := by decide },
  { original := ⟨44385, by norm_num⟩, p := 538649, hp := Block44288.hp538649, r := 268618, t := 202311, hrt := by decide, hc1 := Block44288.hc1538649, hpExp := Block44288.hpExp538649, ht := by decide },
  { original := ⟨44386, by norm_num⟩, p := 538649, hp := Block44288.hp538649, r := 345294, t := 70044, hrt := by decide, hc1 := Block44288.hc1538649, hpExp := Block44288.hpExp538649, ht := by decide },
  { original := ⟨44387, by norm_num⟩, p := 538649, hp := Block44288.hp538649, r := 431691, t := 266294, hrt := by decide, hc1 := Block44288.hc1538649, hpExp := Block44288.hpExp538649, ht := by decide },
  { original := ⟨44388, by norm_num⟩, p := 538711, hp := Block44288.hp538711, r := 532953, t := 271069, hrt := by decide, hc1 := Block44288.hc1538711, hpExp := Block44288.hpExp538711, ht := by decide },
  { original := ⟨44389, by norm_num⟩, p := 538721, hp := Block44288.hp538721, r := 103704, t := 224154, hrt := by decide, hc1 := Block44288.hc1538721, hpExp := Block44288.hpExp538721, ht := by decide },
  { original := ⟨44390, by norm_num⟩, p := 538739, hp := Block44288.hp538739, r := 55876, t := 525135, hrt := by decide, hc1 := Block44288.hc1538739, hpExp := Block44288.hpExp538739, ht := by decide },
  { original := ⟨44391, by norm_num⟩, p := 538763, hp := Block44288.hp538763, r := 80845, t := 46924, hrt := by decide, hc1 := Block44288.hc1538763, hpExp := Block44288.hpExp538763, ht := by decide },
  { original := ⟨44392, by norm_num⟩, p := 538763, hp := Block44288.hp538763, r := 229555, t := 274109, hrt := by decide, hc1 := Block44288.hc1538763, hpExp := Block44288.hpExp538763, ht := by decide },
  { original := ⟨44393, by norm_num⟩, p := 538763, hp := Block44288.hp538763, r := 366942, t := 217730, hrt := by decide, hc1 := Block44288.hc1538763, hpExp := Block44288.hpExp538763, ht := by decide },
  { original := ⟨44394, by norm_num⟩, p := 538771, hp := Block44288.hp538771, r := 10021, t := 496732, hrt := by decide, hc1 := Block44288.hc1538771, hpExp := Block44288.hpExp538771, ht := by decide },
  { original := ⟨44395, by norm_num⟩, p := 538771, hp := Block44288.hp538771, r := 474143, t := 434999, hrt := by decide, hc1 := Block44288.hc1538771, hpExp := Block44288.hpExp538771, ht := by decide },
  { original := ⟨44396, by norm_num⟩, p := 538771, hp := Block44288.hp538771, r := 489065, t := 145811, hrt := by decide, hc1 := Block44288.hc1538771, hpExp := Block44288.hpExp538771, ht := by decide },
  { original := ⟨44397, by norm_num⟩, p := 538777, hp := Block44288.hp538777, r := 252173, t := 473140, hrt := by decide, hc1 := Block44288.hc1538777, hpExp := Block44288.hpExp538777, ht := by decide },
  { original := ⟨44398, by norm_num⟩, p := 538789, hp := Block44288.hp538789, r := 347196, t := 481841, hrt := by decide, hc1 := Block44288.hc1538789, hpExp := Block44288.hpExp538789, ht := by decide },
  { original := ⟨44399, by norm_num⟩, p := 538799, hp := Block44288.hp538799, r := 531629, t := 374324, hrt := by decide, hc1 := Block44288.hc1538799, hpExp := Block44288.hpExp538799, ht := by decide },
  { original := ⟨44400, by norm_num⟩, p := 538817, hp := Block44288.hp538817, r := 214175, t := 225702, hrt := by decide, hc1 := Block44288.hc1538817, hpExp := Block44288.hpExp538817, ht := by decide },
  { original := ⟨44401, by norm_num⟩, p := 538823, hp := Block44288.hp538823, r := 496508, t := 12365, hrt := by decide, hc1 := Block44288.hc1538823, hpExp := Block44288.hpExp538823, ht := by decide },
  { original := ⟨44402, by norm_num⟩, p := 538841, hp := Block44288.hp538841, r := 107130, t := 459668, hrt := by decide, hc1 := Block44288.hc1538841, hpExp := Block44288.hpExp538841, ht := by decide },
  { original := ⟨44403, by norm_num⟩, p := 538841, hp := Block44288.hp538841, r := 327395, t := 164918, hrt := by decide, hc1 := Block44288.hc1538841, hpExp := Block44288.hpExp538841, ht := by decide },
  { original := ⟨44404, by norm_num⟩, p := 538841, hp := Block44288.hp538841, r := 330722, t := 453096, hrt := by decide, hc1 := Block44288.hc1538841, hpExp := Block44288.hpExp538841, ht := by decide },
  { original := ⟨44405, by norm_num⟩, p := 538871, hp := Block44288.hp538871, r := 122972, t := 390759, hrt := by decide, hc1 := Block44288.hc1538871, hpExp := Block44288.hpExp538871, ht := by decide },
  { original := ⟨44406, by norm_num⟩, p := 538877, hp := Block44288.hp538877, r := 56878, t := 204578, hrt := by decide, hc1 := Block44288.hc1538877, hpExp := Block44288.hpExp538877, ht := by decide },
  { original := ⟨44407, by norm_num⟩, p := 538921, hp := Block44288.hp538921, r := 182221, t := 323831, hrt := by decide, hc1 := Block44288.hc1538921, hpExp := Block44288.hpExp538921, ht := by decide },
  { original := ⟨44408, by norm_num⟩, p := 538927, hp := Block44288.hp538927, r := 24044, t := 397400, hrt := by decide, hc1 := Block44288.hc1538927, hpExp := Block44288.hpExp538927, ht := by decide },
  { original := ⟨44409, by norm_num⟩, p := 538927, hp := Block44288.hp538927, r := 65165, t := 442606, hrt := by decide, hc1 := Block44288.hc1538927, hpExp := Block44288.hpExp538927, ht := by decide },
  { original := ⟨44410, by norm_num⟩, p := 538927, hp := Block44288.hp538927, r := 73923, t := 237848, hrt := by decide, hc1 := Block44288.hc1538927, hpExp := Block44288.hpExp538927, ht := by decide },
  { original := ⟨44411, by norm_num⟩, p := 538931, hp := Block44288.hp538931, r := 2977, t := 406552, hrt := by decide, hc1 := Block44288.hc1538931, hpExp := Block44288.hpExp538931, ht := by decide },
  { original := ⟨44412, by norm_num⟩, p := 538939, hp := Block44288.hp538939, r := 12102, t := 104289, hrt := by decide, hc1 := Block44288.hc1538939, hpExp := Block44288.hpExp538939, ht := by decide },
  { original := ⟨44413, by norm_num⟩, p := 538943, hp := Block44288.hp538943, r := 288163, t := 441189, hrt := by decide, hc1 := Block44288.hc1538943, hpExp := Block44288.hpExp538943, ht := by decide },
  { original := ⟨44414, by norm_num⟩, p := 538987, hp := Block44288.hp538987, r := 21884, t := 502174, hrt := by decide, hc1 := Block44288.hc1538987, hpExp := Block44288.hpExp538987, ht := by decide },
  { original := ⟨44415, by norm_num⟩, p := 539039, hp := Block44288.hp539039, r := 5814, t := 271007, hrt := by decide, hc1 := Block44288.hc1539039, hpExp := Block44288.hpExp539039, ht := by decide },
  { original := ⟨44416, by norm_num⟩, p := 539047, hp := Block44288.hp539047, r := 107115, t := 220586, hrt := by decide, hc1 := Block44288.hc1539047, hpExp := Block44288.hpExp539047, ht := by decide },
  { original := ⟨44417, by norm_num⟩, p := 539047, hp := Block44288.hp539047, r := 261618, t := 224887, hrt := by decide, hc1 := Block44288.hc1539047, hpExp := Block44288.hpExp539047, ht := by decide },
  { original := ⟨44418, by norm_num⟩, p := 539047, hp := Block44288.hp539047, r := 523401, t := 93574, hrt := by decide, hc1 := Block44288.hc1539047, hpExp := Block44288.hpExp539047, ht := by decide },
  { original := ⟨44419, by norm_num⟩, p := 539089, hp := Block44288.hp539089, r := 46308, t := 216092, hrt := by decide, hc1 := Block44288.hc1539089, hpExp := Block44288.hpExp539089, ht := by decide },
  { original := ⟨44420, by norm_num⟩, p := 539093, hp := Block44288.hp539093, r := 141203, t := 303818, hrt := by decide, hc1 := Block44288.hc1539093, hpExp := Block44288.hpExp539093, ht := by decide },
  { original := ⟨44421, by norm_num⟩, p := 539093, hp := Block44288.hp539093, r := 265885, t := 150467, hrt := by decide, hc1 := Block44288.hc1539093, hpExp := Block44288.hpExp539093, ht := by decide },
  { original := ⟨44422, by norm_num⟩, p := 539093, hp := Block44288.hp539093, r := 428356, t := 84808, hrt := by decide, hc1 := Block44288.hc1539093, hpExp := Block44288.hpExp539093, ht := by decide },
  { original := ⟨44423, by norm_num⟩, p := 539101, hp := Block44288.hp539101, r := 11409, t := 85661, hrt := by decide, hc1 := Block44288.hc1539101, hpExp := Block44288.hpExp539101, ht := by decide },
  { original := ⟨44424, by norm_num⟩, p := 539107, hp := Block44288.hp539107, r := 228458, t := 503580, hrt := by decide, hc1 := Block44288.hc1539107, hpExp := Block44288.hpExp539107, ht := by decide },
  { original := ⟨44425, by norm_num⟩, p := 539111, hp := Block44288.hp539111, r := 64666, t := 362574, hrt := by decide, hc1 := Block44288.hc1539111, hpExp := Block44288.hpExp539111, ht := by decide },
  { original := ⟨44426, by norm_num⟩, p := 539113, hp := Block44288.hp539113, r := 179277, t := 49207, hrt := by decide, hc1 := Block44288.hc1539113, hpExp := Block44288.hpExp539113, ht := by decide },
  { original := ⟨44427, by norm_num⟩, p := 539113, hp := Block44288.hp539113, r := 383790, t := 243817, hrt := by decide, hc1 := Block44288.hc1539113, hpExp := Block44288.hpExp539113, ht := by decide },
  { original := ⟨44428, by norm_num⟩, p := 539113, hp := Block44288.hp539113, r := 407669, t := 246089, hrt := by decide, hc1 := Block44288.hc1539113, hpExp := Block44288.hpExp539113, ht := by decide },
  { original := ⟨44429, by norm_num⟩, p := 539141, hp := Block44288.hp539141, r := 142265, t := 256651, hrt := by decide, hc1 := Block44288.hc1539141, hpExp := Block44288.hpExp539141, ht := by decide },
  { original := ⟨44430, by norm_num⟩, p := 539141, hp := Block44288.hp539141, r := 303023, t := 168412, hrt := by decide, hc1 := Block44288.hc1539141, hpExp := Block44288.hpExp539141, ht := by decide },
  { original := ⟨44431, by norm_num⟩, p := 539141, hp := Block44288.hp539141, r := 484698, t := 114078, hrt := by decide, hc1 := Block44288.hc1539141, hpExp := Block44288.hpExp539141, ht := by decide },
  { original := ⟨44432, by norm_num⟩, p := 539153, hp := Block44288.hp539153, r := 443316, t := 30381, hrt := by decide, hc1 := Block44288.hc1539153, hpExp := Block44288.hpExp539153, ht := by decide },
  { original := ⟨44433, by norm_num⟩, p := 539159, hp := Block44288.hp539159, r := 9456, t := 254920, hrt := by decide, hc1 := Block44288.hc1539159, hpExp := Block44288.hpExp539159, ht := by decide },
  { original := ⟨44434, by norm_num⟩, p := 539159, hp := Block44288.hp539159, r := 400459, t := 81575, hrt := by decide, hc1 := Block44288.hc1539159, hpExp := Block44288.hpExp539159, ht := by decide },
  { original := ⟨44435, by norm_num⟩, p := 539159, hp := Block44288.hp539159, r := 529625, t := 202664, hrt := by decide, hc1 := Block44288.hc1539159, hpExp := Block44288.hpExp539159, ht := by decide },
  { original := ⟨44436, by norm_num⟩, p := 539167, hp := Block44288.hp539167, r := 325611, t := 153312, hrt := by decide, hc1 := Block44288.hc1539167, hpExp := Block44288.hpExp539167, ht := by decide },
  { original := ⟨44437, by norm_num⟩, p := 539171, hp := Block44288.hp539171, r := 137527, t := 420433, hrt := by decide, hc1 := Block44288.hc1539171, hpExp := Block44288.hpExp539171, ht := by decide },
  { original := ⟨44438, by norm_num⟩, p := 539207, hp := Block44288.hp539207, r := 143655, t := 166111, hrt := by decide, hc1 := Block44288.hc1539207, hpExp := Block44288.hpExp539207, ht := by decide },
  { original := ⟨44439, by norm_num⟩, p := 539219, hp := Block44288.hp539219, r := 97146, t := 333064, hrt := by decide, hc1 := Block44288.hc1539219, hpExp := Block44288.hpExp539219, ht := by decide },
  { original := ⟨44440, by norm_num⟩, p := 539233, hp := Block44288.hp539233, r := 383021, t := 362772, hrt := by decide, hc1 := Block44288.hc1539233, hpExp := Block44288.hpExp539233, ht := by decide },
  { original := ⟨44441, by norm_num⟩, p := 539237, hp := Block44288.hp539237, r := 72336, t := 113976, hrt := by decide, hc1 := Block44288.hc1539237, hpExp := Block44288.hpExp539237, ht := by decide },
  { original := ⟨44442, by norm_num⟩, p := 539237, hp := Block44288.hp539237, r := 366828, t := 440340, hrt := by decide, hc1 := Block44288.hc1539237, hpExp := Block44288.hpExp539237, ht := by decide },
  { original := ⟨44443, by norm_num⟩, p := 539237, hp := Block44288.hp539237, r := 398147, t := 524158, hrt := by decide, hc1 := Block44288.hc1539237, hpExp := Block44288.hpExp539237, ht := by decide },
  { original := ⟨44444, by norm_num⟩, p := 539267, hp := Block44288.hp539267, r := 302344, t := 185256, hrt := by decide, hc1 := Block44288.hc1539267, hpExp := Block44288.hpExp539267, ht := by decide },
  { original := ⟨44445, by norm_num⟩, p := 539269, hp := Block44288.hp539269, r := 391458, t := 179032, hrt := by decide, hc1 := Block44288.hc1539269, hpExp := Block44288.hpExp539269, ht := by decide },
  { original := ⟨44446, by norm_num⟩, p := 539293, hp := Block44288.hp539293, r := 205429, t := 191964, hrt := by decide, hc1 := Block44288.hc1539293, hpExp := Block44288.hpExp539293, ht := by decide },
  { original := ⟨44447, by norm_num⟩, p := 539303, hp := Block44288.hp539303, r := 61633, t := 140188, hrt := by decide, hc1 := Block44288.hc1539303, hpExp := Block44288.hpExp539303, ht := by decide },
  { original := ⟨44448, by norm_num⟩, p := 539309, hp := Block44288.hp539309, r := 452285, t := 355019, hrt := by decide, hc1 := Block44288.hc1539309, hpExp := Block44288.hpExp539309, ht := by decide },
  { original := ⟨44449, by norm_num⟩, p := 539321, hp := Block44288.hp539321, r := 79533, t := 425860, hrt := by decide, hc1 := Block44288.hc1539321, hpExp := Block44288.hpExp539321, ht := by decide },
  { original := ⟨44450, by norm_num⟩, p := 539321, hp := Block44288.hp539321, r := 502240, t := 104578, hrt := by decide, hc1 := Block44288.hc1539321, hpExp := Block44288.hpExp539321, ht := by decide },
  { original := ⟨44451, by norm_num⟩, p := 539321, hp := Block44288.hp539321, r := 505118, t := 8883, hrt := by decide, hc1 := Block44288.hc1539321, hpExp := Block44288.hpExp539321, ht := by decide },
  { original := ⟨44452, by norm_num⟩, p := 539339, hp := Block44288.hp539339, r := 355254, t := 401621, hrt := by decide, hc1 := Block44288.hc1539339, hpExp := Block44288.hpExp539339, ht := by decide },
  { original := ⟨44453, by norm_num⟩, p := 539347, hp := Block44288.hp539347, r := 36490, t := 309448, hrt := by decide, hc1 := Block44288.hc1539347, hpExp := Block44288.hpExp539347, ht := by decide },
  { original := ⟨44454, by norm_num⟩, p := 539347, hp := Block44288.hp539347, r := 332731, t := 275213, hrt := by decide, hc1 := Block44288.hc1539347, hpExp := Block44288.hpExp539347, ht := by decide },
  { original := ⟨44455, by norm_num⟩, p := 539347, hp := Block44288.hp539347, r := 413097, t := 494033, hrt := by decide, hc1 := Block44288.hc1539347, hpExp := Block44288.hpExp539347, ht := by decide },
  { original := ⟨44456, by norm_num⟩, p := 539351, hp := Block44288.hp539351, r := 247490, t := 274788, hrt := by decide, hc1 := Block44288.hc1539351, hpExp := Block44288.hpExp539351, ht := by decide },
  { original := ⟨44457, by norm_num⟩, p := 539389, hp := Block44288.hp539389, r := 103034, t := 198861, hrt := by decide, hc1 := Block44288.hc1539389, hpExp := Block44288.hpExp539389, ht := by decide },
  { original := ⟨44458, by norm_num⟩, p := 539401, hp := Block44288.hp539401, r := 147274, t := 166776, hrt := by decide, hc1 := Block44288.hc1539401, hpExp := Block44288.hpExp539401, ht := by decide },
  { original := ⟨44459, by norm_num⟩, p := 539447, hp := Block44288.hp539447, r := 388370, t := 152418, hrt := by decide, hc1 := Block44288.hc1539447, hpExp := Block44288.hpExp539447, ht := by decide },
  { original := ⟨44460, by norm_num⟩, p := 539449, hp := Block44288.hp539449, r := 385748, t := 449476, hrt := by decide, hc1 := Block44288.hc1539449, hpExp := Block44288.hpExp539449, ht := by decide },
  { original := ⟨44461, by norm_num⟩, p := 539479, hp := Block44288.hp539479, r := 80478, t := 109103, hrt := by decide, hc1 := Block44288.hc1539479, hpExp := Block44288.hpExp539479, ht := by decide },
  { original := ⟨44462, by norm_num⟩, p := 539479, hp := Block44288.hp539479, r := 288862, t := 88786, hrt := by decide, hc1 := Block44288.hc1539479, hpExp := Block44288.hpExp539479, ht := by decide },
  { original := ⟨44463, by norm_num⟩, p := 539479, hp := Block44288.hp539479, r := 322655, t := 341590, hrt := by decide, hc1 := Block44288.hc1539479, hpExp := Block44288.hpExp539479, ht := by decide },
  { original := ⟨44464, by norm_num⟩, p := 539501, hp := Block44288.hp539501, r := 59085, t := 351263, hrt := by decide, hc1 := Block44288.hc1539501, hpExp := Block44288.hpExp539501, ht := by decide },
  { original := ⟨44465, by norm_num⟩, p := 539501, hp := Block44288.hp539501, r := 101777, t := 277555, hrt := by decide, hc1 := Block44288.hc1539501, hpExp := Block44288.hpExp539501, ht := by decide },
  { original := ⟨44466, by norm_num⟩, p := 539501, hp := Block44288.hp539501, r := 459752, t := 450184, hrt := by decide, hc1 := Block44288.hc1539501, hpExp := Block44288.hpExp539501, ht := by decide },
  { original := ⟨44467, by norm_num⟩, p := 539507, hp := Block44288.hp539507, r := 103176, t := 10446, hrt := by decide, hc1 := Block44288.hc1539507, hpExp := Block44288.hpExp539507, ht := by decide },
  { original := ⟨44468, by norm_num⟩, p := 539507, hp := Block44288.hp539507, r := 217120, t := 217258, hrt := by decide, hc1 := Block44288.hc1539507, hpExp := Block44288.hpExp539507, ht := by decide },
  { original := ⟨44469, by norm_num⟩, p := 539507, hp := Block44288.hp539507, r := 322448, t := 311803, hrt := by decide, hc1 := Block44288.hc1539507, hpExp := Block44288.hpExp539507, ht := by decide },
  { original := ⟨44470, by norm_num⟩, p := 539509, hp := Block44288.hp539509, r := 251287, t := 285212, hrt := by decide, hc1 := Block44288.hc1539509, hpExp := Block44288.hpExp539509, ht := by decide },
  { original := ⟨44471, by norm_num⟩, p := 539509, hp := Block44288.hp539509, r := 290819, t := 489407, hrt := by decide, hc1 := Block44288.hc1539509, hpExp := Block44288.hpExp539509, ht := by decide },
  { original := ⟨44472, by norm_num⟩, p := 539509, hp := Block44288.hp539509, r := 531405, t := 304399, hrt := by decide, hc1 := Block44288.hc1539509, hpExp := Block44288.hpExp539509, ht := by decide },
  { original := ⟨44473, by norm_num⟩, p := 539573, hp := Block44288.hp539573, r := 13163, t := 402800, hrt := by decide, hc1 := Block44288.hc1539573, hpExp := Block44288.hpExp539573, ht := by decide },
  { original := ⟨44474, by norm_num⟩, p := 539573, hp := Block44288.hp539573, r := 315396, t := 484943, hrt := by decide, hc1 := Block44288.hc1539573, hpExp := Block44288.hpExp539573, ht := by decide },
  { original := ⟨44475, by norm_num⟩, p := 539573, hp := Block44288.hp539573, r := 331853, t := 191403, hrt := by decide, hc1 := Block44288.hc1539573, hpExp := Block44288.hpExp539573, ht := by decide },
  { original := ⟨44476, by norm_num⟩, p := 539621, hp := Block44288.hp539621, r := 270185, t := 357206, hrt := by decide, hc1 := Block44288.hc1539621, hpExp := Block44288.hpExp539621, ht := by decide },
  { original := ⟨44477, by norm_num⟩, p := 539633, hp := Block44288.hp539633, r := 9007, t := 58601, hrt := by decide, hc1 := Block44288.hc1539633, hpExp := Block44288.hpExp539633, ht := by decide },
  { original := ⟨44478, by norm_num⟩, p := 539639, hp := Block44288.hp539639, r := 401141, t := 522216, hrt := by decide, hc1 := Block44288.hc1539639, hpExp := Block44288.hpExp539639, ht := by decide },
  { original := ⟨44479, by norm_num⟩, p := 539641, hp := Block44288.hp539641, r := 11126, t := 280072, hrt := by decide, hc1 := Block44288.hc1539641, hpExp := Block44288.hpExp539641, ht := by decide },
  { original := ⟨44480, by norm_num⟩, p := 539653, hp := Block44288.hp539653, r := 432250, t := 189597, hrt := by decide, hc1 := Block44288.hc1539653, hpExp := Block44288.hpExp539653, ht := by decide },
  { original := ⟨44481, by norm_num⟩, p := 539687, hp := Block44288.hp539687, r := 80418, t := 50870, hrt := by decide, hc1 := Block44288.hc1539687, hpExp := Block44288.hpExp539687, ht := by decide },
  { original := ⟨44482, by norm_num⟩, p := 539687, hp := Block44288.hp539687, r := 115121, t := 511224, hrt := by decide, hc1 := Block44288.hc1539687, hpExp := Block44288.hpExp539687, ht := by decide },
  { original := ⟨44483, by norm_num⟩, p := 539687, hp := Block44288.hp539687, r := 213582, t := 517280, hrt := by decide, hc1 := Block44288.hc1539687, hpExp := Block44288.hpExp539687, ht := by decide },
  { original := ⟨44484, by norm_num⟩, p := 539711, hp := Block44288.hp539711, r := 111701, t := 157961, hrt := by decide, hc1 := Block44288.hc1539711, hpExp := Block44288.hpExp539711, ht := by decide },
  { original := ⟨44485, by norm_num⟩, p := 539713, hp := Block44288.hp539713, r := 26253, t := 415748, hrt := by decide, hc1 := Block44288.hc1539713, hpExp := Block44288.hpExp539713, ht := by decide },
  { original := ⟨44486, by norm_num⟩, p := 539713, hp := Block44288.hp539713, r := 57435, t := 187734, hrt := by decide, hc1 := Block44288.hc1539713, hpExp := Block44288.hpExp539713, ht := by decide },
  { original := ⟨44487, by norm_num⟩, p := 539713, hp := Block44288.hp539713, r := 125848, t := 475944, hrt := by decide, hc1 := Block44288.hc1539713, hpExp := Block44288.hpExp539713, ht := by decide },
  { original := ⟨44488, by norm_num⟩, p := 539729, hp := Block44288.hp539729, r := 513408, t := 190369, hrt := by decide, hc1 := Block44288.hc1539729, hpExp := Block44288.hpExp539729, ht := by decide },
  { original := ⟨44489, by norm_num⟩, p := 539743, hp := Block44288.hp539743, r := 445703, t := 35179, hrt := by decide, hc1 := Block44288.hc1539743, hpExp := Block44288.hpExp539743, ht := by decide },
  { original := ⟨44490, by norm_num⟩, p := 539761, hp := Block44288.hp539761, r := 359089, t := 369640, hrt := by decide, hc1 := Block44288.hc1539761, hpExp := Block44288.hpExp539761, ht := by decide },
  { original := ⟨44491, by norm_num⟩, p := 539761, hp := Block44288.hp539761, r := 359548, t := 233335, hrt := by decide, hc1 := Block44288.hc1539761, hpExp := Block44288.hpExp539761, ht := by decide },
  { original := ⟨44492, by norm_num⟩, p := 539761, hp := Block44288.hp539761, r := 444157, t := 476547, hrt := by decide, hc1 := Block44288.hc1539761, hpExp := Block44288.hpExp539761, ht := by decide },
  { original := ⟨44493, by norm_num⟩, p := 539797, hp := Block44288.hp539797, r := 127937, t := 486806, hrt := by decide, hc1 := Block44288.hc1539797, hpExp := Block44288.hpExp539797, ht := by decide },
  { original := ⟨44494, by norm_num⟩, p := 539837, hp := Block44288.hp539837, r := 346112, t := 539505, hrt := by decide, hc1 := Block44288.hc1539837, hpExp := Block44288.hpExp539837, ht := by decide },
  { original := ⟨44495, by norm_num⟩, p := 539843, hp := Block44288.hp539843, r := 244429, t := 82387, hrt := by decide, hc1 := Block44288.hc1539843, hpExp := Block44288.hpExp539843, ht := by decide },
  { original := ⟨44496, by norm_num⟩, p := 539849, hp := Block44288.hp539849, r := 229294, t := 493785, hrt := by decide, hc1 := Block44288.hc1539849, hpExp := Block44288.hpExp539849, ht := by decide },
  { original := ⟨44497, by norm_num⟩, p := 539863, hp := Block44288.hp539863, r := 315225, t := 382946, hrt := by decide, hc1 := Block44288.hc1539863, hpExp := Block44288.hpExp539863, ht := by decide },
  { original := ⟨44498, by norm_num⟩, p := 539897, hp := Block44288.hp539897, r := 144338, t := 351772, hrt := by decide, hc1 := Block44288.hc1539897, hpExp := Block44288.hpExp539897, ht := by decide },
  { original := ⟨44499, by norm_num⟩, p := 539899, hp := Block44288.hp539899, r := 64242, t := 424270, hrt := by decide, hc1 := Block44288.hc1539899, hpExp := Block44288.hpExp539899, ht := by decide },
  { original := ⟨44500, by norm_num⟩, p := 539899, hp := Block44288.hp539899, r := 222225, t := 271248, hrt := by decide, hc1 := Block44288.hc1539899, hpExp := Block44288.hpExp539899, ht := by decide },
  { original := ⟨44501, by norm_num⟩, p := 539899, hp := Block44288.hp539899, r := 424136, t := 384280, hrt := by decide, hc1 := Block44288.hc1539899, hpExp := Block44288.hpExp539899, ht := by decide },
  { original := ⟨44502, by norm_num⟩, p := 539921, hp := Block44288.hp539921, r := 363150, t := 53978, hrt := by decide, hc1 := Block44288.hc1539921, hpExp := Block44288.hpExp539921, ht := by decide },
  { original := ⟨44503, by norm_num⟩, p := 539947, hp := Block44288.hp539947, r := 210861, t := 273630, hrt := by decide, hc1 := Block44288.hc1539947, hpExp := Block44288.hpExp539947, ht := by decide },
  { original := ⟨44504, by norm_num⟩, p := 539993, hp := Block44288.hp539993, r := 90267, t := 311103, hrt := by decide, hc1 := Block44288.hc1539993, hpExp := Block44288.hpExp539993, ht := by decide },
  { original := ⟨44505, by norm_num⟩, p := 539993, hp := Block44288.hp539993, r := 401063, t := 207979, hrt := by decide, hc1 := Block44288.hc1539993, hpExp := Block44288.hpExp539993, ht := by decide },
  { original := ⟨44506, by norm_num⟩, p := 539993, hp := Block44288.hp539993, r := 415327, t := 20911, hrt := by decide, hc1 := Block44288.hc1539993, hpExp := Block44288.hpExp539993, ht := by decide },
  { original := ⟨44507, by norm_num⟩, p := 540041, hp := Block44288.hp540041, r := 52481, t := 406118, hrt := by decide, hc1 := Block44288.hc1540041, hpExp := Block44288.hpExp540041, ht := by decide },
  { original := ⟨44508, by norm_num⟩, p := 540041, hp := Block44288.hp540041, r := 364658, t := 475869, hrt := by decide, hc1 := Block44288.hc1540041, hpExp := Block44288.hpExp540041, ht := by decide },
  { original := ⟨44509, by norm_num⟩, p := 540041, hp := Block44288.hp540041, r := 530845, t := 198095, hrt := by decide, hc1 := Block44288.hc1540041, hpExp := Block44288.hpExp540041, ht := by decide },
  { original := ⟨44510, by norm_num⟩, p := 540061, hp := Block44288.hp540061, r := 18892, t := 457251, hrt := by decide, hc1 := Block44288.hc1540061, hpExp := Block44288.hpExp540061, ht := by decide },
  { original := ⟨44511, by norm_num⟩, p := 540061, hp := Block44288.hp540061, r := 130398, t := 171606, hrt := by decide, hc1 := Block44288.hc1540061, hpExp := Block44288.hpExp540061, ht := by decide },
  { original := ⟨44512, by norm_num⟩, p := 540061, hp := Block44288.hp540061, r := 201890, t := 451265, hrt := by decide, hc1 := Block44288.hc1540061, hpExp := Block44288.hpExp540061, ht := by decide },
  { original := ⟨44513, by norm_num⟩, p := 540119, hp := Block44288.hp540119, r := 503092, t := 418154, hrt := by decide, hc1 := Block44288.hc1540119, hpExp := Block44288.hpExp540119, ht := by decide },
  { original := ⟨44514, by norm_num⟩, p := 540121, hp := Block44288.hp540121, r := 189683, t := 494821, hrt := by decide, hc1 := Block44288.hc1540121, hpExp := Block44288.hpExp540121, ht := by decide },
  { original := ⟨44515, by norm_num⟩, p := 540139, hp := Block44288.hp540139, r := 20162, t := 7166, hrt := by decide, hc1 := Block44288.hc1540139, hpExp := Block44288.hpExp540139, ht := by decide },
  { original := ⟨44516, by norm_num⟩, p := 540139, hp := Block44288.hp540139, r := 262431, t := 163308, hrt := by decide, hc1 := Block44288.hc1540139, hpExp := Block44288.hpExp540139, ht := by decide },
  { original := ⟨44517, by norm_num⟩, p := 540139, hp := Block44288.hp540139, r := 495263, t := 369665, hrt := by decide, hc1 := Block44288.hc1540139, hpExp := Block44288.hpExp540139, ht := by decide },
  { original := ⟨44518, by norm_num⟩, p := 540149, hp := Block44288.hp540149, r := 265250, t := 374394, hrt := by decide, hc1 := Block44288.hc1540149, hpExp := Block44288.hpExp540149, ht := by decide },
  { original := ⟨44519, by norm_num⟩, p := 540157, hp := Block44288.hp540157, r := 352416, t := 279908, hrt := by decide, hc1 := Block44288.hc1540157, hpExp := Block44288.hpExp540157, ht := by decide },
  { original := ⟨44520, by norm_num⟩, p := 540167, hp := Block44288.hp540167, r := 19770, t := 338796, hrt := by decide, hc1 := Block44288.hc1540167, hpExp := Block44288.hpExp540167, ht := by decide },
  { original := ⟨44521, by norm_num⟩, p := 540173, hp := Block44288.hp540173, r := 215727, t := 110318, hrt := by decide, hc1 := Block44288.hc1540173, hpExp := Block44288.hpExp540173, ht := by decide },
  { original := ⟨44522, by norm_num⟩, p := 540179, hp := Block44288.hp540179, r := 171014, t := 204267, hrt := by decide, hc1 := Block44288.hc1540179, hpExp := Block44288.hpExp540179, ht := by decide },
  { original := ⟨44523, by norm_num⟩, p := 540187, hp := Block44288.hp540187, r := 300953, t := 185295, hrt := by decide, hc1 := Block44288.hc1540187, hpExp := Block44288.hpExp540187, ht := by decide },
  { original := ⟨44524, by norm_num⟩, p := 540203, hp := Block44288.hp540203, r := 143100, t := 121561, hrt := by decide, hc1 := Block44288.hc1540203, hpExp := Block44288.hpExp540203, ht := by decide },
  { original := ⟨44525, by norm_num⟩, p := 540233, hp := Block44288.hp540233, r := 381548, t := 198888, hrt := by decide, hc1 := Block44288.hc1540233, hpExp := Block44288.hpExp540233, ht := by decide },
  { original := ⟨44526, by norm_num⟩, p := 540269, hp := Block44288.hp540269, r := 158483, t := 213905, hrt := by decide, hc1 := Block44288.hc1540269, hpExp := Block44288.hpExp540269, ht := by decide },
  { original := ⟨44527, by norm_num⟩, p := 540269, hp := Block44288.hp540269, r := 261838, t := 193131, hrt := by decide, hc1 := Block44288.hc1540269, hpExp := Block44288.hpExp540269, ht := by decide },
  { original := ⟨44528, by norm_num⟩, p := 540269, hp := Block44288.hp540269, r := 410459, t := 133233, hrt := by decide, hc1 := Block44288.hc1540269, hpExp := Block44288.hpExp540269, ht := by decide },
  { original := ⟨44529, by norm_num⟩, p := 540271, hp := Block44288.hp540271, r := 236237, t := 367955, hrt := by decide, hc1 := Block44288.hc1540271, hpExp := Block44288.hpExp540271, ht := by decide },
  { original := ⟨44530, by norm_num⟩, p := 540307, hp := Block44288.hp540307, r := 459973, t := 423932, hrt := by decide, hc1 := Block44288.hc1540307, hpExp := Block44288.hpExp540307, ht := by decide },
  { original := ⟨44531, by norm_num⟩, p := 540367, hp := Block44288.hp540367, r := 94706, t := 238874, hrt := by decide, hc1 := Block44288.hc1540367, hpExp := Block44288.hpExp540367, ht := by decide },
  { original := ⟨44532, by norm_num⟩, p := 540373, hp := Block44288.hp540373, r := 272545, t := 297352, hrt := by decide, hc1 := Block44288.hc1540373, hpExp := Block44288.hpExp540373, ht := by decide },
  { original := ⟨44533, by norm_num⟩, p := 540383, hp := Block44288.hp540383, r := 276260, t := 446331, hrt := by decide, hc1 := Block44288.hc1540383, hpExp := Block44288.hpExp540383, ht := by decide },
  { original := ⟨44534, by norm_num⟩, p := 540383, hp := Block44288.hp540383, r := 449524, t := 134296, hrt := by decide, hc1 := Block44288.hc1540383, hpExp := Block44288.hpExp540383, ht := by decide },
  { original := ⟨44535, by norm_num⟩, p := 540383, hp := Block44288.hp540383, r := 481966, t := 500139, hrt := by decide, hc1 := Block44288.hc1540383, hpExp := Block44288.hpExp540383, ht := by decide },
  { original := ⟨44536, by norm_num⟩, p := 540391, hp := Block44288.hp540391, r := 74881, t := 440762, hrt := by decide, hc1 := Block44288.hc1540391, hpExp := Block44288.hpExp540391, ht := by decide },
  { original := ⟨44537, by norm_num⟩, p := 540433, hp := Block44288.hp540433, r := 511093, t := 87826, hrt := by decide, hc1 := Block44288.hc1540433, hpExp := Block44288.hpExp540433, ht := by decide },
  { original := ⟨44538, by norm_num⟩, p := 540437, hp := Block44288.hp540437, r := 401521, t := 219807, hrt := by decide, hc1 := Block44288.hc1540437, hpExp := Block44288.hpExp540437, ht := by decide },
  { original := ⟨44539, by norm_num⟩, p := 540461, hp := Block44288.hp540461, r := 214816, t := 92353, hrt := by decide, hc1 := Block44288.hc1540461, hpExp := Block44288.hpExp540461, ht := by decide },
  { original := ⟨44540, by norm_num⟩, p := 540461, hp := Block44288.hp540461, r := 344360, t := 3685, hrt := by decide, hc1 := Block44288.hc1540461, hpExp := Block44288.hpExp540461, ht := by decide },
  { original := ⟨44541, by norm_num⟩, p := 540461, hp := Block44288.hp540461, r := 540159, t := 444423, hrt := by decide, hc1 := Block44288.hc1540461, hpExp := Block44288.hpExp540461, ht := by decide },
  { original := ⟨44542, by norm_num⟩, p := 540509, hp := Block44288.hp540509, r := 148685, t := 467715, hrt := by decide, hc1 := Block44288.hc1540509, hpExp := Block44288.hpExp540509, ht := by decide },
  { original := ⟨44543, by norm_num⟩, p := 540539, hp := Block44288.hp540539, r := 110748, t := 21903, hrt := by decide, hc1 := Block44288.hc1540539, hpExp := Block44288.hpExp540539, ht := by decide },
  { original := ⟨44544, by norm_num⟩, p := 540541, hp := Block44288.hp540541, r := 3750, t := 494123, hrt := by decide, hc1 := Block44288.hc1540541, hpExp := Block44288.hpExp540541, ht := by decide },
  { original := ⟨44545, by norm_num⟩, p := 540541, hp := Block44288.hp540541, r := 184370, t := 137478, hrt := by decide, hc1 := Block44288.hc1540541, hpExp := Block44288.hpExp540541, ht := by decide },
  { original := ⟨44546, by norm_num⟩, p := 540541, hp := Block44288.hp540541, r := 390041, t := 449481, hrt := by decide, hc1 := Block44288.hc1540541, hpExp := Block44288.hpExp540541, ht := by decide },
  { original := ⟨44547, by norm_num⟩, p := 540557, hp := Block44288.hp540557, r := 53478, t := 363500, hrt := by decide, hc1 := Block44288.hc1540557, hpExp := Block44288.hpExp540557, ht := by decide },
  { original := ⟨44548, by norm_num⟩, p := 540557, hp := Block44288.hp540557, r := 270938, t := 215672, hrt := by decide, hc1 := Block44288.hc1540557, hpExp := Block44288.hpExp540557, ht := by decide },
  { original := ⟨44549, by norm_num⟩, p := 540557, hp := Block44288.hp540557, r := 473637, t := 501942, hrt := by decide, hc1 := Block44288.hc1540557, hpExp := Block44288.hpExp540557, ht := by decide },
  { original := ⟨44550, by norm_num⟩, p := 540559, hp := Block44288.hp540559, r := 233921, t := 172452, hrt := by decide, hc1 := Block44288.hc1540559, hpExp := Block44288.hpExp540559, ht := by decide },
  { original := ⟨44551, by norm_num⟩, p := 540559, hp := Block44288.hp540559, r := 408905, t := 509264, hrt := by decide, hc1 := Block44288.hc1540559, hpExp := Block44288.hpExp540559, ht := by decide },
  { original := ⟨44552, by norm_num⟩, p := 540559, hp := Block44288.hp540559, r := 492985, t := 399402, hrt := by decide, hc1 := Block44288.hc1540559, hpExp := Block44288.hpExp540559, ht := by decide },
  { original := ⟨44553, by norm_num⟩, p := 540587, hp := Block44288.hp540587, r := 151168, t := 60981, hrt := by decide, hc1 := Block44288.hc1540587, hpExp := Block44288.hpExp540587, ht := by decide },
  { original := ⟨44554, by norm_num⟩, p := 540611, hp := Block44288.hp540611, r := 483658, t := 475031, hrt := by decide, hc1 := Block44288.hc1540611, hpExp := Block44288.hpExp540611, ht := by decide },
  { original := ⟨44555, by norm_num⟩, p := 540613, hp := Block44288.hp540613, r := 6384, t := 331215, hrt := by decide, hc1 := Block44288.hc1540613, hpExp := Block44288.hpExp540613, ht := by decide },
  { original := ⟨44556, by norm_num⟩, p := 540619, hp := Block44288.hp540619, r := 539537, t := 167424, hrt := by decide, hc1 := Block44288.hc1540619, hpExp := Block44288.hpExp540619, ht := by decide },
  { original := ⟨44557, by norm_num⟩, p := 540629, hp := Block44288.hp540629, r := 81503, t := 235150, hrt := by decide, hc1 := Block44288.hc1540629, hpExp := Block44288.hpExp540629, ht := by decide },
  { original := ⟨44558, by norm_num⟩, p := 540629, hp := Block44288.hp540629, r := 118574, t := 384286, hrt := by decide, hc1 := Block44288.hc1540629, hpExp := Block44288.hpExp540629, ht := by decide },
  { original := ⟨44559, by norm_num⟩, p := 540629, hp := Block44288.hp540629, r := 419907, t := 461822, hrt := by decide, hc1 := Block44288.hc1540629, hpExp := Block44288.hpExp540629, ht := by decide },
  { original := ⟨44560, by norm_num⟩, p := 540677, hp := Block44288.hp540677, r := 302117, t := 442416, hrt := by decide, hc1 := Block44288.hc1540677, hpExp := Block44288.hpExp540677, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime44288 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert44288 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert44288_original : CertSeq 44288 cert44288 := by intro i; fin_cases i <;> rfl

theorem cert44288_rawRoot (i : Fin 256) : rawEval (cert44288 i).p (cert44288 i).r = 0 := by
  exact cert_rawRoot (cert44288 i)

@[simp] theorem prime44288_absNorm (i : Fin 256) :
    (prime44288 i).asIdeal.absNorm = (cert44288 i).p := by
  simp [prime44288]

@[simp] theorem prime44288_inertiaDeg (i : Fin 256) :
    (prime44288 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime44288]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert44288_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert44288_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44288_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44288_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
