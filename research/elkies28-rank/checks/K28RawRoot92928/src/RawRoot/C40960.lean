import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block40960
theorem hp494101 : Nat.Prime 494101 := by norm_num
theorem hc1494101 : (K28Cubic.c1 : ZMod 494101) ≠ 0 := by decide
theorem hpExp494101 : ¬ 494101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494107 : Nat.Prime 494107 := by norm_num
theorem hc1494107 : (K28Cubic.c1 : ZMod 494107) ≠ 0 := by decide
theorem hpExp494107 : ¬ 494107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494129 : Nat.Prime 494129 := by norm_num
theorem hc1494129 : (K28Cubic.c1 : ZMod 494129) ≠ 0 := by decide
theorem hpExp494129 : ¬ 494129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494141 : Nat.Prime 494141 := by norm_num
theorem hc1494141 : (K28Cubic.c1 : ZMod 494141) ≠ 0 := by decide
theorem hpExp494141 : ¬ 494141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494147 : Nat.Prime 494147 := by norm_num
theorem hc1494147 : (K28Cubic.c1 : ZMod 494147) ≠ 0 := by decide
theorem hpExp494147 : ¬ 494147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494191 : Nat.Prime 494191 := by norm_num
theorem hc1494191 : (K28Cubic.c1 : ZMod 494191) ≠ 0 := by decide
theorem hpExp494191 : ¬ 494191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494213 : Nat.Prime 494213 := by norm_num
theorem hc1494213 : (K28Cubic.c1 : ZMod 494213) ≠ 0 := by decide
theorem hpExp494213 : ¬ 494213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494267 : Nat.Prime 494267 := by norm_num
theorem hc1494267 : (K28Cubic.c1 : ZMod 494267) ≠ 0 := by decide
theorem hpExp494267 : ¬ 494267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494269 : Nat.Prime 494269 := by norm_num
theorem hc1494269 : (K28Cubic.c1 : ZMod 494269) ≠ 0 := by decide
theorem hpExp494269 : ¬ 494269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494281 : Nat.Prime 494281 := by norm_num
theorem hc1494281 : (K28Cubic.c1 : ZMod 494281) ≠ 0 := by decide
theorem hpExp494281 : ¬ 494281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494317 : Nat.Prime 494317 := by norm_num
theorem hc1494317 : (K28Cubic.c1 : ZMod 494317) ≠ 0 := by decide
theorem hpExp494317 : ¬ 494317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494341 : Nat.Prime 494341 := by norm_num
theorem hc1494341 : (K28Cubic.c1 : ZMod 494341) ≠ 0 := by decide
theorem hpExp494341 : ¬ 494341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494353 : Nat.Prime 494353 := by norm_num
theorem hc1494353 : (K28Cubic.c1 : ZMod 494353) ≠ 0 := by decide
theorem hpExp494353 : ¬ 494353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494381 : Nat.Prime 494381 := by norm_num
theorem hc1494381 : (K28Cubic.c1 : ZMod 494381) ≠ 0 := by decide
theorem hpExp494381 : ¬ 494381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494387 : Nat.Prime 494387 := by norm_num
theorem hc1494387 : (K28Cubic.c1 : ZMod 494387) ≠ 0 := by decide
theorem hpExp494387 : ¬ 494387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494407 : Nat.Prime 494407 := by norm_num
theorem hc1494407 : (K28Cubic.c1 : ZMod 494407) ≠ 0 := by decide
theorem hpExp494407 : ¬ 494407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494413 : Nat.Prime 494413 := by norm_num
theorem hc1494413 : (K28Cubic.c1 : ZMod 494413) ≠ 0 := by decide
theorem hpExp494413 : ¬ 494413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494441 : Nat.Prime 494441 := by norm_num
theorem hc1494441 : (K28Cubic.c1 : ZMod 494441) ≠ 0 := by decide
theorem hpExp494441 : ¬ 494441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494471 : Nat.Prime 494471 := by norm_num
theorem hc1494471 : (K28Cubic.c1 : ZMod 494471) ≠ 0 := by decide
theorem hpExp494471 : ¬ 494471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494519 : Nat.Prime 494519 := by norm_num
theorem hc1494519 : (K28Cubic.c1 : ZMod 494519) ≠ 0 := by decide
theorem hpExp494519 : ¬ 494519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494521 : Nat.Prime 494521 := by norm_num
theorem hc1494521 : (K28Cubic.c1 : ZMod 494521) ≠ 0 := by decide
theorem hpExp494521 : ¬ 494521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494539 : Nat.Prime 494539 := by norm_num
theorem hc1494539 : (K28Cubic.c1 : ZMod 494539) ≠ 0 := by decide
theorem hpExp494539 : ¬ 494539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494561 : Nat.Prime 494561 := by norm_num
theorem hc1494561 : (K28Cubic.c1 : ZMod 494561) ≠ 0 := by decide
theorem hpExp494561 : ¬ 494561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494567 : Nat.Prime 494567 := by norm_num
theorem hc1494567 : (K28Cubic.c1 : ZMod 494567) ≠ 0 := by decide
theorem hpExp494567 : ¬ 494567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494587 : Nat.Prime 494587 := by norm_num
theorem hc1494587 : (K28Cubic.c1 : ZMod 494587) ≠ 0 := by decide
theorem hpExp494587 : ¬ 494587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494591 : Nat.Prime 494591 := by norm_num
theorem hc1494591 : (K28Cubic.c1 : ZMod 494591) ≠ 0 := by decide
theorem hpExp494591 : ¬ 494591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494617 : Nat.Prime 494617 := by norm_num
theorem hc1494617 : (K28Cubic.c1 : ZMod 494617) ≠ 0 := by decide
theorem hpExp494617 : ¬ 494617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494639 : Nat.Prime 494639 := by norm_num
theorem hc1494639 : (K28Cubic.c1 : ZMod 494639) ≠ 0 := by decide
theorem hpExp494639 : ¬ 494639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494647 : Nat.Prime 494647 := by norm_num
theorem hc1494647 : (K28Cubic.c1 : ZMod 494647) ≠ 0 := by decide
theorem hpExp494647 : ¬ 494647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494677 : Nat.Prime 494677 := by norm_num
theorem hc1494677 : (K28Cubic.c1 : ZMod 494677) ≠ 0 := by decide
theorem hpExp494677 : ¬ 494677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494687 : Nat.Prime 494687 := by norm_num
theorem hc1494687 : (K28Cubic.c1 : ZMod 494687) ≠ 0 := by decide
theorem hpExp494687 : ¬ 494687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494693 : Nat.Prime 494693 := by norm_num
theorem hc1494693 : (K28Cubic.c1 : ZMod 494693) ≠ 0 := by decide
theorem hpExp494693 : ¬ 494693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494699 : Nat.Prime 494699 := by norm_num
theorem hc1494699 : (K28Cubic.c1 : ZMod 494699) ≠ 0 := by decide
theorem hpExp494699 : ¬ 494699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494713 : Nat.Prime 494713 := by norm_num
theorem hc1494713 : (K28Cubic.c1 : ZMod 494713) ≠ 0 := by decide
theorem hpExp494713 : ¬ 494713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494719 : Nat.Prime 494719 := by norm_num
theorem hc1494719 : (K28Cubic.c1 : ZMod 494719) ≠ 0 := by decide
theorem hpExp494719 : ¬ 494719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494723 : Nat.Prime 494723 := by norm_num
theorem hc1494723 : (K28Cubic.c1 : ZMod 494723) ≠ 0 := by decide
theorem hpExp494723 : ¬ 494723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494737 : Nat.Prime 494737 := by norm_num
theorem hc1494737 : (K28Cubic.c1 : ZMod 494737) ≠ 0 := by decide
theorem hpExp494737 : ¬ 494737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494743 : Nat.Prime 494743 := by norm_num
theorem hc1494743 : (K28Cubic.c1 : ZMod 494743) ≠ 0 := by decide
theorem hpExp494743 : ¬ 494743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494749 : Nat.Prime 494749 := by norm_num
theorem hc1494749 : (K28Cubic.c1 : ZMod 494749) ≠ 0 := by decide
theorem hpExp494749 : ¬ 494749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494759 : Nat.Prime 494759 := by norm_num
theorem hc1494759 : (K28Cubic.c1 : ZMod 494759) ≠ 0 := by decide
theorem hpExp494759 : ¬ 494759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494761 : Nat.Prime 494761 := by norm_num
theorem hc1494761 : (K28Cubic.c1 : ZMod 494761) ≠ 0 := by decide
theorem hpExp494761 : ¬ 494761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494789 : Nat.Prime 494789 := by norm_num
theorem hc1494789 : (K28Cubic.c1 : ZMod 494789) ≠ 0 := by decide
theorem hpExp494789 : ¬ 494789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494803 : Nat.Prime 494803 := by norm_num
theorem hc1494803 : (K28Cubic.c1 : ZMod 494803) ≠ 0 := by decide
theorem hpExp494803 : ¬ 494803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494843 : Nat.Prime 494843 := by norm_num
theorem hc1494843 : (K28Cubic.c1 : ZMod 494843) ≠ 0 := by decide
theorem hpExp494843 : ¬ 494843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494849 : Nat.Prime 494849 := by norm_num
theorem hc1494849 : (K28Cubic.c1 : ZMod 494849) ≠ 0 := by decide
theorem hpExp494849 : ¬ 494849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494873 : Nat.Prime 494873 := by norm_num
theorem hc1494873 : (K28Cubic.c1 : ZMod 494873) ≠ 0 := by decide
theorem hpExp494873 : ¬ 494873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494903 : Nat.Prime 494903 := by norm_num
theorem hc1494903 : (K28Cubic.c1 : ZMod 494903) ≠ 0 := by decide
theorem hpExp494903 : ¬ 494903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494917 : Nat.Prime 494917 := by norm_num
theorem hc1494917 : (K28Cubic.c1 : ZMod 494917) ≠ 0 := by decide
theorem hpExp494917 : ¬ 494917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494927 : Nat.Prime 494927 := by norm_num
theorem hc1494927 : (K28Cubic.c1 : ZMod 494927) ≠ 0 := by decide
theorem hpExp494927 : ¬ 494927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp494939 : Nat.Prime 494939 := by norm_num
theorem hc1494939 : (K28Cubic.c1 : ZMod 494939) ≠ 0 := by decide
theorem hpExp494939 : ¬ 494939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 494939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495017 : Nat.Prime 495017 := by norm_num
theorem hc1495017 : (K28Cubic.c1 : ZMod 495017) ≠ 0 := by decide
theorem hpExp495017 : ¬ 495017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495037 : Nat.Prime 495037 := by norm_num
theorem hc1495037 : (K28Cubic.c1 : ZMod 495037) ≠ 0 := by decide
theorem hpExp495037 : ¬ 495037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495041 : Nat.Prime 495041 := by norm_num
theorem hc1495041 : (K28Cubic.c1 : ZMod 495041) ≠ 0 := by decide
theorem hpExp495041 : ¬ 495041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495043 : Nat.Prime 495043 := by norm_num
theorem hc1495043 : (K28Cubic.c1 : ZMod 495043) ≠ 0 := by decide
theorem hpExp495043 : ¬ 495043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495067 : Nat.Prime 495067 := by norm_num
theorem hc1495067 : (K28Cubic.c1 : ZMod 495067) ≠ 0 := by decide
theorem hpExp495067 : ¬ 495067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495071 : Nat.Prime 495071 := by norm_num
theorem hc1495071 : (K28Cubic.c1 : ZMod 495071) ≠ 0 := by decide
theorem hpExp495071 : ¬ 495071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495109 : Nat.Prime 495109 := by norm_num
theorem hc1495109 : (K28Cubic.c1 : ZMod 495109) ≠ 0 := by decide
theorem hpExp495109 : ¬ 495109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495119 : Nat.Prime 495119 := by norm_num
theorem hc1495119 : (K28Cubic.c1 : ZMod 495119) ≠ 0 := by decide
theorem hpExp495119 : ¬ 495119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495151 : Nat.Prime 495151 := by norm_num
theorem hc1495151 : (K28Cubic.c1 : ZMod 495151) ≠ 0 := by decide
theorem hpExp495151 : ¬ 495151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495161 : Nat.Prime 495161 := by norm_num
theorem hc1495161 : (K28Cubic.c1 : ZMod 495161) ≠ 0 := by decide
theorem hpExp495161 : ¬ 495161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495181 : Nat.Prime 495181 := by norm_num
theorem hc1495181 : (K28Cubic.c1 : ZMod 495181) ≠ 0 := by decide
theorem hpExp495181 : ¬ 495181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495199 : Nat.Prime 495199 := by norm_num
theorem hc1495199 : (K28Cubic.c1 : ZMod 495199) ≠ 0 := by decide
theorem hpExp495199 : ¬ 495199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495211 : Nat.Prime 495211 := by norm_num
theorem hc1495211 : (K28Cubic.c1 : ZMod 495211) ≠ 0 := by decide
theorem hpExp495211 : ¬ 495211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495221 : Nat.Prime 495221 := by norm_num
theorem hc1495221 : (K28Cubic.c1 : ZMod 495221) ≠ 0 := by decide
theorem hpExp495221 : ¬ 495221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495241 : Nat.Prime 495241 := by norm_num
theorem hc1495241 : (K28Cubic.c1 : ZMod 495241) ≠ 0 := by decide
theorem hpExp495241 : ¬ 495241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495289 : Nat.Prime 495289 := by norm_num
theorem hc1495289 : (K28Cubic.c1 : ZMod 495289) ≠ 0 := by decide
theorem hpExp495289 : ¬ 495289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495307 : Nat.Prime 495307 := by norm_num
theorem hc1495307 : (K28Cubic.c1 : ZMod 495307) ≠ 0 := by decide
theorem hpExp495307 : ¬ 495307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495323 : Nat.Prime 495323 := by norm_num
theorem hc1495323 : (K28Cubic.c1 : ZMod 495323) ≠ 0 := by decide
theorem hpExp495323 : ¬ 495323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495361 : Nat.Prime 495361 := by norm_num
theorem hc1495361 : (K28Cubic.c1 : ZMod 495361) ≠ 0 := by decide
theorem hpExp495361 : ¬ 495361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495377 : Nat.Prime 495377 := by norm_num
theorem hc1495377 : (K28Cubic.c1 : ZMod 495377) ≠ 0 := by decide
theorem hpExp495377 : ¬ 495377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495413 : Nat.Prime 495413 := by norm_num
theorem hc1495413 : (K28Cubic.c1 : ZMod 495413) ≠ 0 := by decide
theorem hpExp495413 : ¬ 495413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495421 : Nat.Prime 495421 := by norm_num
theorem hc1495421 : (K28Cubic.c1 : ZMod 495421) ≠ 0 := by decide
theorem hpExp495421 : ¬ 495421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495437 : Nat.Prime 495437 := by norm_num
theorem hc1495437 : (K28Cubic.c1 : ZMod 495437) ≠ 0 := by decide
theorem hpExp495437 : ¬ 495437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495461 : Nat.Prime 495461 := by norm_num
theorem hc1495461 : (K28Cubic.c1 : ZMod 495461) ≠ 0 := by decide
theorem hpExp495461 : ¬ 495461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495491 : Nat.Prime 495491 := by norm_num
theorem hc1495491 : (K28Cubic.c1 : ZMod 495491) ≠ 0 := by decide
theorem hpExp495491 : ¬ 495491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495557 : Nat.Prime 495557 := by norm_num
theorem hc1495557 : (K28Cubic.c1 : ZMod 495557) ≠ 0 := by decide
theorem hpExp495557 : ¬ 495557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495611 : Nat.Prime 495611 := by norm_num
theorem hc1495611 : (K28Cubic.c1 : ZMod 495611) ≠ 0 := by decide
theorem hpExp495611 : ¬ 495611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495613 : Nat.Prime 495613 := by norm_num
theorem hc1495613 : (K28Cubic.c1 : ZMod 495613) ≠ 0 := by decide
theorem hpExp495613 : ¬ 495613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495617 : Nat.Prime 495617 := by norm_num
theorem hc1495617 : (K28Cubic.c1 : ZMod 495617) ≠ 0 := by decide
theorem hpExp495617 : ¬ 495617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495619 : Nat.Prime 495619 := by norm_num
theorem hc1495619 : (K28Cubic.c1 : ZMod 495619) ≠ 0 := by decide
theorem hpExp495619 : ¬ 495619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495629 : Nat.Prime 495629 := by norm_num
theorem hc1495629 : (K28Cubic.c1 : ZMod 495629) ≠ 0 := by decide
theorem hpExp495629 : ¬ 495629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495637 : Nat.Prime 495637 := by norm_num
theorem hc1495637 : (K28Cubic.c1 : ZMod 495637) ≠ 0 := by decide
theorem hpExp495637 : ¬ 495637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495647 : Nat.Prime 495647 := by norm_num
theorem hc1495647 : (K28Cubic.c1 : ZMod 495647) ≠ 0 := by decide
theorem hpExp495647 : ¬ 495647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495667 : Nat.Prime 495667 := by norm_num
theorem hc1495667 : (K28Cubic.c1 : ZMod 495667) ≠ 0 := by decide
theorem hpExp495667 : ¬ 495667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495701 : Nat.Prime 495701 := by norm_num
theorem hc1495701 : (K28Cubic.c1 : ZMod 495701) ≠ 0 := by decide
theorem hpExp495701 : ¬ 495701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495713 : Nat.Prime 495713 := by norm_num
theorem hc1495713 : (K28Cubic.c1 : ZMod 495713) ≠ 0 := by decide
theorem hpExp495713 : ¬ 495713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495751 : Nat.Prime 495751 := by norm_num
theorem hc1495751 : (K28Cubic.c1 : ZMod 495751) ≠ 0 := by decide
theorem hpExp495751 : ¬ 495751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495769 : Nat.Prime 495769 := by norm_num
theorem hc1495769 : (K28Cubic.c1 : ZMod 495769) ≠ 0 := by decide
theorem hpExp495769 : ¬ 495769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495791 : Nat.Prime 495791 := by norm_num
theorem hc1495791 : (K28Cubic.c1 : ZMod 495791) ≠ 0 := by decide
theorem hpExp495791 : ¬ 495791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495797 : Nat.Prime 495797 := by norm_num
theorem hc1495797 : (K28Cubic.c1 : ZMod 495797) ≠ 0 := by decide
theorem hpExp495797 : ¬ 495797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495799 : Nat.Prime 495799 := by norm_num
theorem hc1495799 : (K28Cubic.c1 : ZMod 495799) ≠ 0 := by decide
theorem hpExp495799 : ¬ 495799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495821 : Nat.Prime 495821 := by norm_num
theorem hc1495821 : (K28Cubic.c1 : ZMod 495821) ≠ 0 := by decide
theorem hpExp495821 : ¬ 495821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495829 : Nat.Prime 495829 := by norm_num
theorem hc1495829 : (K28Cubic.c1 : ZMod 495829) ≠ 0 := by decide
theorem hpExp495829 : ¬ 495829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495851 : Nat.Prime 495851 := by norm_num
theorem hc1495851 : (K28Cubic.c1 : ZMod 495851) ≠ 0 := by decide
theorem hpExp495851 : ¬ 495851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495877 : Nat.Prime 495877 := by norm_num
theorem hc1495877 : (K28Cubic.c1 : ZMod 495877) ≠ 0 := by decide
theorem hpExp495877 : ¬ 495877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495899 : Nat.Prime 495899 := by norm_num
theorem hc1495899 : (K28Cubic.c1 : ZMod 495899) ≠ 0 := by decide
theorem hpExp495899 : ¬ 495899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495923 : Nat.Prime 495923 := by norm_num
theorem hc1495923 : (K28Cubic.c1 : ZMod 495923) ≠ 0 := by decide
theorem hpExp495923 : ¬ 495923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495931 : Nat.Prime 495931 := by norm_num
theorem hc1495931 : (K28Cubic.c1 : ZMod 495931) ≠ 0 := by decide
theorem hpExp495931 : ¬ 495931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495947 : Nat.Prime 495947 := by norm_num
theorem hc1495947 : (K28Cubic.c1 : ZMod 495947) ≠ 0 := by decide
theorem hpExp495947 : ¬ 495947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495953 : Nat.Prime 495953 := by norm_num
theorem hc1495953 : (K28Cubic.c1 : ZMod 495953) ≠ 0 := by decide
theorem hpExp495953 : ¬ 495953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495973 : Nat.Prime 495973 := by norm_num
theorem hc1495973 : (K28Cubic.c1 : ZMod 495973) ≠ 0 := by decide
theorem hpExp495973 : ¬ 495973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp495983 : Nat.Prime 495983 := by norm_num
theorem hc1495983 : (K28Cubic.c1 : ZMod 495983) ≠ 0 := by decide
theorem hpExp495983 : ¬ 495983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 495983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496019 : Nat.Prime 496019 := by norm_num
theorem hc1496019 : (K28Cubic.c1 : ZMod 496019) ≠ 0 := by decide
theorem hpExp496019 : ¬ 496019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496039 : Nat.Prime 496039 := by norm_num
theorem hc1496039 : (K28Cubic.c1 : ZMod 496039) ≠ 0 := by decide
theorem hpExp496039 : ¬ 496039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496051 : Nat.Prime 496051 := by norm_num
theorem hc1496051 : (K28Cubic.c1 : ZMod 496051) ≠ 0 := by decide
theorem hpExp496051 : ¬ 496051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496063 : Nat.Prime 496063 := by norm_num
theorem hc1496063 : (K28Cubic.c1 : ZMod 496063) ≠ 0 := by decide
theorem hpExp496063 : ¬ 496063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496073 : Nat.Prime 496073 := by norm_num
theorem hc1496073 : (K28Cubic.c1 : ZMod 496073) ≠ 0 := by decide
theorem hpExp496073 : ¬ 496073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496079 : Nat.Prime 496079 := by norm_num
theorem hc1496079 : (K28Cubic.c1 : ZMod 496079) ≠ 0 := by decide
theorem hpExp496079 : ¬ 496079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496187 : Nat.Prime 496187 := by norm_num
theorem hc1496187 : (K28Cubic.c1 : ZMod 496187) ≠ 0 := by decide
theorem hpExp496187 : ¬ 496187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496229 : Nat.Prime 496229 := by norm_num
theorem hc1496229 : (K28Cubic.c1 : ZMod 496229) ≠ 0 := by decide
theorem hpExp496229 : ¬ 496229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496259 : Nat.Prime 496259 := by norm_num
theorem hc1496259 : (K28Cubic.c1 : ZMod 496259) ≠ 0 := by decide
theorem hpExp496259 : ¬ 496259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496283 : Nat.Prime 496283 := by norm_num
theorem hc1496283 : (K28Cubic.c1 : ZMod 496283) ≠ 0 := by decide
theorem hpExp496283 : ¬ 496283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496291 : Nat.Prime 496291 := by norm_num
theorem hc1496291 : (K28Cubic.c1 : ZMod 496291) ≠ 0 := by decide
theorem hpExp496291 : ¬ 496291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496303 : Nat.Prime 496303 := by norm_num
theorem hc1496303 : (K28Cubic.c1 : ZMod 496303) ≠ 0 := by decide
theorem hpExp496303 : ¬ 496303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496313 : Nat.Prime 496313 := by norm_num
theorem hc1496313 : (K28Cubic.c1 : ZMod 496313) ≠ 0 := by decide
theorem hpExp496313 : ¬ 496313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496333 : Nat.Prime 496333 := by norm_num
theorem hc1496333 : (K28Cubic.c1 : ZMod 496333) ≠ 0 := by decide
theorem hpExp496333 : ¬ 496333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496339 : Nat.Prime 496339 := by norm_num
theorem hc1496339 : (K28Cubic.c1 : ZMod 496339) ≠ 0 := by decide
theorem hpExp496339 : ¬ 496339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496399 : Nat.Prime 496399 := by norm_num
theorem hc1496399 : (K28Cubic.c1 : ZMod 496399) ≠ 0 := by decide
theorem hpExp496399 : ¬ 496399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496427 : Nat.Prime 496427 := by norm_num
theorem hc1496427 : (K28Cubic.c1 : ZMod 496427) ≠ 0 := by decide
theorem hpExp496427 : ¬ 496427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496439 : Nat.Prime 496439 := by norm_num
theorem hc1496439 : (K28Cubic.c1 : ZMod 496439) ≠ 0 := by decide
theorem hpExp496439 : ¬ 496439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496453 : Nat.Prime 496453 := by norm_num
theorem hc1496453 : (K28Cubic.c1 : ZMod 496453) ≠ 0 := by decide
theorem hpExp496453 : ¬ 496453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496459 : Nat.Prime 496459 := by norm_num
theorem hc1496459 : (K28Cubic.c1 : ZMod 496459) ≠ 0 := by decide
theorem hpExp496459 : ¬ 496459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496477 : Nat.Prime 496477 := by norm_num
theorem hc1496477 : (K28Cubic.c1 : ZMod 496477) ≠ 0 := by decide
theorem hpExp496477 : ¬ 496477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496487 : Nat.Prime 496487 := by norm_num
theorem hc1496487 : (K28Cubic.c1 : ZMod 496487) ≠ 0 := by decide
theorem hpExp496487 : ¬ 496487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496499 : Nat.Prime 496499 := by norm_num
theorem hc1496499 : (K28Cubic.c1 : ZMod 496499) ≠ 0 := by decide
theorem hpExp496499 : ¬ 496499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496549 : Nat.Prime 496549 := by norm_num
theorem hc1496549 : (K28Cubic.c1 : ZMod 496549) ≠ 0 := by decide
theorem hpExp496549 : ¬ 496549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496579 : Nat.Prime 496579 := by norm_num
theorem hc1496579 : (K28Cubic.c1 : ZMod 496579) ≠ 0 := by decide
theorem hpExp496579 : ¬ 496579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496583 : Nat.Prime 496583 := by norm_num
theorem hc1496583 : (K28Cubic.c1 : ZMod 496583) ≠ 0 := by decide
theorem hpExp496583 : ¬ 496583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496609 : Nat.Prime 496609 := by norm_num
theorem hc1496609 : (K28Cubic.c1 : ZMod 496609) ≠ 0 := by decide
theorem hpExp496609 : ¬ 496609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496669 : Nat.Prime 496669 := by norm_num
theorem hc1496669 : (K28Cubic.c1 : ZMod 496669) ≠ 0 := by decide
theorem hpExp496669 : ¬ 496669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496687 : Nat.Prime 496687 := by norm_num
theorem hc1496687 : (K28Cubic.c1 : ZMod 496687) ≠ 0 := by decide
theorem hpExp496687 : ¬ 496687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496703 : Nat.Prime 496703 := by norm_num
theorem hc1496703 : (K28Cubic.c1 : ZMod 496703) ≠ 0 := by decide
theorem hpExp496703 : ¬ 496703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496711 : Nat.Prime 496711 := by norm_num
theorem hc1496711 : (K28Cubic.c1 : ZMod 496711) ≠ 0 := by decide
theorem hpExp496711 : ¬ 496711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496747 : Nat.Prime 496747 := by norm_num
theorem hc1496747 : (K28Cubic.c1 : ZMod 496747) ≠ 0 := by decide
theorem hpExp496747 : ¬ 496747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496789 : Nat.Prime 496789 := by norm_num
theorem hc1496789 : (K28Cubic.c1 : ZMod 496789) ≠ 0 := by decide
theorem hpExp496789 : ¬ 496789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496813 : Nat.Prime 496813 := by norm_num
theorem hc1496813 : (K28Cubic.c1 : ZMod 496813) ≠ 0 := by decide
theorem hpExp496813 : ¬ 496813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496817 : Nat.Prime 496817 := by norm_num
theorem hc1496817 : (K28Cubic.c1 : ZMod 496817) ≠ 0 := by decide
theorem hpExp496817 : ¬ 496817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496841 : Nat.Prime 496841 := by norm_num
theorem hc1496841 : (K28Cubic.c1 : ZMod 496841) ≠ 0 := by decide
theorem hpExp496841 : ¬ 496841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496889 : Nat.Prime 496889 := by norm_num
theorem hc1496889 : (K28Cubic.c1 : ZMod 496889) ≠ 0 := by decide
theorem hpExp496889 : ¬ 496889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496897 : Nat.Prime 496897 := by norm_num
theorem hc1496897 : (K28Cubic.c1 : ZMod 496897) ≠ 0 := by decide
theorem hpExp496897 : ¬ 496897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496901 : Nat.Prime 496901 := by norm_num
theorem hc1496901 : (K28Cubic.c1 : ZMod 496901) ≠ 0 := by decide
theorem hpExp496901 : ¬ 496901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496913 : Nat.Prime 496913 := by norm_num
theorem hc1496913 : (K28Cubic.c1 : ZMod 496913) ≠ 0 := by decide
theorem hpExp496913 : ¬ 496913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496949 : Nat.Prime 496949 := by norm_num
theorem hc1496949 : (K28Cubic.c1 : ZMod 496949) ≠ 0 := by decide
theorem hpExp496949 : ¬ 496949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496997 : Nat.Prime 496997 := by norm_num
theorem hc1496997 : (K28Cubic.c1 : ZMod 496997) ≠ 0 := by decide
theorem hpExp496997 : ¬ 496997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp496999 : Nat.Prime 496999 := by norm_num
theorem hc1496999 : (K28Cubic.c1 : ZMod 496999) ≠ 0 := by decide
theorem hpExp496999 : ¬ 496999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 496999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497011 : Nat.Prime 497011 := by norm_num
theorem hc1497011 : (K28Cubic.c1 : ZMod 497011) ≠ 0 := by decide
theorem hpExp497011 : ¬ 497011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497017 : Nat.Prime 497017 := by norm_num
theorem hc1497017 : (K28Cubic.c1 : ZMod 497017) ≠ 0 := by decide
theorem hpExp497017 : ¬ 497017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497041 : Nat.Prime 497041 := by norm_num
theorem hc1497041 : (K28Cubic.c1 : ZMod 497041) ≠ 0 := by decide
theorem hpExp497041 : ¬ 497041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497047 : Nat.Prime 497047 := by norm_num
theorem hc1497047 : (K28Cubic.c1 : ZMod 497047) ≠ 0 := by decide
theorem hpExp497047 : ¬ 497047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497051 : Nat.Prime 497051 := by norm_num
theorem hc1497051 : (K28Cubic.c1 : ZMod 497051) ≠ 0 := by decide
theorem hpExp497051 : ¬ 497051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497069 : Nat.Prime 497069 := by norm_num
theorem hc1497069 : (K28Cubic.c1 : ZMod 497069) ≠ 0 := by decide
theorem hpExp497069 : ¬ 497069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497093 : Nat.Prime 497093 := by norm_num
theorem hc1497093 : (K28Cubic.c1 : ZMod 497093) ≠ 0 := by decide
theorem hpExp497093 : ¬ 497093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497117 : Nat.Prime 497117 := by norm_num
theorem hc1497117 : (K28Cubic.c1 : ZMod 497117) ≠ 0 := by decide
theorem hpExp497117 : ¬ 497117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497141 : Nat.Prime 497141 := by norm_num
theorem hc1497141 : (K28Cubic.c1 : ZMod 497141) ≠ 0 := by decide
theorem hpExp497141 : ¬ 497141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497153 : Nat.Prime 497153 := by norm_num
theorem hc1497153 : (K28Cubic.c1 : ZMod 497153) ≠ 0 := by decide
theorem hpExp497153 : ¬ 497153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497171 : Nat.Prime 497171 := by norm_num
theorem hc1497171 : (K28Cubic.c1 : ZMod 497171) ≠ 0 := by decide
theorem hpExp497171 : ¬ 497171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497257 : Nat.Prime 497257 := by norm_num
theorem hc1497257 : (K28Cubic.c1 : ZMod 497257) ≠ 0 := by decide
theorem hpExp497257 : ¬ 497257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497269 : Nat.Prime 497269 := by norm_num
theorem hc1497269 : (K28Cubic.c1 : ZMod 497269) ≠ 0 := by decide
theorem hpExp497269 : ¬ 497269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497279 : Nat.Prime 497279 := by norm_num
theorem hc1497279 : (K28Cubic.c1 : ZMod 497279) ≠ 0 := by decide
theorem hpExp497279 : ¬ 497279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497291 : Nat.Prime 497291 := by norm_num
theorem hc1497291 : (K28Cubic.c1 : ZMod 497291) ≠ 0 := by decide
theorem hpExp497291 : ¬ 497291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497297 : Nat.Prime 497297 := by norm_num
theorem hc1497297 : (K28Cubic.c1 : ZMod 497297) ≠ 0 := by decide
theorem hpExp497297 : ¬ 497297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp497303 : Nat.Prime 497303 := by norm_num
theorem hc1497303 : (K28Cubic.c1 : ZMod 497303) ≠ 0 := by decide
theorem hpExp497303 : ¬ 497303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 497303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block40960

/-- Raw-root certificates 40960 through 41215; original columns are stored explicitly. -/
def cert40960 : Fin 256 → RootCert := ![
  { original := ⟨40977, by norm_num⟩, p := 494101, hp := Block40960.hp494101, r := 336843, t := 273399, hrt := by decide, hc1 := Block40960.hc1494101, hpExp := Block40960.hpExp494101, ht := by decide },
  { original := ⟨40978, by norm_num⟩, p := 494107, hp := Block40960.hp494107, r := 46451, t := 117152, hrt := by decide, hc1 := Block40960.hc1494107, hpExp := Block40960.hpExp494107, ht := by decide },
  { original := ⟨40979, by norm_num⟩, p := 494107, hp := Block40960.hp494107, r := 239595, t := 118757, hrt := by decide, hc1 := Block40960.hc1494107, hpExp := Block40960.hpExp494107, ht := by decide },
  { original := ⟨40980, by norm_num⟩, p := 494107, hp := Block40960.hp494107, r := 328812, t := 258198, hrt := by decide, hc1 := Block40960.hc1494107, hpExp := Block40960.hpExp494107, ht := by decide },
  { original := ⟨40981, by norm_num⟩, p := 494129, hp := Block40960.hp494129, r := 418066, t := 294087, hrt := by decide, hc1 := Block40960.hc1494129, hpExp := Block40960.hpExp494129, ht := by decide },
  { original := ⟨40982, by norm_num⟩, p := 494141, hp := Block40960.hp494141, r := 445508, t := 258725, hrt := by decide, hc1 := Block40960.hc1494141, hpExp := Block40960.hpExp494141, ht := by decide },
  { original := ⟨40983, by norm_num⟩, p := 494147, hp := Block40960.hp494147, r := 425021, t := 454996, hrt := by decide, hc1 := Block40960.hc1494147, hpExp := Block40960.hpExp494147, ht := by decide },
  { original := ⟨40984, by norm_num⟩, p := 494191, hp := Block40960.hp494191, r := 26243, t := 2426, hrt := by decide, hc1 := Block40960.hc1494191, hpExp := Block40960.hpExp494191, ht := by decide },
  { original := ⟨40985, by norm_num⟩, p := 494213, hp := Block40960.hp494213, r := 2156, t := 158392, hrt := by decide, hc1 := Block40960.hc1494213, hpExp := Block40960.hpExp494213, ht := by decide },
  { original := ⟨40986, by norm_num⟩, p := 494267, hp := Block40960.hp494267, r := 203305, t := 90879, hrt := by decide, hc1 := Block40960.hc1494267, hpExp := Block40960.hpExp494267, ht := by decide },
  { original := ⟨40987, by norm_num⟩, p := 494267, hp := Block40960.hp494267, r := 259037, t := 407764, hrt := by decide, hc1 := Block40960.hc1494267, hpExp := Block40960.hpExp494267, ht := by decide },
  { original := ⟨40988, by norm_num⟩, p := 494267, hp := Block40960.hp494267, r := 346865, t := 489891, hrt := by decide, hc1 := Block40960.hc1494267, hpExp := Block40960.hpExp494267, ht := by decide },
  { original := ⟨40989, by norm_num⟩, p := 494269, hp := Block40960.hp494269, r := 4825, t := 487863, hrt := by decide, hc1 := Block40960.hc1494269, hpExp := Block40960.hpExp494269, ht := by decide },
  { original := ⟨40990, by norm_num⟩, p := 494281, hp := Block40960.hp494281, r := 285539, t := 214133, hrt := by decide, hc1 := Block40960.hc1494281, hpExp := Block40960.hpExp494281, ht := by decide },
  { original := ⟨40991, by norm_num⟩, p := 494281, hp := Block40960.hp494281, r := 299831, t := 245248, hrt := by decide, hc1 := Block40960.hc1494281, hpExp := Block40960.hpExp494281, ht := by decide },
  { original := ⟨40992, by norm_num⟩, p := 494281, hp := Block40960.hp494281, r := 383927, t := 34900, hrt := by decide, hc1 := Block40960.hc1494281, hpExp := Block40960.hpExp494281, ht := by decide },
  { original := ⟨40993, by norm_num⟩, p := 494317, hp := Block40960.hp494317, r := 392774, t := 354881, hrt := by decide, hc1 := Block40960.hc1494317, hpExp := Block40960.hpExp494317, ht := by decide },
  { original := ⟨40994, by norm_num⟩, p := 494341, hp := Block40960.hp494341, r := 262469, t := 448588, hrt := by decide, hc1 := Block40960.hc1494341, hpExp := Block40960.hpExp494341, ht := by decide },
  { original := ⟨40995, by norm_num⟩, p := 494353, hp := Block40960.hp494353, r := 436598, t := 215823, hrt := by decide, hc1 := Block40960.hc1494353, hpExp := Block40960.hpExp494353, ht := by decide },
  { original := ⟨40996, by norm_num⟩, p := 494381, hp := Block40960.hp494381, r := 35254, t := 438218, hrt := by decide, hc1 := Block40960.hc1494381, hpExp := Block40960.hpExp494381, ht := by decide },
  { original := ⟨40997, by norm_num⟩, p := 494387, hp := Block40960.hp494387, r := 254992, t := 348860, hrt := by decide, hc1 := Block40960.hc1494387, hpExp := Block40960.hpExp494387, ht := by decide },
  { original := ⟨40998, by norm_num⟩, p := 494407, hp := Block40960.hp494407, r := 490919, t := 307189, hrt := by decide, hc1 := Block40960.hc1494407, hpExp := Block40960.hpExp494407, ht := by decide },
  { original := ⟨40999, by norm_num⟩, p := 494413, hp := Block40960.hp494413, r := 349195, t := 30853, hrt := by decide, hc1 := Block40960.hc1494413, hpExp := Block40960.hpExp494413, ht := by decide },
  { original := ⟨41000, by norm_num⟩, p := 494413, hp := Block40960.hp494413, r := 400807, t := 30159, hrt := by decide, hc1 := Block40960.hc1494413, hpExp := Block40960.hpExp494413, ht := by decide },
  { original := ⟨41001, by norm_num⟩, p := 494413, hp := Block40960.hp494413, r := 473033, t := 433401, hrt := by decide, hc1 := Block40960.hc1494413, hpExp := Block40960.hpExp494413, ht := by decide },
  { original := ⟨41002, by norm_num⟩, p := 494441, hp := Block40960.hp494441, r := 338245, t := 121033, hrt := by decide, hc1 := Block40960.hc1494441, hpExp := Block40960.hpExp494441, ht := by decide },
  { original := ⟨41003, by norm_num⟩, p := 494471, hp := Block40960.hp494471, r := 211088, t := 404673, hrt := by decide, hc1 := Block40960.hc1494471, hpExp := Block40960.hpExp494471, ht := by decide },
  { original := ⟨41004, by norm_num⟩, p := 494519, hp := Block40960.hp494519, r := 286295, t := 193536, hrt := by decide, hc1 := Block40960.hc1494519, hpExp := Block40960.hpExp494519, ht := by decide },
  { original := ⟨41005, by norm_num⟩, p := 494521, hp := Block40960.hp494521, r := 215453, t := 78310, hrt := by decide, hc1 := Block40960.hc1494521, hpExp := Block40960.hpExp494521, ht := by decide },
  { original := ⟨41006, by norm_num⟩, p := 494521, hp := Block40960.hp494521, r := 272458, t := 102961, hrt := by decide, hc1 := Block40960.hc1494521, hpExp := Block40960.hpExp494521, ht := by decide },
  { original := ⟨41007, by norm_num⟩, p := 494521, hp := Block40960.hp494521, r := 360238, t := 313250, hrt := by decide, hc1 := Block40960.hc1494521, hpExp := Block40960.hpExp494521, ht := by decide },
  { original := ⟨41008, by norm_num⟩, p := 494539, hp := Block40960.hp494539, r := 169053, t := 357153, hrt := by decide, hc1 := Block40960.hc1494539, hpExp := Block40960.hpExp494539, ht := by decide },
  { original := ⟨41009, by norm_num⟩, p := 494561, hp := Block40960.hp494561, r := 161921, t := 260022, hrt := by decide, hc1 := Block40960.hc1494561, hpExp := Block40960.hpExp494561, ht := by decide },
  { original := ⟨41010, by norm_num⟩, p := 494567, hp := Block40960.hp494567, r := 170530, t := 390523, hrt := by decide, hc1 := Block40960.hc1494567, hpExp := Block40960.hpExp494567, ht := by decide },
  { original := ⟨41011, by norm_num⟩, p := 494567, hp := Block40960.hp494567, r := 349607, t := 332462, hrt := by decide, hc1 := Block40960.hc1494567, hpExp := Block40960.hpExp494567, ht := by decide },
  { original := ⟨41012, by norm_num⟩, p := 494567, hp := Block40960.hp494567, r := 449389, t := 266149, hrt := by decide, hc1 := Block40960.hc1494567, hpExp := Block40960.hpExp494567, ht := by decide },
  { original := ⟨41013, by norm_num⟩, p := 494587, hp := Block40960.hp494587, r := 251298, t := 94683, hrt := by decide, hc1 := Block40960.hc1494587, hpExp := Block40960.hpExp494587, ht := by decide },
  { original := ⟨41014, by norm_num⟩, p := 494587, hp := Block40960.hp494587, r := 338033, t := 365820, hrt := by decide, hc1 := Block40960.hc1494587, hpExp := Block40960.hpExp494587, ht := by decide },
  { original := ⟨41015, by norm_num⟩, p := 494587, hp := Block40960.hp494587, r := 488979, t := 34084, hrt := by decide, hc1 := Block40960.hc1494587, hpExp := Block40960.hpExp494587, ht := by decide },
  { original := ⟨41016, by norm_num⟩, p := 494591, hp := Block40960.hp494591, r := 359628, t := 244038, hrt := by decide, hc1 := Block40960.hc1494591, hpExp := Block40960.hpExp494591, ht := by decide },
  { original := ⟨41017, by norm_num⟩, p := 494617, hp := Block40960.hp494617, r := 141772, t := 181231, hrt := by decide, hc1 := Block40960.hc1494617, hpExp := Block40960.hpExp494617, ht := by decide },
  { original := ⟨41018, by norm_num⟩, p := 494639, hp := Block40960.hp494639, r := 105933, t := 443868, hrt := by decide, hc1 := Block40960.hc1494639, hpExp := Block40960.hpExp494639, ht := by decide },
  { original := ⟨41019, by norm_num⟩, p := 494639, hp := Block40960.hp494639, r := 332289, t := 71665, hrt := by decide, hc1 := Block40960.hc1494639, hpExp := Block40960.hpExp494639, ht := by decide },
  { original := ⟨41020, by norm_num⟩, p := 494639, hp := Block40960.hp494639, r := 343695, t := 473745, hrt := by decide, hc1 := Block40960.hc1494639, hpExp := Block40960.hpExp494639, ht := by decide },
  { original := ⟨41021, by norm_num⟩, p := 494647, hp := Block40960.hp494647, r := 59111, t := 175725, hrt := by decide, hc1 := Block40960.hc1494647, hpExp := Block40960.hpExp494647, ht := by decide },
  { original := ⟨41022, by norm_num⟩, p := 494677, hp := Block40960.hp494677, r := 68564, t := 475806, hrt := by decide, hc1 := Block40960.hc1494677, hpExp := Block40960.hpExp494677, ht := by decide },
  { original := ⟨41023, by norm_num⟩, p := 494677, hp := Block40960.hp494677, r := 289286, t := 154748, hrt := by decide, hc1 := Block40960.hc1494677, hpExp := Block40960.hpExp494677, ht := by decide },
  { original := ⟨41024, by norm_num⟩, p := 494677, hp := Block40960.hp494677, r := 455648, t := 358800, hrt := by decide, hc1 := Block40960.hc1494677, hpExp := Block40960.hpExp494677, ht := by decide },
  { original := ⟨41025, by norm_num⟩, p := 494687, hp := Block40960.hp494687, r := 419813, t := 196221, hrt := by decide, hc1 := Block40960.hc1494687, hpExp := Block40960.hpExp494687, ht := by decide },
  { original := ⟨41026, by norm_num⟩, p := 494693, hp := Block40960.hp494693, r := 84129, t := 461167, hrt := by decide, hc1 := Block40960.hc1494693, hpExp := Block40960.hpExp494693, ht := by decide },
  { original := ⟨41027, by norm_num⟩, p := 494693, hp := Block40960.hp494693, r := 130782, t := 357274, hrt := by decide, hc1 := Block40960.hc1494693, hpExp := Block40960.hpExp494693, ht := by decide },
  { original := ⟨41028, by norm_num⟩, p := 494693, hp := Block40960.hp494693, r := 268806, t := 170945, hrt := by decide, hc1 := Block40960.hc1494693, hpExp := Block40960.hpExp494693, ht := by decide },
  { original := ⟨41029, by norm_num⟩, p := 494699, hp := Block40960.hp494699, r := 221772, t := 323880, hrt := by decide, hc1 := Block40960.hc1494699, hpExp := Block40960.hpExp494699, ht := by decide },
  { original := ⟨41030, by norm_num⟩, p := 494713, hp := Block40960.hp494713, r := 413414, t := 211306, hrt := by decide, hc1 := Block40960.hc1494713, hpExp := Block40960.hpExp494713, ht := by decide },
  { original := ⟨41031, by norm_num⟩, p := 494719, hp := Block40960.hp494719, r := 100484, t := 152904, hrt := by decide, hc1 := Block40960.hc1494719, hpExp := Block40960.hpExp494719, ht := by decide },
  { original := ⟨41032, by norm_num⟩, p := 494719, hp := Block40960.hp494719, r := 278715, t := 100178, hrt := by decide, hc1 := Block40960.hc1494719, hpExp := Block40960.hpExp494719, ht := by decide },
  { original := ⟨41033, by norm_num⟩, p := 494719, hp := Block40960.hp494719, r := 435164, t := 241637, hrt := by decide, hc1 := Block40960.hc1494719, hpExp := Block40960.hpExp494719, ht := by decide },
  { original := ⟨41034, by norm_num⟩, p := 494723, hp := Block40960.hp494723, r := 282039, t := 113723, hrt := by decide, hc1 := Block40960.hc1494723, hpExp := Block40960.hpExp494723, ht := by decide },
  { original := ⟨41035, by norm_num⟩, p := 494737, hp := Block40960.hp494737, r := 193105, t := 219357, hrt := by decide, hc1 := Block40960.hc1494737, hpExp := Block40960.hpExp494737, ht := by decide },
  { original := ⟨41036, by norm_num⟩, p := 494743, hp := Block40960.hp494743, r := 209336, t := 273563, hrt := by decide, hc1 := Block40960.hc1494743, hpExp := Block40960.hpExp494743, ht := by decide },
  { original := ⟨41037, by norm_num⟩, p := 494749, hp := Block40960.hp494749, r := 17718, t := 284636, hrt := by decide, hc1 := Block40960.hc1494749, hpExp := Block40960.hpExp494749, ht := by decide },
  { original := ⟨41038, by norm_num⟩, p := 494759, hp := Block40960.hp494759, r := 204347, t := 39139, hrt := by decide, hc1 := Block40960.hc1494759, hpExp := Block40960.hpExp494759, ht := by decide },
  { original := ⟨41039, by norm_num⟩, p := 494761, hp := Block40960.hp494761, r := 75880, t := 425273, hrt := by decide, hc1 := Block40960.hc1494761, hpExp := Block40960.hpExp494761, ht := by decide },
  { original := ⟨41040, by norm_num⟩, p := 494789, hp := Block40960.hp494789, r := 79172, t := 354854, hrt := by decide, hc1 := Block40960.hc1494789, hpExp := Block40960.hpExp494789, ht := by decide },
  { original := ⟨41041, by norm_num⟩, p := 494803, hp := Block40960.hp494803, r := 242614, t := 131547, hrt := by decide, hc1 := Block40960.hc1494803, hpExp := Block40960.hpExp494803, ht := by decide },
  { original := ⟨41042, by norm_num⟩, p := 494843, hp := Block40960.hp494843, r := 185800, t := 336955, hrt := by decide, hc1 := Block40960.hc1494843, hpExp := Block40960.hpExp494843, ht := by decide },
  { original := ⟨41043, by norm_num⟩, p := 494849, hp := Block40960.hp494849, r := 352126, t := 388584, hrt := by decide, hc1 := Block40960.hc1494849, hpExp := Block40960.hpExp494849, ht := by decide },
  { original := ⟨41044, by norm_num⟩, p := 494873, hp := Block40960.hp494873, r := 0, t := 134218, hrt := by decide, hc1 := Block40960.hc1494873, hpExp := Block40960.hpExp494873, ht := by decide },
  { original := ⟨41045, by norm_num⟩, p := 494873, hp := Block40960.hp494873, r := 343134, t := 270833, hrt := by decide, hc1 := Block40960.hc1494873, hpExp := Block40960.hpExp494873, ht := by decide },
  { original := ⟨41046, by norm_num⟩, p := 494873, hp := Block40960.hp494873, r := 475094, t := 89822, hrt := by decide, hc1 := Block40960.hc1494873, hpExp := Block40960.hpExp494873, ht := by decide },
  { original := ⟨41047, by norm_num⟩, p := 494903, hp := Block40960.hp494903, r := 138192, t := 326905, hrt := by decide, hc1 := Block40960.hc1494903, hpExp := Block40960.hpExp494903, ht := by decide },
  { original := ⟨41048, by norm_num⟩, p := 494903, hp := Block40960.hp494903, r := 271571, t := 50583, hrt := by decide, hc1 := Block40960.hc1494903, hpExp := Block40960.hpExp494903, ht := by decide },
  { original := ⟨41049, by norm_num⟩, p := 494903, hp := Block40960.hp494903, r := 343901, t := 117415, hrt := by decide, hc1 := Block40960.hc1494903, hpExp := Block40960.hpExp494903, ht := by decide },
  { original := ⟨41050, by norm_num⟩, p := 494917, hp := Block40960.hp494917, r := 444156, t := 43111, hrt := by decide, hc1 := Block40960.hc1494917, hpExp := Block40960.hpExp494917, ht := by decide },
  { original := ⟨41051, by norm_num⟩, p := 494927, hp := Block40960.hp494927, r := 357952, t := 332761, hrt := by decide, hc1 := Block40960.hc1494927, hpExp := Block40960.hpExp494927, ht := by decide },
  { original := ⟨41052, by norm_num⟩, p := 494939, hp := Block40960.hp494939, r := 198046, t := 211913, hrt := by decide, hc1 := Block40960.hc1494939, hpExp := Block40960.hpExp494939, ht := by decide },
  { original := ⟨41053, by norm_num⟩, p := 495017, hp := Block40960.hp495017, r := 296444, t := 454512, hrt := by decide, hc1 := Block40960.hc1495017, hpExp := Block40960.hpExp495017, ht := by decide },
  { original := ⟨41054, by norm_num⟩, p := 495037, hp := Block40960.hp495037, r := 81988, t := 391114, hrt := by decide, hc1 := Block40960.hc1495037, hpExp := Block40960.hpExp495037, ht := by decide },
  { original := ⟨41055, by norm_num⟩, p := 495041, hp := Block40960.hp495041, r := 36455, t := 331521, hrt := by decide, hc1 := Block40960.hc1495041, hpExp := Block40960.hpExp495041, ht := by decide },
  { original := ⟨41056, by norm_num⟩, p := 495041, hp := Block40960.hp495041, r := 81847, t := 353845, hrt := by decide, hc1 := Block40960.hc1495041, hpExp := Block40960.hpExp495041, ht := by decide },
  { original := ⟨41057, by norm_num⟩, p := 495041, hp := Block40960.hp495041, r := 448697, t := 304716, hrt := by decide, hc1 := Block40960.hc1495041, hpExp := Block40960.hpExp495041, ht := by decide },
  { original := ⟨41058, by norm_num⟩, p := 495043, hp := Block40960.hp495043, r := 31418, t := 164419, hrt := by decide, hc1 := Block40960.hc1495043, hpExp := Block40960.hpExp495043, ht := by decide },
  { original := ⟨41059, by norm_num⟩, p := 495043, hp := Block40960.hp495043, r := 144580, t := 177879, hrt := by decide, hc1 := Block40960.hc1495043, hpExp := Block40960.hpExp495043, ht := by decide },
  { original := ⟨41060, by norm_num⟩, p := 495043, hp := Block40960.hp495043, r := 180278, t := 152745, hrt := by decide, hc1 := Block40960.hc1495043, hpExp := Block40960.hpExp495043, ht := by decide },
  { original := ⟨41061, by norm_num⟩, p := 495067, hp := Block40960.hp495067, r := 151588, t := 283495, hrt := by decide, hc1 := Block40960.hc1495067, hpExp := Block40960.hpExp495067, ht := by decide },
  { original := ⟨41062, by norm_num⟩, p := 495071, hp := Block40960.hp495071, r := 134185, t := 293965, hrt := by decide, hc1 := Block40960.hc1495071, hpExp := Block40960.hpExp495071, ht := by decide },
  { original := ⟨41063, by norm_num⟩, p := 495109, hp := Block40960.hp495109, r := 292071, t := 425572, hrt := by decide, hc1 := Block40960.hc1495109, hpExp := Block40960.hpExp495109, ht := by decide },
  { original := ⟨41064, by norm_num⟩, p := 495119, hp := Block40960.hp495119, r := 185648, t := 161205, hrt := by decide, hc1 := Block40960.hc1495119, hpExp := Block40960.hpExp495119, ht := by decide },
  { original := ⟨41065, by norm_num⟩, p := 495119, hp := Block40960.hp495119, r := 222862, t := 267019, hrt := by decide, hc1 := Block40960.hc1495119, hpExp := Block40960.hpExp495119, ht := by decide },
  { original := ⟨41066, by norm_num⟩, p := 495119, hp := Block40960.hp495119, r := 484774, t := 66895, hrt := by decide, hc1 := Block40960.hc1495119, hpExp := Block40960.hpExp495119, ht := by decide },
  { original := ⟨41067, by norm_num⟩, p := 495151, hp := Block40960.hp495151, r := 275106, t := 68249, hrt := by decide, hc1 := Block40960.hc1495151, hpExp := Block40960.hpExp495151, ht := by decide },
  { original := ⟨41068, by norm_num⟩, p := 495161, hp := Block40960.hp495161, r := 27113, t := 173048, hrt := by decide, hc1 := Block40960.hc1495161, hpExp := Block40960.hpExp495161, ht := by decide },
  { original := ⟨41069, by norm_num⟩, p := 495181, hp := Block40960.hp495181, r := 394294, t := 186892, hrt := by decide, hc1 := Block40960.hc1495181, hpExp := Block40960.hpExp495181, ht := by decide },
  { original := ⟨41070, by norm_num⟩, p := 495199, hp := Block40960.hp495199, r := 35913, t := 373461, hrt := by decide, hc1 := Block40960.hc1495199, hpExp := Block40960.hpExp495199, ht := by decide },
  { original := ⟨41071, by norm_num⟩, p := 495199, hp := Block40960.hp495199, r := 330144, t := 478339, hrt := by decide, hc1 := Block40960.hc1495199, hpExp := Block40960.hpExp495199, ht := by decide },
  { original := ⟨41072, by norm_num⟩, p := 495199, hp := Block40960.hp495199, r := 380090, t := 138598, hrt := by decide, hc1 := Block40960.hc1495199, hpExp := Block40960.hpExp495199, ht := by decide },
  { original := ⟨41073, by norm_num⟩, p := 495211, hp := Block40960.hp495211, r := 195453, t := 283616, hrt := by decide, hc1 := Block40960.hc1495211, hpExp := Block40960.hpExp495211, ht := by decide },
  { original := ⟨41074, by norm_num⟩, p := 495221, hp := Block40960.hp495221, r := 25570, t := 350010, hrt := by decide, hc1 := Block40960.hc1495221, hpExp := Block40960.hpExp495221, ht := by decide },
  { original := ⟨41075, by norm_num⟩, p := 495241, hp := Block40960.hp495241, r := 393294, t := 486338, hrt := by decide, hc1 := Block40960.hc1495241, hpExp := Block40960.hpExp495241, ht := by decide },
  { original := ⟨41076, by norm_num⟩, p := 495289, hp := Block40960.hp495289, r := 44210, t := 60179, hrt := by decide, hc1 := Block40960.hc1495289, hpExp := Block40960.hpExp495289, ht := by decide },
  { original := ⟨41077, by norm_num⟩, p := 495307, hp := Block40960.hp495307, r := 384350, t := 259789, hrt := by decide, hc1 := Block40960.hc1495307, hpExp := Block40960.hpExp495307, ht := by decide },
  { original := ⟨41078, by norm_num⟩, p := 495323, hp := Block40960.hp495323, r := 176749, t := 369989, hrt := by decide, hc1 := Block40960.hc1495323, hpExp := Block40960.hpExp495323, ht := by decide },
  { original := ⟨41079, by norm_num⟩, p := 495361, hp := Block40960.hp495361, r := 342429, t := 158108, hrt := by decide, hc1 := Block40960.hc1495361, hpExp := Block40960.hpExp495361, ht := by decide },
  { original := ⟨41080, by norm_num⟩, p := 495377, hp := Block40960.hp495377, r := 69180, t := 74494, hrt := by decide, hc1 := Block40960.hc1495377, hpExp := Block40960.hpExp495377, ht := by decide },
  { original := ⟨41081, by norm_num⟩, p := 495413, hp := Block40960.hp495413, r := 452805, t := 491187, hrt := by decide, hc1 := Block40960.hc1495413, hpExp := Block40960.hpExp495413, ht := by decide },
  { original := ⟨41082, by norm_num⟩, p := 495421, hp := Block40960.hp495421, r := 339997, t := 85763, hrt := by decide, hc1 := Block40960.hc1495421, hpExp := Block40960.hpExp495421, ht := by decide },
  { original := ⟨41083, by norm_num⟩, p := 495437, hp := Block40960.hp495437, r := 387386, t := 106258, hrt := by decide, hc1 := Block40960.hc1495437, hpExp := Block40960.hpExp495437, ht := by decide },
  { original := ⟨41084, by norm_num⟩, p := 495461, hp := Block40960.hp495461, r := 17726, t := 69348, hrt := by decide, hc1 := Block40960.hc1495461, hpExp := Block40960.hpExp495461, ht := by decide },
  { original := ⟨41085, by norm_num⟩, p := 495461, hp := Block40960.hp495461, r := 80508, t := 170547, hrt := by decide, hc1 := Block40960.hc1495461, hpExp := Block40960.hpExp495461, ht := by decide },
  { original := ⟨41086, by norm_num⟩, p := 495461, hp := Block40960.hp495461, r := 123950, t := 255566, hrt := by decide, hc1 := Block40960.hc1495461, hpExp := Block40960.hpExp495461, ht := by decide },
  { original := ⟨41087, by norm_num⟩, p := 495491, hp := Block40960.hp495491, r := 64796, t := 294795, hrt := by decide, hc1 := Block40960.hc1495491, hpExp := Block40960.hpExp495491, ht := by decide },
  { original := ⟨41088, by norm_num⟩, p := 495491, hp := Block40960.hp495491, r := 94611, t := 250393, hrt := by decide, hc1 := Block40960.hc1495491, hpExp := Block40960.hpExp495491, ht := by decide },
  { original := ⟨41089, by norm_num⟩, p := 495491, hp := Block40960.hp495491, r := 156134, t := 445794, hrt := by decide, hc1 := Block40960.hc1495491, hpExp := Block40960.hpExp495491, ht := by decide },
  { original := ⟨41090, by norm_num⟩, p := 495557, hp := Block40960.hp495557, r := 478214, t := 332718, hrt := by decide, hc1 := Block40960.hc1495557, hpExp := Block40960.hpExp495557, ht := by decide },
  { original := ⟨41091, by norm_num⟩, p := 495611, hp := Block40960.hp495611, r := 307152, t := 339344, hrt := by decide, hc1 := Block40960.hc1495611, hpExp := Block40960.hpExp495611, ht := by decide },
  { original := ⟨41092, by norm_num⟩, p := 495613, hp := Block40960.hp495613, r := 251221, t := 421989, hrt := by decide, hc1 := Block40960.hc1495613, hpExp := Block40960.hpExp495613, ht := by decide },
  { original := ⟨41093, by norm_num⟩, p := 495617, hp := Block40960.hp495617, r := 49907, t := 188992, hrt := by decide, hc1 := Block40960.hc1495617, hpExp := Block40960.hpExp495617, ht := by decide },
  { original := ⟨41094, by norm_num⟩, p := 495617, hp := Block40960.hp495617, r := 137376, t := 50765, hrt := by decide, hc1 := Block40960.hc1495617, hpExp := Block40960.hpExp495617, ht := by decide },
  { original := ⟨41095, by norm_num⟩, p := 495617, hp := Block40960.hp495617, r := 415702, t := 255860, hrt := by decide, hc1 := Block40960.hc1495617, hpExp := Block40960.hpExp495617, ht := by decide },
  { original := ⟨41096, by norm_num⟩, p := 495619, hp := Block40960.hp495619, r := 400006, t := 367417, hrt := by decide, hc1 := Block40960.hc1495619, hpExp := Block40960.hpExp495619, ht := by decide },
  { original := ⟨41097, by norm_num⟩, p := 495629, hp := Block40960.hp495629, r := 2607, t := 25908, hrt := by decide, hc1 := Block40960.hc1495629, hpExp := Block40960.hpExp495629, ht := by decide },
  { original := ⟨41098, by norm_num⟩, p := 495629, hp := Block40960.hp495629, r := 53980, t := 274704, hrt := by decide, hc1 := Block40960.hc1495629, hpExp := Block40960.hpExp495629, ht := by decide },
  { original := ⟨41099, by norm_num⟩, p := 495629, hp := Block40960.hp495629, r := 251309, t := 195017, hrt := by decide, hc1 := Block40960.hc1495629, hpExp := Block40960.hpExp495629, ht := by decide },
  { original := ⟨41100, by norm_num⟩, p := 495637, hp := Block40960.hp495637, r := 84791, t := 371649, hrt := by decide, hc1 := Block40960.hc1495637, hpExp := Block40960.hpExp495637, ht := by decide },
  { original := ⟨41101, by norm_num⟩, p := 495637, hp := Block40960.hp495637, r := 291689, t := 154394, hrt := by decide, hc1 := Block40960.hc1495637, hpExp := Block40960.hpExp495637, ht := by decide },
  { original := ⟨41102, by norm_num⟩, p := 495637, hp := Block40960.hp495637, r := 453934, t := 465231, hrt := by decide, hc1 := Block40960.hc1495637, hpExp := Block40960.hpExp495637, ht := by decide },
  { original := ⟨41103, by norm_num⟩, p := 495647, hp := Block40960.hp495647, r := 128477, t := 475438, hrt := by decide, hc1 := Block40960.hc1495647, hpExp := Block40960.hpExp495647, ht := by decide },
  { original := ⟨41104, by norm_num⟩, p := 495667, hp := Block40960.hp495667, r := 363602, t := 265603, hrt := by decide, hc1 := Block40960.hc1495667, hpExp := Block40960.hpExp495667, ht := by decide },
  { original := ⟨41105, by norm_num⟩, p := 495701, hp := Block40960.hp495701, r := 491767, t := 349433, hrt := by decide, hc1 := Block40960.hc1495701, hpExp := Block40960.hpExp495701, ht := by decide },
  { original := ⟨41106, by norm_num⟩, p := 495713, hp := Block40960.hp495713, r := 471305, t := 148811, hrt := by decide, hc1 := Block40960.hc1495713, hpExp := Block40960.hpExp495713, ht := by decide },
  { original := ⟨41107, by norm_num⟩, p := 495751, hp := Block40960.hp495751, r := 242520, t := 469394, hrt := by decide, hc1 := Block40960.hc1495751, hpExp := Block40960.hpExp495751, ht := by decide },
  { original := ⟨41108, by norm_num⟩, p := 495751, hp := Block40960.hp495751, r := 325109, t := 282772, hrt := by decide, hc1 := Block40960.hc1495751, hpExp := Block40960.hpExp495751, ht := by decide },
  { original := ⟨41109, by norm_num⟩, p := 495751, hp := Block40960.hp495751, r := 471878, t := 239336, hrt := by decide, hc1 := Block40960.hc1495751, hpExp := Block40960.hpExp495751, ht := by decide },
  { original := ⟨41110, by norm_num⟩, p := 495769, hp := Block40960.hp495769, r := 205742, t := 369055, hrt := by decide, hc1 := Block40960.hc1495769, hpExp := Block40960.hpExp495769, ht := by decide },
  { original := ⟨41111, by norm_num⟩, p := 495791, hp := Block40960.hp495791, r := 39889, t := 326352, hrt := by decide, hc1 := Block40960.hc1495791, hpExp := Block40960.hpExp495791, ht := by decide },
  { original := ⟨41112, by norm_num⟩, p := 495797, hp := Block40960.hp495797, r := 46437, t := 399308, hrt := by decide, hc1 := Block40960.hc1495797, hpExp := Block40960.hpExp495797, ht := by decide },
  { original := ⟨41113, by norm_num⟩, p := 495799, hp := Block40960.hp495799, r := 14912, t := 398799, hrt := by decide, hc1 := Block40960.hc1495799, hpExp := Block40960.hpExp495799, ht := by decide },
  { original := ⟨41114, by norm_num⟩, p := 495799, hp := Block40960.hp495799, r := 465936, t := 476393, hrt := by decide, hc1 := Block40960.hc1495799, hpExp := Block40960.hpExp495799, ht := by decide },
  { original := ⟨41115, by norm_num⟩, p := 495799, hp := Block40960.hp495799, r := 488485, t := 116406, hrt := by decide, hc1 := Block40960.hc1495799, hpExp := Block40960.hpExp495799, ht := by decide },
  { original := ⟨41116, by norm_num⟩, p := 495821, hp := Block40960.hp495821, r := 101625, t := 162308, hrt := by decide, hc1 := Block40960.hc1495821, hpExp := Block40960.hpExp495821, ht := by decide },
  { original := ⟨41117, by norm_num⟩, p := 495821, hp := Block40960.hp495821, r := 286770, t := 317603, hrt := by decide, hc1 := Block40960.hc1495821, hpExp := Block40960.hpExp495821, ht := by decide },
  { original := ⟨41118, by norm_num⟩, p := 495821, hp := Block40960.hp495821, r := 472859, t := 15910, hrt := by decide, hc1 := Block40960.hc1495821, hpExp := Block40960.hpExp495821, ht := by decide },
  { original := ⟨41119, by norm_num⟩, p := 495829, hp := Block40960.hp495829, r := 290384, t := 178513, hrt := by decide, hc1 := Block40960.hc1495829, hpExp := Block40960.hpExp495829, ht := by decide },
  { original := ⟨41120, by norm_num⟩, p := 495851, hp := Block40960.hp495851, r := 487684, t := 72701, hrt := by decide, hc1 := Block40960.hc1495851, hpExp := Block40960.hpExp495851, ht := by decide },
  { original := ⟨41121, by norm_num⟩, p := 495877, hp := Block40960.hp495877, r := 234035, t := 406366, hrt := by decide, hc1 := Block40960.hc1495877, hpExp := Block40960.hpExp495877, ht := by decide },
  { original := ⟨41122, by norm_num⟩, p := 495899, hp := Block40960.hp495899, r := 287286, t := 397880, hrt := by decide, hc1 := Block40960.hc1495899, hpExp := Block40960.hpExp495899, ht := by decide },
  { original := ⟨41123, by norm_num⟩, p := 495923, hp := Block40960.hp495923, r := 142767, t := 62872, hrt := by decide, hc1 := Block40960.hc1495923, hpExp := Block40960.hpExp495923, ht := by decide },
  { original := ⟨41124, by norm_num⟩, p := 495923, hp := Block40960.hp495923, r := 144592, t := 244045, hrt := by decide, hc1 := Block40960.hc1495923, hpExp := Block40960.hpExp495923, ht := by decide },
  { original := ⟨41125, by norm_num⟩, p := 495923, hp := Block40960.hp495923, r := 380898, t := 189006, hrt := by decide, hc1 := Block40960.hc1495923, hpExp := Block40960.hpExp495923, ht := by decide },
  { original := ⟨41126, by norm_num⟩, p := 495931, hp := Block40960.hp495931, r := 226171, t := 289469, hrt := by decide, hc1 := Block40960.hc1495931, hpExp := Block40960.hpExp495931, ht := by decide },
  { original := ⟨41127, by norm_num⟩, p := 495947, hp := Block40960.hp495947, r := 284437, t := 407486, hrt := by decide, hc1 := Block40960.hc1495947, hpExp := Block40960.hpExp495947, ht := by decide },
  { original := ⟨41128, by norm_num⟩, p := 495947, hp := Block40960.hp495947, r := 345005, t := 63079, hrt := by decide, hc1 := Block40960.hc1495947, hpExp := Block40960.hpExp495947, ht := by decide },
  { original := ⟨41129, by norm_num⟩, p := 495947, hp := Block40960.hp495947, r := 384815, t := 25382, hrt := by decide, hc1 := Block40960.hc1495947, hpExp := Block40960.hpExp495947, ht := by decide },
  { original := ⟨41130, by norm_num⟩, p := 495953, hp := Block40960.hp495953, r := 163072, t := 178907, hrt := by decide, hc1 := Block40960.hc1495953, hpExp := Block40960.hpExp495953, ht := by decide },
  { original := ⟨41131, by norm_num⟩, p := 495953, hp := Block40960.hp495953, r := 304159, t := 103003, hrt := by decide, hc1 := Block40960.hc1495953, hpExp := Block40960.hpExp495953, ht := by decide },
  { original := ⟨41132, by norm_num⟩, p := 495953, hp := Block40960.hp495953, r := 463664, t := 214043, hrt := by decide, hc1 := Block40960.hc1495953, hpExp := Block40960.hpExp495953, ht := by decide },
  { original := ⟨41133, by norm_num⟩, p := 495973, hp := Block40960.hp495973, r := 168125, t := 260875, hrt := by decide, hc1 := Block40960.hc1495973, hpExp := Block40960.hpExp495973, ht := by decide },
  { original := ⟨41134, by norm_num⟩, p := 495973, hp := Block40960.hp495973, r := 364047, t := 289022, hrt := by decide, hc1 := Block40960.hc1495973, hpExp := Block40960.hpExp495973, ht := by decide },
  { original := ⟨41135, by norm_num⟩, p := 495973, hp := Block40960.hp495973, r := 494874, t := 442049, hrt := by decide, hc1 := Block40960.hc1495973, hpExp := Block40960.hpExp495973, ht := by decide },
  { original := ⟨41136, by norm_num⟩, p := 495983, hp := Block40960.hp495983, r := 56267, t := 202452, hrt := by decide, hc1 := Block40960.hc1495983, hpExp := Block40960.hpExp495983, ht := by decide },
  { original := ⟨41137, by norm_num⟩, p := 496019, hp := Block40960.hp496019, r := 35473, t := 344447, hrt := by decide, hc1 := Block40960.hc1496019, hpExp := Block40960.hpExp496019, ht := by decide },
  { original := ⟨41138, by norm_num⟩, p := 496039, hp := Block40960.hp496039, r := 158802, t := 20824, hrt := by decide, hc1 := Block40960.hc1496039, hpExp := Block40960.hpExp496039, ht := by decide },
  { original := ⟨41139, by norm_num⟩, p := 496051, hp := Block40960.hp496051, r := 382201, t := 31300, hrt := by decide, hc1 := Block40960.hc1496051, hpExp := Block40960.hpExp496051, ht := by decide },
  { original := ⟨41140, by norm_num⟩, p := 496063, hp := Block40960.hp496063, r := 41734, t := 106548, hrt := by decide, hc1 := Block40960.hc1496063, hpExp := Block40960.hpExp496063, ht := by decide },
  { original := ⟨41141, by norm_num⟩, p := 496063, hp := Block40960.hp496063, r := 47501, t := 340262, hrt := by decide, hc1 := Block40960.hc1496063, hpExp := Block40960.hpExp496063, ht := by decide },
  { original := ⟨41142, by norm_num⟩, p := 496063, hp := Block40960.hp496063, r := 348487, t := 49253, hrt := by decide, hc1 := Block40960.hc1496063, hpExp := Block40960.hpExp496063, ht := by decide },
  { original := ⟨41143, by norm_num⟩, p := 496073, hp := Block40960.hp496073, r := 25736, t := 61566, hrt := by decide, hc1 := Block40960.hc1496073, hpExp := Block40960.hpExp496073, ht := by decide },
  { original := ⟨41144, by norm_num⟩, p := 496073, hp := Block40960.hp496073, r := 243039, t := 227410, hrt := by decide, hc1 := Block40960.hc1496073, hpExp := Block40960.hpExp496073, ht := by decide },
  { original := ⟨41145, by norm_num⟩, p := 496073, hp := Block40960.hp496073, r := 418446, t := 207097, hrt := by decide, hc1 := Block40960.hc1496073, hpExp := Block40960.hpExp496073, ht := by decide },
  { original := ⟨41146, by norm_num⟩, p := 496079, hp := Block40960.hp496079, r := 56543, t := 229390, hrt := by decide, hc1 := Block40960.hc1496079, hpExp := Block40960.hpExp496079, ht := by decide },
  { original := ⟨41147, by norm_num⟩, p := 496079, hp := Block40960.hp496079, r := 177814, t := 327552, hrt := by decide, hc1 := Block40960.hc1496079, hpExp := Block40960.hpExp496079, ht := by decide },
  { original := ⟨41148, by norm_num⟩, p := 496079, hp := Block40960.hp496079, r := 257447, t := 435216, hrt := by decide, hc1 := Block40960.hc1496079, hpExp := Block40960.hpExp496079, ht := by decide },
  { original := ⟨41149, by norm_num⟩, p := 496187, hp := Block40960.hp496187, r := 224799, t := 124960, hrt := by decide, hc1 := Block40960.hc1496187, hpExp := Block40960.hpExp496187, ht := by decide },
  { original := ⟨41150, by norm_num⟩, p := 496229, hp := Block40960.hp496229, r := 328019, t := 201932, hrt := by decide, hc1 := Block40960.hc1496229, hpExp := Block40960.hpExp496229, ht := by decide },
  { original := ⟨41151, by norm_num⟩, p := 496259, hp := Block40960.hp496259, r := 1422, t := 540, hrt := by decide, hc1 := Block40960.hc1496259, hpExp := Block40960.hpExp496259, ht := by decide },
  { original := ⟨41152, by norm_num⟩, p := 496259, hp := Block40960.hp496259, r := 33167, t := 213600, hrt := by decide, hc1 := Block40960.hc1496259, hpExp := Block40960.hpExp496259, ht := by decide },
  { original := ⟨41153, by norm_num⟩, p := 496259, hp := Block40960.hp496259, r := 346067, t := 282119, hrt := by decide, hc1 := Block40960.hc1496259, hpExp := Block40960.hpExp496259, ht := by decide },
  { original := ⟨41154, by norm_num⟩, p := 496283, hp := Block40960.hp496283, r := 160356, t := 34674, hrt := by decide, hc1 := Block40960.hc1496283, hpExp := Block40960.hpExp496283, ht := by decide },
  { original := ⟨41155, by norm_num⟩, p := 496291, hp := Block40960.hp496291, r := 37834, t := 330136, hrt := by decide, hc1 := Block40960.hc1496291, hpExp := Block40960.hpExp496291, ht := by decide },
  { original := ⟨41156, by norm_num⟩, p := 496303, hp := Block40960.hp496303, r := 44389, t := 219764, hrt := by decide, hc1 := Block40960.hc1496303, hpExp := Block40960.hpExp496303, ht := by decide },
  { original := ⟨41157, by norm_num⟩, p := 496313, hp := Block40960.hp496313, r := 411422, t := 335749, hrt := by decide, hc1 := Block40960.hc1496313, hpExp := Block40960.hpExp496313, ht := by decide },
  { original := ⟨41158, by norm_num⟩, p := 496333, hp := Block40960.hp496333, r := 181355, t := 471645, hrt := by decide, hc1 := Block40960.hc1496333, hpExp := Block40960.hpExp496333, ht := by decide },
  { original := ⟨41159, by norm_num⟩, p := 496333, hp := Block40960.hp496333, r := 204456, t := 17381, hrt := by decide, hc1 := Block40960.hc1496333, hpExp := Block40960.hpExp496333, ht := by decide },
  { original := ⟨41160, by norm_num⟩, p := 496333, hp := Block40960.hp496333, r := 429659, t := 7307, hrt := by decide, hc1 := Block40960.hc1496333, hpExp := Block40960.hpExp496333, ht := by decide },
  { original := ⟨41161, by norm_num⟩, p := 496339, hp := Block40960.hp496339, r := 442702, t := 373865, hrt := by decide, hc1 := Block40960.hc1496339, hpExp := Block40960.hpExp496339, ht := by decide },
  { original := ⟨41162, by norm_num⟩, p := 496399, hp := Block40960.hp496399, r := 221463, t := 278620, hrt := by decide, hc1 := Block40960.hc1496399, hpExp := Block40960.hpExp496399, ht := by decide },
  { original := ⟨41163, by norm_num⟩, p := 496427, hp := Block40960.hp496427, r := 342850, t := 406295, hrt := by decide, hc1 := Block40960.hc1496427, hpExp := Block40960.hpExp496427, ht := by decide },
  { original := ⟨41164, by norm_num⟩, p := 496439, hp := Block40960.hp496439, r := 291949, t := 82307, hrt := by decide, hc1 := Block40960.hc1496439, hpExp := Block40960.hpExp496439, ht := by decide },
  { original := ⟨41165, by norm_num⟩, p := 496453, hp := Block40960.hp496453, r := 173920, t := 355131, hrt := by decide, hc1 := Block40960.hc1496453, hpExp := Block40960.hpExp496453, ht := by decide },
  { original := ⟨41166, by norm_num⟩, p := 496453, hp := Block40960.hp496453, r := 332351, t := 386301, hrt := by decide, hc1 := Block40960.hc1496453, hpExp := Block40960.hpExp496453, ht := by decide },
  { original := ⟨41167, by norm_num⟩, p := 496453, hp := Block40960.hp496453, r := 376027, t := 251474, hrt := by decide, hc1 := Block40960.hc1496453, hpExp := Block40960.hpExp496453, ht := by decide },
  { original := ⟨41168, by norm_num⟩, p := 496459, hp := Block40960.hp496459, r := 386608, t := 453160, hrt := by decide, hc1 := Block40960.hc1496459, hpExp := Block40960.hpExp496459, ht := by decide },
  { original := ⟨41169, by norm_num⟩, p := 496477, hp := Block40960.hp496477, r := 225619, t := 76946, hrt := by decide, hc1 := Block40960.hc1496477, hpExp := Block40960.hpExp496477, ht := by decide },
  { original := ⟨41170, by norm_num⟩, p := 496477, hp := Block40960.hp496477, r := 341354, t := 66765, hrt := by decide, hc1 := Block40960.hc1496477, hpExp := Block40960.hpExp496477, ht := by decide },
  { original := ⟨41171, by norm_num⟩, p := 496477, hp := Block40960.hp496477, r := 472707, t := 352766, hrt := by decide, hc1 := Block40960.hc1496477, hpExp := Block40960.hpExp496477, ht := by decide },
  { original := ⟨41172, by norm_num⟩, p := 496487, hp := Block40960.hp496487, r := 146873, t := 142339, hrt := by decide, hc1 := Block40960.hc1496487, hpExp := Block40960.hpExp496487, ht := by decide },
  { original := ⟨41173, by norm_num⟩, p := 496487, hp := Block40960.hp496487, r := 382365, t := 47433, hrt := by decide, hc1 := Block40960.hc1496487, hpExp := Block40960.hpExp496487, ht := by decide },
  { original := ⟨41174, by norm_num⟩, p := 496487, hp := Block40960.hp496487, r := 415010, t := 306715, hrt := by decide, hc1 := Block40960.hc1496487, hpExp := Block40960.hpExp496487, ht := by decide },
  { original := ⟨41175, by norm_num⟩, p := 496499, hp := Block40960.hp496499, r := 255863, t := 159369, hrt := by decide, hc1 := Block40960.hc1496499, hpExp := Block40960.hpExp496499, ht := by decide },
  { original := ⟨41176, by norm_num⟩, p := 496549, hp := Block40960.hp496549, r := 89350, t := 206641, hrt := by decide, hc1 := Block40960.hc1496549, hpExp := Block40960.hpExp496549, ht := by decide },
  { original := ⟨41177, by norm_num⟩, p := 496579, hp := Block40960.hp496579, r := 375991, t := 106318, hrt := by decide, hc1 := Block40960.hc1496579, hpExp := Block40960.hpExp496579, ht := by decide },
  { original := ⟨41178, by norm_num⟩, p := 496579, hp := Block40960.hp496579, r := 400589, t := 416976, hrt := by decide, hc1 := Block40960.hc1496579, hpExp := Block40960.hpExp496579, ht := by decide },
  { original := ⟨41179, by norm_num⟩, p := 496579, hp := Block40960.hp496579, r := 476139, t := 469864, hrt := by decide, hc1 := Block40960.hc1496579, hpExp := Block40960.hpExp496579, ht := by decide },
  { original := ⟨41180, by norm_num⟩, p := 496583, hp := Block40960.hp496583, r := 468545, t := 109606, hrt := by decide, hc1 := Block40960.hc1496583, hpExp := Block40960.hpExp496583, ht := by decide },
  { original := ⟨41181, by norm_num⟩, p := 496609, hp := Block40960.hp496609, r := 280198, t := 343628, hrt := by decide, hc1 := Block40960.hc1496609, hpExp := Block40960.hpExp496609, ht := by decide },
  { original := ⟨41182, by norm_num⟩, p := 496669, hp := Block40960.hp496669, r := 152353, t := 235978, hrt := by decide, hc1 := Block40960.hc1496669, hpExp := Block40960.hpExp496669, ht := by decide },
  { original := ⟨41183, by norm_num⟩, p := 496687, hp := Block40960.hp496687, r := 160257, t := 320968, hrt := by decide, hc1 := Block40960.hc1496687, hpExp := Block40960.hpExp496687, ht := by decide },
  { original := ⟨41184, by norm_num⟩, p := 496703, hp := Block40960.hp496703, r := 401468, t := 390835, hrt := by decide, hc1 := Block40960.hc1496703, hpExp := Block40960.hpExp496703, ht := by decide },
  { original := ⟨41185, by norm_num⟩, p := 496711, hp := Block40960.hp496711, r := 452728, t := 423415, hrt := by decide, hc1 := Block40960.hc1496711, hpExp := Block40960.hpExp496711, ht := by decide },
  { original := ⟨41186, by norm_num⟩, p := 496747, hp := Block40960.hp496747, r := 252563, t := 134870, hrt := by decide, hc1 := Block40960.hc1496747, hpExp := Block40960.hpExp496747, ht := by decide },
  { original := ⟨41187, by norm_num⟩, p := 496789, hp := Block40960.hp496789, r := 473261, t := 250331, hrt := by decide, hc1 := Block40960.hc1496789, hpExp := Block40960.hpExp496789, ht := by decide },
  { original := ⟨41188, by norm_num⟩, p := 496813, hp := Block40960.hp496813, r := 203020, t := 309528, hrt := by decide, hc1 := Block40960.hc1496813, hpExp := Block40960.hpExp496813, ht := by decide },
  { original := ⟨41189, by norm_num⟩, p := 496817, hp := Block40960.hp496817, r := 4924, t := 241653, hrt := by decide, hc1 := Block40960.hc1496817, hpExp := Block40960.hpExp496817, ht := by decide },
  { original := ⟨41190, by norm_num⟩, p := 496841, hp := Block40960.hp496841, r := 245112, t := 180751, hrt := by decide, hc1 := Block40960.hc1496841, hpExp := Block40960.hpExp496841, ht := by decide },
  { original := ⟨41191, by norm_num⟩, p := 496889, hp := Block40960.hp496889, r := 277533, t := 394609, hrt := by decide, hc1 := Block40960.hc1496889, hpExp := Block40960.hpExp496889, ht := by decide },
  { original := ⟨41192, by norm_num⟩, p := 496897, hp := Block40960.hp496897, r := 471335, t := 151480, hrt := by decide, hc1 := Block40960.hc1496897, hpExp := Block40960.hpExp496897, ht := by decide },
  { original := ⟨41193, by norm_num⟩, p := 496901, hp := Block40960.hp496901, r := 135764, t := 302145, hrt := by decide, hc1 := Block40960.hc1496901, hpExp := Block40960.hpExp496901, ht := by decide },
  { original := ⟨41194, by norm_num⟩, p := 496913, hp := Block40960.hp496913, r := 210454, t := 298869, hrt := by decide, hc1 := Block40960.hc1496913, hpExp := Block40960.hpExp496913, ht := by decide },
  { original := ⟨41195, by norm_num⟩, p := 496949, hp := Block40960.hp496949, r := 92409, t := 259073, hrt := by decide, hc1 := Block40960.hc1496949, hpExp := Block40960.hpExp496949, ht := by decide },
  { original := ⟨41196, by norm_num⟩, p := 496949, hp := Block40960.hp496949, r := 154686, t := 115424, hrt := by decide, hc1 := Block40960.hc1496949, hpExp := Block40960.hpExp496949, ht := by decide },
  { original := ⟨41197, by norm_num⟩, p := 496949, hp := Block40960.hp496949, r := 211564, t := 122452, hrt := by decide, hc1 := Block40960.hc1496949, hpExp := Block40960.hpExp496949, ht := by decide },
  { original := ⟨41198, by norm_num⟩, p := 496997, hp := Block40960.hp496997, r := 44316, t := 345059, hrt := by decide, hc1 := Block40960.hc1496997, hpExp := Block40960.hpExp496997, ht := by decide },
  { original := ⟨41199, by norm_num⟩, p := 496999, hp := Block40960.hp496999, r := 4631, t := 70529, hrt := by decide, hc1 := Block40960.hc1496999, hpExp := Block40960.hpExp496999, ht := by decide },
  { original := ⟨41200, by norm_num⟩, p := 496999, hp := Block40960.hp496999, r := 189672, t := 486923, hrt := by decide, hc1 := Block40960.hc1496999, hpExp := Block40960.hpExp496999, ht := by decide },
  { original := ⟨41201, by norm_num⟩, p := 496999, hp := Block40960.hp496999, r := 327252, t := 436546, hrt := by decide, hc1 := Block40960.hc1496999, hpExp := Block40960.hpExp496999, ht := by decide },
  { original := ⟨41202, by norm_num⟩, p := 497011, hp := Block40960.hp497011, r := 174811, t := 429011, hrt := by decide, hc1 := Block40960.hc1497011, hpExp := Block40960.hpExp497011, ht := by decide },
  { original := ⟨41203, by norm_num⟩, p := 497011, hp := Block40960.hp497011, r := 400858, t := 59338, hrt := by decide, hc1 := Block40960.hc1497011, hpExp := Block40960.hpExp497011, ht := by decide },
  { original := ⟨41204, by norm_num⟩, p := 497011, hp := Block40960.hp497011, r := 418039, t := 8662, hrt := by decide, hc1 := Block40960.hc1497011, hpExp := Block40960.hpExp497011, ht := by decide },
  { original := ⟨41205, by norm_num⟩, p := 497017, hp := Block40960.hp497017, r := 72616, t := 149018, hrt := by decide, hc1 := Block40960.hc1497017, hpExp := Block40960.hpExp497017, ht := by decide },
  { original := ⟨41206, by norm_num⟩, p := 497041, hp := Block40960.hp497041, r := 446303, t := 186680, hrt := by decide, hc1 := Block40960.hc1497041, hpExp := Block40960.hpExp497041, ht := by decide },
  { original := ⟨41207, by norm_num⟩, p := 497047, hp := Block40960.hp497047, r := 211198, t := 190764, hrt := by decide, hc1 := Block40960.hc1497047, hpExp := Block40960.hpExp497047, ht := by decide },
  { original := ⟨41208, by norm_num⟩, p := 497047, hp := Block40960.hp497047, r := 297820, t := 309328, hrt := by decide, hc1 := Block40960.hc1497047, hpExp := Block40960.hpExp497047, ht := by decide },
  { original := ⟨41209, by norm_num⟩, p := 497047, hp := Block40960.hp497047, r := 410573, t := 494002, hrt := by decide, hc1 := Block40960.hc1497047, hpExp := Block40960.hpExp497047, ht := by decide },
  { original := ⟨41210, by norm_num⟩, p := 497051, hp := Block40960.hp497051, r := 164621, t := 368283, hrt := by decide, hc1 := Block40960.hc1497051, hpExp := Block40960.hpExp497051, ht := by decide },
  { original := ⟨41211, by norm_num⟩, p := 497051, hp := Block40960.hp497051, r := 198007, t := 50811, hrt := by decide, hc1 := Block40960.hc1497051, hpExp := Block40960.hpExp497051, ht := by decide },
  { original := ⟨41212, by norm_num⟩, p := 497051, hp := Block40960.hp497051, r := 454343, t := 77957, hrt := by decide, hc1 := Block40960.hc1497051, hpExp := Block40960.hpExp497051, ht := by decide },
  { original := ⟨41213, by norm_num⟩, p := 497069, hp := Block40960.hp497069, r := 138949, t := 32973, hrt := by decide, hc1 := Block40960.hc1497069, hpExp := Block40960.hpExp497069, ht := by decide },
  { original := ⟨41214, by norm_num⟩, p := 497093, hp := Block40960.hp497093, r := 419717, t := 143109, hrt := by decide, hc1 := Block40960.hc1497093, hpExp := Block40960.hpExp497093, ht := by decide },
  { original := ⟨41215, by norm_num⟩, p := 497117, hp := Block40960.hp497117, r := 486974, t := 414259, hrt := by decide, hc1 := Block40960.hc1497117, hpExp := Block40960.hpExp497117, ht := by decide },
  { original := ⟨41216, by norm_num⟩, p := 497141, hp := Block40960.hp497141, r := 130493, t := 5479, hrt := by decide, hc1 := Block40960.hc1497141, hpExp := Block40960.hpExp497141, ht := by decide },
  { original := ⟨41217, by norm_num⟩, p := 497153, hp := Block40960.hp497153, r := 313380, t := 481339, hrt := by decide, hc1 := Block40960.hc1497153, hpExp := Block40960.hpExp497153, ht := by decide },
  { original := ⟨41218, by norm_num⟩, p := 497171, hp := Block40960.hp497171, r := 276903, t := 344283, hrt := by decide, hc1 := Block40960.hc1497171, hpExp := Block40960.hpExp497171, ht := by decide },
  { original := ⟨41219, by norm_num⟩, p := 497171, hp := Block40960.hp497171, r := 298490, t := 482785, hrt := by decide, hc1 := Block40960.hc1497171, hpExp := Block40960.hpExp497171, ht := by decide },
  { original := ⟨41220, by norm_num⟩, p := 497171, hp := Block40960.hp497171, r := 349246, t := 167274, hrt := by decide, hc1 := Block40960.hc1497171, hpExp := Block40960.hpExp497171, ht := by decide },
  { original := ⟨41221, by norm_num⟩, p := 497257, hp := Block40960.hp497257, r := 196852, t := 307759, hrt := by decide, hc1 := Block40960.hc1497257, hpExp := Block40960.hpExp497257, ht := by decide },
  { original := ⟨41222, by norm_num⟩, p := 497257, hp := Block40960.hp497257, r := 311011, t := 119397, hrt := by decide, hc1 := Block40960.hc1497257, hpExp := Block40960.hpExp497257, ht := by decide },
  { original := ⟨41223, by norm_num⟩, p := 497257, hp := Block40960.hp497257, r := 362693, t := 70101, hrt := by decide, hc1 := Block40960.hc1497257, hpExp := Block40960.hpExp497257, ht := by decide },
  { original := ⟨41224, by norm_num⟩, p := 497269, hp := Block40960.hp497269, r := 1280, t := 356451, hrt := by decide, hc1 := Block40960.hc1497269, hpExp := Block40960.hpExp497269, ht := by decide },
  { original := ⟨41225, by norm_num⟩, p := 497279, hp := Block40960.hp497279, r := 12331, t := 311942, hrt := by decide, hc1 := Block40960.hc1497279, hpExp := Block40960.hpExp497279, ht := by decide },
  { original := ⟨41226, by norm_num⟩, p := 497279, hp := Block40960.hp497279, r := 277881, t := 140929, hrt := by decide, hc1 := Block40960.hc1497279, hpExp := Block40960.hpExp497279, ht := by decide },
  { original := ⟨41227, by norm_num⟩, p := 497279, hp := Block40960.hp497279, r := 371228, t := 44408, hrt := by decide, hc1 := Block40960.hc1497279, hpExp := Block40960.hpExp497279, ht := by decide },
  { original := ⟨41228, by norm_num⟩, p := 497291, hp := Block40960.hp497291, r := 11829, t := 245336, hrt := by decide, hc1 := Block40960.hc1497291, hpExp := Block40960.hpExp497291, ht := by decide },
  { original := ⟨41229, by norm_num⟩, p := 497291, hp := Block40960.hp497291, r := 192137, t := 460811, hrt := by decide, hc1 := Block40960.hc1497291, hpExp := Block40960.hpExp497291, ht := by decide },
  { original := ⟨41230, by norm_num⟩, p := 497291, hp := Block40960.hp497291, r := 373220, t := 288435, hrt := by decide, hc1 := Block40960.hc1497291, hpExp := Block40960.hpExp497291, ht := by decide },
  { original := ⟨41231, by norm_num⟩, p := 497297, hp := Block40960.hp497297, r := 127092, t := 34266, hrt := by decide, hc1 := Block40960.hc1497297, hpExp := Block40960.hpExp497297, ht := by decide },
  { original := ⟨41232, by norm_num⟩, p := 497303, hp := Block40960.hp497303, r := 34759, t := 439607, hrt := by decide, hc1 := Block40960.hc1497303, hpExp := Block40960.hpExp497303, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime40960 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert40960 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert40960_original : CertSeq 40960 cert40960 := by intro i; fin_cases i <;> rfl

theorem cert40960_rawRoot (i : Fin 256) : rawEval (cert40960 i).p (cert40960 i).r = 0 := by
  exact cert_rawRoot (cert40960 i)

@[simp] theorem prime40960_absNorm (i : Fin 256) :
    (prime40960 i).asIdeal.absNorm = (cert40960 i).p := by
  simp [prime40960]

@[simp] theorem prime40960_inertiaDeg (i : Fin 256) :
    (prime40960 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime40960]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert40960_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert40960_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40960_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40960_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
