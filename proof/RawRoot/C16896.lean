import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block16896
theorem hp186023 : Nat.Prime 186023 := by norm_num
theorem hc1186023 : (K28Cubic.c1 : ZMod 186023) ≠ 0 := by decide
theorem hpExp186023 : ¬ 186023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186037 : Nat.Prime 186037 := by norm_num
theorem hc1186037 : (K28Cubic.c1 : ZMod 186037) ≠ 0 := by decide
theorem hpExp186037 : ¬ 186037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186041 : Nat.Prime 186041 := by norm_num
theorem hc1186041 : (K28Cubic.c1 : ZMod 186041) ≠ 0 := by decide
theorem hpExp186041 : ¬ 186041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186071 : Nat.Prime 186071 := by norm_num
theorem hc1186071 : (K28Cubic.c1 : ZMod 186071) ≠ 0 := by decide
theorem hpExp186071 : ¬ 186071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186097 : Nat.Prime 186097 := by norm_num
theorem hc1186097 : (K28Cubic.c1 : ZMod 186097) ≠ 0 := by decide
theorem hpExp186097 : ¬ 186097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186107 : Nat.Prime 186107 := by norm_num
theorem hc1186107 : (K28Cubic.c1 : ZMod 186107) ≠ 0 := by decide
theorem hpExp186107 : ¬ 186107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186113 : Nat.Prime 186113 := by norm_num
theorem hc1186113 : (K28Cubic.c1 : ZMod 186113) ≠ 0 := by decide
theorem hpExp186113 : ¬ 186113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186157 : Nat.Prime 186157 := by norm_num
theorem hc1186157 : (K28Cubic.c1 : ZMod 186157) ≠ 0 := by decide
theorem hpExp186157 : ¬ 186157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186161 : Nat.Prime 186161 := by norm_num
theorem hc1186161 : (K28Cubic.c1 : ZMod 186161) ≠ 0 := by decide
theorem hpExp186161 : ¬ 186161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186187 : Nat.Prime 186187 := by norm_num
theorem hc1186187 : (K28Cubic.c1 : ZMod 186187) ≠ 0 := by decide
theorem hpExp186187 : ¬ 186187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186191 : Nat.Prime 186191 := by norm_num
theorem hc1186191 : (K28Cubic.c1 : ZMod 186191) ≠ 0 := by decide
theorem hpExp186191 : ¬ 186191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186229 : Nat.Prime 186229 := by norm_num
theorem hc1186229 : (K28Cubic.c1 : ZMod 186229) ≠ 0 := by decide
theorem hpExp186229 : ¬ 186229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186239 : Nat.Prime 186239 := by norm_num
theorem hc1186239 : (K28Cubic.c1 : ZMod 186239) ≠ 0 := by decide
theorem hpExp186239 : ¬ 186239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186247 : Nat.Prime 186247 := by norm_num
theorem hc1186247 : (K28Cubic.c1 : ZMod 186247) ≠ 0 := by decide
theorem hpExp186247 : ¬ 186247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186253 : Nat.Prime 186253 := by norm_num
theorem hc1186253 : (K28Cubic.c1 : ZMod 186253) ≠ 0 := by decide
theorem hpExp186253 : ¬ 186253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186271 : Nat.Prime 186271 := by norm_num
theorem hc1186271 : (K28Cubic.c1 : ZMod 186271) ≠ 0 := by decide
theorem hpExp186271 : ¬ 186271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186283 : Nat.Prime 186283 := by norm_num
theorem hc1186283 : (K28Cubic.c1 : ZMod 186283) ≠ 0 := by decide
theorem hpExp186283 : ¬ 186283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186299 : Nat.Prime 186299 := by norm_num
theorem hc1186299 : (K28Cubic.c1 : ZMod 186299) ≠ 0 := by decide
theorem hpExp186299 : ¬ 186299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186301 : Nat.Prime 186301 := by norm_num
theorem hc1186301 : (K28Cubic.c1 : ZMod 186301) ≠ 0 := by decide
theorem hpExp186301 : ¬ 186301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186317 : Nat.Prime 186317 := by norm_num
theorem hc1186317 : (K28Cubic.c1 : ZMod 186317) ≠ 0 := by decide
theorem hpExp186317 : ¬ 186317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186343 : Nat.Prime 186343 := by norm_num
theorem hc1186343 : (K28Cubic.c1 : ZMod 186343) ≠ 0 := by decide
theorem hpExp186343 : ¬ 186343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186379 : Nat.Prime 186379 := by norm_num
theorem hc1186379 : (K28Cubic.c1 : ZMod 186379) ≠ 0 := by decide
theorem hpExp186379 : ¬ 186379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186419 : Nat.Prime 186419 := by norm_num
theorem hc1186419 : (K28Cubic.c1 : ZMod 186419) ≠ 0 := by decide
theorem hpExp186419 : ¬ 186419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186437 : Nat.Prime 186437 := by norm_num
theorem hc1186437 : (K28Cubic.c1 : ZMod 186437) ≠ 0 := by decide
theorem hpExp186437 : ¬ 186437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186479 : Nat.Prime 186479 := by norm_num
theorem hc1186479 : (K28Cubic.c1 : ZMod 186479) ≠ 0 := by decide
theorem hpExp186479 : ¬ 186479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186481 : Nat.Prime 186481 := by norm_num
theorem hc1186481 : (K28Cubic.c1 : ZMod 186481) ≠ 0 := by decide
theorem hpExp186481 : ¬ 186481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186551 : Nat.Prime 186551 := by norm_num
theorem hc1186551 : (K28Cubic.c1 : ZMod 186551) ≠ 0 := by decide
theorem hpExp186551 : ¬ 186551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186569 : Nat.Prime 186569 := by norm_num
theorem hc1186569 : (K28Cubic.c1 : ZMod 186569) ≠ 0 := by decide
theorem hpExp186569 : ¬ 186569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186581 : Nat.Prime 186581 := by norm_num
theorem hc1186581 : (K28Cubic.c1 : ZMod 186581) ≠ 0 := by decide
theorem hpExp186581 : ¬ 186581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186583 : Nat.Prime 186583 := by norm_num
theorem hc1186583 : (K28Cubic.c1 : ZMod 186583) ≠ 0 := by decide
theorem hpExp186583 : ¬ 186583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186587 : Nat.Prime 186587 := by norm_num
theorem hc1186587 : (K28Cubic.c1 : ZMod 186587) ≠ 0 := by decide
theorem hpExp186587 : ¬ 186587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186601 : Nat.Prime 186601 := by norm_num
theorem hc1186601 : (K28Cubic.c1 : ZMod 186601) ≠ 0 := by decide
theorem hpExp186601 : ¬ 186601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186629 : Nat.Prime 186629 := by norm_num
theorem hc1186629 : (K28Cubic.c1 : ZMod 186629) ≠ 0 := by decide
theorem hpExp186629 : ¬ 186629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186647 : Nat.Prime 186647 := by norm_num
theorem hc1186647 : (K28Cubic.c1 : ZMod 186647) ≠ 0 := by decide
theorem hpExp186647 : ¬ 186647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186649 : Nat.Prime 186649 := by norm_num
theorem hc1186649 : (K28Cubic.c1 : ZMod 186649) ≠ 0 := by decide
theorem hpExp186649 : ¬ 186649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186653 : Nat.Prime 186653 := by norm_num
theorem hc1186653 : (K28Cubic.c1 : ZMod 186653) ≠ 0 := by decide
theorem hpExp186653 : ¬ 186653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186671 : Nat.Prime 186671 := by norm_num
theorem hc1186671 : (K28Cubic.c1 : ZMod 186671) ≠ 0 := by decide
theorem hpExp186671 : ¬ 186671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186707 : Nat.Prime 186707 := by norm_num
theorem hc1186707 : (K28Cubic.c1 : ZMod 186707) ≠ 0 := by decide
theorem hpExp186707 : ¬ 186707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186709 : Nat.Prime 186709 := by norm_num
theorem hc1186709 : (K28Cubic.c1 : ZMod 186709) ≠ 0 := by decide
theorem hpExp186709 : ¬ 186709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186727 : Nat.Prime 186727 := by norm_num
theorem hc1186727 : (K28Cubic.c1 : ZMod 186727) ≠ 0 := by decide
theorem hpExp186727 : ¬ 186727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186733 : Nat.Prime 186733 := by norm_num
theorem hc1186733 : (K28Cubic.c1 : ZMod 186733) ≠ 0 := by decide
theorem hpExp186733 : ¬ 186733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186743 : Nat.Prime 186743 := by norm_num
theorem hc1186743 : (K28Cubic.c1 : ZMod 186743) ≠ 0 := by decide
theorem hpExp186743 : ¬ 186743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186761 : Nat.Prime 186761 := by norm_num
theorem hc1186761 : (K28Cubic.c1 : ZMod 186761) ≠ 0 := by decide
theorem hpExp186761 : ¬ 186761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186763 : Nat.Prime 186763 := by norm_num
theorem hc1186763 : (K28Cubic.c1 : ZMod 186763) ≠ 0 := by decide
theorem hpExp186763 : ¬ 186763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186773 : Nat.Prime 186773 := by norm_num
theorem hc1186773 : (K28Cubic.c1 : ZMod 186773) ≠ 0 := by decide
theorem hpExp186773 : ¬ 186773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186799 : Nat.Prime 186799 := by norm_num
theorem hc1186799 : (K28Cubic.c1 : ZMod 186799) ≠ 0 := by decide
theorem hpExp186799 : ¬ 186799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186841 : Nat.Prime 186841 := by norm_num
theorem hc1186841 : (K28Cubic.c1 : ZMod 186841) ≠ 0 := by decide
theorem hpExp186841 : ¬ 186841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186871 : Nat.Prime 186871 := by norm_num
theorem hc1186871 : (K28Cubic.c1 : ZMod 186871) ≠ 0 := by decide
theorem hpExp186871 : ¬ 186871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186877 : Nat.Prime 186877 := by norm_num
theorem hc1186877 : (K28Cubic.c1 : ZMod 186877) ≠ 0 := by decide
theorem hpExp186877 : ¬ 186877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186883 : Nat.Prime 186883 := by norm_num
theorem hc1186883 : (K28Cubic.c1 : ZMod 186883) ≠ 0 := by decide
theorem hpExp186883 : ¬ 186883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186889 : Nat.Prime 186889 := by norm_num
theorem hc1186889 : (K28Cubic.c1 : ZMod 186889) ≠ 0 := by decide
theorem hpExp186889 : ¬ 186889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186947 : Nat.Prime 186947 := by norm_num
theorem hc1186947 : (K28Cubic.c1 : ZMod 186947) ≠ 0 := by decide
theorem hpExp186947 : ¬ 186947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186959 : Nat.Prime 186959 := by norm_num
theorem hc1186959 : (K28Cubic.c1 : ZMod 186959) ≠ 0 := by decide
theorem hpExp186959 : ¬ 186959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187003 : Nat.Prime 187003 := by norm_num
theorem hc1187003 : (K28Cubic.c1 : ZMod 187003) ≠ 0 := by decide
theorem hpExp187003 : ¬ 187003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187069 : Nat.Prime 187069 := by norm_num
theorem hc1187069 : (K28Cubic.c1 : ZMod 187069) ≠ 0 := by decide
theorem hpExp187069 : ¬ 187069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187073 : Nat.Prime 187073 := by norm_num
theorem hc1187073 : (K28Cubic.c1 : ZMod 187073) ≠ 0 := by decide
theorem hpExp187073 : ¬ 187073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187111 : Nat.Prime 187111 := by norm_num
theorem hc1187111 : (K28Cubic.c1 : ZMod 187111) ≠ 0 := by decide
theorem hpExp187111 : ¬ 187111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187123 : Nat.Prime 187123 := by norm_num
theorem hc1187123 : (K28Cubic.c1 : ZMod 187123) ≠ 0 := by decide
theorem hpExp187123 : ¬ 187123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187127 : Nat.Prime 187127 := by norm_num
theorem hc1187127 : (K28Cubic.c1 : ZMod 187127) ≠ 0 := by decide
theorem hpExp187127 : ¬ 187127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187129 : Nat.Prime 187129 := by norm_num
theorem hc1187129 : (K28Cubic.c1 : ZMod 187129) ≠ 0 := by decide
theorem hpExp187129 : ¬ 187129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187133 : Nat.Prime 187133 := by norm_num
theorem hc1187133 : (K28Cubic.c1 : ZMod 187133) ≠ 0 := by decide
theorem hpExp187133 : ¬ 187133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187139 : Nat.Prime 187139 := by norm_num
theorem hc1187139 : (K28Cubic.c1 : ZMod 187139) ≠ 0 := by decide
theorem hpExp187139 : ¬ 187139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187141 : Nat.Prime 187141 := by norm_num
theorem hc1187141 : (K28Cubic.c1 : ZMod 187141) ≠ 0 := by decide
theorem hpExp187141 : ¬ 187141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187163 : Nat.Prime 187163 := by norm_num
theorem hc1187163 : (K28Cubic.c1 : ZMod 187163) ≠ 0 := by decide
theorem hpExp187163 : ¬ 187163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187171 : Nat.Prime 187171 := by norm_num
theorem hc1187171 : (K28Cubic.c1 : ZMod 187171) ≠ 0 := by decide
theorem hpExp187171 : ¬ 187171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187189 : Nat.Prime 187189 := by norm_num
theorem hc1187189 : (K28Cubic.c1 : ZMod 187189) ≠ 0 := by decide
theorem hpExp187189 : ¬ 187189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187193 : Nat.Prime 187193 := by norm_num
theorem hc1187193 : (K28Cubic.c1 : ZMod 187193) ≠ 0 := by decide
theorem hpExp187193 : ¬ 187193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187211 : Nat.Prime 187211 := by norm_num
theorem hc1187211 : (K28Cubic.c1 : ZMod 187211) ≠ 0 := by decide
theorem hpExp187211 : ¬ 187211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187223 : Nat.Prime 187223 := by norm_num
theorem hc1187223 : (K28Cubic.c1 : ZMod 187223) ≠ 0 := by decide
theorem hpExp187223 : ¬ 187223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187237 : Nat.Prime 187237 := by norm_num
theorem hc1187237 : (K28Cubic.c1 : ZMod 187237) ≠ 0 := by decide
theorem hpExp187237 : ¬ 187237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187277 : Nat.Prime 187277 := by norm_num
theorem hc1187277 : (K28Cubic.c1 : ZMod 187277) ≠ 0 := by decide
theorem hpExp187277 : ¬ 187277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187303 : Nat.Prime 187303 := by norm_num
theorem hc1187303 : (K28Cubic.c1 : ZMod 187303) ≠ 0 := by decide
theorem hpExp187303 : ¬ 187303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187339 : Nat.Prime 187339 := by norm_num
theorem hc1187339 : (K28Cubic.c1 : ZMod 187339) ≠ 0 := by decide
theorem hpExp187339 : ¬ 187339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187349 : Nat.Prime 187349 := by norm_num
theorem hc1187349 : (K28Cubic.c1 : ZMod 187349) ≠ 0 := by decide
theorem hpExp187349 : ¬ 187349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187367 : Nat.Prime 187367 := by norm_num
theorem hc1187367 : (K28Cubic.c1 : ZMod 187367) ≠ 0 := by decide
theorem hpExp187367 : ¬ 187367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187373 : Nat.Prime 187373 := by norm_num
theorem hc1187373 : (K28Cubic.c1 : ZMod 187373) ≠ 0 := by decide
theorem hpExp187373 : ¬ 187373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187387 : Nat.Prime 187387 := by norm_num
theorem hc1187387 : (K28Cubic.c1 : ZMod 187387) ≠ 0 := by decide
theorem hpExp187387 : ¬ 187387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187393 : Nat.Prime 187393 := by norm_num
theorem hc1187393 : (K28Cubic.c1 : ZMod 187393) ≠ 0 := by decide
theorem hpExp187393 : ¬ 187393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187409 : Nat.Prime 187409 := by norm_num
theorem hc1187409 : (K28Cubic.c1 : ZMod 187409) ≠ 0 := by decide
theorem hpExp187409 : ¬ 187409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187423 : Nat.Prime 187423 := by norm_num
theorem hc1187423 : (K28Cubic.c1 : ZMod 187423) ≠ 0 := by decide
theorem hpExp187423 : ¬ 187423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187441 : Nat.Prime 187441 := by norm_num
theorem hc1187441 : (K28Cubic.c1 : ZMod 187441) ≠ 0 := by decide
theorem hpExp187441 : ¬ 187441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187469 : Nat.Prime 187469 := by norm_num
theorem hc1187469 : (K28Cubic.c1 : ZMod 187469) ≠ 0 := by decide
theorem hpExp187469 : ¬ 187469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187471 : Nat.Prime 187471 := by norm_num
theorem hc1187471 : (K28Cubic.c1 : ZMod 187471) ≠ 0 := by decide
theorem hpExp187471 : ¬ 187471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187477 : Nat.Prime 187477 := by norm_num
theorem hc1187477 : (K28Cubic.c1 : ZMod 187477) ≠ 0 := by decide
theorem hpExp187477 : ¬ 187477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187513 : Nat.Prime 187513 := by norm_num
theorem hc1187513 : (K28Cubic.c1 : ZMod 187513) ≠ 0 := by decide
theorem hpExp187513 : ¬ 187513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187531 : Nat.Prime 187531 := by norm_num
theorem hc1187531 : (K28Cubic.c1 : ZMod 187531) ≠ 0 := by decide
theorem hpExp187531 : ¬ 187531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187547 : Nat.Prime 187547 := by norm_num
theorem hc1187547 : (K28Cubic.c1 : ZMod 187547) ≠ 0 := by decide
theorem hpExp187547 : ¬ 187547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187573 : Nat.Prime 187573 := by norm_num
theorem hc1187573 : (K28Cubic.c1 : ZMod 187573) ≠ 0 := by decide
theorem hpExp187573 : ¬ 187573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187631 : Nat.Prime 187631 := by norm_num
theorem hc1187631 : (K28Cubic.c1 : ZMod 187631) ≠ 0 := by decide
theorem hpExp187631 : ¬ 187631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187633 : Nat.Prime 187633 := by norm_num
theorem hc1187633 : (K28Cubic.c1 : ZMod 187633) ≠ 0 := by decide
theorem hpExp187633 : ¬ 187633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187637 : Nat.Prime 187637 := by norm_num
theorem hc1187637 : (K28Cubic.c1 : ZMod 187637) ≠ 0 := by decide
theorem hpExp187637 : ¬ 187637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187639 : Nat.Prime 187639 := by norm_num
theorem hc1187639 : (K28Cubic.c1 : ZMod 187639) ≠ 0 := by decide
theorem hpExp187639 : ¬ 187639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187651 : Nat.Prime 187651 := by norm_num
theorem hc1187651 : (K28Cubic.c1 : ZMod 187651) ≠ 0 := by decide
theorem hpExp187651 : ¬ 187651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187687 : Nat.Prime 187687 := by norm_num
theorem hc1187687 : (K28Cubic.c1 : ZMod 187687) ≠ 0 := by decide
theorem hpExp187687 : ¬ 187687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187699 : Nat.Prime 187699 := by norm_num
theorem hc1187699 : (K28Cubic.c1 : ZMod 187699) ≠ 0 := by decide
theorem hpExp187699 : ¬ 187699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187711 : Nat.Prime 187711 := by norm_num
theorem hc1187711 : (K28Cubic.c1 : ZMod 187711) ≠ 0 := by decide
theorem hpExp187711 : ¬ 187711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187751 : Nat.Prime 187751 := by norm_num
theorem hc1187751 : (K28Cubic.c1 : ZMod 187751) ≠ 0 := by decide
theorem hpExp187751 : ¬ 187751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187763 : Nat.Prime 187763 := by norm_num
theorem hc1187763 : (K28Cubic.c1 : ZMod 187763) ≠ 0 := by decide
theorem hpExp187763 : ¬ 187763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187787 : Nat.Prime 187787 := by norm_num
theorem hc1187787 : (K28Cubic.c1 : ZMod 187787) ≠ 0 := by decide
theorem hpExp187787 : ¬ 187787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187793 : Nat.Prime 187793 := by norm_num
theorem hc1187793 : (K28Cubic.c1 : ZMod 187793) ≠ 0 := by decide
theorem hpExp187793 : ¬ 187793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187871 : Nat.Prime 187871 := by norm_num
theorem hc1187871 : (K28Cubic.c1 : ZMod 187871) ≠ 0 := by decide
theorem hpExp187871 : ¬ 187871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187877 : Nat.Prime 187877 := by norm_num
theorem hc1187877 : (K28Cubic.c1 : ZMod 187877) ≠ 0 := by decide
theorem hpExp187877 : ¬ 187877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187883 : Nat.Prime 187883 := by norm_num
theorem hc1187883 : (K28Cubic.c1 : ZMod 187883) ≠ 0 := by decide
theorem hpExp187883 : ¬ 187883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187897 : Nat.Prime 187897 := by norm_num
theorem hc1187897 : (K28Cubic.c1 : ZMod 187897) ≠ 0 := by decide
theorem hpExp187897 : ¬ 187897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187907 : Nat.Prime 187907 := by norm_num
theorem hc1187907 : (K28Cubic.c1 : ZMod 187907) ≠ 0 := by decide
theorem hpExp187907 : ¬ 187907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187931 : Nat.Prime 187931 := by norm_num
theorem hc1187931 : (K28Cubic.c1 : ZMod 187931) ≠ 0 := by decide
theorem hpExp187931 : ¬ 187931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187951 : Nat.Prime 187951 := by norm_num
theorem hc1187951 : (K28Cubic.c1 : ZMod 187951) ≠ 0 := by decide
theorem hpExp187951 : ¬ 187951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187963 : Nat.Prime 187963 := by norm_num
theorem hc1187963 : (K28Cubic.c1 : ZMod 187963) ≠ 0 := by decide
theorem hpExp187963 : ¬ 187963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp187973 : Nat.Prime 187973 := by norm_num
theorem hc1187973 : (K28Cubic.c1 : ZMod 187973) ≠ 0 := by decide
theorem hpExp187973 : ¬ 187973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 187973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188011 : Nat.Prime 188011 := by norm_num
theorem hc1188011 : (K28Cubic.c1 : ZMod 188011) ≠ 0 := by decide
theorem hpExp188011 : ¬ 188011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188017 : Nat.Prime 188017 := by norm_num
theorem hc1188017 : (K28Cubic.c1 : ZMod 188017) ≠ 0 := by decide
theorem hpExp188017 : ¬ 188017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188021 : Nat.Prime 188021 := by norm_num
theorem hc1188021 : (K28Cubic.c1 : ZMod 188021) ≠ 0 := by decide
theorem hpExp188021 : ¬ 188021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188029 : Nat.Prime 188029 := by norm_num
theorem hc1188029 : (K28Cubic.c1 : ZMod 188029) ≠ 0 := by decide
theorem hpExp188029 : ¬ 188029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188137 : Nat.Prime 188137 := by norm_num
theorem hc1188137 : (K28Cubic.c1 : ZMod 188137) ≠ 0 := by decide
theorem hpExp188137 : ¬ 188137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188143 : Nat.Prime 188143 := by norm_num
theorem hc1188143 : (K28Cubic.c1 : ZMod 188143) ≠ 0 := by decide
theorem hpExp188143 : ¬ 188143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188147 : Nat.Prime 188147 := by norm_num
theorem hc1188147 : (K28Cubic.c1 : ZMod 188147) ≠ 0 := by decide
theorem hpExp188147 : ¬ 188147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188179 : Nat.Prime 188179 := by norm_num
theorem hc1188179 : (K28Cubic.c1 : ZMod 188179) ≠ 0 := by decide
theorem hpExp188179 : ¬ 188179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188189 : Nat.Prime 188189 := by norm_num
theorem hc1188189 : (K28Cubic.c1 : ZMod 188189) ≠ 0 := by decide
theorem hpExp188189 : ¬ 188189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188197 : Nat.Prime 188197 := by norm_num
theorem hc1188197 : (K28Cubic.c1 : ZMod 188197) ≠ 0 := by decide
theorem hpExp188197 : ¬ 188197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188261 : Nat.Prime 188261 := by norm_num
theorem hc1188261 : (K28Cubic.c1 : ZMod 188261) ≠ 0 := by decide
theorem hpExp188261 : ¬ 188261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188317 : Nat.Prime 188317 := by norm_num
theorem hc1188317 : (K28Cubic.c1 : ZMod 188317) ≠ 0 := by decide
theorem hpExp188317 : ¬ 188317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188323 : Nat.Prime 188323 := by norm_num
theorem hc1188323 : (K28Cubic.c1 : ZMod 188323) ≠ 0 := by decide
theorem hpExp188323 : ¬ 188323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188333 : Nat.Prime 188333 := by norm_num
theorem hc1188333 : (K28Cubic.c1 : ZMod 188333) ≠ 0 := by decide
theorem hpExp188333 : ¬ 188333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188359 : Nat.Prime 188359 := by norm_num
theorem hc1188359 : (K28Cubic.c1 : ZMod 188359) ≠ 0 := by decide
theorem hpExp188359 : ¬ 188359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188369 : Nat.Prime 188369 := by norm_num
theorem hc1188369 : (K28Cubic.c1 : ZMod 188369) ≠ 0 := by decide
theorem hpExp188369 : ¬ 188369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188401 : Nat.Prime 188401 := by norm_num
theorem hc1188401 : (K28Cubic.c1 : ZMod 188401) ≠ 0 := by decide
theorem hpExp188401 : ¬ 188401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188417 : Nat.Prime 188417 := by norm_num
theorem hc1188417 : (K28Cubic.c1 : ZMod 188417) ≠ 0 := by decide
theorem hpExp188417 : ¬ 188417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188431 : Nat.Prime 188431 := by norm_num
theorem hc1188431 : (K28Cubic.c1 : ZMod 188431) ≠ 0 := by decide
theorem hpExp188431 : ¬ 188431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188437 : Nat.Prime 188437 := by norm_num
theorem hc1188437 : (K28Cubic.c1 : ZMod 188437) ≠ 0 := by decide
theorem hpExp188437 : ¬ 188437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188443 : Nat.Prime 188443 := by norm_num
theorem hc1188443 : (K28Cubic.c1 : ZMod 188443) ≠ 0 := by decide
theorem hpExp188443 : ¬ 188443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188473 : Nat.Prime 188473 := by norm_num
theorem hc1188473 : (K28Cubic.c1 : ZMod 188473) ≠ 0 := by decide
theorem hpExp188473 : ¬ 188473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188483 : Nat.Prime 188483 := by norm_num
theorem hc1188483 : (K28Cubic.c1 : ZMod 188483) ≠ 0 := by decide
theorem hpExp188483 : ¬ 188483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188491 : Nat.Prime 188491 := by norm_num
theorem hc1188491 : (K28Cubic.c1 : ZMod 188491) ≠ 0 := by decide
theorem hpExp188491 : ¬ 188491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188527 : Nat.Prime 188527 := by norm_num
theorem hc1188527 : (K28Cubic.c1 : ZMod 188527) ≠ 0 := by decide
theorem hpExp188527 : ¬ 188527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188563 : Nat.Prime 188563 := by norm_num
theorem hc1188563 : (K28Cubic.c1 : ZMod 188563) ≠ 0 := by decide
theorem hpExp188563 : ¬ 188563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188579 : Nat.Prime 188579 := by norm_num
theorem hc1188579 : (K28Cubic.c1 : ZMod 188579) ≠ 0 := by decide
theorem hpExp188579 : ¬ 188579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188633 : Nat.Prime 188633 := by norm_num
theorem hc1188633 : (K28Cubic.c1 : ZMod 188633) ≠ 0 := by decide
theorem hpExp188633 : ¬ 188633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188653 : Nat.Prime 188653 := by norm_num
theorem hc1188653 : (K28Cubic.c1 : ZMod 188653) ≠ 0 := by decide
theorem hpExp188653 : ¬ 188653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188681 : Nat.Prime 188681 := by norm_num
theorem hc1188681 : (K28Cubic.c1 : ZMod 188681) ≠ 0 := by decide
theorem hpExp188681 : ¬ 188681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188693 : Nat.Prime 188693 := by norm_num
theorem hc1188693 : (K28Cubic.c1 : ZMod 188693) ≠ 0 := by decide
theorem hpExp188693 : ¬ 188693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188701 : Nat.Prime 188701 := by norm_num
theorem hc1188701 : (K28Cubic.c1 : ZMod 188701) ≠ 0 := by decide
theorem hpExp188701 : ¬ 188701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188707 : Nat.Prime 188707 := by norm_num
theorem hc1188707 : (K28Cubic.c1 : ZMod 188707) ≠ 0 := by decide
theorem hpExp188707 : ¬ 188707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188711 : Nat.Prime 188711 := by norm_num
theorem hc1188711 : (K28Cubic.c1 : ZMod 188711) ≠ 0 := by decide
theorem hpExp188711 : ¬ 188711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188729 : Nat.Prime 188729 := by norm_num
theorem hc1188729 : (K28Cubic.c1 : ZMod 188729) ≠ 0 := by decide
theorem hpExp188729 : ¬ 188729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188753 : Nat.Prime 188753 := by norm_num
theorem hc1188753 : (K28Cubic.c1 : ZMod 188753) ≠ 0 := by decide
theorem hpExp188753 : ¬ 188753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188767 : Nat.Prime 188767 := by norm_num
theorem hc1188767 : (K28Cubic.c1 : ZMod 188767) ≠ 0 := by decide
theorem hpExp188767 : ¬ 188767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188779 : Nat.Prime 188779 := by norm_num
theorem hc1188779 : (K28Cubic.c1 : ZMod 188779) ≠ 0 := by decide
theorem hpExp188779 : ¬ 188779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188791 : Nat.Prime 188791 := by norm_num
theorem hc1188791 : (K28Cubic.c1 : ZMod 188791) ≠ 0 := by decide
theorem hpExp188791 : ¬ 188791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188801 : Nat.Prime 188801 := by norm_num
theorem hc1188801 : (K28Cubic.c1 : ZMod 188801) ≠ 0 := by decide
theorem hpExp188801 : ¬ 188801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188827 : Nat.Prime 188827 := by norm_num
theorem hc1188827 : (K28Cubic.c1 : ZMod 188827) ≠ 0 := by decide
theorem hpExp188827 : ¬ 188827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188843 : Nat.Prime 188843 := by norm_num
theorem hc1188843 : (K28Cubic.c1 : ZMod 188843) ≠ 0 := by decide
theorem hpExp188843 : ¬ 188843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188857 : Nat.Prime 188857 := by norm_num
theorem hc1188857 : (K28Cubic.c1 : ZMod 188857) ≠ 0 := by decide
theorem hpExp188857 : ¬ 188857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188861 : Nat.Prime 188861 := by norm_num
theorem hc1188861 : (K28Cubic.c1 : ZMod 188861) ≠ 0 := by decide
theorem hpExp188861 : ¬ 188861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188869 : Nat.Prime 188869 := by norm_num
theorem hc1188869 : (K28Cubic.c1 : ZMod 188869) ≠ 0 := by decide
theorem hpExp188869 : ¬ 188869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188911 : Nat.Prime 188911 := by norm_num
theorem hc1188911 : (K28Cubic.c1 : ZMod 188911) ≠ 0 := by decide
theorem hpExp188911 : ¬ 188911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188927 : Nat.Prime 188927 := by norm_num
theorem hc1188927 : (K28Cubic.c1 : ZMod 188927) ≠ 0 := by decide
theorem hpExp188927 : ¬ 188927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188933 : Nat.Prime 188933 := by norm_num
theorem hc1188933 : (K28Cubic.c1 : ZMod 188933) ≠ 0 := by decide
theorem hpExp188933 : ¬ 188933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188939 : Nat.Prime 188939 := by norm_num
theorem hc1188939 : (K28Cubic.c1 : ZMod 188939) ≠ 0 := by decide
theorem hpExp188939 : ¬ 188939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188941 : Nat.Prime 188941 := by norm_num
theorem hc1188941 : (K28Cubic.c1 : ZMod 188941) ≠ 0 := by decide
theorem hpExp188941 : ¬ 188941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188953 : Nat.Prime 188953 := by norm_num
theorem hc1188953 : (K28Cubic.c1 : ZMod 188953) ≠ 0 := by decide
theorem hpExp188953 : ¬ 188953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188957 : Nat.Prime 188957 := by norm_num
theorem hc1188957 : (K28Cubic.c1 : ZMod 188957) ≠ 0 := by decide
theorem hpExp188957 : ¬ 188957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp188999 : Nat.Prime 188999 := by norm_num
theorem hc1188999 : (K28Cubic.c1 : ZMod 188999) ≠ 0 := by decide
theorem hpExp188999 : ¬ 188999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 188999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189011 : Nat.Prime 189011 := by norm_num
theorem hc1189011 : (K28Cubic.c1 : ZMod 189011) ≠ 0 := by decide
theorem hpExp189011 : ¬ 189011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189017 : Nat.Prime 189017 := by norm_num
theorem hc1189017 : (K28Cubic.c1 : ZMod 189017) ≠ 0 := by decide
theorem hpExp189017 : ¬ 189017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp189019 : Nat.Prime 189019 := by norm_num
theorem hc1189019 : (K28Cubic.c1 : ZMod 189019) ≠ 0 := by decide
theorem hpExp189019 : ¬ 189019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 189019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block16896

/-- Raw-root certificates 16896 through 17151; original columns are stored explicitly. -/
def cert16896 : Fin 256 → RootCert := ![
  { original := ⟨16913, by norm_num⟩, p := 186023, hp := Block16896.hp186023, r := 142945, t := 91235, hrt := by decide, hc1 := Block16896.hc1186023, hpExp := Block16896.hpExp186023, ht := by decide },
  { original := ⟨16914, by norm_num⟩, p := 186037, hp := Block16896.hp186037, r := 103543, t := 13387, hrt := by decide, hc1 := Block16896.hc1186037, hpExp := Block16896.hpExp186037, ht := by decide },
  { original := ⟨16915, by norm_num⟩, p := 186041, hp := Block16896.hp186041, r := 84230, t := 36032, hrt := by decide, hc1 := Block16896.hc1186041, hpExp := Block16896.hpExp186041, ht := by decide },
  { original := ⟨16916, by norm_num⟩, p := 186071, hp := Block16896.hp186071, r := 56945, t := 30445, hrt := by decide, hc1 := Block16896.hc1186071, hpExp := Block16896.hpExp186071, ht := by decide },
  { original := ⟨16917, by norm_num⟩, p := 186071, hp := Block16896.hp186071, r := 71047, t := 129346, hrt := by decide, hc1 := Block16896.hc1186071, hpExp := Block16896.hpExp186071, ht := by decide },
  { original := ⟨16918, by norm_num⟩, p := 186071, hp := Block16896.hp186071, r := 100908, t := 26280, hrt := by decide, hc1 := Block16896.hc1186071, hpExp := Block16896.hpExp186071, ht := by decide },
  { original := ⟨16919, by norm_num⟩, p := 186097, hp := Block16896.hp186097, r := 139295, t := 180268, hrt := by decide, hc1 := Block16896.hc1186097, hpExp := Block16896.hpExp186097, ht := by decide },
  { original := ⟨16920, by norm_num⟩, p := 186107, hp := Block16896.hp186107, r := 53571, t := 75448, hrt := by decide, hc1 := Block16896.hc1186107, hpExp := Block16896.hpExp186107, ht := by decide },
  { original := ⟨16921, by norm_num⟩, p := 186113, hp := Block16896.hp186113, r := 64392, t := 136182, hrt := by decide, hc1 := Block16896.hc1186113, hpExp := Block16896.hpExp186113, ht := by decide },
  { original := ⟨16922, by norm_num⟩, p := 186157, hp := Block16896.hp186157, r := 72492, t := 114219, hrt := by decide, hc1 := Block16896.hc1186157, hpExp := Block16896.hpExp186157, ht := by decide },
  { original := ⟨16923, by norm_num⟩, p := 186161, hp := Block16896.hp186161, r := 157754, t := 55832, hrt := by decide, hc1 := Block16896.hc1186161, hpExp := Block16896.hpExp186161, ht := by decide },
  { original := ⟨16924, by norm_num⟩, p := 186187, hp := Block16896.hp186187, r := 9108, t := 182213, hrt := by decide, hc1 := Block16896.hc1186187, hpExp := Block16896.hpExp186187, ht := by decide },
  { original := ⟨16925, by norm_num⟩, p := 186187, hp := Block16896.hp186187, r := 100909, t := 112000, hrt := by decide, hc1 := Block16896.hc1186187, hpExp := Block16896.hpExp186187, ht := by decide },
  { original := ⟨16926, by norm_num⟩, p := 186187, hp := Block16896.hp186187, r := 177074, t := 78161, hrt := by decide, hc1 := Block16896.hc1186187, hpExp := Block16896.hpExp186187, ht := by decide },
  { original := ⟨16927, by norm_num⟩, p := 186191, hp := Block16896.hp186191, r := 23143, t := 50830, hrt := by decide, hc1 := Block16896.hc1186191, hpExp := Block16896.hpExp186191, ht := by decide },
  { original := ⟨16928, by norm_num⟩, p := 186191, hp := Block16896.hp186191, r := 72618, t := 127117, hrt := by decide, hc1 := Block16896.hc1186191, hpExp := Block16896.hpExp186191, ht := by decide },
  { original := ⟨16929, by norm_num⟩, p := 186191, hp := Block16896.hp186191, r := 143497, t := 8244, hrt := by decide, hc1 := Block16896.hc1186191, hpExp := Block16896.hpExp186191, ht := by decide },
  { original := ⟨16930, by norm_num⟩, p := 186229, hp := Block16896.hp186229, r := 15076, t := 74648, hrt := by decide, hc1 := Block16896.hc1186229, hpExp := Block16896.hpExp186229, ht := by decide },
  { original := ⟨16931, by norm_num⟩, p := 186229, hp := Block16896.hp186229, r := 72452, t := 34795, hrt := by decide, hc1 := Block16896.hc1186229, hpExp := Block16896.hpExp186229, ht := by decide },
  { original := ⟨16932, by norm_num⟩, p := 186229, hp := Block16896.hp186229, r := 156026, t := 76786, hrt := by decide, hc1 := Block16896.hc1186229, hpExp := Block16896.hpExp186229, ht := by decide },
  { original := ⟨16933, by norm_num⟩, p := 186239, hp := Block16896.hp186239, r := 144131, t := 74979, hrt := by decide, hc1 := Block16896.hc1186239, hpExp := Block16896.hpExp186239, ht := by decide },
  { original := ⟨16934, by norm_num⟩, p := 186247, hp := Block16896.hp186247, r := 80654, t := 179819, hrt := by decide, hc1 := Block16896.hc1186247, hpExp := Block16896.hpExp186247, ht := by decide },
  { original := ⟨16935, by norm_num⟩, p := 186253, hp := Block16896.hp186253, r := 35748, t := 90406, hrt := by decide, hc1 := Block16896.hc1186253, hpExp := Block16896.hpExp186253, ht := by decide },
  { original := ⟨16936, by norm_num⟩, p := 186271, hp := Block16896.hp186271, r := 118828, t := 33266, hrt := by decide, hc1 := Block16896.hc1186271, hpExp := Block16896.hpExp186271, ht := by decide },
  { original := ⟨16937, by norm_num⟩, p := 186283, hp := Block16896.hp186283, r := 78931, t := 53209, hrt := by decide, hc1 := Block16896.hc1186283, hpExp := Block16896.hpExp186283, ht := by decide },
  { original := ⟨16938, by norm_num⟩, p := 186299, hp := Block16896.hp186299, r := 27939, t := 132054, hrt := by decide, hc1 := Block16896.hc1186299, hpExp := Block16896.hpExp186299, ht := by decide },
  { original := ⟨16939, by norm_num⟩, p := 186301, hp := Block16896.hp186301, r := 67535, t := 152434, hrt := by decide, hc1 := Block16896.hc1186301, hpExp := Block16896.hpExp186301, ht := by decide },
  { original := ⟨16940, by norm_num⟩, p := 186317, hp := Block16896.hp186317, r := 166645, t := 56058, hrt := by decide, hc1 := Block16896.hc1186317, hpExp := Block16896.hpExp186317, ht := by decide },
  { original := ⟨16941, by norm_num⟩, p := 186343, hp := Block16896.hp186343, r := 14783, t := 154435, hrt := by decide, hc1 := Block16896.hc1186343, hpExp := Block16896.hpExp186343, ht := by decide },
  { original := ⟨16942, by norm_num⟩, p := 186343, hp := Block16896.hp186343, r := 26467, t := 142699, hrt := by decide, hc1 := Block16896.hc1186343, hpExp := Block16896.hpExp186343, ht := by decide },
  { original := ⟨16943, by norm_num⟩, p := 186343, hp := Block16896.hp186343, r := 49557, t := 75552, hrt := by decide, hc1 := Block16896.hc1186343, hpExp := Block16896.hpExp186343, ht := by decide },
  { original := ⟨16944, by norm_num⟩, p := 186379, hp := Block16896.hp186379, r := 16379, t := 35680, hrt := by decide, hc1 := Block16896.hc1186379, hpExp := Block16896.hpExp186379, ht := by decide },
  { original := ⟨16945, by norm_num⟩, p := 186419, hp := Block16896.hp186419, r := 95559, t := 168696, hrt := by decide, hc1 := Block16896.hc1186419, hpExp := Block16896.hpExp186419, ht := by decide },
  { original := ⟨16946, by norm_num⟩, p := 186437, hp := Block16896.hp186437, r := 47785, t := 150624, hrt := by decide, hc1 := Block16896.hc1186437, hpExp := Block16896.hpExp186437, ht := by decide },
  { original := ⟨16947, by norm_num⟩, p := 186479, hp := Block16896.hp186479, r := 9808, t := 161363, hrt := by decide, hc1 := Block16896.hc1186479, hpExp := Block16896.hpExp186479, ht := by decide },
  { original := ⟨16948, by norm_num⟩, p := 186481, hp := Block16896.hp186481, r := 174255, t := 134819, hrt := by decide, hc1 := Block16896.hc1186481, hpExp := Block16896.hpExp186481, ht := by decide },
  { original := ⟨16949, by norm_num⟩, p := 186551, hp := Block16896.hp186551, r := 17510, t := 156106, hrt := by decide, hc1 := Block16896.hc1186551, hpExp := Block16896.hpExp186551, ht := by decide },
  { original := ⟨16950, by norm_num⟩, p := 186551, hp := Block16896.hp186551, r := 52421, t := 113099, hrt := by decide, hc1 := Block16896.hc1186551, hpExp := Block16896.hpExp186551, ht := by decide },
  { original := ⟨16951, by norm_num⟩, p := 186551, hp := Block16896.hp186551, r := 58160, t := 103897, hrt := by decide, hc1 := Block16896.hc1186551, hpExp := Block16896.hpExp186551, ht := by decide },
  { original := ⟨16952, by norm_num⟩, p := 186569, hp := Block16896.hp186569, r := 23637, t := 122932, hrt := by decide, hc1 := Block16896.hc1186569, hpExp := Block16896.hpExp186569, ht := by decide },
  { original := ⟨16953, by norm_num⟩, p := 186581, hp := Block16896.hp186581, r := 40136, t := 140444, hrt := by decide, hc1 := Block16896.hc1186581, hpExp := Block16896.hpExp186581, ht := by decide },
  { original := ⟨16954, by norm_num⟩, p := 186583, hp := Block16896.hp186583, r := 77645, t := 120221, hrt := by decide, hc1 := Block16896.hc1186583, hpExp := Block16896.hpExp186583, ht := by decide },
  { original := ⟨16955, by norm_num⟩, p := 186583, hp := Block16896.hp186583, r := 110793, t := 20354, hrt := by decide, hc1 := Block16896.hc1186583, hpExp := Block16896.hpExp186583, ht := by decide },
  { original := ⟨16956, by norm_num⟩, p := 186583, hp := Block16896.hp186583, r := 177145, t := 46008, hrt := by decide, hc1 := Block16896.hc1186583, hpExp := Block16896.hpExp186583, ht := by decide },
  { original := ⟨16957, by norm_num⟩, p := 186587, hp := Block16896.hp186587, r := 149122, t := 135317, hrt := by decide, hc1 := Block16896.hc1186587, hpExp := Block16896.hpExp186587, ht := by decide },
  { original := ⟨16958, by norm_num⟩, p := 186601, hp := Block16896.hp186601, r := 68549, t := 69032, hrt := by decide, hc1 := Block16896.hc1186601, hpExp := Block16896.hpExp186601, ht := by decide },
  { original := ⟨16959, by norm_num⟩, p := 186629, hp := Block16896.hp186629, r := 182239, t := 40399, hrt := by decide, hc1 := Block16896.hc1186629, hpExp := Block16896.hpExp186629, ht := by decide },
  { original := ⟨16960, by norm_num⟩, p := 186647, hp := Block16896.hp186647, r := 159342, t := 74874, hrt := by decide, hc1 := Block16896.hc1186647, hpExp := Block16896.hpExp186647, ht := by decide },
  { original := ⟨16961, by norm_num⟩, p := 186649, hp := Block16896.hp186649, r := 90199, t := 129725, hrt := by decide, hc1 := Block16896.hc1186649, hpExp := Block16896.hpExp186649, ht := by decide },
  { original := ⟨16962, by norm_num⟩, p := 186653, hp := Block16896.hp186653, r := 167292, t := 43532, hrt := by decide, hc1 := Block16896.hc1186653, hpExp := Block16896.hpExp186653, ht := by decide },
  { original := ⟨16963, by norm_num⟩, p := 186671, hp := Block16896.hp186671, r := 174783, t := 106922, hrt := by decide, hc1 := Block16896.hc1186671, hpExp := Block16896.hpExp186671, ht := by decide },
  { original := ⟨16964, by norm_num⟩, p := 186707, hp := Block16896.hp186707, r := 108964, t := 18360, hrt := by decide, hc1 := Block16896.hc1186707, hpExp := Block16896.hpExp186707, ht := by decide },
  { original := ⟨16965, by norm_num⟩, p := 186709, hp := Block16896.hp186709, r := 21671, t := 118576, hrt := by decide, hc1 := Block16896.hc1186709, hpExp := Block16896.hpExp186709, ht := by decide },
  { original := ⟨16966, by norm_num⟩, p := 186727, hp := Block16896.hp186727, r := 34412, t := 19277, hrt := by decide, hc1 := Block16896.hc1186727, hpExp := Block16896.hpExp186727, ht := by decide },
  { original := ⟨16967, by norm_num⟩, p := 186733, hp := Block16896.hp186733, r := 48821, t := 149788, hrt := by decide, hc1 := Block16896.hc1186733, hpExp := Block16896.hpExp186733, ht := by decide },
  { original := ⟨16968, by norm_num⟩, p := 186733, hp := Block16896.hp186733, r := 88442, t := 115320, hrt := by decide, hc1 := Block16896.hc1186733, hpExp := Block16896.hpExp186733, ht := by decide },
  { original := ⟨16969, by norm_num⟩, p := 186733, hp := Block16896.hp186733, r := 160058, t := 108358, hrt := by decide, hc1 := Block16896.hc1186733, hpExp := Block16896.hpExp186733, ht := by decide },
  { original := ⟨16970, by norm_num⟩, p := 186743, hp := Block16896.hp186743, r := 92662, t := 69566, hrt := by decide, hc1 := Block16896.hc1186743, hpExp := Block16896.hpExp186743, ht := by decide },
  { original := ⟨16971, by norm_num⟩, p := 186761, hp := Block16896.hp186761, r := 30786, t := 147939, hrt := by decide, hc1 := Block16896.hc1186761, hpExp := Block16896.hpExp186761, ht := by decide },
  { original := ⟨16972, by norm_num⟩, p := 186763, hp := Block16896.hp186763, r := 15516, t := 133262, hrt := by decide, hc1 := Block16896.hc1186763, hpExp := Block16896.hpExp186763, ht := by decide },
  { original := ⟨16973, by norm_num⟩, p := 186763, hp := Block16896.hp186763, r := 49740, t := 59170, hrt := by decide, hc1 := Block16896.hc1186763, hpExp := Block16896.hpExp186763, ht := by decide },
  { original := ⟨16974, by norm_num⟩, p := 186763, hp := Block16896.hp186763, r := 156329, t := 181094, hrt := by decide, hc1 := Block16896.hc1186763, hpExp := Block16896.hpExp186763, ht := by decide },
  { original := ⟨16975, by norm_num⟩, p := 186773, hp := Block16896.hp186773, r := 59895, t := 86158, hrt := by decide, hc1 := Block16896.hc1186773, hpExp := Block16896.hpExp186773, ht := by decide },
  { original := ⟨16976, by norm_num⟩, p := 186799, hp := Block16896.hp186799, r := 173589, t := 174292, hrt := by decide, hc1 := Block16896.hc1186799, hpExp := Block16896.hpExp186799, ht := by decide },
  { original := ⟨16977, by norm_num⟩, p := 186841, hp := Block16896.hp186841, r := 65350, t := 123857, hrt := by decide, hc1 := Block16896.hc1186841, hpExp := Block16896.hpExp186841, ht := by decide },
  { original := ⟨16978, by norm_num⟩, p := 186871, hp := Block16896.hp186871, r := 127636, t := 82725, hrt := by decide, hc1 := Block16896.hc1186871, hpExp := Block16896.hpExp186871, ht := by decide },
  { original := ⟨16979, by norm_num⟩, p := 186877, hp := Block16896.hp186877, r := 1705, t := 75498, hrt := by decide, hc1 := Block16896.hc1186877, hpExp := Block16896.hpExp186877, ht := by decide },
  { original := ⟨16980, by norm_num⟩, p := 186877, hp := Block16896.hp186877, r := 2024, t := 154368, hrt := by decide, hc1 := Block16896.hc1186877, hpExp := Block16896.hpExp186877, ht := by decide },
  { original := ⟨16981, by norm_num⟩, p := 186877, hp := Block16896.hp186877, r := 54891, t := 143888, hrt := by decide, hc1 := Block16896.hc1186877, hpExp := Block16896.hpExp186877, ht := by decide },
  { original := ⟨16982, by norm_num⟩, p := 186883, hp := Block16896.hp186883, r := 103362, t := 172360, hrt := by decide, hc1 := Block16896.hc1186883, hpExp := Block16896.hpExp186883, ht := by decide },
  { original := ⟨16983, by norm_num⟩, p := 186883, hp := Block16896.hp186883, r := 132266, t := 29368, hrt := by decide, hc1 := Block16896.hc1186883, hpExp := Block16896.hpExp186883, ht := by decide },
  { original := ⟨16984, by norm_num⟩, p := 186883, hp := Block16896.hp186883, r := 166056, t := 172038, hrt := by decide, hc1 := Block16896.hc1186883, hpExp := Block16896.hpExp186883, ht := by decide },
  { original := ⟨16985, by norm_num⟩, p := 186889, hp := Block16896.hp186889, r := 92555, t := 18138, hrt := by decide, hc1 := Block16896.hc1186889, hpExp := Block16896.hpExp186889, ht := by decide },
  { original := ⟨16986, by norm_num⟩, p := 186947, hp := Block16896.hp186947, r := 132310, t := 179891, hrt := by decide, hc1 := Block16896.hc1186947, hpExp := Block16896.hpExp186947, ht := by decide },
  { original := ⟨16987, by norm_num⟩, p := 186959, hp := Block16896.hp186959, r := 54241, t := 133811, hrt := by decide, hc1 := Block16896.hc1186959, hpExp := Block16896.hpExp186959, ht := by decide },
  { original := ⟨16988, by norm_num⟩, p := 186959, hp := Block16896.hp186959, r := 116104, t := 165788, hrt := by decide, hc1 := Block16896.hc1186959, hpExp := Block16896.hpExp186959, ht := by decide },
  { original := ⟨16989, by norm_num⟩, p := 186959, hp := Block16896.hp186959, r := 117459, t := 74319, hrt := by decide, hc1 := Block16896.hc1186959, hpExp := Block16896.hpExp186959, ht := by decide },
  { original := ⟨16990, by norm_num⟩, p := 187003, hp := Block16896.hp187003, r := 14255, t := 179420, hrt := by decide, hc1 := Block16896.hc1187003, hpExp := Block16896.hpExp187003, ht := by decide },
  { original := ⟨16991, by norm_num⟩, p := 187069, hp := Block16896.hp187069, r := 86966, t := 120544, hrt := by decide, hc1 := Block16896.hc1187069, hpExp := Block16896.hpExp187069, ht := by decide },
  { original := ⟨16992, by norm_num⟩, p := 187073, hp := Block16896.hp187073, r := 34448, t := 175479, hrt := by decide, hc1 := Block16896.hc1187073, hpExp := Block16896.hpExp187073, ht := by decide },
  { original := ⟨16993, by norm_num⟩, p := 187111, hp := Block16896.hp187111, r := 166675, t := 18835, hrt := by decide, hc1 := Block16896.hc1187111, hpExp := Block16896.hpExp187111, ht := by decide },
  { original := ⟨16994, by norm_num⟩, p := 187111, hp := Block16896.hp187111, r := 173346, t := 170354, hrt := by decide, hc1 := Block16896.hc1187111, hpExp := Block16896.hpExp187111, ht := by decide },
  { original := ⟨16995, by norm_num⟩, p := 187111, hp := Block16896.hp187111, r := 184300, t := 185033, hrt := by decide, hc1 := Block16896.hc1187111, hpExp := Block16896.hpExp187111, ht := by decide },
  { original := ⟨16996, by norm_num⟩, p := 187123, hp := Block16896.hp187123, r := 56773, t := 109177, hrt := by decide, hc1 := Block16896.hc1187123, hpExp := Block16896.hpExp187123, ht := by decide },
  { original := ⟨16997, by norm_num⟩, p := 187127, hp := Block16896.hp187127, r := 140637, t := 92967, hrt := by decide, hc1 := Block16896.hc1187127, hpExp := Block16896.hpExp187127, ht := by decide },
  { original := ⟨16998, by norm_num⟩, p := 187129, hp := Block16896.hp187129, r := 11261, t := 45243, hrt := by decide, hc1 := Block16896.hc1187129, hpExp := Block16896.hpExp187129, ht := by decide },
  { original := ⟨16999, by norm_num⟩, p := 187133, hp := Block16896.hp187133, r := 57050, t := 58227, hrt := by decide, hc1 := Block16896.hc1187133, hpExp := Block16896.hpExp187133, ht := by decide },
  { original := ⟨17000, by norm_num⟩, p := 187139, hp := Block16896.hp187139, r := 48027, t := 11649, hrt := by decide, hc1 := Block16896.hc1187139, hpExp := Block16896.hpExp187139, ht := by decide },
  { original := ⟨17001, by norm_num⟩, p := 187141, hp := Block16896.hp187141, r := 154793, t := 139820, hrt := by decide, hc1 := Block16896.hc1187141, hpExp := Block16896.hpExp187141, ht := by decide },
  { original := ⟨17002, by norm_num⟩, p := 187163, hp := Block16896.hp187163, r := 96037, t := 69115, hrt := by decide, hc1 := Block16896.hc1187163, hpExp := Block16896.hpExp187163, ht := by decide },
  { original := ⟨17003, by norm_num⟩, p := 187163, hp := Block16896.hp187163, r := 165125, t := 161828, hrt := by decide, hc1 := Block16896.hc1187163, hpExp := Block16896.hpExp187163, ht := by decide },
  { original := ⟨17004, by norm_num⟩, p := 187163, hp := Block16896.hp187163, r := 165697, t := 143383, hrt := by decide, hc1 := Block16896.hc1187163, hpExp := Block16896.hpExp187163, ht := by decide },
  { original := ⟨17005, by norm_num⟩, p := 187171, hp := Block16896.hp187171, r := 26827, t := 48616, hrt := by decide, hc1 := Block16896.hc1187171, hpExp := Block16896.hpExp187171, ht := by decide },
  { original := ⟨17006, by norm_num⟩, p := 187189, hp := Block16896.hp187189, r := 20447, t := 102655, hrt := by decide, hc1 := Block16896.hc1187189, hpExp := Block16896.hpExp187189, ht := by decide },
  { original := ⟨17007, by norm_num⟩, p := 187193, hp := Block16896.hp187193, r := 93466, t := 182137, hrt := by decide, hc1 := Block16896.hc1187193, hpExp := Block16896.hpExp187193, ht := by decide },
  { original := ⟨17008, by norm_num⟩, p := 187193, hp := Block16896.hp187193, r := 93910, t := 167208, hrt := by decide, hc1 := Block16896.hc1187193, hpExp := Block16896.hpExp187193, ht := by decide },
  { original := ⟨17009, by norm_num⟩, p := 187193, hp := Block16896.hp187193, r := 143717, t := 25041, hrt := by decide, hc1 := Block16896.hc1187193, hpExp := Block16896.hpExp187193, ht := by decide },
  { original := ⟨17010, by norm_num⟩, p := 187211, hp := Block16896.hp187211, r := 151648, t := 147826, hrt := by decide, hc1 := Block16896.hc1187211, hpExp := Block16896.hpExp187211, ht := by decide },
  { original := ⟨17011, by norm_num⟩, p := 187223, hp := Block16896.hp187223, r := 70704, t := 144342, hrt := by decide, hc1 := Block16896.hc1187223, hpExp := Block16896.hpExp187223, ht := by decide },
  { original := ⟨17012, by norm_num⟩, p := 187237, hp := Block16896.hp187237, r := 130208, t := 12560, hrt := by decide, hc1 := Block16896.hc1187237, hpExp := Block16896.hpExp187237, ht := by decide },
  { original := ⟨17013, by norm_num⟩, p := 187277, hp := Block16896.hp187277, r := 27184, t := 143043, hrt := by decide, hc1 := Block16896.hc1187277, hpExp := Block16896.hpExp187277, ht := by decide },
  { original := ⟨17014, by norm_num⟩, p := 187277, hp := Block16896.hp187277, r := 41275, t := 27972, hrt := by decide, hc1 := Block16896.hc1187277, hpExp := Block16896.hpExp187277, ht := by decide },
  { original := ⟨17015, by norm_num⟩, p := 187277, hp := Block16896.hp187277, r := 150553, t := 16262, hrt := by decide, hc1 := Block16896.hc1187277, hpExp := Block16896.hpExp187277, ht := by decide },
  { original := ⟨17016, by norm_num⟩, p := 187303, hp := Block16896.hp187303, r := 142546, t := 121954, hrt := by decide, hc1 := Block16896.hc1187303, hpExp := Block16896.hpExp187303, ht := by decide },
  { original := ⟨17017, by norm_num⟩, p := 187339, hp := Block16896.hp187339, r := 67138, t := 168739, hrt := by decide, hc1 := Block16896.hc1187339, hpExp := Block16896.hpExp187339, ht := by decide },
  { original := ⟨17018, by norm_num⟩, p := 187349, hp := Block16896.hp187349, r := 121827, t := 145171, hrt := by decide, hc1 := Block16896.hc1187349, hpExp := Block16896.hpExp187349, ht := by decide },
  { original := ⟨17019, by norm_num⟩, p := 187367, hp := Block16896.hp187367, r := 103126, t := 164171, hrt := by decide, hc1 := Block16896.hc1187367, hpExp := Block16896.hpExp187367, ht := by decide },
  { original := ⟨17020, by norm_num⟩, p := 187373, hp := Block16896.hp187373, r := 33888, t := 46128, hrt := by decide, hc1 := Block16896.hc1187373, hpExp := Block16896.hpExp187373, ht := by decide },
  { original := ⟨17021, by norm_num⟩, p := 187387, hp := Block16896.hp187387, r := 20757, t := 2100, hrt := by decide, hc1 := Block16896.hc1187387, hpExp := Block16896.hpExp187387, ht := by decide },
  { original := ⟨17022, by norm_num⟩, p := 187393, hp := Block16896.hp187393, r := 50325, t := 65130, hrt := by decide, hc1 := Block16896.hc1187393, hpExp := Block16896.hpExp187393, ht := by decide },
  { original := ⟨17023, by norm_num⟩, p := 187393, hp := Block16896.hp187393, r := 93243, t := 42082, hrt := by decide, hc1 := Block16896.hc1187393, hpExp := Block16896.hpExp187393, ht := by decide },
  { original := ⟨17024, by norm_num⟩, p := 187393, hp := Block16896.hp187393, r := 148826, t := 80181, hrt := by decide, hc1 := Block16896.hc1187393, hpExp := Block16896.hpExp187393, ht := by decide },
  { original := ⟨17025, by norm_num⟩, p := 187409, hp := Block16896.hp187409, r := 185926, t := 158602, hrt := by decide, hc1 := Block16896.hc1187409, hpExp := Block16896.hpExp187409, ht := by decide },
  { original := ⟨17026, by norm_num⟩, p := 187423, hp := Block16896.hp187423, r := 60427, t := 83757, hrt := by decide, hc1 := Block16896.hc1187423, hpExp := Block16896.hpExp187423, ht := by decide },
  { original := ⟨17027, by norm_num⟩, p := 187441, hp := Block16896.hp187441, r := 1201, t := 180402, hrt := by decide, hc1 := Block16896.hc1187441, hpExp := Block16896.hpExp187441, ht := by decide },
  { original := ⟨17028, by norm_num⟩, p := 187441, hp := Block16896.hp187441, r := 56911, t := 184757, hrt := by decide, hc1 := Block16896.hc1187441, hpExp := Block16896.hpExp187441, ht := by decide },
  { original := ⟨17029, by norm_num⟩, p := 187441, hp := Block16896.hp187441, r := 76388, t := 9723, hrt := by decide, hc1 := Block16896.hc1187441, hpExp := Block16896.hpExp187441, ht := by decide },
  { original := ⟨17030, by norm_num⟩, p := 187469, hp := Block16896.hp187469, r := 46469, t := 21885, hrt := by decide, hc1 := Block16896.hc1187469, hpExp := Block16896.hpExp187469, ht := by decide },
  { original := ⟨17031, by norm_num⟩, p := 187471, hp := Block16896.hp187471, r := 127035, t := 43541, hrt := by decide, hc1 := Block16896.hc1187471, hpExp := Block16896.hpExp187471, ht := by decide },
  { original := ⟨17032, by norm_num⟩, p := 187477, hp := Block16896.hp187477, r := 10045, t := 17887, hrt := by decide, hc1 := Block16896.hc1187477, hpExp := Block16896.hpExp187477, ht := by decide },
  { original := ⟨17033, by norm_num⟩, p := 187477, hp := Block16896.hp187477, r := 59110, t := 39723, hrt := by decide, hc1 := Block16896.hc1187477, hpExp := Block16896.hpExp187477, ht := by decide },
  { original := ⟨17034, by norm_num⟩, p := 187477, hp := Block16896.hp187477, r := 105093, t := 129867, hrt := by decide, hc1 := Block16896.hc1187477, hpExp := Block16896.hpExp187477, ht := by decide },
  { original := ⟨17035, by norm_num⟩, p := 187513, hp := Block16896.hp187513, r := 63121, t := 110536, hrt := by decide, hc1 := Block16896.hc1187513, hpExp := Block16896.hpExp187513, ht := by decide },
  { original := ⟨17036, by norm_num⟩, p := 187531, hp := Block16896.hp187531, r := 12666, t := 70464, hrt := by decide, hc1 := Block16896.hc1187531, hpExp := Block16896.hpExp187531, ht := by decide },
  { original := ⟨17037, by norm_num⟩, p := 187547, hp := Block16896.hp187547, r := 155695, t := 66009, hrt := by decide, hc1 := Block16896.hc1187547, hpExp := Block16896.hpExp187547, ht := by decide },
  { original := ⟨17038, by norm_num⟩, p := 187573, hp := Block16896.hp187573, r := 96569, t := 162613, hrt := by decide, hc1 := Block16896.hc1187573, hpExp := Block16896.hpExp187573, ht := by decide },
  { original := ⟨17039, by norm_num⟩, p := 187631, hp := Block16896.hp187631, r := 81585, t := 168778, hrt := by decide, hc1 := Block16896.hc1187631, hpExp := Block16896.hpExp187631, ht := by decide },
  { original := ⟨17040, by norm_num⟩, p := 187633, hp := Block16896.hp187633, r := 52372, t := 176361, hrt := by decide, hc1 := Block16896.hc1187633, hpExp := Block16896.hpExp187633, ht := by decide },
  { original := ⟨17041, by norm_num⟩, p := 187637, hp := Block16896.hp187637, r := 51450, t := 21574, hrt := by decide, hc1 := Block16896.hc1187637, hpExp := Block16896.hpExp187637, ht := by decide },
  { original := ⟨17042, by norm_num⟩, p := 187639, hp := Block16896.hp187639, r := 2185, t := 32046, hrt := by decide, hc1 := Block16896.hc1187639, hpExp := Block16896.hpExp187639, ht := by decide },
  { original := ⟨17043, by norm_num⟩, p := 187639, hp := Block16896.hp187639, r := 92923, t := 25514, hrt := by decide, hc1 := Block16896.hc1187639, hpExp := Block16896.hpExp187639, ht := by decide },
  { original := ⟨17044, by norm_num⟩, p := 187639, hp := Block16896.hp187639, r := 112937, t := 130079, hrt := by decide, hc1 := Block16896.hc1187639, hpExp := Block16896.hpExp187639, ht := by decide },
  { original := ⟨17045, by norm_num⟩, p := 187651, hp := Block16896.hp187651, r := 7417, t := 72694, hrt := by decide, hc1 := Block16896.hc1187651, hpExp := Block16896.hpExp187651, ht := by decide },
  { original := ⟨17046, by norm_num⟩, p := 187687, hp := Block16896.hp187687, r := 122293, t := 95912, hrt := by decide, hc1 := Block16896.hc1187687, hpExp := Block16896.hpExp187687, ht := by decide },
  { original := ⟨17047, by norm_num⟩, p := 187699, hp := Block16896.hp187699, r := 7381, t := 109432, hrt := by decide, hc1 := Block16896.hc1187699, hpExp := Block16896.hpExp187699, ht := by decide },
  { original := ⟨17048, by norm_num⟩, p := 187699, hp := Block16896.hp187699, r := 63770, t := 49349, hrt := by decide, hc1 := Block16896.hc1187699, hpExp := Block16896.hpExp187699, ht := by decide },
  { original := ⟨17049, by norm_num⟩, p := 187699, hp := Block16896.hp187699, r := 109352, t := 28918, hrt := by decide, hc1 := Block16896.hc1187699, hpExp := Block16896.hpExp187699, ht := by decide },
  { original := ⟨17050, by norm_num⟩, p := 187711, hp := Block16896.hp187711, r := 117493, t := 36744, hrt := by decide, hc1 := Block16896.hc1187711, hpExp := Block16896.hpExp187711, ht := by decide },
  { original := ⟨17051, by norm_num⟩, p := 187751, hp := Block16896.hp187751, r := 13754, t := 1018, hrt := by decide, hc1 := Block16896.hc1187751, hpExp := Block16896.hpExp187751, ht := by decide },
  { original := ⟨17052, by norm_num⟩, p := 187763, hp := Block16896.hp187763, r := 62376, t := 11107, hrt := by decide, hc1 := Block16896.hc1187763, hpExp := Block16896.hpExp187763, ht := by decide },
  { original := ⟨17053, by norm_num⟩, p := 187763, hp := Block16896.hp187763, r := 163779, t := 169179, hrt := by decide, hc1 := Block16896.hc1187763, hpExp := Block16896.hpExp187763, ht := by decide },
  { original := ⟨17054, by norm_num⟩, p := 187763, hp := Block16896.hp187763, r := 187067, t := 7477, hrt := by decide, hc1 := Block16896.hc1187763, hpExp := Block16896.hpExp187763, ht := by decide },
  { original := ⟨17055, by norm_num⟩, p := 187787, hp := Block16896.hp187787, r := 123140, t := 118309, hrt := by decide, hc1 := Block16896.hc1187787, hpExp := Block16896.hpExp187787, ht := by decide },
  { original := ⟨17056, by norm_num⟩, p := 187793, hp := Block16896.hp187793, r := 67089, t := 78804, hrt := by decide, hc1 := Block16896.hc1187793, hpExp := Block16896.hpExp187793, ht := by decide },
  { original := ⟨17057, by norm_num⟩, p := 187793, hp := Block16896.hp187793, r := 79300, t := 37078, hrt := by decide, hc1 := Block16896.hc1187793, hpExp := Block16896.hpExp187793, ht := by decide },
  { original := ⟨17058, by norm_num⟩, p := 187793, hp := Block16896.hp187793, r := 172265, t := 71911, hrt := by decide, hc1 := Block16896.hc1187793, hpExp := Block16896.hpExp187793, ht := by decide },
  { original := ⟨17059, by norm_num⟩, p := 187871, hp := Block16896.hp187871, r := 52995, t := 173364, hrt := by decide, hc1 := Block16896.hc1187871, hpExp := Block16896.hpExp187871, ht := by decide },
  { original := ⟨17060, by norm_num⟩, p := 187877, hp := Block16896.hp187877, r := 162719, t := 63056, hrt := by decide, hc1 := Block16896.hc1187877, hpExp := Block16896.hpExp187877, ht := by decide },
  { original := ⟨17061, by norm_num⟩, p := 187883, hp := Block16896.hp187883, r := 74749, t := 35022, hrt := by decide, hc1 := Block16896.hc1187883, hpExp := Block16896.hpExp187883, ht := by decide },
  { original := ⟨17062, by norm_num⟩, p := 187897, hp := Block16896.hp187897, r := 98265, t := 114366, hrt := by decide, hc1 := Block16896.hc1187897, hpExp := Block16896.hpExp187897, ht := by decide },
  { original := ⟨17063, by norm_num⟩, p := 187907, hp := Block16896.hp187907, r := 110320, t := 64297, hrt := by decide, hc1 := Block16896.hc1187907, hpExp := Block16896.hpExp187907, ht := by decide },
  { original := ⟨17064, by norm_num⟩, p := 187931, hp := Block16896.hp187931, r := 73512, t := 171712, hrt := by decide, hc1 := Block16896.hc1187931, hpExp := Block16896.hpExp187931, ht := by decide },
  { original := ⟨17065, by norm_num⟩, p := 187951, hp := Block16896.hp187951, r := 12609, t := 136117, hrt := by decide, hc1 := Block16896.hc1187951, hpExp := Block16896.hpExp187951, ht := by decide },
  { original := ⟨17066, by norm_num⟩, p := 187951, hp := Block16896.hp187951, r := 51371, t := 171188, hrt := by decide, hc1 := Block16896.hc1187951, hpExp := Block16896.hpExp187951, ht := by decide },
  { original := ⟨17067, by norm_num⟩, p := 187951, hp := Block16896.hp187951, r := 130441, t := 68597, hrt := by decide, hc1 := Block16896.hc1187951, hpExp := Block16896.hpExp187951, ht := by decide },
  { original := ⟨17068, by norm_num⟩, p := 187963, hp := Block16896.hp187963, r := 124183, t := 158205, hrt := by decide, hc1 := Block16896.hc1187963, hpExp := Block16896.hpExp187963, ht := by decide },
  { original := ⟨17069, by norm_num⟩, p := 187973, hp := Block16896.hp187973, r := 111693, t := 66309, hrt := by decide, hc1 := Block16896.hc1187973, hpExp := Block16896.hpExp187973, ht := by decide },
  { original := ⟨17070, by norm_num⟩, p := 188011, hp := Block16896.hp188011, r := 145049, t := 30127, hrt := by decide, hc1 := Block16896.hc1188011, hpExp := Block16896.hpExp188011, ht := by decide },
  { original := ⟨17071, by norm_num⟩, p := 188017, hp := Block16896.hp188017, r := 77371, t := 171379, hrt := by decide, hc1 := Block16896.hc1188017, hpExp := Block16896.hpExp188017, ht := by decide },
  { original := ⟨17072, by norm_num⟩, p := 188021, hp := Block16896.hp188021, r := 81176, t := 148949, hrt := by decide, hc1 := Block16896.hc1188021, hpExp := Block16896.hpExp188021, ht := by decide },
  { original := ⟨17073, by norm_num⟩, p := 188021, hp := Block16896.hp188021, r := 85872, t := 36637, hrt := by decide, hc1 := Block16896.hc1188021, hpExp := Block16896.hpExp188021, ht := by decide },
  { original := ⟨17074, by norm_num⟩, p := 188021, hp := Block16896.hp188021, r := 90369, t := 2435, hrt := by decide, hc1 := Block16896.hc1188021, hpExp := Block16896.hpExp188021, ht := by decide },
  { original := ⟨17075, by norm_num⟩, p := 188029, hp := Block16896.hp188029, r := 36702, t := 137819, hrt := by decide, hc1 := Block16896.hc1188029, hpExp := Block16896.hpExp188029, ht := by decide },
  { original := ⟨17076, by norm_num⟩, p := 188029, hp := Block16896.hp188029, r := 83531, t := 174304, hrt := by decide, hc1 := Block16896.hc1188029, hpExp := Block16896.hpExp188029, ht := by decide },
  { original := ⟨17077, by norm_num⟩, p := 188029, hp := Block16896.hp188029, r := 151076, t := 63935, hrt := by decide, hc1 := Block16896.hc1188029, hpExp := Block16896.hpExp188029, ht := by decide },
  { original := ⟨17078, by norm_num⟩, p := 188137, hp := Block16896.hp188137, r := 179820, t := 170283, hrt := by decide, hc1 := Block16896.hc1188137, hpExp := Block16896.hpExp188137, ht := by decide },
  { original := ⟨17079, by norm_num⟩, p := 188143, hp := Block16896.hp188143, r := 90787, t := 156648, hrt := by decide, hc1 := Block16896.hc1188143, hpExp := Block16896.hpExp188143, ht := by decide },
  { original := ⟨17080, by norm_num⟩, p := 188143, hp := Block16896.hp188143, r := 124495, t := 145529, hrt := by decide, hc1 := Block16896.hc1188143, hpExp := Block16896.hpExp188143, ht := by decide },
  { original := ⟨17081, by norm_num⟩, p := 188143, hp := Block16896.hp188143, r := 126047, t := 74109, hrt := by decide, hc1 := Block16896.hc1188143, hpExp := Block16896.hpExp188143, ht := by decide },
  { original := ⟨17082, by norm_num⟩, p := 188147, hp := Block16896.hp188147, r := 27036, t := 124834, hrt := by decide, hc1 := Block16896.hc1188147, hpExp := Block16896.hpExp188147, ht := by decide },
  { original := ⟨17083, by norm_num⟩, p := 188147, hp := Block16896.hp188147, r := 73832, t := 59175, hrt := by decide, hc1 := Block16896.hc1188147, hpExp := Block16896.hpExp188147, ht := by decide },
  { original := ⟨17084, by norm_num⟩, p := 188147, hp := Block16896.hp188147, r := 75078, t := 4138, hrt := by decide, hc1 := Block16896.hc1188147, hpExp := Block16896.hpExp188147, ht := by decide },
  { original := ⟨17085, by norm_num⟩, p := 188179, hp := Block16896.hp188179, r := 22589, t := 4567, hrt := by decide, hc1 := Block16896.hc1188179, hpExp := Block16896.hpExp188179, ht := by decide },
  { original := ⟨17086, by norm_num⟩, p := 188179, hp := Block16896.hp188179, r := 97202, t := 154202, hrt := by decide, hc1 := Block16896.hc1188179, hpExp := Block16896.hpExp188179, ht := by decide },
  { original := ⟨17087, by norm_num⟩, p := 188179, hp := Block16896.hp188179, r := 110638, t := 29410, hrt := by decide, hc1 := Block16896.hc1188179, hpExp := Block16896.hpExp188179, ht := by decide },
  { original := ⟨17088, by norm_num⟩, p := 188189, hp := Block16896.hp188189, r := 48903, t := 178141, hrt := by decide, hc1 := Block16896.hc1188189, hpExp := Block16896.hpExp188189, ht := by decide },
  { original := ⟨17089, by norm_num⟩, p := 188189, hp := Block16896.hp188189, r := 152663, t := 101883, hrt := by decide, hc1 := Block16896.hc1188189, hpExp := Block16896.hpExp188189, ht := by decide },
  { original := ⟨17090, by norm_num⟩, p := 188189, hp := Block16896.hp188189, r := 158577, t := 96354, hrt := by decide, hc1 := Block16896.hc1188189, hpExp := Block16896.hpExp188189, ht := by decide },
  { original := ⟨17091, by norm_num⟩, p := 188197, hp := Block16896.hp188197, r := 5774, t := 99499, hrt := by decide, hc1 := Block16896.hc1188197, hpExp := Block16896.hpExp188197, ht := by decide },
  { original := ⟨17092, by norm_num⟩, p := 188197, hp := Block16896.hp188197, r := 101579, t := 24105, hrt := by decide, hc1 := Block16896.hc1188197, hpExp := Block16896.hpExp188197, ht := by decide },
  { original := ⟨17093, by norm_num⟩, p := 188197, hp := Block16896.hp188197, r := 140901, t := 64593, hrt := by decide, hc1 := Block16896.hc1188197, hpExp := Block16896.hpExp188197, ht := by decide },
  { original := ⟨17094, by norm_num⟩, p := 188261, hp := Block16896.hp188261, r := 37411, t := 170414, hrt := by decide, hc1 := Block16896.hc1188261, hpExp := Block16896.hpExp188261, ht := by decide },
  { original := ⟨17095, by norm_num⟩, p := 188317, hp := Block16896.hp188317, r := 87036, t := 52554, hrt := by decide, hc1 := Block16896.hc1188317, hpExp := Block16896.hpExp188317, ht := by decide },
  { original := ⟨17096, by norm_num⟩, p := 188323, hp := Block16896.hp188323, r := 6793, t := 180988, hrt := by decide, hc1 := Block16896.hc1188323, hpExp := Block16896.hpExp188323, ht := by decide },
  { original := ⟨17097, by norm_num⟩, p := 188323, hp := Block16896.hp188323, r := 10888, t := 91808, hrt := by decide, hc1 := Block16896.hc1188323, hpExp := Block16896.hpExp188323, ht := by decide },
  { original := ⟨17098, by norm_num⟩, p := 188323, hp := Block16896.hp188323, r := 39160, t := 103850, hrt := by decide, hc1 := Block16896.hc1188323, hpExp := Block16896.hpExp188323, ht := by decide },
  { original := ⟨17099, by norm_num⟩, p := 188333, hp := Block16896.hp188333, r := 33517, t := 154984, hrt := by decide, hc1 := Block16896.hc1188333, hpExp := Block16896.hpExp188333, ht := by decide },
  { original := ⟨17100, by norm_num⟩, p := 188333, hp := Block16896.hp188333, r := 55923, t := 170469, hrt := by decide, hc1 := Block16896.hc1188333, hpExp := Block16896.hpExp188333, ht := by decide },
  { original := ⟨17101, by norm_num⟩, p := 188333, hp := Block16896.hp188333, r := 136548, t := 51213, hrt := by decide, hc1 := Block16896.hc1188333, hpExp := Block16896.hpExp188333, ht := by decide },
  { original := ⟨17102, by norm_num⟩, p := 188359, hp := Block16896.hp188359, r := 79160, t := 66579, hrt := by decide, hc1 := Block16896.hc1188359, hpExp := Block16896.hpExp188359, ht := by decide },
  { original := ⟨17103, by norm_num⟩, p := 188369, hp := Block16896.hp188369, r := 85080, t := 82251, hrt := by decide, hc1 := Block16896.hc1188369, hpExp := Block16896.hpExp188369, ht := by decide },
  { original := ⟨17104, by norm_num⟩, p := 188401, hp := Block16896.hp188401, r := 66094, t := 179192, hrt := by decide, hc1 := Block16896.hc1188401, hpExp := Block16896.hpExp188401, ht := by decide },
  { original := ⟨17105, by norm_num⟩, p := 188417, hp := Block16896.hp188417, r := 18717, t := 33613, hrt := by decide, hc1 := Block16896.hc1188417, hpExp := Block16896.hpExp188417, ht := by decide },
  { original := ⟨17106, by norm_num⟩, p := 188431, hp := Block16896.hp188431, r := 98064, t := 34150, hrt := by decide, hc1 := Block16896.hc1188431, hpExp := Block16896.hpExp188431, ht := by decide },
  { original := ⟨17107, by norm_num⟩, p := 188437, hp := Block16896.hp188437, r := 139829, t := 128208, hrt := by decide, hc1 := Block16896.hc1188437, hpExp := Block16896.hpExp188437, ht := by decide },
  { original := ⟨17108, by norm_num⟩, p := 188443, hp := Block16896.hp188443, r := 180714, t := 113136, hrt := by decide, hc1 := Block16896.hc1188443, hpExp := Block16896.hpExp188443, ht := by decide },
  { original := ⟨17109, by norm_num⟩, p := 188473, hp := Block16896.hp188473, r := 119982, t := 47867, hrt := by decide, hc1 := Block16896.hc1188473, hpExp := Block16896.hpExp188473, ht := by decide },
  { original := ⟨17110, by norm_num⟩, p := 188483, hp := Block16896.hp188483, r := 139366, t := 30087, hrt := by decide, hc1 := Block16896.hc1188483, hpExp := Block16896.hpExp188483, ht := by decide },
  { original := ⟨17111, by norm_num⟩, p := 188483, hp := Block16896.hp188483, r := 143754, t := 58137, hrt := by decide, hc1 := Block16896.hc1188483, hpExp := Block16896.hpExp188483, ht := by decide },
  { original := ⟨17112, by norm_num⟩, p := 188483, hp := Block16896.hp188483, r := 180971, t := 100259, hrt := by decide, hc1 := Block16896.hc1188483, hpExp := Block16896.hpExp188483, ht := by decide },
  { original := ⟨17113, by norm_num⟩, p := 188491, hp := Block16896.hp188491, r := 65266, t := 168983, hrt := by decide, hc1 := Block16896.hc1188491, hpExp := Block16896.hpExp188491, ht := by decide },
  { original := ⟨17114, by norm_num⟩, p := 188527, hp := Block16896.hp188527, r := 3125, t := 167386, hrt := by decide, hc1 := Block16896.hc1188527, hpExp := Block16896.hpExp188527, ht := by decide },
  { original := ⟨17115, by norm_num⟩, p := 188527, hp := Block16896.hp188527, r := 73762, t := 73279, hrt := by decide, hc1 := Block16896.hc1188527, hpExp := Block16896.hpExp188527, ht := by decide },
  { original := ⟨17116, by norm_num⟩, p := 188527, hp := Block16896.hp188527, r := 139964, t := 136389, hrt := by decide, hc1 := Block16896.hc1188527, hpExp := Block16896.hpExp188527, ht := by decide },
  { original := ⟨17117, by norm_num⟩, p := 188563, hp := Block16896.hp188563, r := 10968, t := 141321, hrt := by decide, hc1 := Block16896.hc1188563, hpExp := Block16896.hpExp188563, ht := by decide },
  { original := ⟨17118, by norm_num⟩, p := 188563, hp := Block16896.hp188563, r := 88301, t := 88565, hrt := by decide, hc1 := Block16896.hc1188563, hpExp := Block16896.hpExp188563, ht := by decide },
  { original := ⟨17119, by norm_num⟩, p := 188563, hp := Block16896.hp188563, r := 105548, t := 147240, hrt := by decide, hc1 := Block16896.hc1188563, hpExp := Block16896.hpExp188563, ht := by decide },
  { original := ⟨17120, by norm_num⟩, p := 188579, hp := Block16896.hp188579, r := 47934, t := 58315, hrt := by decide, hc1 := Block16896.hc1188579, hpExp := Block16896.hpExp188579, ht := by decide },
  { original := ⟨17121, by norm_num⟩, p := 188633, hp := Block16896.hp188633, r := 68440, t := 176206, hrt := by decide, hc1 := Block16896.hc1188633, hpExp := Block16896.hpExp188633, ht := by decide },
  { original := ⟨17122, by norm_num⟩, p := 188633, hp := Block16896.hp188633, r := 75678, t := 20394, hrt := by decide, hc1 := Block16896.hc1188633, hpExp := Block16896.hpExp188633, ht := by decide },
  { original := ⟨17123, by norm_num⟩, p := 188633, hp := Block16896.hp188633, r := 100189, t := 180666, hrt := by decide, hc1 := Block16896.hc1188633, hpExp := Block16896.hpExp188633, ht := by decide },
  { original := ⟨17124, by norm_num⟩, p := 188653, hp := Block16896.hp188653, r := 82207, t := 36672, hrt := by decide, hc1 := Block16896.hc1188653, hpExp := Block16896.hpExp188653, ht := by decide },
  { original := ⟨17125, by norm_num⟩, p := 188653, hp := Block16896.hp188653, r := 82261, t := 102786, hrt := by decide, hc1 := Block16896.hc1188653, hpExp := Block16896.hpExp188653, ht := by decide },
  { original := ⟨17126, by norm_num⟩, p := 188653, hp := Block16896.hp188653, r := 129419, t := 49195, hrt := by decide, hc1 := Block16896.hc1188653, hpExp := Block16896.hpExp188653, ht := by decide },
  { original := ⟨17127, by norm_num⟩, p := 188681, hp := Block16896.hp188681, r := 31245, t := 159550, hrt := by decide, hc1 := Block16896.hc1188681, hpExp := Block16896.hpExp188681, ht := by decide },
  { original := ⟨17128, by norm_num⟩, p := 188693, hp := Block16896.hp188693, r := 90785, t := 39924, hrt := by decide, hc1 := Block16896.hc1188693, hpExp := Block16896.hpExp188693, ht := by decide },
  { original := ⟨17129, by norm_num⟩, p := 188693, hp := Block16896.hp188693, r := 101027, t := 172597, hrt := by decide, hc1 := Block16896.hc1188693, hpExp := Block16896.hpExp188693, ht := by decide },
  { original := ⟨17130, by norm_num⟩, p := 188693, hp := Block16896.hp188693, r := 158934, t := 164865, hrt := by decide, hc1 := Block16896.hc1188693, hpExp := Block16896.hpExp188693, ht := by decide },
  { original := ⟨17131, by norm_num⟩, p := 188701, hp := Block16896.hp188701, r := 10521, t := 6730, hrt := by decide, hc1 := Block16896.hc1188701, hpExp := Block16896.hpExp188701, ht := by decide },
  { original := ⟨17132, by norm_num⟩, p := 188701, hp := Block16896.hp188701, r := 82513, t := 165076, hrt := by decide, hc1 := Block16896.hc1188701, hpExp := Block16896.hpExp188701, ht := by decide },
  { original := ⟨17133, by norm_num⟩, p := 188701, hp := Block16896.hp188701, r := 172099, t := 16895, hrt := by decide, hc1 := Block16896.hc1188701, hpExp := Block16896.hpExp188701, ht := by decide },
  { original := ⟨17134, by norm_num⟩, p := 188707, hp := Block16896.hp188707, r := 61302, t := 169340, hrt := by decide, hc1 := Block16896.hc1188707, hpExp := Block16896.hpExp188707, ht := by decide },
  { original := ⟨17135, by norm_num⟩, p := 188707, hp := Block16896.hp188707, r := 81020, t := 155171, hrt := by decide, hc1 := Block16896.hc1188707, hpExp := Block16896.hpExp188707, ht := by decide },
  { original := ⟨17136, by norm_num⟩, p := 188707, hp := Block16896.hp188707, r := 183038, t := 52903, hrt := by decide, hc1 := Block16896.hc1188707, hpExp := Block16896.hpExp188707, ht := by decide },
  { original := ⟨17137, by norm_num⟩, p := 188711, hp := Block16896.hp188711, r := 82757, t := 172232, hrt := by decide, hc1 := Block16896.hc1188711, hpExp := Block16896.hpExp188711, ht := by decide },
  { original := ⟨17138, by norm_num⟩, p := 188729, hp := Block16896.hp188729, r := 98993, t := 5540, hrt := by decide, hc1 := Block16896.hc1188729, hpExp := Block16896.hpExp188729, ht := by decide },
  { original := ⟨17139, by norm_num⟩, p := 188753, hp := Block16896.hp188753, r := 105827, t := 38293, hrt := by decide, hc1 := Block16896.hc1188753, hpExp := Block16896.hpExp188753, ht := by decide },
  { original := ⟨17140, by norm_num⟩, p := 188767, hp := Block16896.hp188767, r := 179093, t := 72409, hrt := by decide, hc1 := Block16896.hc1188767, hpExp := Block16896.hpExp188767, ht := by decide },
  { original := ⟨17141, by norm_num⟩, p := 188779, hp := Block16896.hp188779, r := 177165, t := 148090, hrt := by decide, hc1 := Block16896.hc1188779, hpExp := Block16896.hpExp188779, ht := by decide },
  { original := ⟨17142, by norm_num⟩, p := 188791, hp := Block16896.hp188791, r := 122089, t := 149827, hrt := by decide, hc1 := Block16896.hc1188791, hpExp := Block16896.hpExp188791, ht := by decide },
  { original := ⟨17143, by norm_num⟩, p := 188801, hp := Block16896.hp188801, r := 39726, t := 152492, hrt := by decide, hc1 := Block16896.hc1188801, hpExp := Block16896.hpExp188801, ht := by decide },
  { original := ⟨17144, by norm_num⟩, p := 188801, hp := Block16896.hp188801, r := 185140, t := 120477, hrt := by decide, hc1 := Block16896.hc1188801, hpExp := Block16896.hpExp188801, ht := by decide },
  { original := ⟨17145, by norm_num⟩, p := 188801, hp := Block16896.hp188801, r := 186921, t := 104633, hrt := by decide, hc1 := Block16896.hc1188801, hpExp := Block16896.hpExp188801, ht := by decide },
  { original := ⟨17146, by norm_num⟩, p := 188827, hp := Block16896.hp188827, r := 36465, t := 158844, hrt := by decide, hc1 := Block16896.hc1188827, hpExp := Block16896.hpExp188827, ht := by decide },
  { original := ⟨17147, by norm_num⟩, p := 188827, hp := Block16896.hp188827, r := 70186, t := 188369, hrt := by decide, hc1 := Block16896.hc1188827, hpExp := Block16896.hpExp188827, ht := by decide },
  { original := ⟨17148, by norm_num⟩, p := 188827, hp := Block16896.hp188827, r := 108981, t := 30441, hrt := by decide, hc1 := Block16896.hc1188827, hpExp := Block16896.hpExp188827, ht := by decide },
  { original := ⟨17149, by norm_num⟩, p := 188843, hp := Block16896.hp188843, r := 107910, t := 123628, hrt := by decide, hc1 := Block16896.hc1188843, hpExp := Block16896.hpExp188843, ht := by decide },
  { original := ⟨17150, by norm_num⟩, p := 188857, hp := Block16896.hp188857, r := 59579, t := 185230, hrt := by decide, hc1 := Block16896.hc1188857, hpExp := Block16896.hpExp188857, ht := by decide },
  { original := ⟨17151, by norm_num⟩, p := 188861, hp := Block16896.hp188861, r := 39453, t := 90584, hrt := by decide, hc1 := Block16896.hc1188861, hpExp := Block16896.hpExp188861, ht := by decide },
  { original := ⟨17152, by norm_num⟩, p := 188869, hp := Block16896.hp188869, r := 5195, t := 88943, hrt := by decide, hc1 := Block16896.hc1188869, hpExp := Block16896.hpExp188869, ht := by decide },
  { original := ⟨17153, by norm_num⟩, p := 188869, hp := Block16896.hp188869, r := 20555, t := 171042, hrt := by decide, hc1 := Block16896.hc1188869, hpExp := Block16896.hpExp188869, ht := by decide },
  { original := ⟨17154, by norm_num⟩, p := 188869, hp := Block16896.hp188869, r := 49926, t := 117753, hrt := by decide, hc1 := Block16896.hc1188869, hpExp := Block16896.hpExp188869, ht := by decide },
  { original := ⟨17155, by norm_num⟩, p := 188911, hp := Block16896.hp188911, r := 152768, t := 37909, hrt := by decide, hc1 := Block16896.hc1188911, hpExp := Block16896.hpExp188911, ht := by decide },
  { original := ⟨17156, by norm_num⟩, p := 188927, hp := Block16896.hp188927, r := 32953, t := 125667, hrt := by decide, hc1 := Block16896.hc1188927, hpExp := Block16896.hpExp188927, ht := by decide },
  { original := ⟨17157, by norm_num⟩, p := 188933, hp := Block16896.hp188933, r := 185234, t := 2568, hrt := by decide, hc1 := Block16896.hc1188933, hpExp := Block16896.hpExp188933, ht := by decide },
  { original := ⟨17158, by norm_num⟩, p := 188939, hp := Block16896.hp188939, r := 58940, t := 12999, hrt := by decide, hc1 := Block16896.hc1188939, hpExp := Block16896.hpExp188939, ht := by decide },
  { original := ⟨17159, by norm_num⟩, p := 188941, hp := Block16896.hp188941, r := 118168, t := 123286, hrt := by decide, hc1 := Block16896.hc1188941, hpExp := Block16896.hpExp188941, ht := by decide },
  { original := ⟨17160, by norm_num⟩, p := 188953, hp := Block16896.hp188953, r := 71168, t := 22691, hrt := by decide, hc1 := Block16896.hc1188953, hpExp := Block16896.hpExp188953, ht := by decide },
  { original := ⟨17161, by norm_num⟩, p := 188953, hp := Block16896.hp188953, r := 74864, t := 182178, hrt := by decide, hc1 := Block16896.hc1188953, hpExp := Block16896.hpExp188953, ht := by decide },
  { original := ⟨17162, by norm_num⟩, p := 188953, hp := Block16896.hp188953, r := 106714, t := 173037, hrt := by decide, hc1 := Block16896.hc1188953, hpExp := Block16896.hpExp188953, ht := by decide },
  { original := ⟨17163, by norm_num⟩, p := 188957, hp := Block16896.hp188957, r := 80015, t := 47521, hrt := by decide, hc1 := Block16896.hc1188957, hpExp := Block16896.hpExp188957, ht := by decide },
  { original := ⟨17164, by norm_num⟩, p := 188999, hp := Block16896.hp188999, r := 188144, t := 101546, hrt := by decide, hc1 := Block16896.hc1188999, hpExp := Block16896.hpExp188999, ht := by decide },
  { original := ⟨17165, by norm_num⟩, p := 189011, hp := Block16896.hp189011, r := 16162, t := 163285, hrt := by decide, hc1 := Block16896.hc1189011, hpExp := Block16896.hpExp189011, ht := by decide },
  { original := ⟨17166, by norm_num⟩, p := 189017, hp := Block16896.hp189017, r := 141280, t := 156816, hrt := by decide, hc1 := Block16896.hc1189017, hpExp := Block16896.hpExp189017, ht := by decide },
  { original := ⟨17167, by norm_num⟩, p := 189019, hp := Block16896.hp189019, r := 59165, t := 3336, hrt := by decide, hc1 := Block16896.hc1189019, hpExp := Block16896.hpExp189019, ht := by decide },
  { original := ⟨17168, by norm_num⟩, p := 189019, hp := Block16896.hp189019, r := 95305, t := 22351, hrt := by decide, hc1 := Block16896.hc1189019, hpExp := Block16896.hpExp189019, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime16896 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert16896 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert16896_original : CertSeq 16896 cert16896 := by intro i; fin_cases i <;> rfl

theorem cert16896_rawRoot (i : Fin 256) : rawEval (cert16896 i).p (cert16896 i).r = 0 := by
  exact cert_rawRoot (cert16896 i)

@[simp] theorem prime16896_absNorm (i : Fin 256) :
    (prime16896 i).asIdeal.absNorm = (cert16896 i).p := by
  simp [prime16896]

@[simp] theorem prime16896_inertiaDeg (i : Fin 256) :
    (prime16896 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime16896]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert16896_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert16896_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16896_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16896_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
