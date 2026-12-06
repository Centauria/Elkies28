import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block25856
theorem hp298187 : Nat.Prime 298187 := by norm_num
theorem hc1298187 : (K28Cubic.c1 : ZMod 298187) ≠ 0 := by decide
theorem hpExp298187 : ¬ 298187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298201 : Nat.Prime 298201 := by norm_num
theorem hc1298201 : (K28Cubic.c1 : ZMod 298201) ≠ 0 := by decide
theorem hpExp298201 : ¬ 298201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298213 : Nat.Prime 298213 := by norm_num
theorem hc1298213 : (K28Cubic.c1 : ZMod 298213) ≠ 0 := by decide
theorem hpExp298213 : ¬ 298213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298223 : Nat.Prime 298223 := by norm_num
theorem hc1298223 : (K28Cubic.c1 : ZMod 298223) ≠ 0 := by decide
theorem hpExp298223 : ¬ 298223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298237 : Nat.Prime 298237 := by norm_num
theorem hc1298237 : (K28Cubic.c1 : ZMod 298237) ≠ 0 := by decide
theorem hpExp298237 : ¬ 298237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298283 : Nat.Prime 298283 := by norm_num
theorem hc1298283 : (K28Cubic.c1 : ZMod 298283) ≠ 0 := by decide
theorem hpExp298283 : ¬ 298283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298307 : Nat.Prime 298307 := by norm_num
theorem hc1298307 : (K28Cubic.c1 : ZMod 298307) ≠ 0 := by decide
theorem hpExp298307 : ¬ 298307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298327 : Nat.Prime 298327 := by norm_num
theorem hc1298327 : (K28Cubic.c1 : ZMod 298327) ≠ 0 := by decide
theorem hpExp298327 : ¬ 298327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298339 : Nat.Prime 298339 := by norm_num
theorem hc1298339 : (K28Cubic.c1 : ZMod 298339) ≠ 0 := by decide
theorem hpExp298339 : ¬ 298339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298369 : Nat.Prime 298369 := by norm_num
theorem hc1298369 : (K28Cubic.c1 : ZMod 298369) ≠ 0 := by decide
theorem hpExp298369 : ¬ 298369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298373 : Nat.Prime 298373 := by norm_num
theorem hc1298373 : (K28Cubic.c1 : ZMod 298373) ≠ 0 := by decide
theorem hpExp298373 : ¬ 298373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298399 : Nat.Prime 298399 := by norm_num
theorem hc1298399 : (K28Cubic.c1 : ZMod 298399) ≠ 0 := by decide
theorem hpExp298399 : ¬ 298399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298409 : Nat.Prime 298409 := by norm_num
theorem hc1298409 : (K28Cubic.c1 : ZMod 298409) ≠ 0 := by decide
theorem hpExp298409 : ¬ 298409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298411 : Nat.Prime 298411 := by norm_num
theorem hc1298411 : (K28Cubic.c1 : ZMod 298411) ≠ 0 := by decide
theorem hpExp298411 : ¬ 298411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298451 : Nat.Prime 298451 := by norm_num
theorem hc1298451 : (K28Cubic.c1 : ZMod 298451) ≠ 0 := by decide
theorem hpExp298451 : ¬ 298451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298477 : Nat.Prime 298477 := by norm_num
theorem hc1298477 : (K28Cubic.c1 : ZMod 298477) ≠ 0 := by decide
theorem hpExp298477 : ¬ 298477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298483 : Nat.Prime 298483 := by norm_num
theorem hc1298483 : (K28Cubic.c1 : ZMod 298483) ≠ 0 := by decide
theorem hpExp298483 : ¬ 298483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298579 : Nat.Prime 298579 := by norm_num
theorem hc1298579 : (K28Cubic.c1 : ZMod 298579) ≠ 0 := by decide
theorem hpExp298579 : ¬ 298579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298583 : Nat.Prime 298583 := by norm_num
theorem hc1298583 : (K28Cubic.c1 : ZMod 298583) ≠ 0 := by decide
theorem hpExp298583 : ¬ 298583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298601 : Nat.Prime 298601 := by norm_num
theorem hc1298601 : (K28Cubic.c1 : ZMod 298601) ≠ 0 := by decide
theorem hpExp298601 : ¬ 298601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298607 : Nat.Prime 298607 := by norm_num
theorem hc1298607 : (K28Cubic.c1 : ZMod 298607) ≠ 0 := by decide
theorem hpExp298607 : ¬ 298607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298621 : Nat.Prime 298621 := by norm_num
theorem hc1298621 : (K28Cubic.c1 : ZMod 298621) ≠ 0 := by decide
theorem hpExp298621 : ¬ 298621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298631 : Nat.Prime 298631 := by norm_num
theorem hc1298631 : (K28Cubic.c1 : ZMod 298631) ≠ 0 := by decide
theorem hpExp298631 : ¬ 298631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298651 : Nat.Prime 298651 := by norm_num
theorem hc1298651 : (K28Cubic.c1 : ZMod 298651) ≠ 0 := by decide
theorem hpExp298651 : ¬ 298651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298679 : Nat.Prime 298679 := by norm_num
theorem hc1298679 : (K28Cubic.c1 : ZMod 298679) ≠ 0 := by decide
theorem hpExp298679 : ¬ 298679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298687 : Nat.Prime 298687 := by norm_num
theorem hc1298687 : (K28Cubic.c1 : ZMod 298687) ≠ 0 := by decide
theorem hpExp298687 : ¬ 298687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298691 : Nat.Prime 298691 := by norm_num
theorem hc1298691 : (K28Cubic.c1 : ZMod 298691) ≠ 0 := by decide
theorem hpExp298691 : ¬ 298691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298693 : Nat.Prime 298693 := by norm_num
theorem hc1298693 : (K28Cubic.c1 : ZMod 298693) ≠ 0 := by decide
theorem hpExp298693 : ¬ 298693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298723 : Nat.Prime 298723 := by norm_num
theorem hc1298723 : (K28Cubic.c1 : ZMod 298723) ≠ 0 := by decide
theorem hpExp298723 : ¬ 298723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298733 : Nat.Prime 298733 := by norm_num
theorem hc1298733 : (K28Cubic.c1 : ZMod 298733) ≠ 0 := by decide
theorem hpExp298733 : ¬ 298733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298757 : Nat.Prime 298757 := by norm_num
theorem hc1298757 : (K28Cubic.c1 : ZMod 298757) ≠ 0 := by decide
theorem hpExp298757 : ¬ 298757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298759 : Nat.Prime 298759 := by norm_num
theorem hc1298759 : (K28Cubic.c1 : ZMod 298759) ≠ 0 := by decide
theorem hpExp298759 : ¬ 298759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298777 : Nat.Prime 298777 := by norm_num
theorem hc1298777 : (K28Cubic.c1 : ZMod 298777) ≠ 0 := by decide
theorem hpExp298777 : ¬ 298777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298801 : Nat.Prime 298801 := by norm_num
theorem hc1298801 : (K28Cubic.c1 : ZMod 298801) ≠ 0 := by decide
theorem hpExp298801 : ¬ 298801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298841 : Nat.Prime 298841 := by norm_num
theorem hc1298841 : (K28Cubic.c1 : ZMod 298841) ≠ 0 := by decide
theorem hpExp298841 : ¬ 298841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298853 : Nat.Prime 298853 := by norm_num
theorem hc1298853 : (K28Cubic.c1 : ZMod 298853) ≠ 0 := by decide
theorem hpExp298853 : ¬ 298853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298861 : Nat.Prime 298861 := by norm_num
theorem hc1298861 : (K28Cubic.c1 : ZMod 298861) ≠ 0 := by decide
theorem hpExp298861 : ¬ 298861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298937 : Nat.Prime 298937 := by norm_num
theorem hc1298937 : (K28Cubic.c1 : ZMod 298937) ≠ 0 := by decide
theorem hpExp298937 : ¬ 298937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298943 : Nat.Prime 298943 := by norm_num
theorem hc1298943 : (K28Cubic.c1 : ZMod 298943) ≠ 0 := by decide
theorem hpExp298943 : ¬ 298943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298993 : Nat.Prime 298993 := by norm_num
theorem hc1298993 : (K28Cubic.c1 : ZMod 298993) ≠ 0 := by decide
theorem hpExp298993 : ¬ 298993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298999 : Nat.Prime 298999 := by norm_num
theorem hc1298999 : (K28Cubic.c1 : ZMod 298999) ≠ 0 := by decide
theorem hpExp298999 : ¬ 298999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299011 : Nat.Prime 299011 := by norm_num
theorem hc1299011 : (K28Cubic.c1 : ZMod 299011) ≠ 0 := by decide
theorem hpExp299011 : ¬ 299011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299029 : Nat.Prime 299029 := by norm_num
theorem hc1299029 : (K28Cubic.c1 : ZMod 299029) ≠ 0 := by decide
theorem hpExp299029 : ¬ 299029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299053 : Nat.Prime 299053 := by norm_num
theorem hc1299053 : (K28Cubic.c1 : ZMod 299053) ≠ 0 := by decide
theorem hpExp299053 : ¬ 299053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299059 : Nat.Prime 299059 := by norm_num
theorem hc1299059 : (K28Cubic.c1 : ZMod 299059) ≠ 0 := by decide
theorem hpExp299059 : ¬ 299059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299087 : Nat.Prime 299087 := by norm_num
theorem hc1299087 : (K28Cubic.c1 : ZMod 299087) ≠ 0 := by decide
theorem hpExp299087 : ¬ 299087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299099 : Nat.Prime 299099 := by norm_num
theorem hc1299099 : (K28Cubic.c1 : ZMod 299099) ≠ 0 := by decide
theorem hpExp299099 : ¬ 299099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299107 : Nat.Prime 299107 := by norm_num
theorem hc1299107 : (K28Cubic.c1 : ZMod 299107) ≠ 0 := by decide
theorem hpExp299107 : ¬ 299107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299147 : Nat.Prime 299147 := by norm_num
theorem hc1299147 : (K28Cubic.c1 : ZMod 299147) ≠ 0 := by decide
theorem hpExp299147 : ¬ 299147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299171 : Nat.Prime 299171 := by norm_num
theorem hc1299171 : (K28Cubic.c1 : ZMod 299171) ≠ 0 := by decide
theorem hpExp299171 : ¬ 299171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299191 : Nat.Prime 299191 := by norm_num
theorem hc1299191 : (K28Cubic.c1 : ZMod 299191) ≠ 0 := by decide
theorem hpExp299191 : ¬ 299191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299197 : Nat.Prime 299197 := by norm_num
theorem hc1299197 : (K28Cubic.c1 : ZMod 299197) ≠ 0 := by decide
theorem hpExp299197 : ¬ 299197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299261 : Nat.Prime 299261 := by norm_num
theorem hc1299261 : (K28Cubic.c1 : ZMod 299261) ≠ 0 := by decide
theorem hpExp299261 : ¬ 299261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299281 : Nat.Prime 299281 := by norm_num
theorem hc1299281 : (K28Cubic.c1 : ZMod 299281) ≠ 0 := by decide
theorem hpExp299281 : ¬ 299281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299287 : Nat.Prime 299287 := by norm_num
theorem hc1299287 : (K28Cubic.c1 : ZMod 299287) ≠ 0 := by decide
theorem hpExp299287 : ¬ 299287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299317 : Nat.Prime 299317 := by norm_num
theorem hc1299317 : (K28Cubic.c1 : ZMod 299317) ≠ 0 := by decide
theorem hpExp299317 : ¬ 299317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299329 : Nat.Prime 299329 := by norm_num
theorem hc1299329 : (K28Cubic.c1 : ZMod 299329) ≠ 0 := by decide
theorem hpExp299329 : ¬ 299329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299333 : Nat.Prime 299333 := by norm_num
theorem hc1299333 : (K28Cubic.c1 : ZMod 299333) ≠ 0 := by decide
theorem hpExp299333 : ¬ 299333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299359 : Nat.Prime 299359 := by norm_num
theorem hc1299359 : (K28Cubic.c1 : ZMod 299359) ≠ 0 := by decide
theorem hpExp299359 : ¬ 299359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299363 : Nat.Prime 299363 := by norm_num
theorem hc1299363 : (K28Cubic.c1 : ZMod 299363) ≠ 0 := by decide
theorem hpExp299363 : ¬ 299363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299371 : Nat.Prime 299371 := by norm_num
theorem hc1299371 : (K28Cubic.c1 : ZMod 299371) ≠ 0 := by decide
theorem hpExp299371 : ¬ 299371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299393 : Nat.Prime 299393 := by norm_num
theorem hc1299393 : (K28Cubic.c1 : ZMod 299393) ≠ 0 := by decide
theorem hpExp299393 : ¬ 299393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299401 : Nat.Prime 299401 := by norm_num
theorem hc1299401 : (K28Cubic.c1 : ZMod 299401) ≠ 0 := by decide
theorem hpExp299401 : ¬ 299401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299471 : Nat.Prime 299471 := by norm_num
theorem hc1299471 : (K28Cubic.c1 : ZMod 299471) ≠ 0 := by decide
theorem hpExp299471 : ¬ 299471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299473 : Nat.Prime 299473 := by norm_num
theorem hc1299473 : (K28Cubic.c1 : ZMod 299473) ≠ 0 := by decide
theorem hpExp299473 : ¬ 299473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299479 : Nat.Prime 299479 := by norm_num
theorem hc1299479 : (K28Cubic.c1 : ZMod 299479) ≠ 0 := by decide
theorem hpExp299479 : ¬ 299479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299513 : Nat.Prime 299513 := by norm_num
theorem hc1299513 : (K28Cubic.c1 : ZMod 299513) ≠ 0 := by decide
theorem hpExp299513 : ¬ 299513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299527 : Nat.Prime 299527 := by norm_num
theorem hc1299527 : (K28Cubic.c1 : ZMod 299527) ≠ 0 := by decide
theorem hpExp299527 : ¬ 299527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299653 : Nat.Prime 299653 := by norm_num
theorem hc1299653 : (K28Cubic.c1 : ZMod 299653) ≠ 0 := by decide
theorem hpExp299653 : ¬ 299653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299671 : Nat.Prime 299671 := by norm_num
theorem hc1299671 : (K28Cubic.c1 : ZMod 299671) ≠ 0 := by decide
theorem hpExp299671 : ¬ 299671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299681 : Nat.Prime 299681 := by norm_num
theorem hc1299681 : (K28Cubic.c1 : ZMod 299681) ≠ 0 := by decide
theorem hpExp299681 : ¬ 299681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299701 : Nat.Prime 299701 := by norm_num
theorem hc1299701 : (K28Cubic.c1 : ZMod 299701) ≠ 0 := by decide
theorem hpExp299701 : ¬ 299701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299723 : Nat.Prime 299723 := by norm_num
theorem hc1299723 : (K28Cubic.c1 : ZMod 299723) ≠ 0 := by decide
theorem hpExp299723 : ¬ 299723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299731 : Nat.Prime 299731 := by norm_num
theorem hc1299731 : (K28Cubic.c1 : ZMod 299731) ≠ 0 := by decide
theorem hpExp299731 : ¬ 299731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299743 : Nat.Prime 299743 := by norm_num
theorem hc1299743 : (K28Cubic.c1 : ZMod 299743) ≠ 0 := by decide
theorem hpExp299743 : ¬ 299743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299777 : Nat.Prime 299777 := by norm_num
theorem hc1299777 : (K28Cubic.c1 : ZMod 299777) ≠ 0 := by decide
theorem hpExp299777 : ¬ 299777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299807 : Nat.Prime 299807 := by norm_num
theorem hc1299807 : (K28Cubic.c1 : ZMod 299807) ≠ 0 := by decide
theorem hpExp299807 : ¬ 299807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299843 : Nat.Prime 299843 := by norm_num
theorem hc1299843 : (K28Cubic.c1 : ZMod 299843) ≠ 0 := by decide
theorem hpExp299843 : ¬ 299843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299857 : Nat.Prime 299857 := by norm_num
theorem hc1299857 : (K28Cubic.c1 : ZMod 299857) ≠ 0 := by decide
theorem hpExp299857 : ¬ 299857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299881 : Nat.Prime 299881 := by norm_num
theorem hc1299881 : (K28Cubic.c1 : ZMod 299881) ≠ 0 := by decide
theorem hpExp299881 : ¬ 299881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299903 : Nat.Prime 299903 := by norm_num
theorem hc1299903 : (K28Cubic.c1 : ZMod 299903) ≠ 0 := by decide
theorem hpExp299903 : ¬ 299903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299933 : Nat.Prime 299933 := by norm_num
theorem hc1299933 : (K28Cubic.c1 : ZMod 299933) ≠ 0 := by decide
theorem hpExp299933 : ¬ 299933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299941 : Nat.Prime 299941 := by norm_num
theorem hc1299941 : (K28Cubic.c1 : ZMod 299941) ≠ 0 := by decide
theorem hpExp299941 : ¬ 299941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp299969 : Nat.Prime 299969 := by norm_num
theorem hc1299969 : (K28Cubic.c1 : ZMod 299969) ≠ 0 := by decide
theorem hpExp299969 : ¬ 299969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 299969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300017 : Nat.Prime 300017 := by norm_num
theorem hc1300017 : (K28Cubic.c1 : ZMod 300017) ≠ 0 := by decide
theorem hpExp300017 : ¬ 300017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300023 : Nat.Prime 300023 := by norm_num
theorem hc1300023 : (K28Cubic.c1 : ZMod 300023) ≠ 0 := by decide
theorem hpExp300023 : ¬ 300023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300043 : Nat.Prime 300043 := by norm_num
theorem hc1300043 : (K28Cubic.c1 : ZMod 300043) ≠ 0 := by decide
theorem hpExp300043 : ¬ 300043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300073 : Nat.Prime 300073 := by norm_num
theorem hc1300073 : (K28Cubic.c1 : ZMod 300073) ≠ 0 := by decide
theorem hpExp300073 : ¬ 300073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300089 : Nat.Prime 300089 := by norm_num
theorem hc1300089 : (K28Cubic.c1 : ZMod 300089) ≠ 0 := by decide
theorem hpExp300089 : ¬ 300089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300109 : Nat.Prime 300109 := by norm_num
theorem hc1300109 : (K28Cubic.c1 : ZMod 300109) ≠ 0 := by decide
theorem hpExp300109 : ¬ 300109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300119 : Nat.Prime 300119 := by norm_num
theorem hc1300119 : (K28Cubic.c1 : ZMod 300119) ≠ 0 := by decide
theorem hpExp300119 : ¬ 300119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300137 : Nat.Prime 300137 := by norm_num
theorem hc1300137 : (K28Cubic.c1 : ZMod 300137) ≠ 0 := by decide
theorem hpExp300137 : ¬ 300137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300149 : Nat.Prime 300149 := by norm_num
theorem hc1300149 : (K28Cubic.c1 : ZMod 300149) ≠ 0 := by decide
theorem hpExp300149 : ¬ 300149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300151 : Nat.Prime 300151 := by norm_num
theorem hc1300151 : (K28Cubic.c1 : ZMod 300151) ≠ 0 := by decide
theorem hpExp300151 : ¬ 300151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300163 : Nat.Prime 300163 := by norm_num
theorem hc1300163 : (K28Cubic.c1 : ZMod 300163) ≠ 0 := by decide
theorem hpExp300163 : ¬ 300163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300187 : Nat.Prime 300187 := by norm_num
theorem hc1300187 : (K28Cubic.c1 : ZMod 300187) ≠ 0 := by decide
theorem hpExp300187 : ¬ 300187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300191 : Nat.Prime 300191 := by norm_num
theorem hc1300191 : (K28Cubic.c1 : ZMod 300191) ≠ 0 := by decide
theorem hpExp300191 : ¬ 300191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300221 : Nat.Prime 300221 := by norm_num
theorem hc1300221 : (K28Cubic.c1 : ZMod 300221) ≠ 0 := by decide
theorem hpExp300221 : ¬ 300221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300247 : Nat.Prime 300247 := by norm_num
theorem hc1300247 : (K28Cubic.c1 : ZMod 300247) ≠ 0 := by decide
theorem hpExp300247 : ¬ 300247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300299 : Nat.Prime 300299 := by norm_num
theorem hc1300299 : (K28Cubic.c1 : ZMod 300299) ≠ 0 := by decide
theorem hpExp300299 : ¬ 300299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300301 : Nat.Prime 300301 := by norm_num
theorem hc1300301 : (K28Cubic.c1 : ZMod 300301) ≠ 0 := by decide
theorem hpExp300301 : ¬ 300301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300319 : Nat.Prime 300319 := by norm_num
theorem hc1300319 : (K28Cubic.c1 : ZMod 300319) ≠ 0 := by decide
theorem hpExp300319 : ¬ 300319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300323 : Nat.Prime 300323 := by norm_num
theorem hc1300323 : (K28Cubic.c1 : ZMod 300323) ≠ 0 := by decide
theorem hpExp300323 : ¬ 300323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300331 : Nat.Prime 300331 := by norm_num
theorem hc1300331 : (K28Cubic.c1 : ZMod 300331) ≠ 0 := by decide
theorem hpExp300331 : ¬ 300331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300343 : Nat.Prime 300343 := by norm_num
theorem hc1300343 : (K28Cubic.c1 : ZMod 300343) ≠ 0 := by decide
theorem hpExp300343 : ¬ 300343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300347 : Nat.Prime 300347 := by norm_num
theorem hc1300347 : (K28Cubic.c1 : ZMod 300347) ≠ 0 := by decide
theorem hpExp300347 : ¬ 300347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300413 : Nat.Prime 300413 := by norm_num
theorem hc1300413 : (K28Cubic.c1 : ZMod 300413) ≠ 0 := by decide
theorem hpExp300413 : ¬ 300413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300481 : Nat.Prime 300481 := by norm_num
theorem hc1300481 : (K28Cubic.c1 : ZMod 300481) ≠ 0 := by decide
theorem hpExp300481 : ¬ 300481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300491 : Nat.Prime 300491 := by norm_num
theorem hc1300491 : (K28Cubic.c1 : ZMod 300491) ≠ 0 := by decide
theorem hpExp300491 : ¬ 300491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300497 : Nat.Prime 300497 := by norm_num
theorem hc1300497 : (K28Cubic.c1 : ZMod 300497) ≠ 0 := by decide
theorem hpExp300497 : ¬ 300497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300499 : Nat.Prime 300499 := by norm_num
theorem hc1300499 : (K28Cubic.c1 : ZMod 300499) ≠ 0 := by decide
theorem hpExp300499 : ¬ 300499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300511 : Nat.Prime 300511 := by norm_num
theorem hc1300511 : (K28Cubic.c1 : ZMod 300511) ≠ 0 := by decide
theorem hpExp300511 : ¬ 300511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300581 : Nat.Prime 300581 := by norm_num
theorem hc1300581 : (K28Cubic.c1 : ZMod 300581) ≠ 0 := by decide
theorem hpExp300581 : ¬ 300581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300593 : Nat.Prime 300593 := by norm_num
theorem hc1300593 : (K28Cubic.c1 : ZMod 300593) ≠ 0 := by decide
theorem hpExp300593 : ¬ 300593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300623 : Nat.Prime 300623 := by norm_num
theorem hc1300623 : (K28Cubic.c1 : ZMod 300623) ≠ 0 := by decide
theorem hpExp300623 : ¬ 300623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300631 : Nat.Prime 300631 := by norm_num
theorem hc1300631 : (K28Cubic.c1 : ZMod 300631) ≠ 0 := by decide
theorem hpExp300631 : ¬ 300631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300647 : Nat.Prime 300647 := by norm_num
theorem hc1300647 : (K28Cubic.c1 : ZMod 300647) ≠ 0 := by decide
theorem hpExp300647 : ¬ 300647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300649 : Nat.Prime 300649 := by norm_num
theorem hc1300649 : (K28Cubic.c1 : ZMod 300649) ≠ 0 := by decide
theorem hpExp300649 : ¬ 300649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300661 : Nat.Prime 300661 := by norm_num
theorem hc1300661 : (K28Cubic.c1 : ZMod 300661) ≠ 0 := by decide
theorem hpExp300661 : ¬ 300661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300673 : Nat.Prime 300673 := by norm_num
theorem hc1300673 : (K28Cubic.c1 : ZMod 300673) ≠ 0 := by decide
theorem hpExp300673 : ¬ 300673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300719 : Nat.Prime 300719 := by norm_num
theorem hc1300719 : (K28Cubic.c1 : ZMod 300719) ≠ 0 := by decide
theorem hpExp300719 : ¬ 300719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300721 : Nat.Prime 300721 := by norm_num
theorem hc1300721 : (K28Cubic.c1 : ZMod 300721) ≠ 0 := by decide
theorem hpExp300721 : ¬ 300721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300739 : Nat.Prime 300739 := by norm_num
theorem hc1300739 : (K28Cubic.c1 : ZMod 300739) ≠ 0 := by decide
theorem hpExp300739 : ¬ 300739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300749 : Nat.Prime 300749 := by norm_num
theorem hc1300749 : (K28Cubic.c1 : ZMod 300749) ≠ 0 := by decide
theorem hpExp300749 : ¬ 300749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300757 : Nat.Prime 300757 := by norm_num
theorem hc1300757 : (K28Cubic.c1 : ZMod 300757) ≠ 0 := by decide
theorem hpExp300757 : ¬ 300757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300761 : Nat.Prime 300761 := by norm_num
theorem hc1300761 : (K28Cubic.c1 : ZMod 300761) ≠ 0 := by decide
theorem hpExp300761 : ¬ 300761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300779 : Nat.Prime 300779 := by norm_num
theorem hc1300779 : (K28Cubic.c1 : ZMod 300779) ≠ 0 := by decide
theorem hpExp300779 : ¬ 300779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300787 : Nat.Prime 300787 := by norm_num
theorem hc1300787 : (K28Cubic.c1 : ZMod 300787) ≠ 0 := by decide
theorem hpExp300787 : ¬ 300787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300821 : Nat.Prime 300821 := by norm_num
theorem hc1300821 : (K28Cubic.c1 : ZMod 300821) ≠ 0 := by decide
theorem hpExp300821 : ¬ 300821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300857 : Nat.Prime 300857 := by norm_num
theorem hc1300857 : (K28Cubic.c1 : ZMod 300857) ≠ 0 := by decide
theorem hpExp300857 : ¬ 300857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300869 : Nat.Prime 300869 := by norm_num
theorem hc1300869 : (K28Cubic.c1 : ZMod 300869) ≠ 0 := by decide
theorem hpExp300869 : ¬ 300869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300877 : Nat.Prime 300877 := by norm_num
theorem hc1300877 : (K28Cubic.c1 : ZMod 300877) ≠ 0 := by decide
theorem hpExp300877 : ¬ 300877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300889 : Nat.Prime 300889 := by norm_num
theorem hc1300889 : (K28Cubic.c1 : ZMod 300889) ≠ 0 := by decide
theorem hpExp300889 : ¬ 300889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300929 : Nat.Prime 300929 := by norm_num
theorem hc1300929 : (K28Cubic.c1 : ZMod 300929) ≠ 0 := by decide
theorem hpExp300929 : ¬ 300929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300931 : Nat.Prime 300931 := by norm_num
theorem hc1300931 : (K28Cubic.c1 : ZMod 300931) ≠ 0 := by decide
theorem hpExp300931 : ¬ 300931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300961 : Nat.Prime 300961 := by norm_num
theorem hc1300961 : (K28Cubic.c1 : ZMod 300961) ≠ 0 := by decide
theorem hpExp300961 : ¬ 300961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300967 : Nat.Prime 300967 := by norm_num
theorem hc1300967 : (K28Cubic.c1 : ZMod 300967) ≠ 0 := by decide
theorem hpExp300967 : ¬ 300967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300973 : Nat.Prime 300973 := by norm_num
theorem hc1300973 : (K28Cubic.c1 : ZMod 300973) ≠ 0 := by decide
theorem hpExp300973 : ¬ 300973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp300997 : Nat.Prime 300997 := by norm_num
theorem hc1300997 : (K28Cubic.c1 : ZMod 300997) ≠ 0 := by decide
theorem hpExp300997 : ¬ 300997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 300997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301013 : Nat.Prime 301013 := by norm_num
theorem hc1301013 : (K28Cubic.c1 : ZMod 301013) ≠ 0 := by decide
theorem hpExp301013 : ¬ 301013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301027 : Nat.Prime 301027 := by norm_num
theorem hc1301027 : (K28Cubic.c1 : ZMod 301027) ≠ 0 := by decide
theorem hpExp301027 : ¬ 301027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301039 : Nat.Prime 301039 := by norm_num
theorem hc1301039 : (K28Cubic.c1 : ZMod 301039) ≠ 0 := by decide
theorem hpExp301039 : ¬ 301039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301057 : Nat.Prime 301057 := by norm_num
theorem hc1301057 : (K28Cubic.c1 : ZMod 301057) ≠ 0 := by decide
theorem hpExp301057 : ¬ 301057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301079 : Nat.Prime 301079 := by norm_num
theorem hc1301079 : (K28Cubic.c1 : ZMod 301079) ≠ 0 := by decide
theorem hpExp301079 : ¬ 301079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301123 : Nat.Prime 301123 := by norm_num
theorem hc1301123 : (K28Cubic.c1 : ZMod 301123) ≠ 0 := by decide
theorem hpExp301123 : ¬ 301123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301141 : Nat.Prime 301141 := by norm_num
theorem hc1301141 : (K28Cubic.c1 : ZMod 301141) ≠ 0 := by decide
theorem hpExp301141 : ¬ 301141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301153 : Nat.Prime 301153 := by norm_num
theorem hc1301153 : (K28Cubic.c1 : ZMod 301153) ≠ 0 := by decide
theorem hpExp301153 : ¬ 301153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301159 : Nat.Prime 301159 := by norm_num
theorem hc1301159 : (K28Cubic.c1 : ZMod 301159) ≠ 0 := by decide
theorem hpExp301159 : ¬ 301159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301181 : Nat.Prime 301181 := by norm_num
theorem hc1301181 : (K28Cubic.c1 : ZMod 301181) ≠ 0 := by decide
theorem hpExp301181 : ¬ 301181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301211 : Nat.Prime 301211 := by norm_num
theorem hc1301211 : (K28Cubic.c1 : ZMod 301211) ≠ 0 := by decide
theorem hpExp301211 : ¬ 301211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301237 : Nat.Prime 301237 := by norm_num
theorem hc1301237 : (K28Cubic.c1 : ZMod 301237) ≠ 0 := by decide
theorem hpExp301237 : ¬ 301237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301241 : Nat.Prime 301241 := by norm_num
theorem hc1301241 : (K28Cubic.c1 : ZMod 301241) ≠ 0 := by decide
theorem hpExp301241 : ¬ 301241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301243 : Nat.Prime 301243 := by norm_num
theorem hc1301243 : (K28Cubic.c1 : ZMod 301243) ≠ 0 := by decide
theorem hpExp301243 : ¬ 301243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301247 : Nat.Prime 301247 := by norm_num
theorem hc1301247 : (K28Cubic.c1 : ZMod 301247) ≠ 0 := by decide
theorem hpExp301247 : ¬ 301247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301267 : Nat.Prime 301267 := by norm_num
theorem hc1301267 : (K28Cubic.c1 : ZMod 301267) ≠ 0 := by decide
theorem hpExp301267 : ¬ 301267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301319 : Nat.Prime 301319 := by norm_num
theorem hc1301319 : (K28Cubic.c1 : ZMod 301319) ≠ 0 := by decide
theorem hpExp301319 : ¬ 301319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301331 : Nat.Prime 301331 := by norm_num
theorem hc1301331 : (K28Cubic.c1 : ZMod 301331) ≠ 0 := by decide
theorem hpExp301331 : ¬ 301331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301333 : Nat.Prime 301333 := by norm_num
theorem hc1301333 : (K28Cubic.c1 : ZMod 301333) ≠ 0 := by decide
theorem hpExp301333 : ¬ 301333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301361 : Nat.Prime 301361 := by norm_num
theorem hc1301361 : (K28Cubic.c1 : ZMod 301361) ≠ 0 := by decide
theorem hpExp301361 : ¬ 301361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301381 : Nat.Prime 301381 := by norm_num
theorem hc1301381 : (K28Cubic.c1 : ZMod 301381) ≠ 0 := by decide
theorem hpExp301381 : ¬ 301381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301403 : Nat.Prime 301403 := by norm_num
theorem hc1301403 : (K28Cubic.c1 : ZMod 301403) ≠ 0 := by decide
theorem hpExp301403 : ¬ 301403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301423 : Nat.Prime 301423 := by norm_num
theorem hc1301423 : (K28Cubic.c1 : ZMod 301423) ≠ 0 := by decide
theorem hpExp301423 : ¬ 301423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301447 : Nat.Prime 301447 := by norm_num
theorem hc1301447 : (K28Cubic.c1 : ZMod 301447) ≠ 0 := by decide
theorem hpExp301447 : ¬ 301447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301459 : Nat.Prime 301459 := by norm_num
theorem hc1301459 : (K28Cubic.c1 : ZMod 301459) ≠ 0 := by decide
theorem hpExp301459 : ¬ 301459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301471 : Nat.Prime 301471 := by norm_num
theorem hc1301471 : (K28Cubic.c1 : ZMod 301471) ≠ 0 := by decide
theorem hpExp301471 : ¬ 301471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301487 : Nat.Prime 301487 := by norm_num
theorem hc1301487 : (K28Cubic.c1 : ZMod 301487) ≠ 0 := by decide
theorem hpExp301487 : ¬ 301487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block25856

/-- Raw-root certificates 25856 through 26111; original columns are stored explicitly. -/
def cert25856 : Fin 256 → RootCert := ![
  { original := ⟨25873, by norm_num⟩, p := 298187, hp := Block25856.hp298187, r := 134426, t := 278474, hrt := by decide, hc1 := Block25856.hc1298187, hpExp := Block25856.hpExp298187, ht := by decide },
  { original := ⟨25874, by norm_num⟩, p := 298201, hp := Block25856.hp298201, r := 12458, t := 289622, hrt := by decide, hc1 := Block25856.hc1298201, hpExp := Block25856.hpExp298201, ht := by decide },
  { original := ⟨25875, by norm_num⟩, p := 298201, hp := Block25856.hp298201, r := 80179, t := 88645, hrt := by decide, hc1 := Block25856.hc1298201, hpExp := Block25856.hpExp298201, ht := by decide },
  { original := ⟨25876, by norm_num⟩, p := 298201, hp := Block25856.hp298201, r := 196648, t := 218135, hrt := by decide, hc1 := Block25856.hc1298201, hpExp := Block25856.hpExp298201, ht := by decide },
  { original := ⟨25877, by norm_num⟩, p := 298213, hp := Block25856.hp298213, r := 233104, t := 274568, hrt := by decide, hc1 := Block25856.hc1298213, hpExp := Block25856.hpExp298213, ht := by decide },
  { original := ⟨25878, by norm_num⟩, p := 298223, hp := Block25856.hp298223, r := 264379, t := 68144, hrt := by decide, hc1 := Block25856.hc1298223, hpExp := Block25856.hpExp298223, ht := by decide },
  { original := ⟨25879, by norm_num⟩, p := 298237, hp := Block25856.hp298237, r := 81972, t := 209875, hrt := by decide, hc1 := Block25856.hc1298237, hpExp := Block25856.hpExp298237, ht := by decide },
  { original := ⟨25880, by norm_num⟩, p := 298283, hp := Block25856.hp298283, r := 177309, t := 222827, hrt := by decide, hc1 := Block25856.hc1298283, hpExp := Block25856.hpExp298283, ht := by decide },
  { original := ⟨25881, by norm_num⟩, p := 298307, hp := Block25856.hp298307, r := 56812, t := 287374, hrt := by decide, hc1 := Block25856.hc1298307, hpExp := Block25856.hpExp298307, ht := by decide },
  { original := ⟨25882, by norm_num⟩, p := 298307, hp := Block25856.hp298307, r := 137991, t := 265565, hrt := by decide, hc1 := Block25856.hc1298307, hpExp := Block25856.hpExp298307, ht := by decide },
  { original := ⟨25883, by norm_num⟩, p := 298307, hp := Block25856.hp298307, r := 268186, t := 43675, hrt := by decide, hc1 := Block25856.hc1298307, hpExp := Block25856.hpExp298307, ht := by decide },
  { original := ⟨25884, by norm_num⟩, p := 298327, hp := Block25856.hp298327, r := 160110, t := 210155, hrt := by decide, hc1 := Block25856.hc1298327, hpExp := Block25856.hpExp298327, ht := by decide },
  { original := ⟨25885, by norm_num⟩, p := 298339, hp := Block25856.hp298339, r := 92166, t := 230506, hrt := by decide, hc1 := Block25856.hc1298339, hpExp := Block25856.hpExp298339, ht := by decide },
  { original := ⟨25886, by norm_num⟩, p := 298339, hp := Block25856.hp298339, r := 207467, t := 173714, hrt := by decide, hc1 := Block25856.hc1298339, hpExp := Block25856.hpExp298339, ht := by decide },
  { original := ⟨25887, by norm_num⟩, p := 298339, hp := Block25856.hp298339, r := 244722, t := 192458, hrt := by decide, hc1 := Block25856.hc1298339, hpExp := Block25856.hpExp298339, ht := by decide },
  { original := ⟨25888, by norm_num⟩, p := 298369, hp := Block25856.hp298369, r := 49727, t := 32155, hrt := by decide, hc1 := Block25856.hc1298369, hpExp := Block25856.hpExp298369, ht := by decide },
  { original := ⟨25889, by norm_num⟩, p := 298373, hp := Block25856.hp298373, r := 12005, t := 83509, hrt := by decide, hc1 := Block25856.hc1298373, hpExp := Block25856.hpExp298373, ht := by decide },
  { original := ⟨25890, by norm_num⟩, p := 298399, hp := Block25856.hp298399, r := 175280, t := 221982, hrt := by decide, hc1 := Block25856.hc1298399, hpExp := Block25856.hpExp298399, ht := by decide },
  { original := ⟨25891, by norm_num⟩, p := 298409, hp := Block25856.hp298409, r := 145117, t := 256648, hrt := by decide, hc1 := Block25856.hc1298409, hpExp := Block25856.hpExp298409, ht := by decide },
  { original := ⟨25892, by norm_num⟩, p := 298411, hp := Block25856.hp298411, r := 78737, t := 212022, hrt := by decide, hc1 := Block25856.hc1298411, hpExp := Block25856.hpExp298411, ht := by decide },
  { original := ⟨25893, by norm_num⟩, p := 298411, hp := Block25856.hp298411, r := 237651, t := 180650, hrt := by decide, hc1 := Block25856.hc1298411, hpExp := Block25856.hpExp298411, ht := by decide },
  { original := ⟨25894, by norm_num⟩, p := 298411, hp := Block25856.hp298411, r := 266315, t := 204150, hrt := by decide, hc1 := Block25856.hc1298411, hpExp := Block25856.hpExp298411, ht := by decide },
  { original := ⟨25895, by norm_num⟩, p := 298451, hp := Block25856.hp298451, r := 207706, t := 197973, hrt := by decide, hc1 := Block25856.hc1298451, hpExp := Block25856.hpExp298451, ht := by decide },
  { original := ⟨25896, by norm_num⟩, p := 298477, hp := Block25856.hp298477, r := 263696, t := 55646, hrt := by decide, hc1 := Block25856.hc1298477, hpExp := Block25856.hpExp298477, ht := by decide },
  { original := ⟨25897, by norm_num⟩, p := 298483, hp := Block25856.hp298483, r := 77621, t := 268677, hrt := by decide, hc1 := Block25856.hc1298483, hpExp := Block25856.hpExp298483, ht := by decide },
  { original := ⟨25898, by norm_num⟩, p := 298579, hp := Block25856.hp298579, r := 53576, t := 239501, hrt := by decide, hc1 := Block25856.hc1298579, hpExp := Block25856.hpExp298579, ht := by decide },
  { original := ⟨25899, by norm_num⟩, p := 298583, hp := Block25856.hp298583, r := 258401, t := 276990, hrt := by decide, hc1 := Block25856.hc1298583, hpExp := Block25856.hpExp298583, ht := by decide },
  { original := ⟨25900, by norm_num⟩, p := 298601, hp := Block25856.hp298601, r := 34408, t := 28881, hrt := by decide, hc1 := Block25856.hc1298601, hpExp := Block25856.hpExp298601, ht := by decide },
  { original := ⟨25901, by norm_num⟩, p := 298601, hp := Block25856.hp298601, r := 44930, t := 101430, hrt := by decide, hc1 := Block25856.hc1298601, hpExp := Block25856.hpExp298601, ht := by decide },
  { original := ⟨25902, by norm_num⟩, p := 298601, hp := Block25856.hp298601, r := 157231, t := 168290, hrt := by decide, hc1 := Block25856.hc1298601, hpExp := Block25856.hpExp298601, ht := by decide },
  { original := ⟨25903, by norm_num⟩, p := 298607, hp := Block25856.hp298607, r := 92857, t := 36826, hrt := by decide, hc1 := Block25856.hc1298607, hpExp := Block25856.hpExp298607, ht := by decide },
  { original := ⟨25904, by norm_num⟩, p := 298607, hp := Block25856.hp298607, r := 144235, t := 269960, hrt := by decide, hc1 := Block25856.hc1298607, hpExp := Block25856.hpExp298607, ht := by decide },
  { original := ⟨25905, by norm_num⟩, p := 298607, hp := Block25856.hp298607, r := 215024, t := 290428, hrt := by decide, hc1 := Block25856.hc1298607, hpExp := Block25856.hpExp298607, ht := by decide },
  { original := ⟨25906, by norm_num⟩, p := 298621, hp := Block25856.hp298621, r := 84820, t := 146601, hrt := by decide, hc1 := Block25856.hc1298621, hpExp := Block25856.hpExp298621, ht := by decide },
  { original := ⟨25907, by norm_num⟩, p := 298631, hp := Block25856.hp298631, r := 128705, t := 140400, hrt := by decide, hc1 := Block25856.hc1298631, hpExp := Block25856.hpExp298631, ht := by decide },
  { original := ⟨25908, by norm_num⟩, p := 298651, hp := Block25856.hp298651, r := 272852, t := 222615, hrt := by decide, hc1 := Block25856.hc1298651, hpExp := Block25856.hpExp298651, ht := by decide },
  { original := ⟨25909, by norm_num⟩, p := 298679, hp := Block25856.hp298679, r := 42283, t := 158285, hrt := by decide, hc1 := Block25856.hc1298679, hpExp := Block25856.hpExp298679, ht := by decide },
  { original := ⟨25910, by norm_num⟩, p := 298679, hp := Block25856.hp298679, r := 46885, t := 298677, hrt := by decide, hc1 := Block25856.hc1298679, hpExp := Block25856.hpExp298679, ht := by decide },
  { original := ⟨25911, by norm_num⟩, p := 298679, hp := Block25856.hp298679, r := 162243, t := 140396, hrt := by decide, hc1 := Block25856.hc1298679, hpExp := Block25856.hpExp298679, ht := by decide },
  { original := ⟨25912, by norm_num⟩, p := 298687, hp := Block25856.hp298687, r := 1434, t := 50193, hrt := by decide, hc1 := Block25856.hc1298687, hpExp := Block25856.hpExp298687, ht := by decide },
  { original := ⟨25913, by norm_num⟩, p := 298691, hp := Block25856.hp298691, r := 121054, t := 260030, hrt := by decide, hc1 := Block25856.hc1298691, hpExp := Block25856.hpExp298691, ht := by decide },
  { original := ⟨25914, by norm_num⟩, p := 298693, hp := Block25856.hp298693, r := 58772, t := 278681, hrt := by decide, hc1 := Block25856.hc1298693, hpExp := Block25856.hpExp298693, ht := by decide },
  { original := ⟨25915, by norm_num⟩, p := 298693, hp := Block25856.hp298693, r := 139960, t := 109785, hrt := by decide, hc1 := Block25856.hc1298693, hpExp := Block25856.hpExp298693, ht := by decide },
  { original := ⟨25916, by norm_num⟩, p := 298693, hp := Block25856.hp298693, r := 295323, t := 208920, hrt := by decide, hc1 := Block25856.hc1298693, hpExp := Block25856.hpExp298693, ht := by decide },
  { original := ⟨25917, by norm_num⟩, p := 298723, hp := Block25856.hp298723, r := 20080, t := 59758, hrt := by decide, hc1 := Block25856.hc1298723, hpExp := Block25856.hpExp298723, ht := by decide },
  { original := ⟨25918, by norm_num⟩, p := 298733, hp := Block25856.hp298733, r := 55820, t := 268274, hrt := by decide, hc1 := Block25856.hc1298733, hpExp := Block25856.hpExp298733, ht := by decide },
  { original := ⟨25919, by norm_num⟩, p := 298757, hp := Block25856.hp298757, r := 65257, t := 52712, hrt := by decide, hc1 := Block25856.hc1298757, hpExp := Block25856.hpExp298757, ht := by decide },
  { original := ⟨25920, by norm_num⟩, p := 298757, hp := Block25856.hp298757, r := 66966, t := 144734, hrt := by decide, hc1 := Block25856.hc1298757, hpExp := Block25856.hpExp298757, ht := by decide },
  { original := ⟨25921, by norm_num⟩, p := 298757, hp := Block25856.hp298757, r := 154327, t := 101311, hrt := by decide, hc1 := Block25856.hc1298757, hpExp := Block25856.hpExp298757, ht := by decide },
  { original := ⟨25922, by norm_num⟩, p := 298759, hp := Block25856.hp298759, r := 1331, t := 75338, hrt := by decide, hc1 := Block25856.hc1298759, hpExp := Block25856.hpExp298759, ht := by decide },
  { original := ⟨25923, by norm_num⟩, p := 298777, hp := Block25856.hp298777, r := 82154, t := 151852, hrt := by decide, hc1 := Block25856.hc1298777, hpExp := Block25856.hpExp298777, ht := by decide },
  { original := ⟨25924, by norm_num⟩, p := 298801, hp := Block25856.hp298801, r := 160179, t := 210715, hrt := by decide, hc1 := Block25856.hc1298801, hpExp := Block25856.hpExp298801, ht := by decide },
  { original := ⟨25925, by norm_num⟩, p := 298841, hp := Block25856.hp298841, r := 147180, t := 133770, hrt := by decide, hc1 := Block25856.hc1298841, hpExp := Block25856.hpExp298841, ht := by decide },
  { original := ⟨25926, by norm_num⟩, p := 298841, hp := Block25856.hp298841, r := 206503, t := 75432, hrt := by decide, hc1 := Block25856.hc1298841, hpExp := Block25856.hpExp298841, ht := by decide },
  { original := ⟨25927, by norm_num⟩, p := 298841, hp := Block25856.hp298841, r := 230665, t := 89639, hrt := by decide, hc1 := Block25856.hc1298841, hpExp := Block25856.hpExp298841, ht := by decide },
  { original := ⟨25928, by norm_num⟩, p := 298853, hp := Block25856.hp298853, r := 64292, t := 134073, hrt := by decide, hc1 := Block25856.hc1298853, hpExp := Block25856.hpExp298853, ht := by decide },
  { original := ⟨25929, by norm_num⟩, p := 298853, hp := Block25856.hp298853, r := 69491, t := 174705, hrt := by decide, hc1 := Block25856.hc1298853, hpExp := Block25856.hpExp298853, ht := by decide },
  { original := ⟨25930, by norm_num⟩, p := 298853, hp := Block25856.hp298853, r := 295426, t := 288928, hrt := by decide, hc1 := Block25856.hc1298853, hpExp := Block25856.hpExp298853, ht := by decide },
  { original := ⟨25931, by norm_num⟩, p := 298861, hp := Block25856.hp298861, r := 34294, t := 127855, hrt := by decide, hc1 := Block25856.hc1298861, hpExp := Block25856.hpExp298861, ht := by decide },
  { original := ⟨25932, by norm_num⟩, p := 298861, hp := Block25856.hp298861, r := 45056, t := 23858, hrt := by decide, hc1 := Block25856.hc1298861, hpExp := Block25856.hpExp298861, ht := by decide },
  { original := ⟨25933, by norm_num⟩, p := 298861, hp := Block25856.hp298861, r := 105624, t := 147148, hrt := by decide, hc1 := Block25856.hc1298861, hpExp := Block25856.hpExp298861, ht := by decide },
  { original := ⟨25934, by norm_num⟩, p := 298937, hp := Block25856.hp298937, r := 28208, t := 240017, hrt := by decide, hc1 := Block25856.hc1298937, hpExp := Block25856.hpExp298937, ht := by decide },
  { original := ⟨25935, by norm_num⟩, p := 298937, hp := Block25856.hp298937, r := 120645, t := 113062, hrt := by decide, hc1 := Block25856.hc1298937, hpExp := Block25856.hpExp298937, ht := by decide },
  { original := ⟨25936, by norm_num⟩, p := 298937, hp := Block25856.hp298937, r := 280724, t := 244795, hrt := by decide, hc1 := Block25856.hc1298937, hpExp := Block25856.hpExp298937, ht := by decide },
  { original := ⟨25937, by norm_num⟩, p := 298943, hp := Block25856.hp298943, r := 117600, t := 130565, hrt := by decide, hc1 := Block25856.hc1298943, hpExp := Block25856.hpExp298943, ht := by decide },
  { original := ⟨25938, by norm_num⟩, p := 298993, hp := Block25856.hp298993, r := 40553, t := 67582, hrt := by decide, hc1 := Block25856.hc1298993, hpExp := Block25856.hpExp298993, ht := by decide },
  { original := ⟨25939, by norm_num⟩, p := 298999, hp := Block25856.hp298999, r := 33232, t := 157748, hrt := by decide, hc1 := Block25856.hc1298999, hpExp := Block25856.hpExp298999, ht := by decide },
  { original := ⟨25940, by norm_num⟩, p := 299011, hp := Block25856.hp299011, r := 157826, t := 100681, hrt := by decide, hc1 := Block25856.hc1299011, hpExp := Block25856.hpExp299011, ht := by decide },
  { original := ⟨25941, by norm_num⟩, p := 299029, hp := Block25856.hp299029, r := 123935, t := 47421, hrt := by decide, hc1 := Block25856.hc1299029, hpExp := Block25856.hpExp299029, ht := by decide },
  { original := ⟨25942, by norm_num⟩, p := 299053, hp := Block25856.hp299053, r := 100633, t := 146482, hrt := by decide, hc1 := Block25856.hc1299053, hpExp := Block25856.hpExp299053, ht := by decide },
  { original := ⟨25943, by norm_num⟩, p := 299059, hp := Block25856.hp299059, r := 292294, t := 83452, hrt := by decide, hc1 := Block25856.hc1299059, hpExp := Block25856.hpExp299059, ht := by decide },
  { original := ⟨25944, by norm_num⟩, p := 299087, hp := Block25856.hp299087, r := 201159, t := 188311, hrt := by decide, hc1 := Block25856.hc1299087, hpExp := Block25856.hpExp299087, ht := by decide },
  { original := ⟨25945, by norm_num⟩, p := 299099, hp := Block25856.hp299099, r := 25048, t := 235412, hrt := by decide, hc1 := Block25856.hc1299099, hpExp := Block25856.hpExp299099, ht := by decide },
  { original := ⟨25946, by norm_num⟩, p := 299099, hp := Block25856.hp299099, r := 222763, t := 12492, hrt := by decide, hc1 := Block25856.hc1299099, hpExp := Block25856.hpExp299099, ht := by decide },
  { original := ⟨25947, by norm_num⟩, p := 299099, hp := Block25856.hp299099, r := 225649, t := 51195, hrt := by decide, hc1 := Block25856.hc1299099, hpExp := Block25856.hpExp299099, ht := by decide },
  { original := ⟨25948, by norm_num⟩, p := 299107, hp := Block25856.hp299107, r := 91717, t := 276182, hrt := by decide, hc1 := Block25856.hc1299107, hpExp := Block25856.hpExp299107, ht := by decide },
  { original := ⟨25949, by norm_num⟩, p := 299147, hp := Block25856.hp299147, r := 128657, t := 147632, hrt := by decide, hc1 := Block25856.hc1299147, hpExp := Block25856.hpExp299147, ht := by decide },
  { original := ⟨25950, by norm_num⟩, p := 299171, hp := Block25856.hp299171, r := 34901, t := 69434, hrt := by decide, hc1 := Block25856.hc1299171, hpExp := Block25856.hpExp299171, ht := by decide },
  { original := ⟨25951, by norm_num⟩, p := 299191, hp := Block25856.hp299191, r := 211678, t := 51559, hrt := by decide, hc1 := Block25856.hc1299191, hpExp := Block25856.hpExp299191, ht := by decide },
  { original := ⟨25952, by norm_num⟩, p := 299197, hp := Block25856.hp299197, r := 136816, t := 222281, hrt := by decide, hc1 := Block25856.hc1299197, hpExp := Block25856.hpExp299197, ht := by decide },
  { original := ⟨25953, by norm_num⟩, p := 299261, hp := Block25856.hp299261, r := 254182, t := 146426, hrt := by decide, hc1 := Block25856.hc1299261, hpExp := Block25856.hpExp299261, ht := by decide },
  { original := ⟨25954, by norm_num⟩, p := 299261, hp := Block25856.hp299261, r := 254986, t := 27881, hrt := by decide, hc1 := Block25856.hc1299261, hpExp := Block25856.hpExp299261, ht := by decide },
  { original := ⟨25955, by norm_num⟩, p := 299261, hp := Block25856.hp299261, r := 259167, t := 124954, hrt := by decide, hc1 := Block25856.hc1299261, hpExp := Block25856.hpExp299261, ht := by decide },
  { original := ⟨25956, by norm_num⟩, p := 299281, hp := Block25856.hp299281, r := 120828, t := 63547, hrt := by decide, hc1 := Block25856.hc1299281, hpExp := Block25856.hpExp299281, ht := by decide },
  { original := ⟨25957, by norm_num⟩, p := 299287, hp := Block25856.hp299287, r := 129906, t := 257914, hrt := by decide, hc1 := Block25856.hc1299287, hpExp := Block25856.hpExp299287, ht := by decide },
  { original := ⟨25958, by norm_num⟩, p := 299287, hp := Block25856.hp299287, r := 160746, t := 147495, hrt := by decide, hc1 := Block25856.hc1299287, hpExp := Block25856.hpExp299287, ht := by decide },
  { original := ⟨25959, by norm_num⟩, p := 299287, hp := Block25856.hp299287, r := 280871, t := 193165, hrt := by decide, hc1 := Block25856.hc1299287, hpExp := Block25856.hpExp299287, ht := by decide },
  { original := ⟨25960, by norm_num⟩, p := 299317, hp := Block25856.hp299317, r := 120645, t := 38160, hrt := by decide, hc1 := Block25856.hc1299317, hpExp := Block25856.hpExp299317, ht := by decide },
  { original := ⟨25961, by norm_num⟩, p := 299329, hp := Block25856.hp299329, r := 281719, t := 40321, hrt := by decide, hc1 := Block25856.hc1299329, hpExp := Block25856.hpExp299329, ht := by decide },
  { original := ⟨25962, by norm_num⟩, p := 299333, hp := Block25856.hp299333, r := 102996, t := 265318, hrt := by decide, hc1 := Block25856.hc1299333, hpExp := Block25856.hpExp299333, ht := by decide },
  { original := ⟨25963, by norm_num⟩, p := 299359, hp := Block25856.hp299359, r := 47218, t := 56584, hrt := by decide, hc1 := Block25856.hc1299359, hpExp := Block25856.hpExp299359, ht := by decide },
  { original := ⟨25964, by norm_num⟩, p := 299363, hp := Block25856.hp299363, r := 161683, t := 192996, hrt := by decide, hc1 := Block25856.hc1299363, hpExp := Block25856.hpExp299363, ht := by decide },
  { original := ⟨25965, by norm_num⟩, p := 299363, hp := Block25856.hp299363, r := 210698, t := 180924, hrt := by decide, hc1 := Block25856.hc1299363, hpExp := Block25856.hpExp299363, ht := by decide },
  { original := ⟨25966, by norm_num⟩, p := 299363, hp := Block25856.hp299363, r := 251594, t := 224806, hrt := by decide, hc1 := Block25856.hc1299363, hpExp := Block25856.hpExp299363, ht := by decide },
  { original := ⟨25967, by norm_num⟩, p := 299371, hp := Block25856.hp299371, r := 143667, t := 103955, hrt := by decide, hc1 := Block25856.hc1299371, hpExp := Block25856.hpExp299371, ht := by decide },
  { original := ⟨25968, by norm_num⟩, p := 299393, hp := Block25856.hp299393, r := 88122, t := 130670, hrt := by decide, hc1 := Block25856.hc1299393, hpExp := Block25856.hpExp299393, ht := by decide },
  { original := ⟨25969, by norm_num⟩, p := 299393, hp := Block25856.hp299393, r := 196817, t := 281024, hrt := by decide, hc1 := Block25856.hc1299393, hpExp := Block25856.hpExp299393, ht := by decide },
  { original := ⟨25970, by norm_num⟩, p := 299393, hp := Block25856.hp299393, r := 288056, t := 187092, hrt := by decide, hc1 := Block25856.hc1299393, hpExp := Block25856.hpExp299393, ht := by decide },
  { original := ⟨25971, by norm_num⟩, p := 299401, hp := Block25856.hp299401, r := 266204, t := 43658, hrt := by decide, hc1 := Block25856.hc1299401, hpExp := Block25856.hpExp299401, ht := by decide },
  { original := ⟨25972, by norm_num⟩, p := 299471, hp := Block25856.hp299471, r := 28180, t := 253455, hrt := by decide, hc1 := Block25856.hc1299471, hpExp := Block25856.hpExp299471, ht := by decide },
  { original := ⟨25973, by norm_num⟩, p := 299471, hp := Block25856.hp299471, r := 98623, t := 274354, hrt := by decide, hc1 := Block25856.hc1299471, hpExp := Block25856.hpExp299471, ht := by decide },
  { original := ⟨25974, by norm_num⟩, p := 299471, hp := Block25856.hp299471, r := 234314, t := 71133, hrt := by decide, hc1 := Block25856.hc1299471, hpExp := Block25856.hpExp299471, ht := by decide },
  { original := ⟨25975, by norm_num⟩, p := 299473, hp := Block25856.hp299473, r := 224871, t := 180489, hrt := by decide, hc1 := Block25856.hc1299473, hpExp := Block25856.hpExp299473, ht := by decide },
  { original := ⟨25976, by norm_num⟩, p := 299479, hp := Block25856.hp299479, r := 138625, t := 228504, hrt := by decide, hc1 := Block25856.hc1299479, hpExp := Block25856.hpExp299479, ht := by decide },
  { original := ⟨25977, by norm_num⟩, p := 299513, hp := Block25856.hp299513, r := 263, t := 268202, hrt := by decide, hc1 := Block25856.hc1299513, hpExp := Block25856.hpExp299513, ht := by decide },
  { original := ⟨25978, by norm_num⟩, p := 299513, hp := Block25856.hp299513, r := 119733, t := 102895, hrt := by decide, hc1 := Block25856.hc1299513, hpExp := Block25856.hpExp299513, ht := by decide },
  { original := ⟨25979, by norm_num⟩, p := 299513, hp := Block25856.hp299513, r := 161015, t := 227929, hrt := by decide, hc1 := Block25856.hc1299513, hpExp := Block25856.hpExp299513, ht := by decide },
  { original := ⟨25980, by norm_num⟩, p := 299527, hp := Block25856.hp299527, r := 75966, t := 66897, hrt := by decide, hc1 := Block25856.hc1299527, hpExp := Block25856.hpExp299527, ht := by decide },
  { original := ⟨25981, by norm_num⟩, p := 299653, hp := Block25856.hp299653, r := 16178, t := 77544, hrt := by decide, hc1 := Block25856.hc1299653, hpExp := Block25856.hpExp299653, ht := by decide },
  { original := ⟨25982, by norm_num⟩, p := 299671, hp := Block25856.hp299671, r := 256411, t := 57344, hrt := by decide, hc1 := Block25856.hc1299671, hpExp := Block25856.hpExp299671, ht := by decide },
  { original := ⟨25983, by norm_num⟩, p := 299681, hp := Block25856.hp299681, r := 75771, t := 174031, hrt := by decide, hc1 := Block25856.hc1299681, hpExp := Block25856.hpExp299681, ht := by decide },
  { original := ⟨25984, by norm_num⟩, p := 299701, hp := Block25856.hp299701, r := 286293, t := 5218, hrt := by decide, hc1 := Block25856.hc1299701, hpExp := Block25856.hpExp299701, ht := by decide },
  { original := ⟨25985, by norm_num⟩, p := 299723, hp := Block25856.hp299723, r := 12966, t := 22595, hrt := by decide, hc1 := Block25856.hc1299723, hpExp := Block25856.hpExp299723, ht := by decide },
  { original := ⟨25986, by norm_num⟩, p := 299723, hp := Block25856.hp299723, r := 55358, t := 238970, hrt := by decide, hc1 := Block25856.hc1299723, hpExp := Block25856.hpExp299723, ht := by decide },
  { original := ⟨25987, by norm_num⟩, p := 299723, hp := Block25856.hp299723, r := 213923, t := 38158, hrt := by decide, hc1 := Block25856.hc1299723, hpExp := Block25856.hpExp299723, ht := by decide },
  { original := ⟨25988, by norm_num⟩, p := 299731, hp := Block25856.hp299731, r := 119515, t := 103751, hrt := by decide, hc1 := Block25856.hc1299731, hpExp := Block25856.hpExp299731, ht := by decide },
  { original := ⟨25989, by norm_num⟩, p := 299731, hp := Block25856.hp299731, r := 174961, t := 9937, hrt := by decide, hc1 := Block25856.hc1299731, hpExp := Block25856.hpExp299731, ht := by decide },
  { original := ⟨25990, by norm_num⟩, p := 299731, hp := Block25856.hp299731, r := 177245, t := 186043, hrt := by decide, hc1 := Block25856.hc1299731, hpExp := Block25856.hpExp299731, ht := by decide },
  { original := ⟨25991, by norm_num⟩, p := 299743, hp := Block25856.hp299743, r := 93588, t := 57563, hrt := by decide, hc1 := Block25856.hc1299743, hpExp := Block25856.hpExp299743, ht := by decide },
  { original := ⟨25992, by norm_num⟩, p := 299743, hp := Block25856.hp299743, r := 105663, t := 17372, hrt := by decide, hc1 := Block25856.hc1299743, hpExp := Block25856.hpExp299743, ht := by decide },
  { original := ⟨25993, by norm_num⟩, p := 299743, hp := Block25856.hp299743, r := 178770, t := 224808, hrt := by decide, hc1 := Block25856.hc1299743, hpExp := Block25856.hpExp299743, ht := by decide },
  { original := ⟨25994, by norm_num⟩, p := 299777, hp := Block25856.hp299777, r := 183794, t := 278055, hrt := by decide, hc1 := Block25856.hc1299777, hpExp := Block25856.hpExp299777, ht := by decide },
  { original := ⟨25995, by norm_num⟩, p := 299777, hp := Block25856.hp299777, r := 273119, t := 123484, hrt := by decide, hc1 := Block25856.hc1299777, hpExp := Block25856.hpExp299777, ht := by decide },
  { original := ⟨25996, by norm_num⟩, p := 299777, hp := Block25856.hp299777, r := 283163, t := 198015, hrt := by decide, hc1 := Block25856.hc1299777, hpExp := Block25856.hpExp299777, ht := by decide },
  { original := ⟨25997, by norm_num⟩, p := 299807, hp := Block25856.hp299807, r := 203280, t := 179064, hrt := by decide, hc1 := Block25856.hc1299807, hpExp := Block25856.hpExp299807, ht := by decide },
  { original := ⟨25998, by norm_num⟩, p := 299807, hp := Block25856.hp299807, r := 245559, t := 287727, hrt := by decide, hc1 := Block25856.hc1299807, hpExp := Block25856.hpExp299807, ht := by decide },
  { original := ⟨25999, by norm_num⟩, p := 299807, hp := Block25856.hp299807, r := 277438, t := 132823, hrt := by decide, hc1 := Block25856.hc1299807, hpExp := Block25856.hpExp299807, ht := by decide },
  { original := ⟨26000, by norm_num⟩, p := 299843, hp := Block25856.hp299843, r := 156654, t := 4483, hrt := by decide, hc1 := Block25856.hc1299843, hpExp := Block25856.hpExp299843, ht := by decide },
  { original := ⟨26001, by norm_num⟩, p := 299857, hp := Block25856.hp299857, r := 12845, t := 196797, hrt := by decide, hc1 := Block25856.hc1299857, hpExp := Block25856.hpExp299857, ht := by decide },
  { original := ⟨26002, by norm_num⟩, p := 299857, hp := Block25856.hp299857, r := 144294, t := 161897, hrt := by decide, hc1 := Block25856.hc1299857, hpExp := Block25856.hpExp299857, ht := by decide },
  { original := ⟨26003, by norm_num⟩, p := 299857, hp := Block25856.hp299857, r := 219264, t := 241020, hrt := by decide, hc1 := Block25856.hc1299857, hpExp := Block25856.hpExp299857, ht := by decide },
  { original := ⟨26004, by norm_num⟩, p := 299881, hp := Block25856.hp299881, r := 55384, t := 271886, hrt := by decide, hc1 := Block25856.hc1299881, hpExp := Block25856.hpExp299881, ht := by decide },
  { original := ⟨26005, by norm_num⟩, p := 299903, hp := Block25856.hp299903, r := 92427, t := 103903, hrt := by decide, hc1 := Block25856.hc1299903, hpExp := Block25856.hpExp299903, ht := by decide },
  { original := ⟨26006, by norm_num⟩, p := 299933, hp := Block25856.hp299933, r := 123509, t := 270116, hrt := by decide, hc1 := Block25856.hc1299933, hpExp := Block25856.hpExp299933, ht := by decide },
  { original := ⟨26007, by norm_num⟩, p := 299941, hp := Block25856.hp299941, r := 88029, t := 254119, hrt := by decide, hc1 := Block25856.hc1299941, hpExp := Block25856.hpExp299941, ht := by decide },
  { original := ⟨26008, by norm_num⟩, p := 299941, hp := Block25856.hp299941, r := 192510, t := 20090, hrt := by decide, hc1 := Block25856.hc1299941, hpExp := Block25856.hpExp299941, ht := by decide },
  { original := ⟨26009, by norm_num⟩, p := 299941, hp := Block25856.hp299941, r := 200243, t := 25732, hrt := by decide, hc1 := Block25856.hc1299941, hpExp := Block25856.hpExp299941, ht := by decide },
  { original := ⟨26010, by norm_num⟩, p := 299969, hp := Block25856.hp299969, r := 181146, t := 140881, hrt := by decide, hc1 := Block25856.hc1299969, hpExp := Block25856.hpExp299969, ht := by decide },
  { original := ⟨26011, by norm_num⟩, p := 300017, hp := Block25856.hp300017, r := 53001, t := 261318, hrt := by decide, hc1 := Block25856.hc1300017, hpExp := Block25856.hpExp300017, ht := by decide },
  { original := ⟨26012, by norm_num⟩, p := 300017, hp := Block25856.hp300017, r := 176880, t := 246932, hrt := by decide, hc1 := Block25856.hc1300017, hpExp := Block25856.hpExp300017, ht := by decide },
  { original := ⟨26013, by norm_num⟩, p := 300017, hp := Block25856.hp300017, r := 177498, t := 91784, hrt := by decide, hc1 := Block25856.hc1300017, hpExp := Block25856.hpExp300017, ht := by decide },
  { original := ⟨26014, by norm_num⟩, p := 300023, hp := Block25856.hp300023, r := 287791, t := 138102, hrt := by decide, hc1 := Block25856.hc1300023, hpExp := Block25856.hpExp300023, ht := by decide },
  { original := ⟨26015, by norm_num⟩, p := 300043, hp := Block25856.hp300043, r := 111870, t := 127111, hrt := by decide, hc1 := Block25856.hc1300043, hpExp := Block25856.hpExp300043, ht := by decide },
  { original := ⟨26016, by norm_num⟩, p := 300073, hp := Block25856.hp300073, r := 51419, t := 16958, hrt := by decide, hc1 := Block25856.hc1300073, hpExp := Block25856.hpExp300073, ht := by decide },
  { original := ⟨26017, by norm_num⟩, p := 300073, hp := Block25856.hp300073, r := 71424, t := 150722, hrt := by decide, hc1 := Block25856.hc1300073, hpExp := Block25856.hpExp300073, ht := by decide },
  { original := ⟨26018, by norm_num⟩, p := 300073, hp := Block25856.hp300073, r := 189940, t := 132393, hrt := by decide, hc1 := Block25856.hc1300073, hpExp := Block25856.hpExp300073, ht := by decide },
  { original := ⟨26019, by norm_num⟩, p := 300089, hp := Block25856.hp300089, r := 167416, t := 236618, hrt := by decide, hc1 := Block25856.hc1300089, hpExp := Block25856.hpExp300089, ht := by decide },
  { original := ⟨26020, by norm_num⟩, p := 300109, hp := Block25856.hp300109, r := 64239, t := 11809, hrt := by decide, hc1 := Block25856.hc1300109, hpExp := Block25856.hpExp300109, ht := by decide },
  { original := ⟨26021, by norm_num⟩, p := 300109, hp := Block25856.hp300109, r := 175144, t := 158586, hrt := by decide, hc1 := Block25856.hc1300109, hpExp := Block25856.hpExp300109, ht := by decide },
  { original := ⟨26022, by norm_num⟩, p := 300109, hp := Block25856.hp300109, r := 211278, t := 129714, hrt := by decide, hc1 := Block25856.hc1300109, hpExp := Block25856.hpExp300109, ht := by decide },
  { original := ⟨26023, by norm_num⟩, p := 300119, hp := Block25856.hp300119, r := 28619, t := 84158, hrt := by decide, hc1 := Block25856.hc1300119, hpExp := Block25856.hpExp300119, ht := by decide },
  { original := ⟨26024, by norm_num⟩, p := 300119, hp := Block25856.hp300119, r := 49364, t := 220938, hrt := by decide, hc1 := Block25856.hc1300119, hpExp := Block25856.hpExp300119, ht := by decide },
  { original := ⟨26025, by norm_num⟩, p := 300119, hp := Block25856.hp300119, r := 295702, t := 295142, hrt := by decide, hc1 := Block25856.hc1300119, hpExp := Block25856.hpExp300119, ht := by decide },
  { original := ⟨26026, by norm_num⟩, p := 300137, hp := Block25856.hp300137, r := 5074, t := 84972, hrt := by decide, hc1 := Block25856.hc1300137, hpExp := Block25856.hpExp300137, ht := by decide },
  { original := ⟨26027, by norm_num⟩, p := 300149, hp := Block25856.hp300149, r := 270027, t := 206956, hrt := by decide, hc1 := Block25856.hc1300149, hpExp := Block25856.hpExp300149, ht := by decide },
  { original := ⟨26028, by norm_num⟩, p := 300151, hp := Block25856.hp300151, r := 107638, t := 292662, hrt := by decide, hc1 := Block25856.hc1300151, hpExp := Block25856.hpExp300151, ht := by decide },
  { original := ⟨26029, by norm_num⟩, p := 300163, hp := Block25856.hp300163, r := 122308, t := 230967, hrt := by decide, hc1 := Block25856.hc1300163, hpExp := Block25856.hpExp300163, ht := by decide },
  { original := ⟨26030, by norm_num⟩, p := 300187, hp := Block25856.hp300187, r := 147458, t := 79460, hrt := by decide, hc1 := Block25856.hc1300187, hpExp := Block25856.hpExp300187, ht := by decide },
  { original := ⟨26031, by norm_num⟩, p := 300191, hp := Block25856.hp300191, r := 80958, t := 57125, hrt := by decide, hc1 := Block25856.hc1300191, hpExp := Block25856.hpExp300191, ht := by decide },
  { original := ⟨26032, by norm_num⟩, p := 300221, hp := Block25856.hp300221, r := 40746, t := 295879, hrt := by decide, hc1 := Block25856.hc1300221, hpExp := Block25856.hpExp300221, ht := by decide },
  { original := ⟨26033, by norm_num⟩, p := 300247, hp := Block25856.hp300247, r := 282942, t := 154345, hrt := by decide, hc1 := Block25856.hc1300247, hpExp := Block25856.hpExp300247, ht := by decide },
  { original := ⟨26034, by norm_num⟩, p := 300299, hp := Block25856.hp300299, r := 138093, t := 105923, hrt := by decide, hc1 := Block25856.hc1300299, hpExp := Block25856.hpExp300299, ht := by decide },
  { original := ⟨26035, by norm_num⟩, p := 300301, hp := Block25856.hp300301, r := 107623, t := 137437, hrt := by decide, hc1 := Block25856.hc1300301, hpExp := Block25856.hpExp300301, ht := by decide },
  { original := ⟨26036, by norm_num⟩, p := 300319, hp := Block25856.hp300319, r := 205265, t := 299878, hrt := by decide, hc1 := Block25856.hc1300319, hpExp := Block25856.hpExp300319, ht := by decide },
  { original := ⟨26037, by norm_num⟩, p := 300323, hp := Block25856.hp300323, r := 246278, t := 286887, hrt := by decide, hc1 := Block25856.hc1300323, hpExp := Block25856.hpExp300323, ht := by decide },
  { original := ⟨26038, by norm_num⟩, p := 300331, hp := Block25856.hp300331, r := 16250, t := 102687, hrt := by decide, hc1 := Block25856.hc1300331, hpExp := Block25856.hpExp300331, ht := by decide },
  { original := ⟨26039, by norm_num⟩, p := 300343, hp := Block25856.hp300343, r := 241888, t := 61029, hrt := by decide, hc1 := Block25856.hc1300343, hpExp := Block25856.hpExp300343, ht := by decide },
  { original := ⟨26040, by norm_num⟩, p := 300347, hp := Block25856.hp300347, r := 68424, t := 49405, hrt := by decide, hc1 := Block25856.hc1300347, hpExp := Block25856.hpExp300347, ht := by decide },
  { original := ⟨26041, by norm_num⟩, p := 300413, hp := Block25856.hp300413, r := 127249, t := 33685, hrt := by decide, hc1 := Block25856.hc1300413, hpExp := Block25856.hpExp300413, ht := by decide },
  { original := ⟨26042, by norm_num⟩, p := 300481, hp := Block25856.hp300481, r := 262836, t := 209977, hrt := by decide, hc1 := Block25856.hc1300481, hpExp := Block25856.hpExp300481, ht := by decide },
  { original := ⟨26043, by norm_num⟩, p := 300491, hp := Block25856.hp300491, r := 205865, t := 265704, hrt := by decide, hc1 := Block25856.hc1300491, hpExp := Block25856.hpExp300491, ht := by decide },
  { original := ⟨26044, by norm_num⟩, p := 300497, hp := Block25856.hp300497, r := 151257, t := 230517, hrt := by decide, hc1 := Block25856.hc1300497, hpExp := Block25856.hpExp300497, ht := by decide },
  { original := ⟨26045, by norm_num⟩, p := 300499, hp := Block25856.hp300499, r := 153296, t := 185724, hrt := by decide, hc1 := Block25856.hc1300499, hpExp := Block25856.hpExp300499, ht := by decide },
  { original := ⟨26046, by norm_num⟩, p := 300511, hp := Block25856.hp300511, r := 168586, t := 138609, hrt := by decide, hc1 := Block25856.hc1300511, hpExp := Block25856.hpExp300511, ht := by decide },
  { original := ⟨26047, by norm_num⟩, p := 300581, hp := Block25856.hp300581, r := 184504, t := 131437, hrt := by decide, hc1 := Block25856.hc1300581, hpExp := Block25856.hpExp300581, ht := by decide },
  { original := ⟨26048, by norm_num⟩, p := 300593, hp := Block25856.hp300593, r := 86754, t := 166225, hrt := by decide, hc1 := Block25856.hc1300593, hpExp := Block25856.hpExp300593, ht := by decide },
  { original := ⟨26049, by norm_num⟩, p := 300623, hp := Block25856.hp300623, r := 173684, t := 292273, hrt := by decide, hc1 := Block25856.hc1300623, hpExp := Block25856.hpExp300623, ht := by decide },
  { original := ⟨26050, by norm_num⟩, p := 300631, hp := Block25856.hp300631, r := 160424, t := 142608, hrt := by decide, hc1 := Block25856.hc1300631, hpExp := Block25856.hpExp300631, ht := by decide },
  { original := ⟨26051, by norm_num⟩, p := 300647, hp := Block25856.hp300647, r := 272098, t := 114408, hrt := by decide, hc1 := Block25856.hc1300647, hpExp := Block25856.hpExp300647, ht := by decide },
  { original := ⟨26052, by norm_num⟩, p := 300649, hp := Block25856.hp300649, r := 8488, t := 270604, hrt := by decide, hc1 := Block25856.hc1300649, hpExp := Block25856.hpExp300649, ht := by decide },
  { original := ⟨26053, by norm_num⟩, p := 300649, hp := Block25856.hp300649, r := 104800, t := 34545, hrt := by decide, hc1 := Block25856.hc1300649, hpExp := Block25856.hpExp300649, ht := by decide },
  { original := ⟨26054, by norm_num⟩, p := 300649, hp := Block25856.hp300649, r := 205631, t := 296149, hrt := by decide, hc1 := Block25856.hc1300649, hpExp := Block25856.hpExp300649, ht := by decide },
  { original := ⟨26055, by norm_num⟩, p := 300661, hp := Block25856.hp300661, r := 58618, t := 75257, hrt := by decide, hc1 := Block25856.hc1300661, hpExp := Block25856.hpExp300661, ht := by decide },
  { original := ⟨26056, by norm_num⟩, p := 300661, hp := Block25856.hp300661, r := 134258, t := 8659, hrt := by decide, hc1 := Block25856.hc1300661, hpExp := Block25856.hpExp300661, ht := by decide },
  { original := ⟨26057, by norm_num⟩, p := 300661, hp := Block25856.hp300661, r := 170004, t := 216745, hrt := by decide, hc1 := Block25856.hc1300661, hpExp := Block25856.hpExp300661, ht := by decide },
  { original := ⟨26058, by norm_num⟩, p := 300673, hp := Block25856.hp300673, r := 265877, t := 173119, hrt := by decide, hc1 := Block25856.hc1300673, hpExp := Block25856.hpExp300673, ht := by decide },
  { original := ⟨26059, by norm_num⟩, p := 300719, hp := Block25856.hp300719, r := 226108, t := 240725, hrt := by decide, hc1 := Block25856.hc1300719, hpExp := Block25856.hpExp300719, ht := by decide },
  { original := ⟨26060, by norm_num⟩, p := 300721, hp := Block25856.hp300721, r := 563, t := 14456, hrt := by decide, hc1 := Block25856.hc1300721, hpExp := Block25856.hpExp300721, ht := by decide },
  { original := ⟨26061, by norm_num⟩, p := 300721, hp := Block25856.hp300721, r := 100185, t := 18139, hrt := by decide, hc1 := Block25856.hc1300721, hpExp := Block25856.hpExp300721, ht := by decide },
  { original := ⟨26062, by norm_num⟩, p := 300721, hp := Block25856.hp300721, r := 284062, t := 268126, hrt := by decide, hc1 := Block25856.hc1300721, hpExp := Block25856.hpExp300721, ht := by decide },
  { original := ⟨26063, by norm_num⟩, p := 300739, hp := Block25856.hp300739, r := 25288, t := 289987, hrt := by decide, hc1 := Block25856.hc1300739, hpExp := Block25856.hpExp300739, ht := by decide },
  { original := ⟨26064, by norm_num⟩, p := 300749, hp := Block25856.hp300749, r := 201348, t := 130216, hrt := by decide, hc1 := Block25856.hc1300749, hpExp := Block25856.hpExp300749, ht := by decide },
  { original := ⟨26065, by norm_num⟩, p := 300757, hp := Block25856.hp300757, r := 131784, t := 117910, hrt := by decide, hc1 := Block25856.hc1300757, hpExp := Block25856.hpExp300757, ht := by decide },
  { original := ⟨26066, by norm_num⟩, p := 300761, hp := Block25856.hp300761, r := 130138, t := 169970, hrt := by decide, hc1 := Block25856.hc1300761, hpExp := Block25856.hpExp300761, ht := by decide },
  { original := ⟨26067, by norm_num⟩, p := 300779, hp := Block25856.hp300779, r := 173855, t := 167238, hrt := by decide, hc1 := Block25856.hc1300779, hpExp := Block25856.hpExp300779, ht := by decide },
  { original := ⟨26068, by norm_num⟩, p := 300787, hp := Block25856.hp300787, r := 196533, t := 103971, hrt := by decide, hc1 := Block25856.hc1300787, hpExp := Block25856.hpExp300787, ht := by decide },
  { original := ⟨26069, by norm_num⟩, p := 300821, hp := Block25856.hp300821, r := 117189, t := 15996, hrt := by decide, hc1 := Block25856.hc1300821, hpExp := Block25856.hpExp300821, ht := by decide },
  { original := ⟨26070, by norm_num⟩, p := 300857, hp := Block25856.hp300857, r := 88693, t := 145318, hrt := by decide, hc1 := Block25856.hc1300857, hpExp := Block25856.hpExp300857, ht := by decide },
  { original := ⟨26071, by norm_num⟩, p := 300869, hp := Block25856.hp300869, r := 15617, t := 39263, hrt := by decide, hc1 := Block25856.hc1300869, hpExp := Block25856.hpExp300869, ht := by decide },
  { original := ⟨26072, by norm_num⟩, p := 300877, hp := Block25856.hp300877, r := 183431, t := 224556, hrt := by decide, hc1 := Block25856.hc1300877, hpExp := Block25856.hpExp300877, ht := by decide },
  { original := ⟨26073, by norm_num⟩, p := 300889, hp := Block25856.hp300889, r := 71208, t := 91681, hrt := by decide, hc1 := Block25856.hc1300889, hpExp := Block25856.hpExp300889, ht := by decide },
  { original := ⟨26074, by norm_num⟩, p := 300929, hp := Block25856.hp300929, r := 221255, t := 285490, hrt := by decide, hc1 := Block25856.hc1300929, hpExp := Block25856.hpExp300929, ht := by decide },
  { original := ⟨26075, by norm_num⟩, p := 300931, hp := Block25856.hp300931, r := 136140, t := 170265, hrt := by decide, hc1 := Block25856.hc1300931, hpExp := Block25856.hpExp300931, ht := by decide },
  { original := ⟨26076, by norm_num⟩, p := 300961, hp := Block25856.hp300961, r := 188155, t := 23525, hrt := by decide, hc1 := Block25856.hc1300961, hpExp := Block25856.hpExp300961, ht := by decide },
  { original := ⟨26077, by norm_num⟩, p := 300967, hp := Block25856.hp300967, r := 19215, t := 293985, hrt := by decide, hc1 := Block25856.hc1300967, hpExp := Block25856.hpExp300967, ht := by decide },
  { original := ⟨26078, by norm_num⟩, p := 300967, hp := Block25856.hp300967, r := 71698, t := 177145, hrt := by decide, hc1 := Block25856.hc1300967, hpExp := Block25856.hpExp300967, ht := by decide },
  { original := ⟨26079, by norm_num⟩, p := 300967, hp := Block25856.hp300967, r := 108152, t := 130804, hrt := by decide, hc1 := Block25856.hc1300967, hpExp := Block25856.hpExp300967, ht := by decide },
  { original := ⟨26080, by norm_num⟩, p := 300973, hp := Block25856.hp300973, r := 117336, t := 166188, hrt := by decide, hc1 := Block25856.hc1300973, hpExp := Block25856.hpExp300973, ht := by decide },
  { original := ⟨26081, by norm_num⟩, p := 300973, hp := Block25856.hp300973, r := 169265, t := 89687, hrt := by decide, hc1 := Block25856.hc1300973, hpExp := Block25856.hpExp300973, ht := by decide },
  { original := ⟨26082, by norm_num⟩, p := 300973, hp := Block25856.hp300973, r := 184641, t := 45098, hrt := by decide, hc1 := Block25856.hc1300973, hpExp := Block25856.hpExp300973, ht := by decide },
  { original := ⟨26083, by norm_num⟩, p := 300997, hp := Block25856.hp300997, r := 9153, t := 243593, hrt := by decide, hc1 := Block25856.hc1300997, hpExp := Block25856.hpExp300997, ht := by decide },
  { original := ⟨26084, by norm_num⟩, p := 300997, hp := Block25856.hp300997, r := 187554, t := 241733, hrt := by decide, hc1 := Block25856.hc1300997, hpExp := Block25856.hpExp300997, ht := by decide },
  { original := ⟨26085, by norm_num⟩, p := 300997, hp := Block25856.hp300997, r := 223327, t := 116668, hrt := by decide, hc1 := Block25856.hc1300997, hpExp := Block25856.hpExp300997, ht := by decide },
  { original := ⟨26086, by norm_num⟩, p := 301013, hp := Block25856.hp301013, r := 20770, t := 36373, hrt := by decide, hc1 := Block25856.hc1301013, hpExp := Block25856.hpExp301013, ht := by decide },
  { original := ⟨26087, by norm_num⟩, p := 301013, hp := Block25856.hp301013, r := 98802, t := 93526, hrt := by decide, hc1 := Block25856.hc1301013, hpExp := Block25856.hpExp301013, ht := by decide },
  { original := ⟨26088, by norm_num⟩, p := 301013, hp := Block25856.hp301013, r := 249344, t := 171114, hrt := by decide, hc1 := Block25856.hc1301013, hpExp := Block25856.hpExp301013, ht := by decide },
  { original := ⟨26089, by norm_num⟩, p := 301027, hp := Block25856.hp301027, r := 171936, t := 281487, hrt := by decide, hc1 := Block25856.hc1301027, hpExp := Block25856.hpExp301027, ht := by decide },
  { original := ⟨26090, by norm_num⟩, p := 301039, hp := Block25856.hp301039, r := 299230, t := 174596, hrt := by decide, hc1 := Block25856.hc1301039, hpExp := Block25856.hpExp301039, ht := by decide },
  { original := ⟨26091, by norm_num⟩, p := 301057, hp := Block25856.hp301057, r := 140064, t := 299653, hrt := by decide, hc1 := Block25856.hc1301057, hpExp := Block25856.hpExp301057, ht := by decide },
  { original := ⟨26092, by norm_num⟩, p := 301079, hp := Block25856.hp301079, r := 240857, t := 33016, hrt := by decide, hc1 := Block25856.hc1301079, hpExp := Block25856.hpExp301079, ht := by decide },
  { original := ⟨26093, by norm_num⟩, p := 301123, hp := Block25856.hp301123, r := 250341, t := 256782, hrt := by decide, hc1 := Block25856.hc1301123, hpExp := Block25856.hpExp301123, ht := by decide },
  { original := ⟨26094, by norm_num⟩, p := 301141, hp := Block25856.hp301141, r := 64421, t := 232762, hrt := by decide, hc1 := Block25856.hc1301141, hpExp := Block25856.hpExp301141, ht := by decide },
  { original := ⟨26095, by norm_num⟩, p := 301141, hp := Block25856.hp301141, r := 218848, t := 129397, hrt := by decide, hc1 := Block25856.hc1301141, hpExp := Block25856.hpExp301141, ht := by decide },
  { original := ⟨26096, by norm_num⟩, p := 301141, hp := Block25856.hp301141, r := 264824, t := 240123, hrt := by decide, hc1 := Block25856.hc1301141, hpExp := Block25856.hpExp301141, ht := by decide },
  { original := ⟨26097, by norm_num⟩, p := 301153, hp := Block25856.hp301153, r := 81919, t := 56887, hrt := by decide, hc1 := Block25856.hc1301153, hpExp := Block25856.hpExp301153, ht := by decide },
  { original := ⟨26098, by norm_num⟩, p := 301153, hp := Block25856.hp301153, r := 219933, t := 98588, hrt := by decide, hc1 := Block25856.hc1301153, hpExp := Block25856.hpExp301153, ht := by decide },
  { original := ⟨26099, by norm_num⟩, p := 301153, hp := Block25856.hp301153, r := 294632, t := 145678, hrt := by decide, hc1 := Block25856.hc1301153, hpExp := Block25856.hpExp301153, ht := by decide },
  { original := ⟨26100, by norm_num⟩, p := 301159, hp := Block25856.hp301159, r := 195570, t := 154719, hrt := by decide, hc1 := Block25856.hc1301159, hpExp := Block25856.hpExp301159, ht := by decide },
  { original := ⟨26101, by norm_num⟩, p := 301159, hp := Block25856.hp301159, r := 236592, t := 183481, hrt := by decide, hc1 := Block25856.hc1301159, hpExp := Block25856.hpExp301159, ht := by decide },
  { original := ⟨26102, by norm_num⟩, p := 301159, hp := Block25856.hp301159, r := 251480, t := 264118, hrt := by decide, hc1 := Block25856.hc1301159, hpExp := Block25856.hpExp301159, ht := by decide },
  { original := ⟨26103, by norm_num⟩, p := 301181, hp := Block25856.hp301181, r := 115589, t := 125964, hrt := by decide, hc1 := Block25856.hc1301181, hpExp := Block25856.hpExp301181, ht := by decide },
  { original := ⟨26104, by norm_num⟩, p := 301211, hp := Block25856.hp301211, r := 41864, t := 7014, hrt := by decide, hc1 := Block25856.hc1301211, hpExp := Block25856.hpExp301211, ht := by decide },
  { original := ⟨26105, by norm_num⟩, p := 301237, hp := Block25856.hp301237, r := 240514, t := 173249, hrt := by decide, hc1 := Block25856.hc1301237, hpExp := Block25856.hpExp301237, ht := by decide },
  { original := ⟨26106, by norm_num⟩, p := 301241, hp := Block25856.hp301241, r := 186834, t := 15390, hrt := by decide, hc1 := Block25856.hc1301241, hpExp := Block25856.hpExp301241, ht := by decide },
  { original := ⟨26107, by norm_num⟩, p := 301243, hp := Block25856.hp301243, r := 41782, t := 102712, hrt := by decide, hc1 := Block25856.hc1301243, hpExp := Block25856.hpExp301243, ht := by decide },
  { original := ⟨26108, by norm_num⟩, p := 301247, hp := Block25856.hp301247, r := 230987, t := 129817, hrt := by decide, hc1 := Block25856.hc1301247, hpExp := Block25856.hpExp301247, ht := by decide },
  { original := ⟨26109, by norm_num⟩, p := 301267, hp := Block25856.hp301267, r := 158492, t := 10292, hrt := by decide, hc1 := Block25856.hc1301267, hpExp := Block25856.hpExp301267, ht := by decide },
  { original := ⟨26110, by norm_num⟩, p := 301267, hp := Block25856.hp301267, r := 225572, t := 62710, hrt := by decide, hc1 := Block25856.hc1301267, hpExp := Block25856.hpExp301267, ht := by decide },
  { original := ⟨26111, by norm_num⟩, p := 301267, hp := Block25856.hp301267, r := 298164, t := 228265, hrt := by decide, hc1 := Block25856.hc1301267, hpExp := Block25856.hpExp301267, ht := by decide },
  { original := ⟨26112, by norm_num⟩, p := 301319, hp := Block25856.hp301319, r := 76759, t := 265303, hrt := by decide, hc1 := Block25856.hc1301319, hpExp := Block25856.hpExp301319, ht := by decide },
  { original := ⟨26113, by norm_num⟩, p := 301319, hp := Block25856.hp301319, r := 164510, t := 31680, hrt := by decide, hc1 := Block25856.hc1301319, hpExp := Block25856.hpExp301319, ht := by decide },
  { original := ⟨26114, by norm_num⟩, p := 301319, hp := Block25856.hp301319, r := 277980, t := 4336, hrt := by decide, hc1 := Block25856.hc1301319, hpExp := Block25856.hpExp301319, ht := by decide },
  { original := ⟨26115, by norm_num⟩, p := 301331, hp := Block25856.hp301331, r := 67507, t := 81059, hrt := by decide, hc1 := Block25856.hc1301331, hpExp := Block25856.hpExp301331, ht := by decide },
  { original := ⟨26116, by norm_num⟩, p := 301333, hp := Block25856.hp301333, r := 154696, t := 191376, hrt := by decide, hc1 := Block25856.hc1301333, hpExp := Block25856.hpExp301333, ht := by decide },
  { original := ⟨26117, by norm_num⟩, p := 301361, hp := Block25856.hp301361, r := 174454, t := 10946, hrt := by decide, hc1 := Block25856.hc1301361, hpExp := Block25856.hpExp301361, ht := by decide },
  { original := ⟨26118, by norm_num⟩, p := 301361, hp := Block25856.hp301361, r := 293162, t := 185146, hrt := by decide, hc1 := Block25856.hc1301361, hpExp := Block25856.hpExp301361, ht := by decide },
  { original := ⟨26119, by norm_num⟩, p := 301361, hp := Block25856.hp301361, r := 297127, t := 105269, hrt := by decide, hc1 := Block25856.hc1301361, hpExp := Block25856.hpExp301361, ht := by decide },
  { original := ⟨26120, by norm_num⟩, p := 301381, hp := Block25856.hp301381, r := 79640, t := 143111, hrt := by decide, hc1 := Block25856.hc1301381, hpExp := Block25856.hpExp301381, ht := by decide },
  { original := ⟨26121, by norm_num⟩, p := 301403, hp := Block25856.hp301403, r := 279713, t := 266585, hrt := by decide, hc1 := Block25856.hc1301403, hpExp := Block25856.hpExp301403, ht := by decide },
  { original := ⟨26122, by norm_num⟩, p := 301423, hp := Block25856.hp301423, r := 181092, t := 94003, hrt := by decide, hc1 := Block25856.hc1301423, hpExp := Block25856.hpExp301423, ht := by decide },
  { original := ⟨26123, by norm_num⟩, p := 301423, hp := Block25856.hp301423, r := 231780, t := 264479, hrt := by decide, hc1 := Block25856.hc1301423, hpExp := Block25856.hpExp301423, ht := by decide },
  { original := ⟨26124, by norm_num⟩, p := 301423, hp := Block25856.hp301423, r := 285385, t := 244364, hrt := by decide, hc1 := Block25856.hc1301423, hpExp := Block25856.hpExp301423, ht := by decide },
  { original := ⟨26125, by norm_num⟩, p := 301447, hp := Block25856.hp301447, r := 278653, t := 132207, hrt := by decide, hc1 := Block25856.hc1301447, hpExp := Block25856.hpExp301447, ht := by decide },
  { original := ⟨26126, by norm_num⟩, p := 301459, hp := Block25856.hp301459, r := 104775, t := 83475, hrt := by decide, hc1 := Block25856.hc1301459, hpExp := Block25856.hpExp301459, ht := by decide },
  { original := ⟨26127, by norm_num⟩, p := 301471, hp := Block25856.hp301471, r := 143460, t := 89769, hrt := by decide, hc1 := Block25856.hc1301471, hpExp := Block25856.hpExp301471, ht := by decide },
  { original := ⟨26128, by norm_num⟩, p := 301487, hp := Block25856.hp301487, r := 152882, t := 149799, hrt := by decide, hc1 := Block25856.hc1301487, hpExp := Block25856.hpExp301487, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime25856 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert25856 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert25856_original : CertSeq 25856 cert25856 := by intro i; fin_cases i <;> rfl

theorem cert25856_rawRoot (i : Fin 256) : rawEval (cert25856 i).p (cert25856 i).r = 0 := by
  exact cert_rawRoot (cert25856 i)

@[simp] theorem prime25856_absNorm (i : Fin 256) :
    (prime25856 i).asIdeal.absNorm = (cert25856 i).p := by
  simp [prime25856]

@[simp] theorem prime25856_inertiaDeg (i : Fin 256) :
    (prime25856 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime25856]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert25856_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert25856_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25856_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25856_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
