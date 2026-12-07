import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block87808
theorem hp1130581 : Nat.Prime 1130581 := by norm_num
theorem hc11130581 : (K28Cubic.c1 : ZMod 1130581) ≠ 0 := by decide
theorem hpExp1130581 : ¬ 1130581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130587 : Nat.Prime 1130587 := by norm_num
theorem hc11130587 : (K28Cubic.c1 : ZMod 1130587) ≠ 0 := by decide
theorem hpExp1130587 : ¬ 1130587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130621 : Nat.Prime 1130621 := by norm_num
theorem hc11130621 : (K28Cubic.c1 : ZMod 1130621) ≠ 0 := by decide
theorem hpExp1130621 : ¬ 1130621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130627 : Nat.Prime 1130627 := by norm_num
theorem hc11130627 : (K28Cubic.c1 : ZMod 1130627) ≠ 0 := by decide
theorem hpExp1130627 : ¬ 1130627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130629 : Nat.Prime 1130629 := by norm_num
theorem hc11130629 : (K28Cubic.c1 : ZMod 1130629) ≠ 0 := by decide
theorem hpExp1130629 : ¬ 1130629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130639 : Nat.Prime 1130639 := by norm_num
theorem hc11130639 : (K28Cubic.c1 : ZMod 1130639) ≠ 0 := by decide
theorem hpExp1130639 : ¬ 1130639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130641 : Nat.Prime 1130641 := by norm_num
theorem hc11130641 : (K28Cubic.c1 : ZMod 1130641) ≠ 0 := by decide
theorem hpExp1130641 : ¬ 1130641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130651 : Nat.Prime 1130651 := by norm_num
theorem hc11130651 : (K28Cubic.c1 : ZMod 1130651) ≠ 0 := by decide
theorem hpExp1130651 : ¬ 1130651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130693 : Nat.Prime 1130693 := by norm_num
theorem hc11130693 : (K28Cubic.c1 : ZMod 1130693) ≠ 0 := by decide
theorem hpExp1130693 : ¬ 1130693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130699 : Nat.Prime 1130699 := by norm_num
theorem hc11130699 : (K28Cubic.c1 : ZMod 1130699) ≠ 0 := by decide
theorem hpExp1130699 : ¬ 1130699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130711 : Nat.Prime 1130711 := by norm_num
theorem hc11130711 : (K28Cubic.c1 : ZMod 1130711) ≠ 0 := by decide
theorem hpExp1130711 : ¬ 1130711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130741 : Nat.Prime 1130741 := by norm_num
theorem hc11130741 : (K28Cubic.c1 : ZMod 1130741) ≠ 0 := by decide
theorem hpExp1130741 : ¬ 1130741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130777 : Nat.Prime 1130777 := by norm_num
theorem hc11130777 : (K28Cubic.c1 : ZMod 1130777) ≠ 0 := by decide
theorem hpExp1130777 : ¬ 1130777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130803 : Nat.Prime 1130803 := by norm_num
theorem hc11130803 : (K28Cubic.c1 : ZMod 1130803) ≠ 0 := by decide
theorem hpExp1130803 : ¬ 1130803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130807 : Nat.Prime 1130807 := by norm_num
theorem hc11130807 : (K28Cubic.c1 : ZMod 1130807) ≠ 0 := by decide
theorem hpExp1130807 : ¬ 1130807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130809 : Nat.Prime 1130809 := by norm_num
theorem hc11130809 : (K28Cubic.c1 : ZMod 1130809) ≠ 0 := by decide
theorem hpExp1130809 : ¬ 1130809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130813 : Nat.Prime 1130813 := by norm_num
theorem hc11130813 : (K28Cubic.c1 : ZMod 1130813) ≠ 0 := by decide
theorem hpExp1130813 : ¬ 1130813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130819 : Nat.Prime 1130819 := by norm_num
theorem hc11130819 : (K28Cubic.c1 : ZMod 1130819) ≠ 0 := by decide
theorem hpExp1130819 : ¬ 1130819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130827 : Nat.Prime 1130827 := by norm_num
theorem hc11130827 : (K28Cubic.c1 : ZMod 1130827) ≠ 0 := by decide
theorem hpExp1130827 : ¬ 1130827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130863 : Nat.Prime 1130863 := by norm_num
theorem hc11130863 : (K28Cubic.c1 : ZMod 1130863) ≠ 0 := by decide
theorem hpExp1130863 : ¬ 1130863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130929 : Nat.Prime 1130929 := by norm_num
theorem hc11130929 : (K28Cubic.c1 : ZMod 1130929) ≠ 0 := by decide
theorem hpExp1130929 : ¬ 1130929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130947 : Nat.Prime 1130947 := by norm_num
theorem hc11130947 : (K28Cubic.c1 : ZMod 1130947) ≠ 0 := by decide
theorem hpExp1130947 : ¬ 1130947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130963 : Nat.Prime 1130963 := by norm_num
theorem hc11130963 : (K28Cubic.c1 : ZMod 1130963) ≠ 0 := by decide
theorem hpExp1130963 : ¬ 1130963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130981 : Nat.Prime 1130981 := by norm_num
theorem hc11130981 : (K28Cubic.c1 : ZMod 1130981) ≠ 0 := by decide
theorem hpExp1130981 : ¬ 1130981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131023 : Nat.Prime 1131023 := by norm_num
theorem hc11131023 : (K28Cubic.c1 : ZMod 1131023) ≠ 0 := by decide
theorem hpExp1131023 : ¬ 1131023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131079 : Nat.Prime 1131079 := by norm_num
theorem hc11131079 : (K28Cubic.c1 : ZMod 1131079) ≠ 0 := by decide
theorem hpExp1131079 : ¬ 1131079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131113 : Nat.Prime 1131113 := by norm_num
theorem hc11131113 : (K28Cubic.c1 : ZMod 1131113) ≠ 0 := by decide
theorem hpExp1131113 : ¬ 1131113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131131 : Nat.Prime 1131131 := by norm_num
theorem hc11131131 : (K28Cubic.c1 : ZMod 1131131) ≠ 0 := by decide
theorem hpExp1131131 : ¬ 1131131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131133 : Nat.Prime 1131133 := by norm_num
theorem hc11131133 : (K28Cubic.c1 : ZMod 1131133) ≠ 0 := by decide
theorem hpExp1131133 : ¬ 1131133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131139 : Nat.Prime 1131139 := by norm_num
theorem hc11131139 : (K28Cubic.c1 : ZMod 1131139) ≠ 0 := by decide
theorem hpExp1131139 : ¬ 1131139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131181 : Nat.Prime 1131181 := by norm_num
theorem hc11131181 : (K28Cubic.c1 : ZMod 1131181) ≠ 0 := by decide
theorem hpExp1131181 : ¬ 1131181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131191 : Nat.Prime 1131191 := by norm_num
theorem hc11131191 : (K28Cubic.c1 : ZMod 1131191) ≠ 0 := by decide
theorem hpExp1131191 : ¬ 1131191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131253 : Nat.Prime 1131253 := by norm_num
theorem hc11131253 : (K28Cubic.c1 : ZMod 1131253) ≠ 0 := by decide
theorem hpExp1131253 : ¬ 1131253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131259 : Nat.Prime 1131259 := by norm_num
theorem hc11131259 : (K28Cubic.c1 : ZMod 1131259) ≠ 0 := by decide
theorem hpExp1131259 : ¬ 1131259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131271 : Nat.Prime 1131271 := by norm_num
theorem hc11131271 : (K28Cubic.c1 : ZMod 1131271) ≠ 0 := by decide
theorem hpExp1131271 : ¬ 1131271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131307 : Nat.Prime 1131307 := by norm_num
theorem hc11131307 : (K28Cubic.c1 : ZMod 1131307) ≠ 0 := by decide
theorem hpExp1131307 : ¬ 1131307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131329 : Nat.Prime 1131329 := by norm_num
theorem hc11131329 : (K28Cubic.c1 : ZMod 1131329) ≠ 0 := by decide
theorem hpExp1131329 : ¬ 1131329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131341 : Nat.Prime 1131341 := by norm_num
theorem hc11131341 : (K28Cubic.c1 : ZMod 1131341) ≠ 0 := by decide
theorem hpExp1131341 : ¬ 1131341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131343 : Nat.Prime 1131343 := by norm_num
theorem hc11131343 : (K28Cubic.c1 : ZMod 1131343) ≠ 0 := by decide
theorem hpExp1131343 : ¬ 1131343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131379 : Nat.Prime 1131379 := by norm_num
theorem hc11131379 : (K28Cubic.c1 : ZMod 1131379) ≠ 0 := by decide
theorem hpExp1131379 : ¬ 1131379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131397 : Nat.Prime 1131397 := by norm_num
theorem hc11131397 : (K28Cubic.c1 : ZMod 1131397) ≠ 0 := by decide
theorem hpExp1131397 : ¬ 1131397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131413 : Nat.Prime 1131413 := by norm_num
theorem hc11131413 : (K28Cubic.c1 : ZMod 1131413) ≠ 0 := by decide
theorem hpExp1131413 : ¬ 1131413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131419 : Nat.Prime 1131419 := by norm_num
theorem hc11131419 : (K28Cubic.c1 : ZMod 1131419) ≠ 0 := by decide
theorem hpExp1131419 : ¬ 1131419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131437 : Nat.Prime 1131437 := by norm_num
theorem hc11131437 : (K28Cubic.c1 : ZMod 1131437) ≠ 0 := by decide
theorem hpExp1131437 : ¬ 1131437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131451 : Nat.Prime 1131451 := by norm_num
theorem hc11131451 : (K28Cubic.c1 : ZMod 1131451) ≠ 0 := by decide
theorem hpExp1131451 : ¬ 1131451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131467 : Nat.Prime 1131467 := by norm_num
theorem hc11131467 : (K28Cubic.c1 : ZMod 1131467) ≠ 0 := by decide
theorem hpExp1131467 : ¬ 1131467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131479 : Nat.Prime 1131479 := by norm_num
theorem hc11131479 : (K28Cubic.c1 : ZMod 1131479) ≠ 0 := by decide
theorem hpExp1131479 : ¬ 1131479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131509 : Nat.Prime 1131509 := by norm_num
theorem hc11131509 : (K28Cubic.c1 : ZMod 1131509) ≠ 0 := by decide
theorem hpExp1131509 : ¬ 1131509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131547 : Nat.Prime 1131547 := by norm_num
theorem hc11131547 : (K28Cubic.c1 : ZMod 1131547) ≠ 0 := by decide
theorem hpExp1131547 : ¬ 1131547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131553 : Nat.Prime 1131553 := by norm_num
theorem hc11131553 : (K28Cubic.c1 : ZMod 1131553) ≠ 0 := by decide
theorem hpExp1131553 : ¬ 1131553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131569 : Nat.Prime 1131569 := by norm_num
theorem hc11131569 : (K28Cubic.c1 : ZMod 1131569) ≠ 0 := by decide
theorem hpExp1131569 : ¬ 1131569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131617 : Nat.Prime 1131617 := by norm_num
theorem hc11131617 : (K28Cubic.c1 : ZMod 1131617) ≠ 0 := by decide
theorem hpExp1131617 : ¬ 1131617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131629 : Nat.Prime 1131629 := by norm_num
theorem hc11131629 : (K28Cubic.c1 : ZMod 1131629) ≠ 0 := by decide
theorem hpExp1131629 : ¬ 1131629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131643 : Nat.Prime 1131643 := by norm_num
theorem hc11131643 : (K28Cubic.c1 : ZMod 1131643) ≠ 0 := by decide
theorem hpExp1131643 : ¬ 1131643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131653 : Nat.Prime 1131653 := by norm_num
theorem hc11131653 : (K28Cubic.c1 : ZMod 1131653) ≠ 0 := by decide
theorem hpExp1131653 : ¬ 1131653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131671 : Nat.Prime 1131671 := by norm_num
theorem hc11131671 : (K28Cubic.c1 : ZMod 1131671) ≠ 0 := by decide
theorem hpExp1131671 : ¬ 1131671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131737 : Nat.Prime 1131737 := by norm_num
theorem hc11131737 : (K28Cubic.c1 : ZMod 1131737) ≠ 0 := by decide
theorem hpExp1131737 : ¬ 1131737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131749 : Nat.Prime 1131749 := by norm_num
theorem hc11131749 : (K28Cubic.c1 : ZMod 1131749) ≠ 0 := by decide
theorem hpExp1131749 : ¬ 1131749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131751 : Nat.Prime 1131751 := by norm_num
theorem hc11131751 : (K28Cubic.c1 : ZMod 1131751) ≠ 0 := by decide
theorem hpExp1131751 : ¬ 1131751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131799 : Nat.Prime 1131799 := by norm_num
theorem hc11131799 : (K28Cubic.c1 : ZMod 1131799) ≠ 0 := by decide
theorem hpExp1131799 : ¬ 1131799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131821 : Nat.Prime 1131821 := by norm_num
theorem hc11131821 : (K28Cubic.c1 : ZMod 1131821) ≠ 0 := by decide
theorem hpExp1131821 : ¬ 1131821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131829 : Nat.Prime 1131829 := by norm_num
theorem hc11131829 : (K28Cubic.c1 : ZMod 1131829) ≠ 0 := by decide
theorem hpExp1131829 : ¬ 1131829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131839 : Nat.Prime 1131839 := by norm_num
theorem hc11131839 : (K28Cubic.c1 : ZMod 1131839) ≠ 0 := by decide
theorem hpExp1131839 : ¬ 1131839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131881 : Nat.Prime 1131881 := by norm_num
theorem hc11131881 : (K28Cubic.c1 : ZMod 1131881) ≠ 0 := by decide
theorem hpExp1131881 : ¬ 1131881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131883 : Nat.Prime 1131883 := by norm_num
theorem hc11131883 : (K28Cubic.c1 : ZMod 1131883) ≠ 0 := by decide
theorem hpExp1131883 : ¬ 1131883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131913 : Nat.Prime 1131913 := by norm_num
theorem hc11131913 : (K28Cubic.c1 : ZMod 1131913) ≠ 0 := by decide
theorem hpExp1131913 : ¬ 1131913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131917 : Nat.Prime 1131917 := by norm_num
theorem hc11131917 : (K28Cubic.c1 : ZMod 1131917) ≠ 0 := by decide
theorem hpExp1131917 : ¬ 1131917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131919 : Nat.Prime 1131919 := by norm_num
theorem hc11131919 : (K28Cubic.c1 : ZMod 1131919) ≠ 0 := by decide
theorem hpExp1131919 : ¬ 1131919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131959 : Nat.Prime 1131959 := by norm_num
theorem hc11131959 : (K28Cubic.c1 : ZMod 1131959) ≠ 0 := by decide
theorem hpExp1131959 : ¬ 1131959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1131973 : Nat.Prime 1131973 := by norm_num
theorem hc11131973 : (K28Cubic.c1 : ZMod 1131973) ≠ 0 := by decide
theorem hpExp1131973 : ¬ 1131973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1131973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132003 : Nat.Prime 1132003 := by norm_num
theorem hc11132003 : (K28Cubic.c1 : ZMod 1132003) ≠ 0 := by decide
theorem hpExp1132003 : ¬ 1132003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132009 : Nat.Prime 1132009 := by norm_num
theorem hc11132009 : (K28Cubic.c1 : ZMod 1132009) ≠ 0 := by decide
theorem hpExp1132009 : ¬ 1132009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132063 : Nat.Prime 1132063 := by norm_num
theorem hc11132063 : (K28Cubic.c1 : ZMod 1132063) ≠ 0 := by decide
theorem hpExp1132063 : ¬ 1132063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132067 : Nat.Prime 1132067 := by norm_num
theorem hc11132067 : (K28Cubic.c1 : ZMod 1132067) ≠ 0 := by decide
theorem hpExp1132067 : ¬ 1132067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132091 : Nat.Prime 1132091 := by norm_num
theorem hc11132091 : (K28Cubic.c1 : ZMod 1132091) ≠ 0 := by decide
theorem hpExp1132091 : ¬ 1132091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132123 : Nat.Prime 1132123 := by norm_num
theorem hc11132123 : (K28Cubic.c1 : ZMod 1132123) ≠ 0 := by decide
theorem hpExp1132123 : ¬ 1132123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132141 : Nat.Prime 1132141 := by norm_num
theorem hc11132141 : (K28Cubic.c1 : ZMod 1132141) ≠ 0 := by decide
theorem hpExp1132141 : ¬ 1132141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132177 : Nat.Prime 1132177 := by norm_num
theorem hc11132177 : (K28Cubic.c1 : ZMod 1132177) ≠ 0 := by decide
theorem hpExp1132177 : ¬ 1132177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132259 : Nat.Prime 1132259 := by norm_num
theorem hc11132259 : (K28Cubic.c1 : ZMod 1132259) ≠ 0 := by decide
theorem hpExp1132259 : ¬ 1132259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132291 : Nat.Prime 1132291 := by norm_num
theorem hc11132291 : (K28Cubic.c1 : ZMod 1132291) ≠ 0 := by decide
theorem hpExp1132291 : ¬ 1132291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132301 : Nat.Prime 1132301 := by norm_num
theorem hc11132301 : (K28Cubic.c1 : ZMod 1132301) ≠ 0 := by decide
theorem hpExp1132301 : ¬ 1132301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132309 : Nat.Prime 1132309 := by norm_num
theorem hc11132309 : (K28Cubic.c1 : ZMod 1132309) ≠ 0 := by decide
theorem hpExp1132309 : ¬ 1132309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132393 : Nat.Prime 1132393 := by norm_num
theorem hc11132393 : (K28Cubic.c1 : ZMod 1132393) ≠ 0 := by decide
theorem hpExp1132393 : ¬ 1132393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132403 : Nat.Prime 1132403 := by norm_num
theorem hc11132403 : (K28Cubic.c1 : ZMod 1132403) ≠ 0 := by decide
theorem hpExp1132403 : ¬ 1132403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132409 : Nat.Prime 1132409 := by norm_num
theorem hc11132409 : (K28Cubic.c1 : ZMod 1132409) ≠ 0 := by decide
theorem hpExp1132409 : ¬ 1132409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132423 : Nat.Prime 1132423 := by norm_num
theorem hc11132423 : (K28Cubic.c1 : ZMod 1132423) ≠ 0 := by decide
theorem hpExp1132423 : ¬ 1132423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132463 : Nat.Prime 1132463 := by norm_num
theorem hc11132463 : (K28Cubic.c1 : ZMod 1132463) ≠ 0 := by decide
theorem hpExp1132463 : ¬ 1132463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132471 : Nat.Prime 1132471 := by norm_num
theorem hc11132471 : (K28Cubic.c1 : ZMod 1132471) ≠ 0 := by decide
theorem hpExp1132471 : ¬ 1132471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132477 : Nat.Prime 1132477 := by norm_num
theorem hc11132477 : (K28Cubic.c1 : ZMod 1132477) ≠ 0 := by decide
theorem hpExp1132477 : ¬ 1132477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132487 : Nat.Prime 1132487 := by norm_num
theorem hc11132487 : (K28Cubic.c1 : ZMod 1132487) ≠ 0 := by decide
theorem hpExp1132487 : ¬ 1132487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132511 : Nat.Prime 1132511 := by norm_num
theorem hc11132511 : (K28Cubic.c1 : ZMod 1132511) ≠ 0 := by decide
theorem hpExp1132511 : ¬ 1132511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132519 : Nat.Prime 1132519 := by norm_num
theorem hc11132519 : (K28Cubic.c1 : ZMod 1132519) ≠ 0 := by decide
theorem hpExp1132519 : ¬ 1132519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132541 : Nat.Prime 1132541 := by norm_num
theorem hc11132541 : (K28Cubic.c1 : ZMod 1132541) ≠ 0 := by decide
theorem hpExp1132541 : ¬ 1132541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132561 : Nat.Prime 1132561 := by norm_num
theorem hc11132561 : (K28Cubic.c1 : ZMod 1132561) ≠ 0 := by decide
theorem hpExp1132561 : ¬ 1132561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132583 : Nat.Prime 1132583 := by norm_num
theorem hc11132583 : (K28Cubic.c1 : ZMod 1132583) ≠ 0 := by decide
theorem hpExp1132583 : ¬ 1132583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132601 : Nat.Prime 1132601 := by norm_num
theorem hc11132601 : (K28Cubic.c1 : ZMod 1132601) ≠ 0 := by decide
theorem hpExp1132601 : ¬ 1132601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132603 : Nat.Prime 1132603 := by norm_num
theorem hc11132603 : (K28Cubic.c1 : ZMod 1132603) ≠ 0 := by decide
theorem hpExp1132603 : ¬ 1132603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132627 : Nat.Prime 1132627 := by norm_num
theorem hc11132627 : (K28Cubic.c1 : ZMod 1132627) ≠ 0 := by decide
theorem hpExp1132627 : ¬ 1132627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132633 : Nat.Prime 1132633 := by norm_num
theorem hc11132633 : (K28Cubic.c1 : ZMod 1132633) ≠ 0 := by decide
theorem hpExp1132633 : ¬ 1132633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132643 : Nat.Prime 1132643 := by norm_num
theorem hc11132643 : (K28Cubic.c1 : ZMod 1132643) ≠ 0 := by decide
theorem hpExp1132643 : ¬ 1132643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132673 : Nat.Prime 1132673 := by norm_num
theorem hc11132673 : (K28Cubic.c1 : ZMod 1132673) ≠ 0 := by decide
theorem hpExp1132673 : ¬ 1132673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132679 : Nat.Prime 1132679 := by norm_num
theorem hc11132679 : (K28Cubic.c1 : ZMod 1132679) ≠ 0 := by decide
theorem hpExp1132679 : ¬ 1132679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132697 : Nat.Prime 1132697 := by norm_num
theorem hc11132697 : (K28Cubic.c1 : ZMod 1132697) ≠ 0 := by decide
theorem hpExp1132697 : ¬ 1132697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132721 : Nat.Prime 1132721 := by norm_num
theorem hc11132721 : (K28Cubic.c1 : ZMod 1132721) ≠ 0 := by decide
theorem hpExp1132721 : ¬ 1132721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132753 : Nat.Prime 1132753 := by norm_num
theorem hc11132753 : (K28Cubic.c1 : ZMod 1132753) ≠ 0 := by decide
theorem hpExp1132753 : ¬ 1132753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132787 : Nat.Prime 1132787 := by norm_num
theorem hc11132787 : (K28Cubic.c1 : ZMod 1132787) ≠ 0 := by decide
theorem hpExp1132787 : ¬ 1132787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132793 : Nat.Prime 1132793 := by norm_num
theorem hc11132793 : (K28Cubic.c1 : ZMod 1132793) ≠ 0 := by decide
theorem hpExp1132793 : ¬ 1132793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132811 : Nat.Prime 1132811 := by norm_num
theorem hc11132811 : (K28Cubic.c1 : ZMod 1132811) ≠ 0 := by decide
theorem hpExp1132811 : ¬ 1132811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132823 : Nat.Prime 1132823 := by norm_num
theorem hc11132823 : (K28Cubic.c1 : ZMod 1132823) ≠ 0 := by decide
theorem hpExp1132823 : ¬ 1132823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132909 : Nat.Prime 1132909 := by norm_num
theorem hc11132909 : (K28Cubic.c1 : ZMod 1132909) ≠ 0 := by decide
theorem hpExp1132909 : ¬ 1132909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132969 : Nat.Prime 1132969 := by norm_num
theorem hc11132969 : (K28Cubic.c1 : ZMod 1132969) ≠ 0 := by decide
theorem hpExp1132969 : ¬ 1132969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132979 : Nat.Prime 1132979 := by norm_num
theorem hc11132979 : (K28Cubic.c1 : ZMod 1132979) ≠ 0 := by decide
theorem hpExp1132979 : ¬ 1132979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132987 : Nat.Prime 1132987 := by norm_num
theorem hc11132987 : (K28Cubic.c1 : ZMod 1132987) ≠ 0 := by decide
theorem hpExp1132987 : ¬ 1132987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132991 : Nat.Prime 1132991 := by norm_num
theorem hc11132991 : (K28Cubic.c1 : ZMod 1132991) ≠ 0 := by decide
theorem hpExp1132991 : ¬ 1132991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132993 : Nat.Prime 1132993 := by norm_num
theorem hc11132993 : (K28Cubic.c1 : ZMod 1132993) ≠ 0 := by decide
theorem hpExp1132993 : ¬ 1132993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1132997 : Nat.Prime 1132997 := by norm_num
theorem hc11132997 : (K28Cubic.c1 : ZMod 1132997) ≠ 0 := by decide
theorem hpExp1132997 : ¬ 1132997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1132997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133009 : Nat.Prime 1133009 := by norm_num
theorem hc11133009 : (K28Cubic.c1 : ZMod 1133009) ≠ 0 := by decide
theorem hpExp1133009 : ¬ 1133009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133017 : Nat.Prime 1133017 := by norm_num
theorem hc11133017 : (K28Cubic.c1 : ZMod 1133017) ≠ 0 := by decide
theorem hpExp1133017 : ¬ 1133017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133147 : Nat.Prime 1133147 := by norm_num
theorem hc11133147 : (K28Cubic.c1 : ZMod 1133147) ≠ 0 := by decide
theorem hpExp1133147 : ¬ 1133147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133173 : Nat.Prime 1133173 := by norm_num
theorem hc11133173 : (K28Cubic.c1 : ZMod 1133173) ≠ 0 := by decide
theorem hpExp1133173 : ¬ 1133173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133177 : Nat.Prime 1133177 := by norm_num
theorem hc11133177 : (K28Cubic.c1 : ZMod 1133177) ≠ 0 := by decide
theorem hpExp1133177 : ¬ 1133177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133189 : Nat.Prime 1133189 := by norm_num
theorem hc11133189 : (K28Cubic.c1 : ZMod 1133189) ≠ 0 := by decide
theorem hpExp1133189 : ¬ 1133189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133191 : Nat.Prime 1133191 := by norm_num
theorem hc11133191 : (K28Cubic.c1 : ZMod 1133191) ≠ 0 := by decide
theorem hpExp1133191 : ¬ 1133191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133219 : Nat.Prime 1133219 := by norm_num
theorem hc11133219 : (K28Cubic.c1 : ZMod 1133219) ≠ 0 := by decide
theorem hpExp1133219 : ¬ 1133219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133227 : Nat.Prime 1133227 := by norm_num
theorem hc11133227 : (K28Cubic.c1 : ZMod 1133227) ≠ 0 := by decide
theorem hpExp1133227 : ¬ 1133227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133239 : Nat.Prime 1133239 := by norm_num
theorem hc11133239 : (K28Cubic.c1 : ZMod 1133239) ≠ 0 := by decide
theorem hpExp1133239 : ¬ 1133239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133257 : Nat.Prime 1133257 := by norm_num
theorem hc11133257 : (K28Cubic.c1 : ZMod 1133257) ≠ 0 := by decide
theorem hpExp1133257 : ¬ 1133257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133261 : Nat.Prime 1133261 := by norm_num
theorem hc11133261 : (K28Cubic.c1 : ZMod 1133261) ≠ 0 := by decide
theorem hpExp1133261 : ¬ 1133261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133263 : Nat.Prime 1133263 := by norm_num
theorem hc11133263 : (K28Cubic.c1 : ZMod 1133263) ≠ 0 := by decide
theorem hpExp1133263 : ¬ 1133263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133303 : Nat.Prime 1133303 := by norm_num
theorem hc11133303 : (K28Cubic.c1 : ZMod 1133303) ≠ 0 := by decide
theorem hpExp1133303 : ¬ 1133303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133357 : Nat.Prime 1133357 := by norm_num
theorem hc11133357 : (K28Cubic.c1 : ZMod 1133357) ≠ 0 := by decide
theorem hpExp1133357 : ¬ 1133357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133359 : Nat.Prime 1133359 := by norm_num
theorem hc11133359 : (K28Cubic.c1 : ZMod 1133359) ≠ 0 := by decide
theorem hpExp1133359 : ¬ 1133359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133381 : Nat.Prime 1133381 := by norm_num
theorem hc11133381 : (K28Cubic.c1 : ZMod 1133381) ≠ 0 := by decide
theorem hpExp1133381 : ¬ 1133381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133387 : Nat.Prime 1133387 := by norm_num
theorem hc11133387 : (K28Cubic.c1 : ZMod 1133387) ≠ 0 := by decide
theorem hpExp1133387 : ¬ 1133387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133459 : Nat.Prime 1133459 := by norm_num
theorem hc11133459 : (K28Cubic.c1 : ZMod 1133459) ≠ 0 := by decide
theorem hpExp1133459 : ¬ 1133459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133467 : Nat.Prime 1133467 := by norm_num
theorem hc11133467 : (K28Cubic.c1 : ZMod 1133467) ≠ 0 := by decide
theorem hpExp1133467 : ¬ 1133467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133477 : Nat.Prime 1133477 := by norm_num
theorem hc11133477 : (K28Cubic.c1 : ZMod 1133477) ≠ 0 := by decide
theorem hpExp1133477 : ¬ 1133477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133501 : Nat.Prime 1133501 := by norm_num
theorem hc11133501 : (K28Cubic.c1 : ZMod 1133501) ≠ 0 := by decide
theorem hpExp1133501 : ¬ 1133501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133507 : Nat.Prime 1133507 := by norm_num
theorem hc11133507 : (K28Cubic.c1 : ZMod 1133507) ≠ 0 := by decide
theorem hpExp1133507 : ¬ 1133507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133513 : Nat.Prime 1133513 := by norm_num
theorem hc11133513 : (K28Cubic.c1 : ZMod 1133513) ≠ 0 := by decide
theorem hpExp1133513 : ¬ 1133513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133519 : Nat.Prime 1133519 := by norm_num
theorem hc11133519 : (K28Cubic.c1 : ZMod 1133519) ≠ 0 := by decide
theorem hpExp1133519 : ¬ 1133519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133537 : Nat.Prime 1133537 := by norm_num
theorem hc11133537 : (K28Cubic.c1 : ZMod 1133537) ≠ 0 := by decide
theorem hpExp1133537 : ¬ 1133537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133591 : Nat.Prime 1133591 := by norm_num
theorem hc11133591 : (K28Cubic.c1 : ZMod 1133591) ≠ 0 := by decide
theorem hpExp1133591 : ¬ 1133591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133623 : Nat.Prime 1133623 := by norm_num
theorem hc11133623 : (K28Cubic.c1 : ZMod 1133623) ≠ 0 := by decide
theorem hpExp1133623 : ¬ 1133623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133651 : Nat.Prime 1133651 := by norm_num
theorem hc11133651 : (K28Cubic.c1 : ZMod 1133651) ≠ 0 := by decide
theorem hpExp1133651 : ¬ 1133651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133659 : Nat.Prime 1133659 := by norm_num
theorem hc11133659 : (K28Cubic.c1 : ZMod 1133659) ≠ 0 := by decide
theorem hpExp1133659 : ¬ 1133659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133677 : Nat.Prime 1133677 := by norm_num
theorem hc11133677 : (K28Cubic.c1 : ZMod 1133677) ≠ 0 := by decide
theorem hpExp1133677 : ¬ 1133677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133681 : Nat.Prime 1133681 := by norm_num
theorem hc11133681 : (K28Cubic.c1 : ZMod 1133681) ≠ 0 := by decide
theorem hpExp1133681 : ¬ 1133681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133683 : Nat.Prime 1133683 := by norm_num
theorem hc11133683 : (K28Cubic.c1 : ZMod 1133683) ≠ 0 := by decide
theorem hpExp1133683 : ¬ 1133683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133689 : Nat.Prime 1133689 := by norm_num
theorem hc11133689 : (K28Cubic.c1 : ZMod 1133689) ≠ 0 := by decide
theorem hpExp1133689 : ¬ 1133689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133731 : Nat.Prime 1133731 := by norm_num
theorem hc11133731 : (K28Cubic.c1 : ZMod 1133731) ≠ 0 := by decide
theorem hpExp1133731 : ¬ 1133731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133789 : Nat.Prime 1133789 := by norm_num
theorem hc11133789 : (K28Cubic.c1 : ZMod 1133789) ≠ 0 := by decide
theorem hpExp1133789 : ¬ 1133789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133809 : Nat.Prime 1133809 := by norm_num
theorem hc11133809 : (K28Cubic.c1 : ZMod 1133809) ≠ 0 := by decide
theorem hpExp1133809 : ¬ 1133809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133819 : Nat.Prime 1133819 := by norm_num
theorem hc11133819 : (K28Cubic.c1 : ZMod 1133819) ≠ 0 := by decide
theorem hpExp1133819 : ¬ 1133819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133827 : Nat.Prime 1133827 := by norm_num
theorem hc11133827 : (K28Cubic.c1 : ZMod 1133827) ≠ 0 := by decide
theorem hpExp1133827 : ¬ 1133827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133837 : Nat.Prime 1133837 := by norm_num
theorem hc11133837 : (K28Cubic.c1 : ZMod 1133837) ≠ 0 := by decide
theorem hpExp1133837 : ¬ 1133837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133843 : Nat.Prime 1133843 := by norm_num
theorem hc11133843 : (K28Cubic.c1 : ZMod 1133843) ≠ 0 := by decide
theorem hpExp1133843 : ¬ 1133843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133851 : Nat.Prime 1133851 := by norm_num
theorem hc11133851 : (K28Cubic.c1 : ZMod 1133851) ≠ 0 := by decide
theorem hpExp1133851 : ¬ 1133851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133893 : Nat.Prime 1133893 := by norm_num
theorem hc11133893 : (K28Cubic.c1 : ZMod 1133893) ≠ 0 := by decide
theorem hpExp1133893 : ¬ 1133893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133903 : Nat.Prime 1133903 := by norm_num
theorem hc11133903 : (K28Cubic.c1 : ZMod 1133903) ≠ 0 := by decide
theorem hpExp1133903 : ¬ 1133903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133911 : Nat.Prime 1133911 := by norm_num
theorem hc11133911 : (K28Cubic.c1 : ZMod 1133911) ≠ 0 := by decide
theorem hpExp1133911 : ¬ 1133911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133933 : Nat.Prime 1133933 := by norm_num
theorem hc11133933 : (K28Cubic.c1 : ZMod 1133933) ≠ 0 := by decide
theorem hpExp1133933 : ¬ 1133933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133947 : Nat.Prime 1133947 := by norm_num
theorem hc11133947 : (K28Cubic.c1 : ZMod 1133947) ≠ 0 := by decide
theorem hpExp1133947 : ¬ 1133947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133959 : Nat.Prime 1133959 := by norm_num
theorem hc11133959 : (K28Cubic.c1 : ZMod 1133959) ≠ 0 := by decide
theorem hpExp1133959 : ¬ 1133959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133963 : Nat.Prime 1133963 := by norm_num
theorem hc11133963 : (K28Cubic.c1 : ZMod 1133963) ≠ 0 := by decide
theorem hpExp1133963 : ¬ 1133963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1133989 : Nat.Prime 1133989 := by norm_num
theorem hc11133989 : (K28Cubic.c1 : ZMod 1133989) ≠ 0 := by decide
theorem hpExp1133989 : ¬ 1133989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1133989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block87808

/-- Raw-root certificates 87808 through 88063; original columns are stored explicitly. -/
def cert87808 : Fin 256 → RootCert := ![
  { original := ⟨87825, by norm_num⟩, p := 1130581, hp := Block87808.hp1130581, r := 388583, t := 947805, hrt := by decide, hc1 := Block87808.hc11130581, hpExp := Block87808.hpExp1130581, ht := by decide },
  { original := ⟨87826, by norm_num⟩, p := 1130587, hp := Block87808.hp1130587, r := 481957, t := 724468, hrt := by decide, hc1 := Block87808.hc11130587, hpExp := Block87808.hpExp1130587, ht := by decide },
  { original := ⟨87827, by norm_num⟩, p := 1130621, hp := Block87808.hp1130621, r := 98400, t := 971967, hrt := by decide, hc1 := Block87808.hc11130621, hpExp := Block87808.hpExp1130621, ht := by decide },
  { original := ⟨87828, by norm_num⟩, p := 1130621, hp := Block87808.hp1130621, r := 294793, t := 869397, hrt := by decide, hc1 := Block87808.hc11130621, hpExp := Block87808.hpExp1130621, ht := by decide },
  { original := ⟨87829, by norm_num⟩, p := 1130621, hp := Block87808.hp1130621, r := 567457, t := 419878, hrt := by decide, hc1 := Block87808.hc11130621, hpExp := Block87808.hpExp1130621, ht := by decide },
  { original := ⟨87830, by norm_num⟩, p := 1130627, hp := Block87808.hp1130627, r := 950554, t := 76625, hrt := by decide, hc1 := Block87808.hc11130627, hpExp := Block87808.hpExp1130627, ht := by decide },
  { original := ⟨87831, by norm_num⟩, p := 1130629, hp := Block87808.hp1130629, r := 964935, t := 977378, hrt := by decide, hc1 := Block87808.hc11130629, hpExp := Block87808.hpExp1130629, ht := by decide },
  { original := ⟨87832, by norm_num⟩, p := 1130639, hp := Block87808.hp1130639, r := 87879, t := 685993, hrt := by decide, hc1 := Block87808.hc11130639, hpExp := Block87808.hpExp1130639, ht := by decide },
  { original := ⟨87833, by norm_num⟩, p := 1130639, hp := Block87808.hp1130639, r := 723239, t := 149564, hrt := by decide, hc1 := Block87808.hc11130639, hpExp := Block87808.hpExp1130639, ht := by decide },
  { original := ⟨87834, by norm_num⟩, p := 1130639, hp := Block87808.hp1130639, r := 970281, t := 295082, hrt := by decide, hc1 := Block87808.hc11130639, hpExp := Block87808.hpExp1130639, ht := by decide },
  { original := ⟨87835, by norm_num⟩, p := 1130641, hp := Block87808.hp1130641, r := 387918, t := 173448, hrt := by decide, hc1 := Block87808.hc11130641, hpExp := Block87808.hpExp1130641, ht := by decide },
  { original := ⟨87836, by norm_num⟩, p := 1130641, hp := Block87808.hp1130641, r := 651641, t := 840290, hrt := by decide, hc1 := Block87808.hc11130641, hpExp := Block87808.hpExp1130641, ht := by decide },
  { original := ⟨87837, by norm_num⟩, p := 1130641, hp := Block87808.hp1130641, r := 999029, t := 116903, hrt := by decide, hc1 := Block87808.hc11130641, hpExp := Block87808.hpExp1130641, ht := by decide },
  { original := ⟨87838, by norm_num⟩, p := 1130651, hp := Block87808.hp1130651, r := 521854, t := 193454, hrt := by decide, hc1 := Block87808.hc11130651, hpExp := Block87808.hpExp1130651, ht := by decide },
  { original := ⟨87839, by norm_num⟩, p := 1130693, hp := Block87808.hp1130693, r := 519520, t := 502380, hrt := by decide, hc1 := Block87808.hc11130693, hpExp := Block87808.hpExp1130693, ht := by decide },
  { original := ⟨87840, by norm_num⟩, p := 1130693, hp := Block87808.hp1130693, r := 535255, t := 607101, hrt := by decide, hc1 := Block87808.hc11130693, hpExp := Block87808.hpExp1130693, ht := by decide },
  { original := ⟨87841, by norm_num⟩, p := 1130693, hp := Block87808.hp1130693, r := 624371, t := 21212, hrt := by decide, hc1 := Block87808.hc11130693, hpExp := Block87808.hpExp1130693, ht := by decide },
  { original := ⟨87842, by norm_num⟩, p := 1130699, hp := Block87808.hp1130699, r := 69367, t := 369744, hrt := by decide, hc1 := Block87808.hc11130699, hpExp := Block87808.hpExp1130699, ht := by decide },
  { original := ⟨87843, by norm_num⟩, p := 1130699, hp := Block87808.hp1130699, r := 165383, t := 77367, hrt := by decide, hc1 := Block87808.hc11130699, hpExp := Block87808.hpExp1130699, ht := by decide },
  { original := ⟨87844, by norm_num⟩, p := 1130699, hp := Block87808.hp1130699, r := 1088268, t := 683588, hrt := by decide, hc1 := Block87808.hc11130699, hpExp := Block87808.hpExp1130699, ht := by decide },
  { original := ⟨87845, by norm_num⟩, p := 1130711, hp := Block87808.hp1130711, r := 308672, t := 995743, hrt := by decide, hc1 := Block87808.hc11130711, hpExp := Block87808.hpExp1130711, ht := by decide },
  { original := ⟨87846, by norm_num⟩, p := 1130741, hp := Block87808.hp1130741, r := 712542, t := 922088, hrt := by decide, hc1 := Block87808.hc11130741, hpExp := Block87808.hpExp1130741, ht := by decide },
  { original := ⟨87847, by norm_num⟩, p := 1130777, hp := Block87808.hp1130777, r := 985506, t := 508831, hrt := by decide, hc1 := Block87808.hc11130777, hpExp := Block87808.hpExp1130777, ht := by decide },
  { original := ⟨87848, by norm_num⟩, p := 1130803, hp := Block87808.hp1130803, r := 1009638, t := 949084, hrt := by decide, hc1 := Block87808.hc11130803, hpExp := Block87808.hpExp1130803, ht := by decide },
  { original := ⟨87849, by norm_num⟩, p := 1130807, hp := Block87808.hp1130807, r := 34350, t := 985902, hrt := by decide, hc1 := Block87808.hc11130807, hpExp := Block87808.hpExp1130807, ht := by decide },
  { original := ⟨87850, by norm_num⟩, p := 1130807, hp := Block87808.hp1130807, r := 422276, t := 152423, hrt := by decide, hc1 := Block87808.hc11130807, hpExp := Block87808.hpExp1130807, ht := by decide },
  { original := ⟨87851, by norm_num⟩, p := 1130807, hp := Block87808.hp1130807, r := 1011008, t := 1123289, hrt := by decide, hc1 := Block87808.hc11130807, hpExp := Block87808.hpExp1130807, ht := by decide },
  { original := ⟨87852, by norm_num⟩, p := 1130809, hp := Block87808.hp1130809, r := 549412, t := 79863, hrt := by decide, hc1 := Block87808.hc11130809, hpExp := Block87808.hpExp1130809, ht := by decide },
  { original := ⟨87853, by norm_num⟩, p := 1130809, hp := Block87808.hp1130809, r := 653848, t := 173884, hrt := by decide, hc1 := Block87808.hc11130809, hpExp := Block87808.hpExp1130809, ht := by decide },
  { original := ⟨87854, by norm_num⟩, p := 1130809, hp := Block87808.hp1130809, r := 905458, t := 877062, hrt := by decide, hc1 := Block87808.hc11130809, hpExp := Block87808.hpExp1130809, ht := by decide },
  { original := ⟨87855, by norm_num⟩, p := 1130813, hp := Block87808.hp1130813, r := 1127187, t := 82376, hrt := by decide, hc1 := Block87808.hc11130813, hpExp := Block87808.hpExp1130813, ht := by decide },
  { original := ⟨87856, by norm_num⟩, p := 1130819, hp := Block87808.hp1130819, r := 861963, t := 535908, hrt := by decide, hc1 := Block87808.hc11130819, hpExp := Block87808.hpExp1130819, ht := by decide },
  { original := ⟨87857, by norm_num⟩, p := 1130827, hp := Block87808.hp1130827, r := 439480, t := 513540, hrt := by decide, hc1 := Block87808.hc11130827, hpExp := Block87808.hpExp1130827, ht := by decide },
  { original := ⟨87858, by norm_num⟩, p := 1130863, hp := Block87808.hp1130863, r := 399287, t := 416753, hrt := by decide, hc1 := Block87808.hc11130863, hpExp := Block87808.hpExp1130863, ht := by decide },
  { original := ⟨87859, by norm_num⟩, p := 1130929, hp := Block87808.hp1130929, r := 152001, t := 748564, hrt := by decide, hc1 := Block87808.hc11130929, hpExp := Block87808.hpExp1130929, ht := by decide },
  { original := ⟨87860, by norm_num⟩, p := 1130929, hp := Block87808.hp1130929, r := 281545, t := 315252, hrt := by decide, hc1 := Block87808.hc11130929, hpExp := Block87808.hpExp1130929, ht := by decide },
  { original := ⟨87861, by norm_num⟩, p := 1130929, hp := Block87808.hp1130929, r := 346396, t := 67113, hrt := by decide, hc1 := Block87808.hc11130929, hpExp := Block87808.hpExp1130929, ht := by decide },
  { original := ⟨87862, by norm_num⟩, p := 1130947, hp := Block87808.hp1130947, r := 1095054, t := 591178, hrt := by decide, hc1 := Block87808.hc11130947, hpExp := Block87808.hpExp1130947, ht := by decide },
  { original := ⟨87863, by norm_num⟩, p := 1130963, hp := Block87808.hp1130963, r := 138110, t := 756878, hrt := by decide, hc1 := Block87808.hc11130963, hpExp := Block87808.hpExp1130963, ht := by decide },
  { original := ⟨87864, by norm_num⟩, p := 1130981, hp := Block87808.hp1130981, r := 79507, t := 271290, hrt := by decide, hc1 := Block87808.hc11130981, hpExp := Block87808.hpExp1130981, ht := by decide },
  { original := ⟨87865, by norm_num⟩, p := 1130981, hp := Block87808.hp1130981, r := 480760, t := 158438, hrt := by decide, hc1 := Block87808.hc11130981, hpExp := Block87808.hpExp1130981, ht := by decide },
  { original := ⟨87866, by norm_num⟩, p := 1130981, hp := Block87808.hp1130981, r := 517133, t := 701253, hrt := by decide, hc1 := Block87808.hc11130981, hpExp := Block87808.hpExp1130981, ht := by decide },
  { original := ⟨87867, by norm_num⟩, p := 1131023, hp := Block87808.hp1131023, r := 870028, t := 537359, hrt := by decide, hc1 := Block87808.hc11131023, hpExp := Block87808.hpExp1131023, ht := by decide },
  { original := ⟨87868, by norm_num⟩, p := 1131079, hp := Block87808.hp1131079, r := 358373, t := 828728, hrt := by decide, hc1 := Block87808.hc11131079, hpExp := Block87808.hpExp1131079, ht := by decide },
  { original := ⟨87869, by norm_num⟩, p := 1131113, hp := Block87808.hp1131113, r := 1003475, t := 305930, hrt := by decide, hc1 := Block87808.hc11131113, hpExp := Block87808.hpExp1131113, ht := by decide },
  { original := ⟨87870, by norm_num⟩, p := 1131131, hp := Block87808.hp1131131, r := 43740, t := 217671, hrt := by decide, hc1 := Block87808.hc11131131, hpExp := Block87808.hpExp1131131, ht := by decide },
  { original := ⟨87871, by norm_num⟩, p := 1131133, hp := Block87808.hp1131133, r := 805243, t := 1097300, hrt := by decide, hc1 := Block87808.hc11131133, hpExp := Block87808.hpExp1131133, ht := by decide },
  { original := ⟨87872, by norm_num⟩, p := 1131139, hp := Block87808.hp1131139, r := 884604, t := 27722, hrt := by decide, hc1 := Block87808.hc11131139, hpExp := Block87808.hpExp1131139, ht := by decide },
  { original := ⟨87873, by norm_num⟩, p := 1131181, hp := Block87808.hp1131181, r := 379656, t := 701012, hrt := by decide, hc1 := Block87808.hc11131181, hpExp := Block87808.hpExp1131181, ht := by decide },
  { original := ⟨87874, by norm_num⟩, p := 1131181, hp := Block87808.hp1131181, r := 521999, t := 1084463, hrt := by decide, hc1 := Block87808.hc11131181, hpExp := Block87808.hpExp1131181, ht := by decide },
  { original := ⟨87875, by norm_num⟩, p := 1131181, hp := Block87808.hp1131181, r := 708661, t := 476887, hrt := by decide, hc1 := Block87808.hc11131181, hpExp := Block87808.hpExp1131181, ht := by decide },
  { original := ⟨87876, by norm_num⟩, p := 1131191, hp := Block87808.hp1131191, r := 447169, t := 242575, hrt := by decide, hc1 := Block87808.hc11131191, hpExp := Block87808.hpExp1131191, ht := by decide },
  { original := ⟨87877, by norm_num⟩, p := 1131253, hp := Block87808.hp1131253, r := 271439, t := 307751, hrt := by decide, hc1 := Block87808.hc11131253, hpExp := Block87808.hpExp1131253, ht := by decide },
  { original := ⟨87878, by norm_num⟩, p := 1131253, hp := Block87808.hp1131253, r := 545420, t := 972306, hrt := by decide, hc1 := Block87808.hc11131253, hpExp := Block87808.hpExp1131253, ht := by decide },
  { original := ⟨87879, by norm_num⟩, p := 1131253, hp := Block87808.hp1131253, r := 842229, t := 982449, hrt := by decide, hc1 := Block87808.hc11131253, hpExp := Block87808.hpExp1131253, ht := by decide },
  { original := ⟨87880, by norm_num⟩, p := 1131259, hp := Block87808.hp1131259, r := 405989, t := 378179, hrt := by decide, hc1 := Block87808.hc11131259, hpExp := Block87808.hpExp1131259, ht := by decide },
  { original := ⟨87881, by norm_num⟩, p := 1131259, hp := Block87808.hp1131259, r := 418212, t := 1097651, hrt := by decide, hc1 := Block87808.hc11131259, hpExp := Block87808.hpExp1131259, ht := by decide },
  { original := ⟨87882, by norm_num⟩, p := 1131259, hp := Block87808.hp1131259, r := 1047061, t := 786688, hrt := by decide, hc1 := Block87808.hc11131259, hpExp := Block87808.hpExp1131259, ht := by decide },
  { original := ⟨87883, by norm_num⟩, p := 1131271, hp := Block87808.hp1131271, r := 146448, t := 465133, hrt := by decide, hc1 := Block87808.hc11131271, hpExp := Block87808.hpExp1131271, ht := by decide },
  { original := ⟨87884, by norm_num⟩, p := 1131307, hp := Block87808.hp1131307, r := 230362, t := 13276, hrt := by decide, hc1 := Block87808.hc11131307, hpExp := Block87808.hpExp1131307, ht := by decide },
  { original := ⟨87885, by norm_num⟩, p := 1131307, hp := Block87808.hp1131307, r := 231515, t := 761385, hrt := by decide, hc1 := Block87808.hc11131307, hpExp := Block87808.hpExp1131307, ht := by decide },
  { original := ⟨87886, by norm_num⟩, p := 1131307, hp := Block87808.hp1131307, r := 498984, t := 356646, hrt := by decide, hc1 := Block87808.hc11131307, hpExp := Block87808.hpExp1131307, ht := by decide },
  { original := ⟨87887, by norm_num⟩, p := 1131329, hp := Block87808.hp1131329, r := 198619, t := 35519, hrt := by decide, hc1 := Block87808.hc11131329, hpExp := Block87808.hpExp1131329, ht := by decide },
  { original := ⟨87888, by norm_num⟩, p := 1131329, hp := Block87808.hp1131329, r := 382158, t := 269482, hrt := by decide, hc1 := Block87808.hc11131329, hpExp := Block87808.hpExp1131329, ht := by decide },
  { original := ⟨87889, by norm_num⟩, p := 1131329, hp := Block87808.hp1131329, r := 897298, t := 826328, hrt := by decide, hc1 := Block87808.hc11131329, hpExp := Block87808.hpExp1131329, ht := by decide },
  { original := ⟨87890, by norm_num⟩, p := 1131341, hp := Block87808.hp1131341, r := 600329, t := 205603, hrt := by decide, hc1 := Block87808.hc11131341, hpExp := Block87808.hpExp1131341, ht := by decide },
  { original := ⟨87891, by norm_num⟩, p := 1131343, hp := Block87808.hp1131343, r := 406187, t := 744190, hrt := by decide, hc1 := Block87808.hc11131343, hpExp := Block87808.hpExp1131343, ht := by decide },
  { original := ⟨87892, by norm_num⟩, p := 1131379, hp := Block87808.hp1131379, r := 458691, t := 810035, hrt := by decide, hc1 := Block87808.hc11131379, hpExp := Block87808.hpExp1131379, ht := by decide },
  { original := ⟨87893, by norm_num⟩, p := 1131397, hp := Block87808.hp1131397, r := 935125, t := 293740, hrt := by decide, hc1 := Block87808.hc11131397, hpExp := Block87808.hpExp1131397, ht := by decide },
  { original := ⟨87894, by norm_num⟩, p := 1131413, hp := Block87808.hp1131413, r := 523594, t := 602547, hrt := by decide, hc1 := Block87808.hc11131413, hpExp := Block87808.hpExp1131413, ht := by decide },
  { original := ⟨87895, by norm_num⟩, p := 1131419, hp := Block87808.hp1131419, r := 316086, t := 365311, hrt := by decide, hc1 := Block87808.hc11131419, hpExp := Block87808.hpExp1131419, ht := by decide },
  { original := ⟨87896, by norm_num⟩, p := 1131437, hp := Block87808.hp1131437, r := 4013, t := 385702, hrt := by decide, hc1 := Block87808.hc11131437, hpExp := Block87808.hpExp1131437, ht := by decide },
  { original := ⟨87897, by norm_num⟩, p := 1131437, hp := Block87808.hp1131437, r := 217783, t := 484529, hrt := by decide, hc1 := Block87808.hc11131437, hpExp := Block87808.hpExp1131437, ht := by decide },
  { original := ⟨87898, by norm_num⟩, p := 1131437, hp := Block87808.hp1131437, r := 279103, t := 261206, hrt := by decide, hc1 := Block87808.hc11131437, hpExp := Block87808.hpExp1131437, ht := by decide },
  { original := ⟨87899, by norm_num⟩, p := 1131451, hp := Block87808.hp1131451, r := 1114716, t := 940089, hrt := by decide, hc1 := Block87808.hc11131451, hpExp := Block87808.hpExp1131451, ht := by decide },
  { original := ⟨87900, by norm_num⟩, p := 1131467, hp := Block87808.hp1131467, r := 460036, t := 280322, hrt := by decide, hc1 := Block87808.hc11131467, hpExp := Block87808.hpExp1131467, ht := by decide },
  { original := ⟨87901, by norm_num⟩, p := 1131479, hp := Block87808.hp1131479, r := 284481, t := 57890, hrt := by decide, hc1 := Block87808.hc11131479, hpExp := Block87808.hpExp1131479, ht := by decide },
  { original := ⟨87902, by norm_num⟩, p := 1131509, hp := Block87808.hp1131509, r := 5258, t := 40488, hrt := by decide, hc1 := Block87808.hc11131509, hpExp := Block87808.hpExp1131509, ht := by decide },
  { original := ⟨87903, by norm_num⟩, p := 1131547, hp := Block87808.hp1131547, r := 191882, t := 339838, hrt := by decide, hc1 := Block87808.hc11131547, hpExp := Block87808.hpExp1131547, ht := by decide },
  { original := ⟨87904, by norm_num⟩, p := 1131553, hp := Block87808.hp1131553, r := 144684, t := 603295, hrt := by decide, hc1 := Block87808.hc11131553, hpExp := Block87808.hpExp1131553, ht := by decide },
  { original := ⟨87905, by norm_num⟩, p := 1131569, hp := Block87808.hp1131569, r := 199517, t := 757176, hrt := by decide, hc1 := Block87808.hc11131569, hpExp := Block87808.hpExp1131569, ht := by decide },
  { original := ⟨87906, by norm_num⟩, p := 1131617, hp := Block87808.hp1131617, r := 687587, t := 336432, hrt := by decide, hc1 := Block87808.hc11131617, hpExp := Block87808.hpExp1131617, ht := by decide },
  { original := ⟨87907, by norm_num⟩, p := 1131629, hp := Block87808.hp1131629, r := 500205, t := 596150, hrt := by decide, hc1 := Block87808.hc11131629, hpExp := Block87808.hpExp1131629, ht := by decide },
  { original := ⟨87908, by norm_num⟩, p := 1131643, hp := Block87808.hp1131643, r := 713737, t := 895844, hrt := by decide, hc1 := Block87808.hc11131643, hpExp := Block87808.hpExp1131643, ht := by decide },
  { original := ⟨87909, by norm_num⟩, p := 1131653, hp := Block87808.hp1131653, r := 142214, t := 152043, hrt := by decide, hc1 := Block87808.hc11131653, hpExp := Block87808.hpExp1131653, ht := by decide },
  { original := ⟨87910, by norm_num⟩, p := 1131671, hp := Block87808.hp1131671, r := 57778, t := 260759, hrt := by decide, hc1 := Block87808.hc11131671, hpExp := Block87808.hpExp1131671, ht := by decide },
  { original := ⟨87911, by norm_num⟩, p := 1131737, hp := Block87808.hp1131737, r := 847735, t := 607079, hrt := by decide, hc1 := Block87808.hc11131737, hpExp := Block87808.hpExp1131737, ht := by decide },
  { original := ⟨87912, by norm_num⟩, p := 1131749, hp := Block87808.hp1131749, r := 599582, t := 513584, hrt := by decide, hc1 := Block87808.hc11131749, hpExp := Block87808.hpExp1131749, ht := by decide },
  { original := ⟨87913, by norm_num⟩, p := 1131751, hp := Block87808.hp1131751, r := 969943, t := 834746, hrt := by decide, hc1 := Block87808.hc11131751, hpExp := Block87808.hpExp1131751, ht := by decide },
  { original := ⟨87914, by norm_num⟩, p := 1131799, hp := Block87808.hp1131799, r := 530822, t := 923679, hrt := by decide, hc1 := Block87808.hc11131799, hpExp := Block87808.hpExp1131799, ht := by decide },
  { original := ⟨87915, by norm_num⟩, p := 1131821, hp := Block87808.hp1131821, r := 1032492, t := 251320, hrt := by decide, hc1 := Block87808.hc11131821, hpExp := Block87808.hpExp1131821, ht := by decide },
  { original := ⟨87916, by norm_num⟩, p := 1131829, hp := Block87808.hp1131829, r := 633665, t := 447558, hrt := by decide, hc1 := Block87808.hc11131829, hpExp := Block87808.hpExp1131829, ht := by decide },
  { original := ⟨87917, by norm_num⟩, p := 1131839, hp := Block87808.hp1131839, r := 1071413, t := 251265, hrt := by decide, hc1 := Block87808.hc11131839, hpExp := Block87808.hpExp1131839, ht := by decide },
  { original := ⟨87918, by norm_num⟩, p := 1131881, hp := Block87808.hp1131881, r := 145305, t := 908407, hrt := by decide, hc1 := Block87808.hc11131881, hpExp := Block87808.hpExp1131881, ht := by decide },
  { original := ⟨87919, by norm_num⟩, p := 1131881, hp := Block87808.hp1131881, r := 415338, t := 1114663, hrt := by decide, hc1 := Block87808.hc11131881, hpExp := Block87808.hpExp1131881, ht := by decide },
  { original := ⟨87920, by norm_num⟩, p := 1131881, hp := Block87808.hp1131881, r := 1103302, t := 240692, hrt := by decide, hc1 := Block87808.hc11131881, hpExp := Block87808.hpExp1131881, ht := by decide },
  { original := ⟨87921, by norm_num⟩, p := 1131883, hp := Block87808.hp1131883, r := 272109, t := 326008, hrt := by decide, hc1 := Block87808.hc11131883, hpExp := Block87808.hpExp1131883, ht := by decide },
  { original := ⟨87922, by norm_num⟩, p := 1131913, hp := Block87808.hp1131913, r := 6610, t := 369799, hrt := by decide, hc1 := Block87808.hc11131913, hpExp := Block87808.hpExp1131913, ht := by decide },
  { original := ⟨87923, by norm_num⟩, p := 1131913, hp := Block87808.hp1131913, r := 54812, t := 220445, hrt := by decide, hc1 := Block87808.hc11131913, hpExp := Block87808.hpExp1131913, ht := by decide },
  { original := ⟨87924, by norm_num⟩, p := 1131913, hp := Block87808.hp1131913, r := 456809, t := 541669, hrt := by decide, hc1 := Block87808.hc11131913, hpExp := Block87808.hpExp1131913, ht := by decide },
  { original := ⟨87925, by norm_num⟩, p := 1131917, hp := Block87808.hp1131917, r := 32906, t := 950270, hrt := by decide, hc1 := Block87808.hc11131917, hpExp := Block87808.hpExp1131917, ht := by decide },
  { original := ⟨87926, by norm_num⟩, p := 1131917, hp := Block87808.hp1131917, r := 977619, t := 56767, hrt := by decide, hc1 := Block87808.hc11131917, hpExp := Block87808.hpExp1131917, ht := by decide },
  { original := ⟨87927, by norm_num⟩, p := 1131917, hp := Block87808.hp1131917, r := 1059664, t := 124880, hrt := by decide, hc1 := Block87808.hc11131917, hpExp := Block87808.hpExp1131917, ht := by decide },
  { original := ⟨87928, by norm_num⟩, p := 1131919, hp := Block87808.hp1131919, r := 202128, t := 708311, hrt := by decide, hc1 := Block87808.hc11131919, hpExp := Block87808.hpExp1131919, ht := by decide },
  { original := ⟨87929, by norm_num⟩, p := 1131959, hp := Block87808.hp1131959, r := 111170, t := 847962, hrt := by decide, hc1 := Block87808.hc11131959, hpExp := Block87808.hpExp1131959, ht := by decide },
  { original := ⟨87930, by norm_num⟩, p := 1131959, hp := Block87808.hp1131959, r := 146918, t := 124588, hrt := by decide, hc1 := Block87808.hc11131959, hpExp := Block87808.hpExp1131959, ht := by decide },
  { original := ⟨87931, by norm_num⟩, p := 1131959, hp := Block87808.hp1131959, r := 543181, t := 159409, hrt := by decide, hc1 := Block87808.hc11131959, hpExp := Block87808.hpExp1131959, ht := by decide },
  { original := ⟨87932, by norm_num⟩, p := 1131973, hp := Block87808.hp1131973, r := 204763, t := 789417, hrt := by decide, hc1 := Block87808.hc11131973, hpExp := Block87808.hpExp1131973, ht := by decide },
  { original := ⟨87933, by norm_num⟩, p := 1132003, hp := Block87808.hp1132003, r := 418366, t := 784943, hrt := by decide, hc1 := Block87808.hc11132003, hpExp := Block87808.hpExp1132003, ht := by decide },
  { original := ⟨87934, by norm_num⟩, p := 1132009, hp := Block87808.hp1132009, r := 631749, t := 584100, hrt := by decide, hc1 := Block87808.hc11132009, hpExp := Block87808.hpExp1132009, ht := by decide },
  { original := ⟨87935, by norm_num⟩, p := 1132063, hp := Block87808.hp1132063, r := 524640, t := 129392, hrt := by decide, hc1 := Block87808.hc11132063, hpExp := Block87808.hpExp1132063, ht := by decide },
  { original := ⟨87936, by norm_num⟩, p := 1132067, hp := Block87808.hp1132067, r := 929652, t := 257275, hrt := by decide, hc1 := Block87808.hc11132067, hpExp := Block87808.hpExp1132067, ht := by decide },
  { original := ⟨87937, by norm_num⟩, p := 1132091, hp := Block87808.hp1132091, r := 49540, t := 915448, hrt := by decide, hc1 := Block87808.hc11132091, hpExp := Block87808.hpExp1132091, ht := by decide },
  { original := ⟨87938, by norm_num⟩, p := 1132091, hp := Block87808.hp1132091, r := 401031, t := 1124692, hrt := by decide, hc1 := Block87808.hc11132091, hpExp := Block87808.hpExp1132091, ht := by decide },
  { original := ⟨87939, by norm_num⟩, p := 1132091, hp := Block87808.hp1132091, r := 487471, t := 224042, hrt := by decide, hc1 := Block87808.hc11132091, hpExp := Block87808.hpExp1132091, ht := by decide },
  { original := ⟨87940, by norm_num⟩, p := 1132123, hp := Block87808.hp1132123, r := 308070, t := 207635, hrt := by decide, hc1 := Block87808.hc11132123, hpExp := Block87808.hpExp1132123, ht := by decide },
  { original := ⟨87941, by norm_num⟩, p := 1132123, hp := Block87808.hp1132123, r := 533897, t := 315261, hrt := by decide, hc1 := Block87808.hc11132123, hpExp := Block87808.hpExp1132123, ht := by decide },
  { original := ⟨87942, by norm_num⟩, p := 1132123, hp := Block87808.hp1132123, r := 897120, t := 609227, hrt := by decide, hc1 := Block87808.hc11132123, hpExp := Block87808.hpExp1132123, ht := by decide },
  { original := ⟨87943, by norm_num⟩, p := 1132141, hp := Block87808.hp1132141, r := 660274, t := 592489, hrt := by decide, hc1 := Block87808.hc11132141, hpExp := Block87808.hpExp1132141, ht := by decide },
  { original := ⟨87944, by norm_num⟩, p := 1132177, hp := Block87808.hp1132177, r := 130782, t := 906140, hrt := by decide, hc1 := Block87808.hc11132177, hpExp := Block87808.hpExp1132177, ht := by decide },
  { original := ⟨87945, by norm_num⟩, p := 1132259, hp := Block87808.hp1132259, r := 274604, t := 557954, hrt := by decide, hc1 := Block87808.hc11132259, hpExp := Block87808.hpExp1132259, ht := by decide },
  { original := ⟨87946, by norm_num⟩, p := 1132259, hp := Block87808.hp1132259, r := 335390, t := 967959, hrt := by decide, hc1 := Block87808.hc11132259, hpExp := Block87808.hpExp1132259, ht := by decide },
  { original := ⟨87947, by norm_num⟩, p := 1132259, hp := Block87808.hp1132259, r := 577105, t := 738605, hrt := by decide, hc1 := Block87808.hc11132259, hpExp := Block87808.hpExp1132259, ht := by decide },
  { original := ⟨87948, by norm_num⟩, p := 1132291, hp := Block87808.hp1132291, r := 577609, t := 1076135, hrt := by decide, hc1 := Block87808.hc11132291, hpExp := Block87808.hpExp1132291, ht := by decide },
  { original := ⟨87949, by norm_num⟩, p := 1132301, hp := Block87808.hp1132301, r := 1098734, t := 178278, hrt := by decide, hc1 := Block87808.hc11132301, hpExp := Block87808.hpExp1132301, ht := by decide },
  { original := ⟨87950, by norm_num⟩, p := 1132309, hp := Block87808.hp1132309, r := 402511, t := 22427, hrt := by decide, hc1 := Block87808.hc11132309, hpExp := Block87808.hpExp1132309, ht := by decide },
  { original := ⟨87951, by norm_num⟩, p := 1132393, hp := Block87808.hp1132393, r := 101629, t := 657914, hrt := by decide, hc1 := Block87808.hc11132393, hpExp := Block87808.hpExp1132393, ht := by decide },
  { original := ⟨87952, by norm_num⟩, p := 1132403, hp := Block87808.hp1132403, r := 766760, t := 1114063, hrt := by decide, hc1 := Block87808.hc11132403, hpExp := Block87808.hpExp1132403, ht := by decide },
  { original := ⟨87953, by norm_num⟩, p := 1132409, hp := Block87808.hp1132409, r := 141941, t := 942405, hrt := by decide, hc1 := Block87808.hc11132409, hpExp := Block87808.hpExp1132409, ht := by decide },
  { original := ⟨87954, by norm_num⟩, p := 1132409, hp := Block87808.hp1132409, r := 233612, t := 667394, hrt := by decide, hc1 := Block87808.hc11132409, hpExp := Block87808.hpExp1132409, ht := by decide },
  { original := ⟨87955, by norm_num⟩, p := 1132409, hp := Block87808.hp1132409, r := 401658, t := 655019, hrt := by decide, hc1 := Block87808.hc11132409, hpExp := Block87808.hpExp1132409, ht := by decide },
  { original := ⟨87956, by norm_num⟩, p := 1132423, hp := Block87808.hp1132423, r := 199136, t := 884390, hrt := by decide, hc1 := Block87808.hc11132423, hpExp := Block87808.hpExp1132423, ht := by decide },
  { original := ⟨87957, by norm_num⟩, p := 1132463, hp := Block87808.hp1132463, r := 346064, t := 474939, hrt := by decide, hc1 := Block87808.hc11132463, hpExp := Block87808.hpExp1132463, ht := by decide },
  { original := ⟨87958, by norm_num⟩, p := 1132471, hp := Block87808.hp1132471, r := 77261, t := 860527, hrt := by decide, hc1 := Block87808.hc11132471, hpExp := Block87808.hpExp1132471, ht := by decide },
  { original := ⟨87959, by norm_num⟩, p := 1132477, hp := Block87808.hp1132477, r := 68620, t := 181368, hrt := by decide, hc1 := Block87808.hc11132477, hpExp := Block87808.hpExp1132477, ht := by decide },
  { original := ⟨87960, by norm_num⟩, p := 1132477, hp := Block87808.hp1132477, r := 188583, t := 208992, hrt := by decide, hc1 := Block87808.hc11132477, hpExp := Block87808.hpExp1132477, ht := by decide },
  { original := ⟨87961, by norm_num⟩, p := 1132477, hp := Block87808.hp1132477, r := 1020591, t := 742117, hrt := by decide, hc1 := Block87808.hc11132477, hpExp := Block87808.hpExp1132477, ht := by decide },
  { original := ⟨87962, by norm_num⟩, p := 1132487, hp := Block87808.hp1132487, r := 765530, t := 1025852, hrt := by decide, hc1 := Block87808.hc11132487, hpExp := Block87808.hpExp1132487, ht := by decide },
  { original := ⟨87963, by norm_num⟩, p := 1132511, hp := Block87808.hp1132511, r := 353281, t := 885353, hrt := by decide, hc1 := Block87808.hc11132511, hpExp := Block87808.hpExp1132511, ht := by decide },
  { original := ⟨87964, by norm_num⟩, p := 1132519, hp := Block87808.hp1132519, r := 77230, t := 49478, hrt := by decide, hc1 := Block87808.hc11132519, hpExp := Block87808.hpExp1132519, ht := by decide },
  { original := ⟨87965, by norm_num⟩, p := 1132519, hp := Block87808.hp1132519, r := 503705, t := 1126068, hrt := by decide, hc1 := Block87808.hc11132519, hpExp := Block87808.hpExp1132519, ht := by decide },
  { original := ⟨87966, by norm_num⟩, p := 1132519, hp := Block87808.hp1132519, r := 788075, t := 1089492, hrt := by decide, hc1 := Block87808.hc11132519, hpExp := Block87808.hpExp1132519, ht := by decide },
  { original := ⟨87967, by norm_num⟩, p := 1132541, hp := Block87808.hp1132541, r := 331004, t := 774206, hrt := by decide, hc1 := Block87808.hc11132541, hpExp := Block87808.hpExp1132541, ht := by decide },
  { original := ⟨87968, by norm_num⟩, p := 1132541, hp := Block87808.hp1132541, r := 411967, t := 1023243, hrt := by decide, hc1 := Block87808.hc11132541, hpExp := Block87808.hpExp1132541, ht := by decide },
  { original := ⟨87969, by norm_num⟩, p := 1132541, hp := Block87808.hp1132541, r := 655730, t := 467633, hrt := by decide, hc1 := Block87808.hc11132541, hpExp := Block87808.hpExp1132541, ht := by decide },
  { original := ⟨87970, by norm_num⟩, p := 1132561, hp := Block87808.hp1132561, r := 208152, t := 53867, hrt := by decide, hc1 := Block87808.hc11132561, hpExp := Block87808.hpExp1132561, ht := by decide },
  { original := ⟨87971, by norm_num⟩, p := 1132583, hp := Block87808.hp1132583, r := 738815, t := 540783, hrt := by decide, hc1 := Block87808.hc11132583, hpExp := Block87808.hpExp1132583, ht := by decide },
  { original := ⟨87972, by norm_num⟩, p := 1132601, hp := Block87808.hp1132601, r := 207762, t := 292053, hrt := by decide, hc1 := Block87808.hc11132601, hpExp := Block87808.hpExp1132601, ht := by decide },
  { original := ⟨87973, by norm_num⟩, p := 1132603, hp := Block87808.hp1132603, r := 1044381, t := 618208, hrt := by decide, hc1 := Block87808.hc11132603, hpExp := Block87808.hpExp1132603, ht := by decide },
  { original := ⟨87974, by norm_num⟩, p := 1132627, hp := Block87808.hp1132627, r := 99517, t := 830352, hrt := by decide, hc1 := Block87808.hc11132627, hpExp := Block87808.hpExp1132627, ht := by decide },
  { original := ⟨87975, by norm_num⟩, p := 1132627, hp := Block87808.hp1132627, r := 160393, t := 562238, hrt := by decide, hc1 := Block87808.hc11132627, hpExp := Block87808.hpExp1132627, ht := by decide },
  { original := ⟨87976, by norm_num⟩, p := 1132627, hp := Block87808.hp1132627, r := 311802, t := 872664, hrt := by decide, hc1 := Block87808.hc11132627, hpExp := Block87808.hpExp1132627, ht := by decide },
  { original := ⟨87977, by norm_num⟩, p := 1132633, hp := Block87808.hp1132633, r := 442387, t := 915683, hrt := by decide, hc1 := Block87808.hc11132633, hpExp := Block87808.hpExp1132633, ht := by decide },
  { original := ⟨87978, by norm_num⟩, p := 1132643, hp := Block87808.hp1132643, r := 913360, t := 18111, hrt := by decide, hc1 := Block87808.hc11132643, hpExp := Block87808.hpExp1132643, ht := by decide },
  { original := ⟨87979, by norm_num⟩, p := 1132673, hp := Block87808.hp1132673, r := 146840, t := 323842, hrt := by decide, hc1 := Block87808.hc11132673, hpExp := Block87808.hpExp1132673, ht := by decide },
  { original := ⟨87980, by norm_num⟩, p := 1132673, hp := Block87808.hp1132673, r := 789013, t := 1033430, hrt := by decide, hc1 := Block87808.hc11132673, hpExp := Block87808.hpExp1132673, ht := by decide },
  { original := ⟨87981, by norm_num⟩, p := 1132673, hp := Block87808.hp1132673, r := 827203, t := 908074, hrt := by decide, hc1 := Block87808.hc11132673, hpExp := Block87808.hpExp1132673, ht := by decide },
  { original := ⟨87982, by norm_num⟩, p := 1132679, hp := Block87808.hp1132679, r := 260201, t := 762405, hrt := by decide, hc1 := Block87808.hc11132679, hpExp := Block87808.hpExp1132679, ht := by decide },
  { original := ⟨87983, by norm_num⟩, p := 1132679, hp := Block87808.hp1132679, r := 263313, t := 1019907, hrt := by decide, hc1 := Block87808.hc11132679, hpExp := Block87808.hpExp1132679, ht := by decide },
  { original := ⟨87984, by norm_num⟩, p := 1132679, hp := Block87808.hp1132679, r := 496036, t := 483046, hrt := by decide, hc1 := Block87808.hc11132679, hpExp := Block87808.hpExp1132679, ht := by decide },
  { original := ⟨87985, by norm_num⟩, p := 1132697, hp := Block87808.hp1132697, r := 603932, t := 287689, hrt := by decide, hc1 := Block87808.hc11132697, hpExp := Block87808.hpExp1132697, ht := by decide },
  { original := ⟨87986, by norm_num⟩, p := 1132721, hp := Block87808.hp1132721, r := 262547, t := 652896, hrt := by decide, hc1 := Block87808.hc11132721, hpExp := Block87808.hpExp1132721, ht := by decide },
  { original := ⟨87987, by norm_num⟩, p := 1132753, hp := Block87808.hp1132753, r := 357393, t := 1062227, hrt := by decide, hc1 := Block87808.hc11132753, hpExp := Block87808.hpExp1132753, ht := by decide },
  { original := ⟨87988, by norm_num⟩, p := 1132753, hp := Block87808.hp1132753, r := 837208, t := 1098649, hrt := by decide, hc1 := Block87808.hc11132753, hpExp := Block87808.hpExp1132753, ht := by decide },
  { original := ⟨87989, by norm_num⟩, p := 1132753, hp := Block87808.hp1132753, r := 894414, t := 104630, hrt := by decide, hc1 := Block87808.hc11132753, hpExp := Block87808.hpExp1132753, ht := by decide },
  { original := ⟨87990, by norm_num⟩, p := 1132787, hp := Block87808.hp1132787, r := 155239, t := 1131993, hrt := by decide, hc1 := Block87808.hc11132787, hpExp := Block87808.hpExp1132787, ht := by decide },
  { original := ⟨87991, by norm_num⟩, p := 1132787, hp := Block87808.hp1132787, r := 869850, t := 861245, hrt := by decide, hc1 := Block87808.hc11132787, hpExp := Block87808.hpExp1132787, ht := by decide },
  { original := ⟨87992, by norm_num⟩, p := 1132787, hp := Block87808.hp1132787, r := 1058462, t := 272336, hrt := by decide, hc1 := Block87808.hc11132787, hpExp := Block87808.hpExp1132787, ht := by decide },
  { original := ⟨87993, by norm_num⟩, p := 1132793, hp := Block87808.hp1132793, r := 825519, t := 247267, hrt := by decide, hc1 := Block87808.hc11132793, hpExp := Block87808.hpExp1132793, ht := by decide },
  { original := ⟨87994, by norm_num⟩, p := 1132811, hp := Block87808.hp1132811, r := 369927, t := 1111210, hrt := by decide, hc1 := Block87808.hc11132811, hpExp := Block87808.hpExp1132811, ht := by decide },
  { original := ⟨87995, by norm_num⟩, p := 1132823, hp := Block87808.hp1132823, r := 660621, t := 1054168, hrt := by decide, hc1 := Block87808.hc11132823, hpExp := Block87808.hpExp1132823, ht := by decide },
  { original := ⟨87996, by norm_num⟩, p := 1132909, hp := Block87808.hp1132909, r := 510004, t := 574593, hrt := by decide, hc1 := Block87808.hc11132909, hpExp := Block87808.hpExp1132909, ht := by decide },
  { original := ⟨87997, by norm_num⟩, p := 1132969, hp := Block87808.hp1132969, r := 627233, t := 834217, hrt := by decide, hc1 := Block87808.hc11132969, hpExp := Block87808.hpExp1132969, ht := by decide },
  { original := ⟨87998, by norm_num⟩, p := 1132979, hp := Block87808.hp1132979, r := 45732, t := 81056, hrt := by decide, hc1 := Block87808.hc11132979, hpExp := Block87808.hpExp1132979, ht := by decide },
  { original := ⟨87999, by norm_num⟩, p := 1132987, hp := Block87808.hp1132987, r := 998231, t := 440002, hrt := by decide, hc1 := Block87808.hc11132987, hpExp := Block87808.hpExp1132987, ht := by decide },
  { original := ⟨88000, by norm_num⟩, p := 1132991, hp := Block87808.hp1132991, r := 217657, t := 876398, hrt := by decide, hc1 := Block87808.hc11132991, hpExp := Block87808.hpExp1132991, ht := by decide },
  { original := ⟨88001, by norm_num⟩, p := 1132991, hp := Block87808.hp1132991, r := 423066, t := 453536, hrt := by decide, hc1 := Block87808.hc11132991, hpExp := Block87808.hpExp1132991, ht := by decide },
  { original := ⟨88002, by norm_num⟩, p := 1132991, hp := Block87808.hp1132991, r := 1023119, t := 936048, hrt := by decide, hc1 := Block87808.hc11132991, hpExp := Block87808.hpExp1132991, ht := by decide },
  { original := ⟨88003, by norm_num⟩, p := 1132993, hp := Block87808.hp1132993, r := 4316, t := 611565, hrt := by decide, hc1 := Block87808.hc11132993, hpExp := Block87808.hpExp1132993, ht := by decide },
  { original := ⟨88004, by norm_num⟩, p := 1132993, hp := Block87808.hp1132993, r := 107172, t := 344552, hrt := by decide, hc1 := Block87808.hc11132993, hpExp := Block87808.hpExp1132993, ht := by decide },
  { original := ⟨88005, by norm_num⟩, p := 1132993, hp := Block87808.hp1132993, r := 933347, t := 176876, hrt := by decide, hc1 := Block87808.hc11132993, hpExp := Block87808.hpExp1132993, ht := by decide },
  { original := ⟨88006, by norm_num⟩, p := 1132997, hp := Block87808.hp1132997, r := 211988, t := 461426, hrt := by decide, hc1 := Block87808.hc11132997, hpExp := Block87808.hpExp1132997, ht := by decide },
  { original := ⟨88007, by norm_num⟩, p := 1133009, hp := Block87808.hp1133009, r := 351191, t := 357143, hrt := by decide, hc1 := Block87808.hc11133009, hpExp := Block87808.hpExp1133009, ht := by decide },
  { original := ⟨88008, by norm_num⟩, p := 1133017, hp := Block87808.hp1133017, r := 97897, t := 441542, hrt := by decide, hc1 := Block87808.hc11133017, hpExp := Block87808.hpExp1133017, ht := by decide },
  { original := ⟨88009, by norm_num⟩, p := 1133147, hp := Block87808.hp1133147, r := 532864, t := 1003253, hrt := by decide, hc1 := Block87808.hc11133147, hpExp := Block87808.hpExp1133147, ht := by decide },
  { original := ⟨88010, by norm_num⟩, p := 1133147, hp := Block87808.hp1133147, r := 690805, t := 706816, hrt := by decide, hc1 := Block87808.hc11133147, hpExp := Block87808.hpExp1133147, ht := by decide },
  { original := ⟨88011, by norm_num⟩, p := 1133147, hp := Block87808.hp1133147, r := 1049723, t := 556225, hrt := by decide, hc1 := Block87808.hc11133147, hpExp := Block87808.hpExp1133147, ht := by decide },
  { original := ⟨88012, by norm_num⟩, p := 1133173, hp := Block87808.hp1133173, r := 183455, t := 95811, hrt := by decide, hc1 := Block87808.hc11133173, hpExp := Block87808.hpExp1133173, ht := by decide },
  { original := ⟨88013, by norm_num⟩, p := 1133177, hp := Block87808.hp1133177, r := 573135, t := 645562, hrt := by decide, hc1 := Block87808.hc11133177, hpExp := Block87808.hpExp1133177, ht := by decide },
  { original := ⟨88014, by norm_num⟩, p := 1133189, hp := Block87808.hp1133189, r := 193594, t := 116038, hrt := by decide, hc1 := Block87808.hc11133189, hpExp := Block87808.hpExp1133189, ht := by decide },
  { original := ⟨88015, by norm_num⟩, p := 1133191, hp := Block87808.hp1133191, r := 694648, t := 162802, hrt := by decide, hc1 := Block87808.hc11133191, hpExp := Block87808.hpExp1133191, ht := by decide },
  { original := ⟨88016, by norm_num⟩, p := 1133219, hp := Block87808.hp1133219, r := 521741, t := 537117, hrt := by decide, hc1 := Block87808.hc11133219, hpExp := Block87808.hpExp1133219, ht := by decide },
  { original := ⟨88017, by norm_num⟩, p := 1133227, hp := Block87808.hp1133227, r := 491991, t := 876212, hrt := by decide, hc1 := Block87808.hc11133227, hpExp := Block87808.hpExp1133227, ht := by decide },
  { original := ⟨88018, by norm_num⟩, p := 1133227, hp := Block87808.hp1133227, r := 708736, t := 986888, hrt := by decide, hc1 := Block87808.hc11133227, hpExp := Block87808.hpExp1133227, ht := by decide },
  { original := ⟨88019, by norm_num⟩, p := 1133227, hp := Block87808.hp1133227, r := 828055, t := 403354, hrt := by decide, hc1 := Block87808.hc11133227, hpExp := Block87808.hpExp1133227, ht := by decide },
  { original := ⟨88020, by norm_num⟩, p := 1133239, hp := Block87808.hp1133239, r := 531960, t := 892427, hrt := by decide, hc1 := Block87808.hc11133239, hpExp := Block87808.hpExp1133239, ht := by decide },
  { original := ⟨88021, by norm_num⟩, p := 1133239, hp := Block87808.hp1133239, r := 750622, t := 103858, hrt := by decide, hc1 := Block87808.hc11133239, hpExp := Block87808.hpExp1133239, ht := by decide },
  { original := ⟨88022, by norm_num⟩, p := 1133239, hp := Block87808.hp1133239, r := 901464, t := 136954, hrt := by decide, hc1 := Block87808.hc11133239, hpExp := Block87808.hpExp1133239, ht := by decide },
  { original := ⟨88023, by norm_num⟩, p := 1133257, hp := Block87808.hp1133257, r := 490043, t := 964913, hrt := by decide, hc1 := Block87808.hc11133257, hpExp := Block87808.hpExp1133257, ht := by decide },
  { original := ⟨88024, by norm_num⟩, p := 1133261, hp := Block87808.hp1133261, r := 72704, t := 946029, hrt := by decide, hc1 := Block87808.hc11133261, hpExp := Block87808.hpExp1133261, ht := by decide },
  { original := ⟨88025, by norm_num⟩, p := 1133263, hp := Block87808.hp1133263, r := 1067851, t := 46689, hrt := by decide, hc1 := Block87808.hc11133263, hpExp := Block87808.hpExp1133263, ht := by decide },
  { original := ⟨88026, by norm_num⟩, p := 1133303, hp := Block87808.hp1133303, r := 81292, t := 1008269, hrt := by decide, hc1 := Block87808.hc11133303, hpExp := Block87808.hpExp1133303, ht := by decide },
  { original := ⟨88027, by norm_num⟩, p := 1133357, hp := Block87808.hp1133357, r := 486652, t := 135429, hrt := by decide, hc1 := Block87808.hc11133357, hpExp := Block87808.hpExp1133357, ht := by decide },
  { original := ⟨88028, by norm_num⟩, p := 1133357, hp := Block87808.hp1133357, r := 797759, t := 348395, hrt := by decide, hc1 := Block87808.hc11133357, hpExp := Block87808.hpExp1133357, ht := by decide },
  { original := ⟨88029, by norm_num⟩, p := 1133357, hp := Block87808.hp1133357, r := 1018328, t := 649533, hrt := by decide, hc1 := Block87808.hc11133357, hpExp := Block87808.hpExp1133357, ht := by decide },
  { original := ⟨88030, by norm_num⟩, p := 1133359, hp := Block87808.hp1133359, r := 261089, t := 1041120, hrt := by decide, hc1 := Block87808.hc11133359, hpExp := Block87808.hpExp1133359, ht := by decide },
  { original := ⟨88031, by norm_num⟩, p := 1133359, hp := Block87808.hp1133359, r := 464206, t := 7997, hrt := by decide, hc1 := Block87808.hc11133359, hpExp := Block87808.hpExp1133359, ht := by decide },
  { original := ⟨88032, by norm_num⟩, p := 1133359, hp := Block87808.hp1133359, r := 928438, t := 84242, hrt := by decide, hc1 := Block87808.hc11133359, hpExp := Block87808.hpExp1133359, ht := by decide },
  { original := ⟨88033, by norm_num⟩, p := 1133381, hp := Block87808.hp1133381, r := 363456, t := 624381, hrt := by decide, hc1 := Block87808.hc11133381, hpExp := Block87808.hpExp1133381, ht := by decide },
  { original := ⟨88034, by norm_num⟩, p := 1133387, hp := Block87808.hp1133387, r := 674796, t := 386283, hrt := by decide, hc1 := Block87808.hc11133387, hpExp := Block87808.hpExp1133387, ht := by decide },
  { original := ⟨88035, by norm_num⟩, p := 1133459, hp := Block87808.hp1133459, r := 730850, t := 403525, hrt := by decide, hc1 := Block87808.hc11133459, hpExp := Block87808.hpExp1133459, ht := by decide },
  { original := ⟨88036, by norm_num⟩, p := 1133467, hp := Block87808.hp1133467, r := 563449, t := 322441, hrt := by decide, hc1 := Block87808.hc11133467, hpExp := Block87808.hpExp1133467, ht := by decide },
  { original := ⟨88037, by norm_num⟩, p := 1133477, hp := Block87808.hp1133477, r := 50497, t := 229095, hrt := by decide, hc1 := Block87808.hc11133477, hpExp := Block87808.hpExp1133477, ht := by decide },
  { original := ⟨88038, by norm_num⟩, p := 1133477, hp := Block87808.hp1133477, r := 396330, t := 313219, hrt := by decide, hc1 := Block87808.hc11133477, hpExp := Block87808.hpExp1133477, ht := by decide },
  { original := ⟨88039, by norm_num⟩, p := 1133477, hp := Block87808.hp1133477, r := 1009755, t := 591163, hrt := by decide, hc1 := Block87808.hc11133477, hpExp := Block87808.hpExp1133477, ht := by decide },
  { original := ⟨88040, by norm_num⟩, p := 1133501, hp := Block87808.hp1133501, r := 672589, t := 759523, hrt := by decide, hc1 := Block87808.hc11133501, hpExp := Block87808.hpExp1133501, ht := by decide },
  { original := ⟨88041, by norm_num⟩, p := 1133507, hp := Block87808.hp1133507, r := 628178, t := 48257, hrt := by decide, hc1 := Block87808.hc11133507, hpExp := Block87808.hpExp1133507, ht := by decide },
  { original := ⟨88042, by norm_num⟩, p := 1133513, hp := Block87808.hp1133513, r := 155290, t := 221602, hrt := by decide, hc1 := Block87808.hc11133513, hpExp := Block87808.hpExp1133513, ht := by decide },
  { original := ⟨88043, by norm_num⟩, p := 1133519, hp := Block87808.hp1133519, r := 989383, t := 803248, hrt := by decide, hc1 := Block87808.hc11133519, hpExp := Block87808.hpExp1133519, ht := by decide },
  { original := ⟨88044, by norm_num⟩, p := 1133537, hp := Block87808.hp1133537, r := 371480, t := 680155, hrt := by decide, hc1 := Block87808.hc11133537, hpExp := Block87808.hpExp1133537, ht := by decide },
  { original := ⟨88045, by norm_num⟩, p := 1133591, hp := Block87808.hp1133591, r := 454516, t := 303040, hrt := by decide, hc1 := Block87808.hc11133591, hpExp := Block87808.hpExp1133591, ht := by decide },
  { original := ⟨88046, by norm_num⟩, p := 1133623, hp := Block87808.hp1133623, r := 164679, t := 527914, hrt := by decide, hc1 := Block87808.hc11133623, hpExp := Block87808.hpExp1133623, ht := by decide },
  { original := ⟨88047, by norm_num⟩, p := 1133651, hp := Block87808.hp1133651, r := 14839, t := 177521, hrt := by decide, hc1 := Block87808.hc11133651, hpExp := Block87808.hpExp1133651, ht := by decide },
  { original := ⟨88048, by norm_num⟩, p := 1133651, hp := Block87808.hp1133651, r := 132857, t := 832101, hrt := by decide, hc1 := Block87808.hc11133651, hpExp := Block87808.hpExp1133651, ht := by decide },
  { original := ⟨88049, by norm_num⟩, p := 1133651, hp := Block87808.hp1133651, r := 581348, t := 124029, hrt := by decide, hc1 := Block87808.hc11133651, hpExp := Block87808.hpExp1133651, ht := by decide },
  { original := ⟨88050, by norm_num⟩, p := 1133659, hp := Block87808.hp1133659, r := 6033, t := 759068, hrt := by decide, hc1 := Block87808.hc11133659, hpExp := Block87808.hpExp1133659, ht := by decide },
  { original := ⟨88051, by norm_num⟩, p := 1133677, hp := Block87808.hp1133677, r := 180490, t := 934994, hrt := by decide, hc1 := Block87808.hc11133677, hpExp := Block87808.hpExp1133677, ht := by decide },
  { original := ⟨88052, by norm_num⟩, p := 1133677, hp := Block87808.hp1133677, r := 766688, t := 752952, hrt := by decide, hc1 := Block87808.hc11133677, hpExp := Block87808.hpExp1133677, ht := by decide },
  { original := ⟨88053, by norm_num⟩, p := 1133677, hp := Block87808.hp1133677, r := 885669, t := 579408, hrt := by decide, hc1 := Block87808.hc11133677, hpExp := Block87808.hpExp1133677, ht := by decide },
  { original := ⟨88054, by norm_num⟩, p := 1133681, hp := Block87808.hp1133681, r := 438740, t := 625817, hrt := by decide, hc1 := Block87808.hc11133681, hpExp := Block87808.hpExp1133681, ht := by decide },
  { original := ⟨88055, by norm_num⟩, p := 1133681, hp := Block87808.hp1133681, r := 483627, t := 863338, hrt := by decide, hc1 := Block87808.hc11133681, hpExp := Block87808.hpExp1133681, ht := by decide },
  { original := ⟨88056, by norm_num⟩, p := 1133681, hp := Block87808.hp1133681, r := 973975, t := 778207, hrt := by decide, hc1 := Block87808.hc11133681, hpExp := Block87808.hpExp1133681, ht := by decide },
  { original := ⟨88057, by norm_num⟩, p := 1133683, hp := Block87808.hp1133683, r := 836386, t := 1012672, hrt := by decide, hc1 := Block87808.hc11133683, hpExp := Block87808.hpExp1133683, ht := by decide },
  { original := ⟨88058, by norm_num⟩, p := 1133689, hp := Block87808.hp1133689, r := 19484, t := 607128, hrt := by decide, hc1 := Block87808.hc11133689, hpExp := Block87808.hpExp1133689, ht := by decide },
  { original := ⟨88059, by norm_num⟩, p := 1133731, hp := Block87808.hp1133731, r := 28572, t := 126164, hrt := by decide, hc1 := Block87808.hc11133731, hpExp := Block87808.hpExp1133731, ht := by decide },
  { original := ⟨88060, by norm_num⟩, p := 1133731, hp := Block87808.hp1133731, r := 830610, t := 707498, hrt := by decide, hc1 := Block87808.hc11133731, hpExp := Block87808.hpExp1133731, ht := by decide },
  { original := ⟨88061, by norm_num⟩, p := 1133731, hp := Block87808.hp1133731, r := 945095, t := 300069, hrt := by decide, hc1 := Block87808.hc11133731, hpExp := Block87808.hpExp1133731, ht := by decide },
  { original := ⟨88062, by norm_num⟩, p := 1133789, hp := Block87808.hp1133789, r := 419968, t := 204613, hrt := by decide, hc1 := Block87808.hc11133789, hpExp := Block87808.hpExp1133789, ht := by decide },
  { original := ⟨88063, by norm_num⟩, p := 1133809, hp := Block87808.hp1133809, r := 563449, t := 181589, hrt := by decide, hc1 := Block87808.hc11133809, hpExp := Block87808.hpExp1133809, ht := by decide },
  { original := ⟨88064, by norm_num⟩, p := 1133809, hp := Block87808.hp1133809, r := 1055021, t := 462877, hrt := by decide, hc1 := Block87808.hc11133809, hpExp := Block87808.hpExp1133809, ht := by decide },
  { original := ⟨88065, by norm_num⟩, p := 1133809, hp := Block87808.hp1133809, r := 1070058, t := 489343, hrt := by decide, hc1 := Block87808.hc11133809, hpExp := Block87808.hpExp1133809, ht := by decide },
  { original := ⟨88066, by norm_num⟩, p := 1133819, hp := Block87808.hp1133819, r := 967953, t := 943982, hrt := by decide, hc1 := Block87808.hc11133819, hpExp := Block87808.hpExp1133819, ht := by decide },
  { original := ⟨88067, by norm_num⟩, p := 1133827, hp := Block87808.hp1133827, r := 250725, t := 725801, hrt := by decide, hc1 := Block87808.hc11133827, hpExp := Block87808.hpExp1133827, ht := by decide },
  { original := ⟨88068, by norm_num⟩, p := 1133837, hp := Block87808.hp1133837, r := 575236, t := 1086562, hrt := by decide, hc1 := Block87808.hc11133837, hpExp := Block87808.hpExp1133837, ht := by decide },
  { original := ⟨88069, by norm_num⟩, p := 1133843, hp := Block87808.hp1133843, r := 817201, t := 902907, hrt := by decide, hc1 := Block87808.hc11133843, hpExp := Block87808.hpExp1133843, ht := by decide },
  { original := ⟨88070, by norm_num⟩, p := 1133851, hp := Block87808.hp1133851, r := 636673, t := 379631, hrt := by decide, hc1 := Block87808.hc11133851, hpExp := Block87808.hpExp1133851, ht := by decide },
  { original := ⟨88071, by norm_num⟩, p := 1133893, hp := Block87808.hp1133893, r := 709663, t := 765560, hrt := by decide, hc1 := Block87808.hc11133893, hpExp := Block87808.hpExp1133893, ht := by decide },
  { original := ⟨88072, by norm_num⟩, p := 1133903, hp := Block87808.hp1133903, r := 36349, t := 58311, hrt := by decide, hc1 := Block87808.hc11133903, hpExp := Block87808.hpExp1133903, ht := by decide },
  { original := ⟨88073, by norm_num⟩, p := 1133903, hp := Block87808.hp1133903, r := 361217, t := 765263, hrt := by decide, hc1 := Block87808.hc11133903, hpExp := Block87808.hpExp1133903, ht := by decide },
  { original := ⟨88074, by norm_num⟩, p := 1133903, hp := Block87808.hp1133903, r := 718553, t := 310329, hrt := by decide, hc1 := Block87808.hc11133903, hpExp := Block87808.hpExp1133903, ht := by decide },
  { original := ⟨88075, by norm_num⟩, p := 1133911, hp := Block87808.hp1133911, r := 911666, t := 618378, hrt := by decide, hc1 := Block87808.hc11133911, hpExp := Block87808.hpExp1133911, ht := by decide },
  { original := ⟨88076, by norm_num⟩, p := 1133933, hp := Block87808.hp1133933, r := 508633, t := 449597, hrt := by decide, hc1 := Block87808.hc11133933, hpExp := Block87808.hpExp1133933, ht := by decide },
  { original := ⟨88077, by norm_num⟩, p := 1133947, hp := Block87808.hp1133947, r := 588816, t := 659530, hrt := by decide, hc1 := Block87808.hc11133947, hpExp := Block87808.hpExp1133947, ht := by decide },
  { original := ⟨88078, by norm_num⟩, p := 1133959, hp := Block87808.hp1133959, r := 22961, t := 360445, hrt := by decide, hc1 := Block87808.hc11133959, hpExp := Block87808.hpExp1133959, ht := by decide },
  { original := ⟨88079, by norm_num⟩, p := 1133963, hp := Block87808.hp1133963, r := 907301, t := 306480, hrt := by decide, hc1 := Block87808.hc11133963, hpExp := Block87808.hpExp1133963, ht := by decide },
  { original := ⟨88080, by norm_num⟩, p := 1133989, hp := Block87808.hp1133989, r := 811808, t := 206654, hrt := by decide, hc1 := Block87808.hc11133989, hpExp := Block87808.hpExp1133989, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime87808 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert87808 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert87808_original : CertSeq 87808 cert87808 := by intro i; fin_cases i <;> rfl

theorem cert87808_rawRoot (i : Fin 256) : rawEval (cert87808 i).p (cert87808 i).r = 0 := by
  exact cert_rawRoot (cert87808 i)

@[simp] theorem prime87808_absNorm (i : Fin 256) :
    (prime87808 i).asIdeal.absNorm = (cert87808 i).p := by
  simp [prime87808]

@[simp] theorem prime87808_inertiaDeg (i : Fin 256) :
    (prime87808 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime87808]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert87808_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert87808_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87808_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87808_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
