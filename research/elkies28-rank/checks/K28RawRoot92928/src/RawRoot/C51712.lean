import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block51712
theorem hp636569 : Nat.Prime 636569 := by norm_num
theorem hc1636569 : (K28Cubic.c1 : ZMod 636569) ≠ 0 := by decide
theorem hpExp636569 : ¬ 636569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636613 : Nat.Prime 636613 := by norm_num
theorem hc1636613 : (K28Cubic.c1 : ZMod 636613) ≠ 0 := by decide
theorem hpExp636613 : ¬ 636613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636631 : Nat.Prime 636631 := by norm_num
theorem hc1636631 : (K28Cubic.c1 : ZMod 636631) ≠ 0 := by decide
theorem hpExp636631 : ¬ 636631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636653 : Nat.Prime 636653 := by norm_num
theorem hc1636653 : (K28Cubic.c1 : ZMod 636653) ≠ 0 := by decide
theorem hpExp636653 : ¬ 636653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636673 : Nat.Prime 636673 := by norm_num
theorem hc1636673 : (K28Cubic.c1 : ZMod 636673) ≠ 0 := by decide
theorem hpExp636673 : ¬ 636673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636697 : Nat.Prime 636697 := by norm_num
theorem hc1636697 : (K28Cubic.c1 : ZMod 636697) ≠ 0 := by decide
theorem hpExp636697 : ¬ 636697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636721 : Nat.Prime 636721 := by norm_num
theorem hc1636721 : (K28Cubic.c1 : ZMod 636721) ≠ 0 := by decide
theorem hpExp636721 : ¬ 636721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636749 : Nat.Prime 636749 := by norm_num
theorem hc1636749 : (K28Cubic.c1 : ZMod 636749) ≠ 0 := by decide
theorem hpExp636749 : ¬ 636749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636761 : Nat.Prime 636761 := by norm_num
theorem hc1636761 : (K28Cubic.c1 : ZMod 636761) ≠ 0 := by decide
theorem hpExp636761 : ¬ 636761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636763 : Nat.Prime 636763 := by norm_num
theorem hc1636763 : (K28Cubic.c1 : ZMod 636763) ≠ 0 := by decide
theorem hpExp636763 : ¬ 636763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636773 : Nat.Prime 636773 := by norm_num
theorem hc1636773 : (K28Cubic.c1 : ZMod 636773) ≠ 0 := by decide
theorem hpExp636773 : ¬ 636773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636809 : Nat.Prime 636809 := by norm_num
theorem hc1636809 : (K28Cubic.c1 : ZMod 636809) ≠ 0 := by decide
theorem hpExp636809 : ¬ 636809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636817 : Nat.Prime 636817 := by norm_num
theorem hc1636817 : (K28Cubic.c1 : ZMod 636817) ≠ 0 := by decide
theorem hpExp636817 : ¬ 636817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636829 : Nat.Prime 636829 := by norm_num
theorem hc1636829 : (K28Cubic.c1 : ZMod 636829) ≠ 0 := by decide
theorem hpExp636829 : ¬ 636829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636863 : Nat.Prime 636863 := by norm_num
theorem hc1636863 : (K28Cubic.c1 : ZMod 636863) ≠ 0 := by decide
theorem hpExp636863 : ¬ 636863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636877 : Nat.Prime 636877 := by norm_num
theorem hc1636877 : (K28Cubic.c1 : ZMod 636877) ≠ 0 := by decide
theorem hpExp636877 : ¬ 636877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636917 : Nat.Prime 636917 := by norm_num
theorem hc1636917 : (K28Cubic.c1 : ZMod 636917) ≠ 0 := by decide
theorem hpExp636917 : ¬ 636917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636919 : Nat.Prime 636919 := by norm_num
theorem hc1636919 : (K28Cubic.c1 : ZMod 636919) ≠ 0 := by decide
theorem hpExp636919 : ¬ 636919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636931 : Nat.Prime 636931 := by norm_num
theorem hc1636931 : (K28Cubic.c1 : ZMod 636931) ≠ 0 := by decide
theorem hpExp636931 : ¬ 636931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp636997 : Nat.Prime 636997 := by norm_num
theorem hc1636997 : (K28Cubic.c1 : ZMod 636997) ≠ 0 := by decide
theorem hpExp636997 : ¬ 636997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 636997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637073 : Nat.Prime 637073 := by norm_num
theorem hc1637073 : (K28Cubic.c1 : ZMod 637073) ≠ 0 := by decide
theorem hpExp637073 : ¬ 637073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637139 : Nat.Prime 637139 := by norm_num
theorem hc1637139 : (K28Cubic.c1 : ZMod 637139) ≠ 0 := by decide
theorem hpExp637139 : ¬ 637139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637157 : Nat.Prime 637157 := by norm_num
theorem hc1637157 : (K28Cubic.c1 : ZMod 637157) ≠ 0 := by decide
theorem hpExp637157 : ¬ 637157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637163 : Nat.Prime 637163 := by norm_num
theorem hc1637163 : (K28Cubic.c1 : ZMod 637163) ≠ 0 := by decide
theorem hpExp637163 : ¬ 637163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637171 : Nat.Prime 637171 := by norm_num
theorem hc1637171 : (K28Cubic.c1 : ZMod 637171) ≠ 0 := by decide
theorem hpExp637171 : ¬ 637171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637199 : Nat.Prime 637199 := by norm_num
theorem hc1637199 : (K28Cubic.c1 : ZMod 637199) ≠ 0 := by decide
theorem hpExp637199 : ¬ 637199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637201 : Nat.Prime 637201 := by norm_num
theorem hc1637201 : (K28Cubic.c1 : ZMod 637201) ≠ 0 := by decide
theorem hpExp637201 : ¬ 637201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637271 : Nat.Prime 637271 := by norm_num
theorem hc1637271 : (K28Cubic.c1 : ZMod 637271) ≠ 0 := by decide
theorem hpExp637271 : ¬ 637271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637283 : Nat.Prime 637283 := by norm_num
theorem hc1637283 : (K28Cubic.c1 : ZMod 637283) ≠ 0 := by decide
theorem hpExp637283 : ¬ 637283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637291 : Nat.Prime 637291 := by norm_num
theorem hc1637291 : (K28Cubic.c1 : ZMod 637291) ≠ 0 := by decide
theorem hpExp637291 : ¬ 637291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637327 : Nat.Prime 637327 := by norm_num
theorem hc1637327 : (K28Cubic.c1 : ZMod 637327) ≠ 0 := by decide
theorem hpExp637327 : ¬ 637327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637337 : Nat.Prime 637337 := by norm_num
theorem hc1637337 : (K28Cubic.c1 : ZMod 637337) ≠ 0 := by decide
theorem hpExp637337 : ¬ 637337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637379 : Nat.Prime 637379 := by norm_num
theorem hc1637379 : (K28Cubic.c1 : ZMod 637379) ≠ 0 := by decide
theorem hpExp637379 : ¬ 637379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637409 : Nat.Prime 637409 := by norm_num
theorem hc1637409 : (K28Cubic.c1 : ZMod 637409) ≠ 0 := by decide
theorem hpExp637409 : ¬ 637409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637421 : Nat.Prime 637421 := by norm_num
theorem hc1637421 : (K28Cubic.c1 : ZMod 637421) ≠ 0 := by decide
theorem hpExp637421 : ¬ 637421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637423 : Nat.Prime 637423 := by norm_num
theorem hc1637423 : (K28Cubic.c1 : ZMod 637423) ≠ 0 := by decide
theorem hpExp637423 : ¬ 637423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637447 : Nat.Prime 637447 := by norm_num
theorem hc1637447 : (K28Cubic.c1 : ZMod 637447) ≠ 0 := by decide
theorem hpExp637447 : ¬ 637447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637459 : Nat.Prime 637459 := by norm_num
theorem hc1637459 : (K28Cubic.c1 : ZMod 637459) ≠ 0 := by decide
theorem hpExp637459 : ¬ 637459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637471 : Nat.Prime 637471 := by norm_num
theorem hc1637471 : (K28Cubic.c1 : ZMod 637471) ≠ 0 := by decide
theorem hpExp637471 : ¬ 637471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637489 : Nat.Prime 637489 := by norm_num
theorem hc1637489 : (K28Cubic.c1 : ZMod 637489) ≠ 0 := by decide
theorem hpExp637489 : ¬ 637489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637499 : Nat.Prime 637499 := by norm_num
theorem hc1637499 : (K28Cubic.c1 : ZMod 637499) ≠ 0 := by decide
theorem hpExp637499 : ¬ 637499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637529 : Nat.Prime 637529 := by norm_num
theorem hc1637529 : (K28Cubic.c1 : ZMod 637529) ≠ 0 := by decide
theorem hpExp637529 : ¬ 637529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637531 : Nat.Prime 637531 := by norm_num
theorem hc1637531 : (K28Cubic.c1 : ZMod 637531) ≠ 0 := by decide
theorem hpExp637531 : ¬ 637531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637543 : Nat.Prime 637543 := by norm_num
theorem hc1637543 : (K28Cubic.c1 : ZMod 637543) ≠ 0 := by decide
theorem hpExp637543 : ¬ 637543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637627 : Nat.Prime 637627 := by norm_num
theorem hc1637627 : (K28Cubic.c1 : ZMod 637627) ≠ 0 := by decide
theorem hpExp637627 : ¬ 637627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637657 : Nat.Prime 637657 := by norm_num
theorem hc1637657 : (K28Cubic.c1 : ZMod 637657) ≠ 0 := by decide
theorem hpExp637657 : ¬ 637657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637691 : Nat.Prime 637691 := by norm_num
theorem hc1637691 : (K28Cubic.c1 : ZMod 637691) ≠ 0 := by decide
theorem hpExp637691 : ¬ 637691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637709 : Nat.Prime 637709 := by norm_num
theorem hc1637709 : (K28Cubic.c1 : ZMod 637709) ≠ 0 := by decide
theorem hpExp637709 : ¬ 637709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637711 : Nat.Prime 637711 := by norm_num
theorem hc1637711 : (K28Cubic.c1 : ZMod 637711) ≠ 0 := by decide
theorem hpExp637711 : ¬ 637711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637717 : Nat.Prime 637717 := by norm_num
theorem hc1637717 : (K28Cubic.c1 : ZMod 637717) ≠ 0 := by decide
theorem hpExp637717 : ¬ 637717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637723 : Nat.Prime 637723 := by norm_num
theorem hc1637723 : (K28Cubic.c1 : ZMod 637723) ≠ 0 := by decide
theorem hpExp637723 : ¬ 637723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637727 : Nat.Prime 637727 := by norm_num
theorem hc1637727 : (K28Cubic.c1 : ZMod 637727) ≠ 0 := by decide
theorem hpExp637727 : ¬ 637727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637729 : Nat.Prime 637729 := by norm_num
theorem hc1637729 : (K28Cubic.c1 : ZMod 637729) ≠ 0 := by decide
theorem hpExp637729 : ¬ 637729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637751 : Nat.Prime 637751 := by norm_num
theorem hc1637751 : (K28Cubic.c1 : ZMod 637751) ≠ 0 := by decide
theorem hpExp637751 : ¬ 637751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637771 : Nat.Prime 637771 := by norm_num
theorem hc1637771 : (K28Cubic.c1 : ZMod 637771) ≠ 0 := by decide
theorem hpExp637771 : ¬ 637771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637781 : Nat.Prime 637781 := by norm_num
theorem hc1637781 : (K28Cubic.c1 : ZMod 637781) ≠ 0 := by decide
theorem hpExp637781 : ¬ 637781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637787 : Nat.Prime 637787 := by norm_num
theorem hc1637787 : (K28Cubic.c1 : ZMod 637787) ≠ 0 := by decide
theorem hpExp637787 : ¬ 637787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637817 : Nat.Prime 637817 := by norm_num
theorem hc1637817 : (K28Cubic.c1 : ZMod 637817) ≠ 0 := by decide
theorem hpExp637817 : ¬ 637817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637829 : Nat.Prime 637829 := by norm_num
theorem hc1637829 : (K28Cubic.c1 : ZMod 637829) ≠ 0 := by decide
theorem hpExp637829 : ¬ 637829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637873 : Nat.Prime 637873 := by norm_num
theorem hc1637873 : (K28Cubic.c1 : ZMod 637873) ≠ 0 := by decide
theorem hpExp637873 : ¬ 637873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637883 : Nat.Prime 637883 := by norm_num
theorem hc1637883 : (K28Cubic.c1 : ZMod 637883) ≠ 0 := by decide
theorem hpExp637883 : ¬ 637883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637933 : Nat.Prime 637933 := by norm_num
theorem hc1637933 : (K28Cubic.c1 : ZMod 637933) ≠ 0 := by decide
theorem hpExp637933 : ¬ 637933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637937 : Nat.Prime 637937 := by norm_num
theorem hc1637937 : (K28Cubic.c1 : ZMod 637937) ≠ 0 := by decide
theorem hpExp637937 : ¬ 637937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp637939 : Nat.Prime 637939 := by norm_num
theorem hc1637939 : (K28Cubic.c1 : ZMod 637939) ≠ 0 := by decide
theorem hpExp637939 : ¬ 637939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 637939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638023 : Nat.Prime 638023 := by norm_num
theorem hc1638023 : (K28Cubic.c1 : ZMod 638023) ≠ 0 := by decide
theorem hpExp638023 : ¬ 638023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638047 : Nat.Prime 638047 := by norm_num
theorem hc1638047 : (K28Cubic.c1 : ZMod 638047) ≠ 0 := by decide
theorem hpExp638047 : ¬ 638047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638051 : Nat.Prime 638051 := by norm_num
theorem hc1638051 : (K28Cubic.c1 : ZMod 638051) ≠ 0 := by decide
theorem hpExp638051 : ¬ 638051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638059 : Nat.Prime 638059 := by norm_num
theorem hc1638059 : (K28Cubic.c1 : ZMod 638059) ≠ 0 := by decide
theorem hpExp638059 : ¬ 638059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638063 : Nat.Prime 638063 := by norm_num
theorem hc1638063 : (K28Cubic.c1 : ZMod 638063) ≠ 0 := by decide
theorem hpExp638063 : ¬ 638063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638081 : Nat.Prime 638081 := by norm_num
theorem hc1638081 : (K28Cubic.c1 : ZMod 638081) ≠ 0 := by decide
theorem hpExp638081 : ¬ 638081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638117 : Nat.Prime 638117 := by norm_num
theorem hc1638117 : (K28Cubic.c1 : ZMod 638117) ≠ 0 := by decide
theorem hpExp638117 : ¬ 638117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638159 : Nat.Prime 638159 := by norm_num
theorem hc1638159 : (K28Cubic.c1 : ZMod 638159) ≠ 0 := by decide
theorem hpExp638159 : ¬ 638159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638171 : Nat.Prime 638171 := by norm_num
theorem hc1638171 : (K28Cubic.c1 : ZMod 638171) ≠ 0 := by decide
theorem hpExp638171 : ¬ 638171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638177 : Nat.Prime 638177 := by norm_num
theorem hc1638177 : (K28Cubic.c1 : ZMod 638177) ≠ 0 := by decide
theorem hpExp638177 : ¬ 638177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638179 : Nat.Prime 638179 := by norm_num
theorem hc1638179 : (K28Cubic.c1 : ZMod 638179) ≠ 0 := by decide
theorem hpExp638179 : ¬ 638179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638201 : Nat.Prime 638201 := by norm_num
theorem hc1638201 : (K28Cubic.c1 : ZMod 638201) ≠ 0 := by decide
theorem hpExp638201 : ¬ 638201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638233 : Nat.Prime 638233 := by norm_num
theorem hc1638233 : (K28Cubic.c1 : ZMod 638233) ≠ 0 := by decide
theorem hpExp638233 : ¬ 638233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638263 : Nat.Prime 638263 := by norm_num
theorem hc1638263 : (K28Cubic.c1 : ZMod 638263) ≠ 0 := by decide
theorem hpExp638263 : ¬ 638263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638269 : Nat.Prime 638269 := by norm_num
theorem hc1638269 : (K28Cubic.c1 : ZMod 638269) ≠ 0 := by decide
theorem hpExp638269 : ¬ 638269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638303 : Nat.Prime 638303 := by norm_num
theorem hc1638303 : (K28Cubic.c1 : ZMod 638303) ≠ 0 := by decide
theorem hpExp638303 : ¬ 638303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638317 : Nat.Prime 638317 := by norm_num
theorem hc1638317 : (K28Cubic.c1 : ZMod 638317) ≠ 0 := by decide
theorem hpExp638317 : ¬ 638317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638327 : Nat.Prime 638327 := by norm_num
theorem hc1638327 : (K28Cubic.c1 : ZMod 638327) ≠ 0 := by decide
theorem hpExp638327 : ¬ 638327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638371 : Nat.Prime 638371 := by norm_num
theorem hc1638371 : (K28Cubic.c1 : ZMod 638371) ≠ 0 := by decide
theorem hpExp638371 : ¬ 638371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638423 : Nat.Prime 638423 := by norm_num
theorem hc1638423 : (K28Cubic.c1 : ZMod 638423) ≠ 0 := by decide
theorem hpExp638423 : ¬ 638423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638431 : Nat.Prime 638431 := by norm_num
theorem hc1638431 : (K28Cubic.c1 : ZMod 638431) ≠ 0 := by decide
theorem hpExp638431 : ¬ 638431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638437 : Nat.Prime 638437 := by norm_num
theorem hc1638437 : (K28Cubic.c1 : ZMod 638437) ≠ 0 := by decide
theorem hpExp638437 : ¬ 638437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638453 : Nat.Prime 638453 := by norm_num
theorem hc1638453 : (K28Cubic.c1 : ZMod 638453) ≠ 0 := by decide
theorem hpExp638453 : ¬ 638453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638459 : Nat.Prime 638459 := by norm_num
theorem hc1638459 : (K28Cubic.c1 : ZMod 638459) ≠ 0 := by decide
theorem hpExp638459 : ¬ 638459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638467 : Nat.Prime 638467 := by norm_num
theorem hc1638467 : (K28Cubic.c1 : ZMod 638467) ≠ 0 := by decide
theorem hpExp638467 : ¬ 638467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638501 : Nat.Prime 638501 := by norm_num
theorem hc1638501 : (K28Cubic.c1 : ZMod 638501) ≠ 0 := by decide
theorem hpExp638501 : ¬ 638501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638567 : Nat.Prime 638567 := by norm_num
theorem hc1638567 : (K28Cubic.c1 : ZMod 638567) ≠ 0 := by decide
theorem hpExp638567 : ¬ 638567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638581 : Nat.Prime 638581 := by norm_num
theorem hc1638581 : (K28Cubic.c1 : ZMod 638581) ≠ 0 := by decide
theorem hpExp638581 : ¬ 638581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638587 : Nat.Prime 638587 := by norm_num
theorem hc1638587 : (K28Cubic.c1 : ZMod 638587) ≠ 0 := by decide
theorem hpExp638587 : ¬ 638587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638621 : Nat.Prime 638621 := by norm_num
theorem hc1638621 : (K28Cubic.c1 : ZMod 638621) ≠ 0 := by decide
theorem hpExp638621 : ¬ 638621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638633 : Nat.Prime 638633 := by norm_num
theorem hc1638633 : (K28Cubic.c1 : ZMod 638633) ≠ 0 := by decide
theorem hpExp638633 : ¬ 638633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638669 : Nat.Prime 638669 := by norm_num
theorem hc1638669 : (K28Cubic.c1 : ZMod 638669) ≠ 0 := by decide
theorem hpExp638669 : ¬ 638669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638689 : Nat.Prime 638689 := by norm_num
theorem hc1638689 : (K28Cubic.c1 : ZMod 638689) ≠ 0 := by decide
theorem hpExp638689 : ¬ 638689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638767 : Nat.Prime 638767 := by norm_num
theorem hc1638767 : (K28Cubic.c1 : ZMod 638767) ≠ 0 := by decide
theorem hpExp638767 : ¬ 638767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638857 : Nat.Prime 638857 := by norm_num
theorem hc1638857 : (K28Cubic.c1 : ZMod 638857) ≠ 0 := by decide
theorem hpExp638857 : ¬ 638857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638861 : Nat.Prime 638861 := by norm_num
theorem hc1638861 : (K28Cubic.c1 : ZMod 638861) ≠ 0 := by decide
theorem hpExp638861 : ¬ 638861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638893 : Nat.Prime 638893 := by norm_num
theorem hc1638893 : (K28Cubic.c1 : ZMod 638893) ≠ 0 := by decide
theorem hpExp638893 : ¬ 638893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638933 : Nat.Prime 638933 := by norm_num
theorem hc1638933 : (K28Cubic.c1 : ZMod 638933) ≠ 0 := by decide
theorem hpExp638933 : ¬ 638933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638959 : Nat.Prime 638959 := by norm_num
theorem hc1638959 : (K28Cubic.c1 : ZMod 638959) ≠ 0 := by decide
theorem hpExp638959 : ¬ 638959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638971 : Nat.Prime 638971 := by norm_num
theorem hc1638971 : (K28Cubic.c1 : ZMod 638971) ≠ 0 := by decide
theorem hpExp638971 : ¬ 638971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638977 : Nat.Prime 638977 := by norm_num
theorem hc1638977 : (K28Cubic.c1 : ZMod 638977) ≠ 0 := by decide
theorem hpExp638977 : ¬ 638977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638993 : Nat.Prime 638993 := by norm_num
theorem hc1638993 : (K28Cubic.c1 : ZMod 638993) ≠ 0 := by decide
theorem hpExp638993 : ¬ 638993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp638999 : Nat.Prime 638999 := by norm_num
theorem hc1638999 : (K28Cubic.c1 : ZMod 638999) ≠ 0 := by decide
theorem hpExp638999 : ¬ 638999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 638999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639011 : Nat.Prime 639011 := by norm_num
theorem hc1639011 : (K28Cubic.c1 : ZMod 639011) ≠ 0 := by decide
theorem hpExp639011 : ¬ 639011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639043 : Nat.Prime 639043 := by norm_num
theorem hc1639043 : (K28Cubic.c1 : ZMod 639043) ≠ 0 := by decide
theorem hpExp639043 : ¬ 639043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639053 : Nat.Prime 639053 := by norm_num
theorem hc1639053 : (K28Cubic.c1 : ZMod 639053) ≠ 0 := by decide
theorem hpExp639053 : ¬ 639053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639137 : Nat.Prime 639137 := by norm_num
theorem hc1639137 : (K28Cubic.c1 : ZMod 639137) ≠ 0 := by decide
theorem hpExp639137 : ¬ 639137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639157 : Nat.Prime 639157 := by norm_num
theorem hc1639157 : (K28Cubic.c1 : ZMod 639157) ≠ 0 := by decide
theorem hpExp639157 : ¬ 639157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639167 : Nat.Prime 639167 := by norm_num
theorem hc1639167 : (K28Cubic.c1 : ZMod 639167) ≠ 0 := by decide
theorem hpExp639167 : ¬ 639167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639169 : Nat.Prime 639169 := by norm_num
theorem hc1639169 : (K28Cubic.c1 : ZMod 639169) ≠ 0 := by decide
theorem hpExp639169 : ¬ 639169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639181 : Nat.Prime 639181 := by norm_num
theorem hc1639181 : (K28Cubic.c1 : ZMod 639181) ≠ 0 := by decide
theorem hpExp639181 : ¬ 639181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639263 : Nat.Prime 639263 := by norm_num
theorem hc1639263 : (K28Cubic.c1 : ZMod 639263) ≠ 0 := by decide
theorem hpExp639263 : ¬ 639263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639299 : Nat.Prime 639299 := by norm_num
theorem hc1639299 : (K28Cubic.c1 : ZMod 639299) ≠ 0 := by decide
theorem hpExp639299 : ¬ 639299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639307 : Nat.Prime 639307 := by norm_num
theorem hc1639307 : (K28Cubic.c1 : ZMod 639307) ≠ 0 := by decide
theorem hpExp639307 : ¬ 639307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639311 : Nat.Prime 639311 := by norm_num
theorem hc1639311 : (K28Cubic.c1 : ZMod 639311) ≠ 0 := by decide
theorem hpExp639311 : ¬ 639311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639337 : Nat.Prime 639337 := by norm_num
theorem hc1639337 : (K28Cubic.c1 : ZMod 639337) ≠ 0 := by decide
theorem hpExp639337 : ¬ 639337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639371 : Nat.Prime 639371 := by norm_num
theorem hc1639371 : (K28Cubic.c1 : ZMod 639371) ≠ 0 := by decide
theorem hpExp639371 : ¬ 639371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639391 : Nat.Prime 639391 := by norm_num
theorem hc1639391 : (K28Cubic.c1 : ZMod 639391) ≠ 0 := by decide
theorem hpExp639391 : ¬ 639391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639487 : Nat.Prime 639487 := by norm_num
theorem hc1639487 : (K28Cubic.c1 : ZMod 639487) ≠ 0 := by decide
theorem hpExp639487 : ¬ 639487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639491 : Nat.Prime 639491 := by norm_num
theorem hc1639491 : (K28Cubic.c1 : ZMod 639491) ≠ 0 := by decide
theorem hpExp639491 : ¬ 639491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639493 : Nat.Prime 639493 := by norm_num
theorem hc1639493 : (K28Cubic.c1 : ZMod 639493) ≠ 0 := by decide
theorem hpExp639493 : ¬ 639493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639517 : Nat.Prime 639517 := by norm_num
theorem hc1639517 : (K28Cubic.c1 : ZMod 639517) ≠ 0 := by decide
theorem hpExp639517 : ¬ 639517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639547 : Nat.Prime 639547 := by norm_num
theorem hc1639547 : (K28Cubic.c1 : ZMod 639547) ≠ 0 := by decide
theorem hpExp639547 : ¬ 639547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639571 : Nat.Prime 639571 := by norm_num
theorem hc1639571 : (K28Cubic.c1 : ZMod 639571) ≠ 0 := by decide
theorem hpExp639571 : ¬ 639571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639577 : Nat.Prime 639577 := by norm_num
theorem hc1639577 : (K28Cubic.c1 : ZMod 639577) ≠ 0 := by decide
theorem hpExp639577 : ¬ 639577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639589 : Nat.Prime 639589 := by norm_num
theorem hc1639589 : (K28Cubic.c1 : ZMod 639589) ≠ 0 := by decide
theorem hpExp639589 : ¬ 639589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639599 : Nat.Prime 639599 := by norm_num
theorem hc1639599 : (K28Cubic.c1 : ZMod 639599) ≠ 0 := by decide
theorem hpExp639599 : ¬ 639599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639671 : Nat.Prime 639671 := by norm_num
theorem hc1639671 : (K28Cubic.c1 : ZMod 639671) ≠ 0 := by decide
theorem hpExp639671 : ¬ 639671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639679 : Nat.Prime 639679 := by norm_num
theorem hc1639679 : (K28Cubic.c1 : ZMod 639679) ≠ 0 := by decide
theorem hpExp639679 : ¬ 639679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639697 : Nat.Prime 639697 := by norm_num
theorem hc1639697 : (K28Cubic.c1 : ZMod 639697) ≠ 0 := by decide
theorem hpExp639697 : ¬ 639697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639703 : Nat.Prime 639703 := by norm_num
theorem hc1639703 : (K28Cubic.c1 : ZMod 639703) ≠ 0 := by decide
theorem hpExp639703 : ¬ 639703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639713 : Nat.Prime 639713 := by norm_num
theorem hc1639713 : (K28Cubic.c1 : ZMod 639713) ≠ 0 := by decide
theorem hpExp639713 : ¬ 639713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639719 : Nat.Prime 639719 := by norm_num
theorem hc1639719 : (K28Cubic.c1 : ZMod 639719) ≠ 0 := by decide
theorem hpExp639719 : ¬ 639719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639739 : Nat.Prime 639739 := by norm_num
theorem hc1639739 : (K28Cubic.c1 : ZMod 639739) ≠ 0 := by decide
theorem hpExp639739 : ¬ 639739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639757 : Nat.Prime 639757 := by norm_num
theorem hc1639757 : (K28Cubic.c1 : ZMod 639757) ≠ 0 := by decide
theorem hpExp639757 : ¬ 639757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639839 : Nat.Prime 639839 := by norm_num
theorem hc1639839 : (K28Cubic.c1 : ZMod 639839) ≠ 0 := by decide
theorem hpExp639839 : ¬ 639839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639853 : Nat.Prime 639853 := by norm_num
theorem hc1639853 : (K28Cubic.c1 : ZMod 639853) ≠ 0 := by decide
theorem hpExp639853 : ¬ 639853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639857 : Nat.Prime 639857 := by norm_num
theorem hc1639857 : (K28Cubic.c1 : ZMod 639857) ≠ 0 := by decide
theorem hpExp639857 : ¬ 639857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639907 : Nat.Prime 639907 := by norm_num
theorem hc1639907 : (K28Cubic.c1 : ZMod 639907) ≠ 0 := by decide
theorem hpExp639907 : ¬ 639907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639911 : Nat.Prime 639911 := by norm_num
theorem hc1639911 : (K28Cubic.c1 : ZMod 639911) ≠ 0 := by decide
theorem hpExp639911 : ¬ 639911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639937 : Nat.Prime 639937 := by norm_num
theorem hc1639937 : (K28Cubic.c1 : ZMod 639937) ≠ 0 := by decide
theorem hpExp639937 : ¬ 639937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639949 : Nat.Prime 639949 := by norm_num
theorem hc1639949 : (K28Cubic.c1 : ZMod 639949) ≠ 0 := by decide
theorem hpExp639949 : ¬ 639949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639983 : Nat.Prime 639983 := by norm_num
theorem hc1639983 : (K28Cubic.c1 : ZMod 639983) ≠ 0 := by decide
theorem hpExp639983 : ¬ 639983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp639997 : Nat.Prime 639997 := by norm_num
theorem hc1639997 : (K28Cubic.c1 : ZMod 639997) ≠ 0 := by decide
theorem hpExp639997 : ¬ 639997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 639997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640027 : Nat.Prime 640027 := by norm_num
theorem hc1640027 : (K28Cubic.c1 : ZMod 640027) ≠ 0 := by decide
theorem hpExp640027 : ¬ 640027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640039 : Nat.Prime 640039 := by norm_num
theorem hc1640039 : (K28Cubic.c1 : ZMod 640039) ≠ 0 := by decide
theorem hpExp640039 : ¬ 640039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640043 : Nat.Prime 640043 := by norm_num
theorem hc1640043 : (K28Cubic.c1 : ZMod 640043) ≠ 0 := by decide
theorem hpExp640043 : ¬ 640043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640109 : Nat.Prime 640109 := by norm_num
theorem hc1640109 : (K28Cubic.c1 : ZMod 640109) ≠ 0 := by decide
theorem hpExp640109 : ¬ 640109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640121 : Nat.Prime 640121 := by norm_num
theorem hc1640121 : (K28Cubic.c1 : ZMod 640121) ≠ 0 := by decide
theorem hpExp640121 : ¬ 640121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640127 : Nat.Prime 640127 := by norm_num
theorem hc1640127 : (K28Cubic.c1 : ZMod 640127) ≠ 0 := by decide
theorem hpExp640127 : ¬ 640127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640139 : Nat.Prime 640139 := by norm_num
theorem hc1640139 : (K28Cubic.c1 : ZMod 640139) ≠ 0 := by decide
theorem hpExp640139 : ¬ 640139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640151 : Nat.Prime 640151 := by norm_num
theorem hc1640151 : (K28Cubic.c1 : ZMod 640151) ≠ 0 := by decide
theorem hpExp640151 : ¬ 640151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640193 : Nat.Prime 640193 := by norm_num
theorem hc1640193 : (K28Cubic.c1 : ZMod 640193) ≠ 0 := by decide
theorem hpExp640193 : ¬ 640193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640219 : Nat.Prime 640219 := by norm_num
theorem hc1640219 : (K28Cubic.c1 : ZMod 640219) ≠ 0 := by decide
theorem hpExp640219 : ¬ 640219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640223 : Nat.Prime 640223 := by norm_num
theorem hc1640223 : (K28Cubic.c1 : ZMod 640223) ≠ 0 := by decide
theorem hpExp640223 : ¬ 640223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640231 : Nat.Prime 640231 := by norm_num
theorem hc1640231 : (K28Cubic.c1 : ZMod 640231) ≠ 0 := by decide
theorem hpExp640231 : ¬ 640231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640247 : Nat.Prime 640247 := by norm_num
theorem hc1640247 : (K28Cubic.c1 : ZMod 640247) ≠ 0 := by decide
theorem hpExp640247 : ¬ 640247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640259 : Nat.Prime 640259 := by norm_num
theorem hc1640259 : (K28Cubic.c1 : ZMod 640259) ≠ 0 := by decide
theorem hpExp640259 : ¬ 640259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640261 : Nat.Prime 640261 := by norm_num
theorem hc1640261 : (K28Cubic.c1 : ZMod 640261) ≠ 0 := by decide
theorem hpExp640261 : ¬ 640261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640279 : Nat.Prime 640279 := by norm_num
theorem hc1640279 : (K28Cubic.c1 : ZMod 640279) ≠ 0 := by decide
theorem hpExp640279 : ¬ 640279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640303 : Nat.Prime 640303 := by norm_num
theorem hc1640303 : (K28Cubic.c1 : ZMod 640303) ≠ 0 := by decide
theorem hpExp640303 : ¬ 640303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640363 : Nat.Prime 640363 := by norm_num
theorem hc1640363 : (K28Cubic.c1 : ZMod 640363) ≠ 0 := by decide
theorem hpExp640363 : ¬ 640363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640369 : Nat.Prime 640369 := by norm_num
theorem hc1640369 : (K28Cubic.c1 : ZMod 640369) ≠ 0 := by decide
theorem hpExp640369 : ¬ 640369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640411 : Nat.Prime 640411 := by norm_num
theorem hc1640411 : (K28Cubic.c1 : ZMod 640411) ≠ 0 := by decide
theorem hpExp640411 : ¬ 640411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640421 : Nat.Prime 640421 := by norm_num
theorem hc1640421 : (K28Cubic.c1 : ZMod 640421) ≠ 0 := by decide
theorem hpExp640421 : ¬ 640421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640457 : Nat.Prime 640457 := by norm_num
theorem hc1640457 : (K28Cubic.c1 : ZMod 640457) ≠ 0 := by decide
theorem hpExp640457 : ¬ 640457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block51712

/-- Raw-root certificates 51712 through 51967; original columns are stored explicitly. -/
def cert51712 : Fin 256 → RootCert := ![
  { original := ⟨51729, by norm_num⟩, p := 636569, hp := Block51712.hp636569, r := 381915, t := 143546, hrt := by decide, hc1 := Block51712.hc1636569, hpExp := Block51712.hpExp636569, ht := by decide },
  { original := ⟨51730, by norm_num⟩, p := 636613, hp := Block51712.hp636613, r := 307193, t := 386962, hrt := by decide, hc1 := Block51712.hc1636613, hpExp := Block51712.hpExp636613, ht := by decide },
  { original := ⟨51731, by norm_num⟩, p := 636613, hp := Block51712.hp636613, r := 542392, t := 281241, hrt := by decide, hc1 := Block51712.hc1636613, hpExp := Block51712.hpExp636613, ht := by decide },
  { original := ⟨51732, by norm_num⟩, p := 636613, hp := Block51712.hp636613, r := 614950, t := 605023, hrt := by decide, hc1 := Block51712.hc1636613, hpExp := Block51712.hpExp636613, ht := by decide },
  { original := ⟨51733, by norm_num⟩, p := 636631, hp := Block51712.hp636631, r := 326770, t := 421502, hrt := by decide, hc1 := Block51712.hc1636631, hpExp := Block51712.hpExp636631, ht := by decide },
  { original := ⟨51734, by norm_num⟩, p := 636653, hp := Block51712.hp636653, r := 354470, t := 455052, hrt := by decide, hc1 := Block51712.hc1636653, hpExp := Block51712.hpExp636653, ht := by decide },
  { original := ⟨51735, by norm_num⟩, p := 636673, hp := Block51712.hp636673, r := 17862, t := 267552, hrt := by decide, hc1 := Block51712.hc1636673, hpExp := Block51712.hpExp636673, ht := by decide },
  { original := ⟨51736, by norm_num⟩, p := 636697, hp := Block51712.hp636697, r := 237395, t := 621584, hrt := by decide, hc1 := Block51712.hc1636697, hpExp := Block51712.hpExp636697, ht := by decide },
  { original := ⟨51737, by norm_num⟩, p := 636721, hp := Block51712.hp636721, r := 52847, t := 381711, hrt := by decide, hc1 := Block51712.hc1636721, hpExp := Block51712.hpExp636721, ht := by decide },
  { original := ⟨51738, by norm_num⟩, p := 636721, hp := Block51712.hp636721, r := 66148, t := 150628, hrt := by decide, hc1 := Block51712.hc1636721, hpExp := Block51712.hpExp636721, ht := by decide },
  { original := ⟨51739, by norm_num⟩, p := 636721, hp := Block51712.hp636721, r := 320172, t := 104382, hrt := by decide, hc1 := Block51712.hc1636721, hpExp := Block51712.hpExp636721, ht := by decide },
  { original := ⟨51740, by norm_num⟩, p := 636749, hp := Block51712.hp636749, r := 333542, t := 283378, hrt := by decide, hc1 := Block51712.hc1636749, hpExp := Block51712.hpExp636749, ht := by decide },
  { original := ⟨51741, by norm_num⟩, p := 636761, hp := Block51712.hp636761, r := 569817, t := 249864, hrt := by decide, hc1 := Block51712.hc1636761, hpExp := Block51712.hpExp636761, ht := by decide },
  { original := ⟨51742, by norm_num⟩, p := 636763, hp := Block51712.hp636763, r := 254714, t := 313523, hrt := by decide, hc1 := Block51712.hc1636763, hpExp := Block51712.hpExp636763, ht := by decide },
  { original := ⟨51743, by norm_num⟩, p := 636773, hp := Block51712.hp636773, r := 167738, t := 78187, hrt := by decide, hc1 := Block51712.hc1636773, hpExp := Block51712.hpExp636773, ht := by decide },
  { original := ⟨51744, by norm_num⟩, p := 636773, hp := Block51712.hp636773, r := 556186, t := 2658, hrt := by decide, hc1 := Block51712.hc1636773, hpExp := Block51712.hpExp636773, ht := by decide },
  { original := ⟨51745, by norm_num⟩, p := 636773, hp := Block51712.hp636773, r := 636633, t := 555928, hrt := by decide, hc1 := Block51712.hc1636773, hpExp := Block51712.hpExp636773, ht := by decide },
  { original := ⟨51746, by norm_num⟩, p := 636809, hp := Block51712.hp636809, r := 122805, t := 276747, hrt := by decide, hc1 := Block51712.hc1636809, hpExp := Block51712.hpExp636809, ht := by decide },
  { original := ⟨51747, by norm_num⟩, p := 636817, hp := Block51712.hp636817, r := 557987, t := 315488, hrt := by decide, hc1 := Block51712.hc1636817, hpExp := Block51712.hpExp636817, ht := by decide },
  { original := ⟨51748, by norm_num⟩, p := 636829, hp := Block51712.hp636829, r := 258714, t := 16046, hrt := by decide, hc1 := Block51712.hc1636829, hpExp := Block51712.hpExp636829, ht := by decide },
  { original := ⟨51749, by norm_num⟩, p := 636863, hp := Block51712.hp636863, r := 141684, t := 338922, hrt := by decide, hc1 := Block51712.hc1636863, hpExp := Block51712.hpExp636863, ht := by decide },
  { original := ⟨51750, by norm_num⟩, p := 636877, hp := Block51712.hp636877, r := 390718, t := 492157, hrt := by decide, hc1 := Block51712.hc1636877, hpExp := Block51712.hpExp636877, ht := by decide },
  { original := ⟨51751, by norm_num⟩, p := 636917, hp := Block51712.hp636917, r := 476020, t := 471297, hrt := by decide, hc1 := Block51712.hc1636917, hpExp := Block51712.hpExp636917, ht := by decide },
  { original := ⟨51752, by norm_num⟩, p := 636919, hp := Block51712.hp636919, r := 199913, t := 141162, hrt := by decide, hc1 := Block51712.hc1636919, hpExp := Block51712.hpExp636919, ht := by decide },
  { original := ⟨51753, by norm_num⟩, p := 636931, hp := Block51712.hp636931, r := 103240, t := 151162, hrt := by decide, hc1 := Block51712.hc1636931, hpExp := Block51712.hpExp636931, ht := by decide },
  { original := ⟨51754, by norm_num⟩, p := 636997, hp := Block51712.hp636997, r := 226970, t := 78752, hrt := by decide, hc1 := Block51712.hc1636997, hpExp := Block51712.hpExp636997, ht := by decide },
  { original := ⟨51755, by norm_num⟩, p := 636997, hp := Block51712.hp636997, r := 272573, t := 575792, hrt := by decide, hc1 := Block51712.hc1636997, hpExp := Block51712.hpExp636997, ht := by decide },
  { original := ⟨51756, by norm_num⟩, p := 636997, hp := Block51712.hp636997, r := 397019, t := 619450, hrt := by decide, hc1 := Block51712.hc1636997, hpExp := Block51712.hpExp636997, ht := by decide },
  { original := ⟨51757, by norm_num⟩, p := 637073, hp := Block51712.hp637073, r := 233325, t := 312369, hrt := by decide, hc1 := Block51712.hc1637073, hpExp := Block51712.hpExp637073, ht := by decide },
  { original := ⟨51758, by norm_num⟩, p := 637139, hp := Block51712.hp637139, r := 506231, t := 172777, hrt := by decide, hc1 := Block51712.hc1637139, hpExp := Block51712.hpExp637139, ht := by decide },
  { original := ⟨51759, by norm_num⟩, p := 637157, hp := Block51712.hp637157, r := 447235, t := 171874, hrt := by decide, hc1 := Block51712.hc1637157, hpExp := Block51712.hpExp637157, ht := by decide },
  { original := ⟨51760, by norm_num⟩, p := 637163, hp := Block51712.hp637163, r := 632770, t := 459049, hrt := by decide, hc1 := Block51712.hc1637163, hpExp := Block51712.hpExp637163, ht := by decide },
  { original := ⟨51761, by norm_num⟩, p := 637171, hp := Block51712.hp637171, r := 464851, t := 360252, hrt := by decide, hc1 := Block51712.hc1637171, hpExp := Block51712.hpExp637171, ht := by decide },
  { original := ⟨51762, by norm_num⟩, p := 637199, hp := Block51712.hp637199, r := 98221, t := 631352, hrt := by decide, hc1 := Block51712.hc1637199, hpExp := Block51712.hpExp637199, ht := by decide },
  { original := ⟨51763, by norm_num⟩, p := 637201, hp := Block51712.hp637201, r := 606886, t := 119396, hrt := by decide, hc1 := Block51712.hc1637201, hpExp := Block51712.hpExp637201, ht := by decide },
  { original := ⟨51764, by norm_num⟩, p := 637271, hp := Block51712.hp637271, r := 116283, t := 173741, hrt := by decide, hc1 := Block51712.hc1637271, hpExp := Block51712.hpExp637271, ht := by decide },
  { original := ⟨51765, by norm_num⟩, p := 637283, hp := Block51712.hp637283, r := 69007, t := 360539, hrt := by decide, hc1 := Block51712.hc1637283, hpExp := Block51712.hpExp637283, ht := by decide },
  { original := ⟨51766, by norm_num⟩, p := 637283, hp := Block51712.hp637283, r := 390625, t := 363887, hrt := by decide, hc1 := Block51712.hc1637283, hpExp := Block51712.hpExp637283, ht := by decide },
  { original := ⟨51767, by norm_num⟩, p := 637283, hp := Block51712.hp637283, r := 499202, t := 550140, hrt := by decide, hc1 := Block51712.hc1637283, hpExp := Block51712.hpExp637283, ht := by decide },
  { original := ⟨51768, by norm_num⟩, p := 637291, hp := Block51712.hp637291, r := 582643, t := 433537, hrt := by decide, hc1 := Block51712.hc1637291, hpExp := Block51712.hpExp637291, ht := by decide },
  { original := ⟨51769, by norm_num⟩, p := 637327, hp := Block51712.hp637327, r := 546416, t := 625939, hrt := by decide, hc1 := Block51712.hc1637327, hpExp := Block51712.hpExp637327, ht := by decide },
  { original := ⟨51770, by norm_num⟩, p := 637337, hp := Block51712.hp637337, r := 434743, t := 530143, hrt := by decide, hc1 := Block51712.hc1637337, hpExp := Block51712.hpExp637337, ht := by decide },
  { original := ⟨51771, by norm_num⟩, p := 637379, hp := Block51712.hp637379, r := 44808, t := 393738, hrt := by decide, hc1 := Block51712.hc1637379, hpExp := Block51712.hpExp637379, ht := by decide },
  { original := ⟨51772, by norm_num⟩, p := 637409, hp := Block51712.hp637409, r := 369999, t := 442894, hrt := by decide, hc1 := Block51712.hc1637409, hpExp := Block51712.hpExp637409, ht := by decide },
  { original := ⟨51773, by norm_num⟩, p := 637421, hp := Block51712.hp637421, r := 182369, t := 252448, hrt := by decide, hc1 := Block51712.hc1637421, hpExp := Block51712.hpExp637421, ht := by decide },
  { original := ⟨51774, by norm_num⟩, p := 637423, hp := Block51712.hp637423, r := 63930, t := 390620, hrt := by decide, hc1 := Block51712.hc1637423, hpExp := Block51712.hpExp637423, ht := by decide },
  { original := ⟨51775, by norm_num⟩, p := 637447, hp := Block51712.hp637447, r := 586778, t := 457255, hrt := by decide, hc1 := Block51712.hc1637447, hpExp := Block51712.hpExp637447, ht := by decide },
  { original := ⟨51776, by norm_num⟩, p := 637459, hp := Block51712.hp637459, r := 219583, t := 137237, hrt := by decide, hc1 := Block51712.hc1637459, hpExp := Block51712.hpExp637459, ht := by decide },
  { original := ⟨51777, by norm_num⟩, p := 637471, hp := Block51712.hp637471, r := 277713, t := 466550, hrt := by decide, hc1 := Block51712.hc1637471, hpExp := Block51712.hpExp637471, ht := by decide },
  { original := ⟨51778, by norm_num⟩, p := 637489, hp := Block51712.hp637489, r := 183249, t := 509158, hrt := by decide, hc1 := Block51712.hc1637489, hpExp := Block51712.hpExp637489, ht := by decide },
  { original := ⟨51779, by norm_num⟩, p := 637499, hp := Block51712.hp637499, r := 294061, t := 148596, hrt := by decide, hc1 := Block51712.hc1637499, hpExp := Block51712.hpExp637499, ht := by decide },
  { original := ⟨51780, by norm_num⟩, p := 637499, hp := Block51712.hp637499, r := 300525, t := 550914, hrt := by decide, hc1 := Block51712.hc1637499, hpExp := Block51712.hpExp637499, ht := by decide },
  { original := ⟨51781, by norm_num⟩, p := 637499, hp := Block51712.hp637499, r := 539587, t := 575488, hrt := by decide, hc1 := Block51712.hc1637499, hpExp := Block51712.hpExp637499, ht := by decide },
  { original := ⟨51782, by norm_num⟩, p := 637529, hp := Block51712.hp637529, r := 204774, t := 522882, hrt := by decide, hc1 := Block51712.hc1637529, hpExp := Block51712.hpExp637529, ht := by decide },
  { original := ⟨51783, by norm_num⟩, p := 637531, hp := Block51712.hp637531, r := 228870, t := 316595, hrt := by decide, hc1 := Block51712.hc1637531, hpExp := Block51712.hpExp637531, ht := by decide },
  { original := ⟨51784, by norm_num⟩, p := 637543, hp := Block51712.hp637543, r := 472884, t := 631505, hrt := by decide, hc1 := Block51712.hc1637543, hpExp := Block51712.hpExp637543, ht := by decide },
  { original := ⟨51785, by norm_num⟩, p := 637627, hp := Block51712.hp637627, r := 558091, t := 619842, hrt := by decide, hc1 := Block51712.hc1637627, hpExp := Block51712.hpExp637627, ht := by decide },
  { original := ⟨51786, by norm_num⟩, p := 637657, hp := Block51712.hp637657, r := 511292, t := 398324, hrt := by decide, hc1 := Block51712.hc1637657, hpExp := Block51712.hpExp637657, ht := by decide },
  { original := ⟨51787, by norm_num⟩, p := 637691, hp := Block51712.hp637691, r := 436693, t := 342599, hrt := by decide, hc1 := Block51712.hc1637691, hpExp := Block51712.hpExp637691, ht := by decide },
  { original := ⟨51788, by norm_num⟩, p := 637709, hp := Block51712.hp637709, r := 267496, t := 153322, hrt := by decide, hc1 := Block51712.hc1637709, hpExp := Block51712.hpExp637709, ht := by decide },
  { original := ⟨51789, by norm_num⟩, p := 637709, hp := Block51712.hp637709, r := 293041, t := 296140, hrt := by decide, hc1 := Block51712.hc1637709, hpExp := Block51712.hpExp637709, ht := by decide },
  { original := ⟨51790, by norm_num⟩, p := 637709, hp := Block51712.hp637709, r := 604439, t := 188247, hrt := by decide, hc1 := Block51712.hc1637709, hpExp := Block51712.hpExp637709, ht := by decide },
  { original := ⟨51791, by norm_num⟩, p := 637711, hp := Block51712.hp637711, r := 108953, t := 24108, hrt := by decide, hc1 := Block51712.hc1637711, hpExp := Block51712.hpExp637711, ht := by decide },
  { original := ⟨51792, by norm_num⟩, p := 637717, hp := Block51712.hp637717, r := 187342, t := 518981, hrt := by decide, hc1 := Block51712.hc1637717, hpExp := Block51712.hpExp637717, ht := by decide },
  { original := ⟨51793, by norm_num⟩, p := 637717, hp := Block51712.hp637717, r := 427250, t := 354150, hrt := by decide, hc1 := Block51712.hc1637717, hpExp := Block51712.hpExp637717, ht := by decide },
  { original := ⟨51794, by norm_num⟩, p := 637717, hp := Block51712.hp637717, r := 517821, t := 402303, hrt := by decide, hc1 := Block51712.hc1637717, hpExp := Block51712.hpExp637717, ht := by decide },
  { original := ⟨51795, by norm_num⟩, p := 637723, hp := Block51712.hp637723, r := 212842, t := 329230, hrt := by decide, hc1 := Block51712.hc1637723, hpExp := Block51712.hpExp637723, ht := by decide },
  { original := ⟨51796, by norm_num⟩, p := 637727, hp := Block51712.hp637727, r := 592337, t := 334904, hrt := by decide, hc1 := Block51712.hc1637727, hpExp := Block51712.hpExp637727, ht := by decide },
  { original := ⟨51797, by norm_num⟩, p := 637729, hp := Block51712.hp637729, r := 428627, t := 601664, hrt := by decide, hc1 := Block51712.hc1637729, hpExp := Block51712.hpExp637729, ht := by decide },
  { original := ⟨51798, by norm_num⟩, p := 637751, hp := Block51712.hp637751, r := 209439, t := 119564, hrt := by decide, hc1 := Block51712.hc1637751, hpExp := Block51712.hpExp637751, ht := by decide },
  { original := ⟨51799, by norm_num⟩, p := 637771, hp := Block51712.hp637771, r := 42781, t := 376907, hrt := by decide, hc1 := Block51712.hc1637771, hpExp := Block51712.hpExp637771, ht := by decide },
  { original := ⟨51800, by norm_num⟩, p := 637781, hp := Block51712.hp637781, r := 38836, t := 589289, hrt := by decide, hc1 := Block51712.hc1637781, hpExp := Block51712.hpExp637781, ht := by decide },
  { original := ⟨51801, by norm_num⟩, p := 637781, hp := Block51712.hp637781, r := 333128, t := 27009, hrt := by decide, hc1 := Block51712.hc1637781, hpExp := Block51712.hpExp637781, ht := by decide },
  { original := ⟨51802, by norm_num⟩, p := 637781, hp := Block51712.hp637781, r := 419013, t := 21483, hrt := by decide, hc1 := Block51712.hc1637781, hpExp := Block51712.hpExp637781, ht := by decide },
  { original := ⟨51803, by norm_num⟩, p := 637787, hp := Block51712.hp637787, r := 301393, t := 510196, hrt := by decide, hc1 := Block51712.hc1637787, hpExp := Block51712.hpExp637787, ht := by decide },
  { original := ⟨51804, by norm_num⟩, p := 637787, hp := Block51712.hp637787, r := 348699, t := 75579, hrt := by decide, hc1 := Block51712.hc1637787, hpExp := Block51712.hpExp637787, ht := by decide },
  { original := ⟨51805, by norm_num⟩, p := 637787, hp := Block51712.hp637787, r := 445348, t := 52012, hrt := by decide, hc1 := Block51712.hc1637787, hpExp := Block51712.hpExp637787, ht := by decide },
  { original := ⟨51806, by norm_num⟩, p := 637817, hp := Block51712.hp637817, r := 7325, t := 531810, hrt := by decide, hc1 := Block51712.hc1637817, hpExp := Block51712.hpExp637817, ht := by decide },
  { original := ⟨51807, by norm_num⟩, p := 637817, hp := Block51712.hp637817, r := 49122, t := 404665, hrt := by decide, hc1 := Block51712.hc1637817, hpExp := Block51712.hpExp637817, ht := by decide },
  { original := ⟨51808, by norm_num⟩, p := 637817, hp := Block51712.hp637817, r := 453557, t := 339159, hrt := by decide, hc1 := Block51712.hc1637817, hpExp := Block51712.hpExp637817, ht := by decide },
  { original := ⟨51809, by norm_num⟩, p := 637829, hp := Block51712.hp637829, r := 297488, t := 57948, hrt := by decide, hc1 := Block51712.hc1637829, hpExp := Block51712.hpExp637829, ht := by decide },
  { original := ⟨51810, by norm_num⟩, p := 637873, hp := Block51712.hp637873, r := 134449, t := 320116, hrt := by decide, hc1 := Block51712.hc1637873, hpExp := Block51712.hpExp637873, ht := by decide },
  { original := ⟨51811, by norm_num⟩, p := 637873, hp := Block51712.hp637873, r := 135891, t := 3610, hrt := by decide, hc1 := Block51712.hc1637873, hpExp := Block51712.hpExp637873, ht := by decide },
  { original := ⟨51812, by norm_num⟩, p := 637873, hp := Block51712.hp637873, r := 622205, t := 314147, hrt := by decide, hc1 := Block51712.hc1637873, hpExp := Block51712.hpExp637873, ht := by decide },
  { original := ⟨51813, by norm_num⟩, p := 637883, hp := Block51712.hp637883, r := 432306, t := 256839, hrt := by decide, hc1 := Block51712.hc1637883, hpExp := Block51712.hpExp637883, ht := by decide },
  { original := ⟨51814, by norm_num⟩, p := 637933, hp := Block51712.hp637933, r := 511994, t := 621628, hrt := by decide, hc1 := Block51712.hc1637933, hpExp := Block51712.hpExp637933, ht := by decide },
  { original := ⟨51815, by norm_num⟩, p := 637937, hp := Block51712.hp637937, r := 386045, t := 405597, hrt := by decide, hc1 := Block51712.hc1637937, hpExp := Block51712.hpExp637937, ht := by decide },
  { original := ⟨51816, by norm_num⟩, p := 637939, hp := Block51712.hp637939, r := 553405, t := 168571, hrt := by decide, hc1 := Block51712.hc1637939, hpExp := Block51712.hpExp637939, ht := by decide },
  { original := ⟨51817, by norm_num⟩, p := 638023, hp := Block51712.hp638023, r := 421787, t := 269317, hrt := by decide, hc1 := Block51712.hc1638023, hpExp := Block51712.hpExp638023, ht := by decide },
  { original := ⟨51818, by norm_num⟩, p := 638047, hp := Block51712.hp638047, r := 47710, t := 504903, hrt := by decide, hc1 := Block51712.hc1638047, hpExp := Block51712.hpExp638047, ht := by decide },
  { original := ⟨51819, by norm_num⟩, p := 638047, hp := Block51712.hp638047, r := 88594, t := 603907, hrt := by decide, hc1 := Block51712.hc1638047, hpExp := Block51712.hpExp638047, ht := by decide },
  { original := ⟨51820, by norm_num⟩, p := 638047, hp := Block51712.hp638047, r := 409529, t := 167284, hrt := by decide, hc1 := Block51712.hc1638047, hpExp := Block51712.hpExp638047, ht := by decide },
  { original := ⟨51821, by norm_num⟩, p := 638051, hp := Block51712.hp638051, r := 31689, t := 475297, hrt := by decide, hc1 := Block51712.hc1638051, hpExp := Block51712.hpExp638051, ht := by decide },
  { original := ⟨51822, by norm_num⟩, p := 638059, hp := Block51712.hp638059, r := 546226, t := 572515, hrt := by decide, hc1 := Block51712.hc1638059, hpExp := Block51712.hpExp638059, ht := by decide },
  { original := ⟨51823, by norm_num⟩, p := 638063, hp := Block51712.hp638063, r := 78038, t := 429982, hrt := by decide, hc1 := Block51712.hc1638063, hpExp := Block51712.hpExp638063, ht := by decide },
  { original := ⟨51824, by norm_num⟩, p := 638063, hp := Block51712.hp638063, r := 448847, t := 297137, hrt := by decide, hc1 := Block51712.hc1638063, hpExp := Block51712.hpExp638063, ht := by decide },
  { original := ⟨51825, by norm_num⟩, p := 638063, hp := Block51712.hp638063, r := 475366, t := 549007, hrt := by decide, hc1 := Block51712.hc1638063, hpExp := Block51712.hpExp638063, ht := by decide },
  { original := ⟨51826, by norm_num⟩, p := 638081, hp := Block51712.hp638081, r := 166567, t := 367592, hrt := by decide, hc1 := Block51712.hc1638081, hpExp := Block51712.hpExp638081, ht := by decide },
  { original := ⟨51827, by norm_num⟩, p := 638081, hp := Block51712.hp638081, r := 244694, t := 521114, hrt := by decide, hc1 := Block51712.hc1638081, hpExp := Block51712.hpExp638081, ht := by decide },
  { original := ⟨51828, by norm_num⟩, p := 638081, hp := Block51712.hp638081, r := 546319, t := 387456, hrt := by decide, hc1 := Block51712.hc1638081, hpExp := Block51712.hpExp638081, ht := by decide },
  { original := ⟨51829, by norm_num⟩, p := 638117, hp := Block51712.hp638117, r := 77918, t := 414382, hrt := by decide, hc1 := Block51712.hc1638117, hpExp := Block51712.hpExp638117, ht := by decide },
  { original := ⟨51830, by norm_num⟩, p := 638159, hp := Block51712.hp638159, r := 543837, t := 627298, hrt := by decide, hc1 := Block51712.hc1638159, hpExp := Block51712.hpExp638159, ht := by decide },
  { original := ⟨51831, by norm_num⟩, p := 638171, hp := Block51712.hp638171, r := 135788, t := 269399, hrt := by decide, hc1 := Block51712.hc1638171, hpExp := Block51712.hpExp638171, ht := by decide },
  { original := ⟨51832, by norm_num⟩, p := 638177, hp := Block51712.hp638177, r := 143363, t := 334420, hrt := by decide, hc1 := Block51712.hc1638177, hpExp := Block51712.hpExp638177, ht := by decide },
  { original := ⟨51833, by norm_num⟩, p := 638179, hp := Block51712.hp638179, r := 394198, t := 254402, hrt := by decide, hc1 := Block51712.hc1638179, hpExp := Block51712.hpExp638179, ht := by decide },
  { original := ⟨51834, by norm_num⟩, p := 638179, hp := Block51712.hp638179, r := 614228, t := 614562, hrt := by decide, hc1 := Block51712.hc1638179, hpExp := Block51712.hpExp638179, ht := by decide },
  { original := ⟨51835, by norm_num⟩, p := 638179, hp := Block51712.hp638179, r := 617795, t := 407394, hrt := by decide, hc1 := Block51712.hc1638179, hpExp := Block51712.hpExp638179, ht := by decide },
  { original := ⟨51836, by norm_num⟩, p := 638201, hp := Block51712.hp638201, r := 228100, t := 258029, hrt := by decide, hc1 := Block51712.hc1638201, hpExp := Block51712.hpExp638201, ht := by decide },
  { original := ⟨51837, by norm_num⟩, p := 638233, hp := Block51712.hp638233, r := 270227, t := 237862, hrt := by decide, hc1 := Block51712.hc1638233, hpExp := Block51712.hpExp638233, ht := by decide },
  { original := ⟨51838, by norm_num⟩, p := 638233, hp := Block51712.hp638233, r := 431902, t := 629216, hrt := by decide, hc1 := Block51712.hc1638233, hpExp := Block51712.hpExp638233, ht := by decide },
  { original := ⟨51839, by norm_num⟩, p := 638233, hp := Block51712.hp638233, r := 502044, t := 409388, hrt := by decide, hc1 := Block51712.hc1638233, hpExp := Block51712.hpExp638233, ht := by decide },
  { original := ⟨51840, by norm_num⟩, p := 638263, hp := Block51712.hp638263, r := 264325, t := 284947, hrt := by decide, hc1 := Block51712.hc1638263, hpExp := Block51712.hpExp638263, ht := by decide },
  { original := ⟨51841, by norm_num⟩, p := 638269, hp := Block51712.hp638269, r := 178655, t := 56968, hrt := by decide, hc1 := Block51712.hc1638269, hpExp := Block51712.hpExp638269, ht := by decide },
  { original := ⟨51842, by norm_num⟩, p := 638303, hp := Block51712.hp638303, r := 151313, t := 585391, hrt := by decide, hc1 := Block51712.hc1638303, hpExp := Block51712.hpExp638303, ht := by decide },
  { original := ⟨51843, by norm_num⟩, p := 638317, hp := Block51712.hp638317, r := 412209, t := 382566, hrt := by decide, hc1 := Block51712.hc1638317, hpExp := Block51712.hpExp638317, ht := by decide },
  { original := ⟨51844, by norm_num⟩, p := 638327, hp := Block51712.hp638327, r := 343798, t := 374017, hrt := by decide, hc1 := Block51712.hc1638327, hpExp := Block51712.hpExp638327, ht := by decide },
  { original := ⟨51845, by norm_num⟩, p := 638371, hp := Block51712.hp638371, r := 50938, t := 606170, hrt := by decide, hc1 := Block51712.hc1638371, hpExp := Block51712.hpExp638371, ht := by decide },
  { original := ⟨51846, by norm_num⟩, p := 638423, hp := Block51712.hp638423, r := 244330, t := 578762, hrt := by decide, hc1 := Block51712.hc1638423, hpExp := Block51712.hpExp638423, ht := by decide },
  { original := ⟨51847, by norm_num⟩, p := 638431, hp := Block51712.hp638431, r := 451682, t := 447363, hrt := by decide, hc1 := Block51712.hc1638431, hpExp := Block51712.hpExp638431, ht := by decide },
  { original := ⟨51848, by norm_num⟩, p := 638431, hp := Block51712.hp638431, r := 474663, t := 522050, hrt := by decide, hc1 := Block51712.hc1638431, hpExp := Block51712.hpExp638431, ht := by decide },
  { original := ⟨51849, by norm_num⟩, p := 638431, hp := Block51712.hp638431, r := 573626, t := 307449, hrt := by decide, hc1 := Block51712.hc1638431, hpExp := Block51712.hpExp638431, ht := by decide },
  { original := ⟨51850, by norm_num⟩, p := 638437, hp := Block51712.hp638437, r := 446639, t := 610784, hrt := by decide, hc1 := Block51712.hc1638437, hpExp := Block51712.hpExp638437, ht := by decide },
  { original := ⟨51851, by norm_num⟩, p := 638453, hp := Block51712.hp638453, r := 177306, t := 232699, hrt := by decide, hc1 := Block51712.hc1638453, hpExp := Block51712.hpExp638453, ht := by decide },
  { original := ⟨51852, by norm_num⟩, p := 638453, hp := Block51712.hp638453, r := 489831, t := 300154, hrt := by decide, hc1 := Block51712.hc1638453, hpExp := Block51712.hpExp638453, ht := by decide },
  { original := ⟨51853, by norm_num⟩, p := 638453, hp := Block51712.hp638453, r := 543782, t := 105600, hrt := by decide, hc1 := Block51712.hc1638453, hpExp := Block51712.hpExp638453, ht := by decide },
  { original := ⟨51854, by norm_num⟩, p := 638459, hp := Block51712.hp638459, r := 127683, t := 97367, hrt := by decide, hc1 := Block51712.hc1638459, hpExp := Block51712.hpExp638459, ht := by decide },
  { original := ⟨51855, by norm_num⟩, p := 638467, hp := Block51712.hp638467, r := 259062, t := 598492, hrt := by decide, hc1 := Block51712.hc1638467, hpExp := Block51712.hpExp638467, ht := by decide },
  { original := ⟨51856, by norm_num⟩, p := 638501, hp := Block51712.hp638501, r := 188264, t := 106006, hrt := by decide, hc1 := Block51712.hc1638501, hpExp := Block51712.hpExp638501, ht := by decide },
  { original := ⟨51857, by norm_num⟩, p := 638567, hp := Block51712.hp638567, r := 25667, t := 334031, hrt := by decide, hc1 := Block51712.hc1638567, hpExp := Block51712.hpExp638567, ht := by decide },
  { original := ⟨51858, by norm_num⟩, p := 638567, hp := Block51712.hp638567, r := 294142, t := 619490, hrt := by decide, hc1 := Block51712.hc1638567, hpExp := Block51712.hpExp638567, ht := by decide },
  { original := ⟨51859, by norm_num⟩, p := 638567, hp := Block51712.hp638567, r := 322859, t := 323613, hrt := by decide, hc1 := Block51712.hc1638567, hpExp := Block51712.hpExp638567, ht := by decide },
  { original := ⟨51860, by norm_num⟩, p := 638581, hp := Block51712.hp638581, r := 311126, t := 74470, hrt := by decide, hc1 := Block51712.hc1638581, hpExp := Block51712.hpExp638581, ht := by decide },
  { original := ⟨51861, by norm_num⟩, p := 638587, hp := Block51712.hp638587, r := 92733, t := 187805, hrt := by decide, hc1 := Block51712.hc1638587, hpExp := Block51712.hpExp638587, ht := by decide },
  { original := ⟨51862, by norm_num⟩, p := 638587, hp := Block51712.hp638587, r := 161997, t := 202892, hrt := by decide, hc1 := Block51712.hc1638587, hpExp := Block51712.hpExp638587, ht := by decide },
  { original := ⟨51863, by norm_num⟩, p := 638587, hp := Block51712.hp638587, r := 319186, t := 247890, hrt := by decide, hc1 := Block51712.hc1638587, hpExp := Block51712.hpExp638587, ht := by decide },
  { original := ⟨51864, by norm_num⟩, p := 638621, hp := Block51712.hp638621, r := 109874, t := 109063, hrt := by decide, hc1 := Block51712.hc1638621, hpExp := Block51712.hpExp638621, ht := by decide },
  { original := ⟨51865, by norm_num⟩, p := 638633, hp := Block51712.hp638633, r := 492712, t := 345339, hrt := by decide, hc1 := Block51712.hc1638633, hpExp := Block51712.hpExp638633, ht := by decide },
  { original := ⟨51866, by norm_num⟩, p := 638669, hp := Block51712.hp638669, r := 512561, t := 17146, hrt := by decide, hc1 := Block51712.hc1638669, hpExp := Block51712.hpExp638669, ht := by decide },
  { original := ⟨51867, by norm_num⟩, p := 638689, hp := Block51712.hp638689, r := 569334, t := 491358, hrt := by decide, hc1 := Block51712.hc1638689, hpExp := Block51712.hpExp638689, ht := by decide },
  { original := ⟨51868, by norm_num⟩, p := 638767, hp := Block51712.hp638767, r := 317328, t := 217509, hrt := by decide, hc1 := Block51712.hc1638767, hpExp := Block51712.hpExp638767, ht := by decide },
  { original := ⟨51869, by norm_num⟩, p := 638857, hp := Block51712.hp638857, r := 22291, t := 213880, hrt := by decide, hc1 := Block51712.hc1638857, hpExp := Block51712.hpExp638857, ht := by decide },
  { original := ⟨51870, by norm_num⟩, p := 638857, hp := Block51712.hp638857, r := 486953, t := 7872, hrt := by decide, hc1 := Block51712.hc1638857, hpExp := Block51712.hpExp638857, ht := by decide },
  { original := ⟨51871, by norm_num⟩, p := 638857, hp := Block51712.hp638857, r := 515301, t := 417105, hrt := by decide, hc1 := Block51712.hc1638857, hpExp := Block51712.hpExp638857, ht := by decide },
  { original := ⟨51872, by norm_num⟩, p := 638861, hp := Block51712.hp638861, r := 187823, t := 189483, hrt := by decide, hc1 := Block51712.hc1638861, hpExp := Block51712.hpExp638861, ht := by decide },
  { original := ⟨51873, by norm_num⟩, p := 638861, hp := Block51712.hp638861, r := 353513, t := 146930, hrt := by decide, hc1 := Block51712.hc1638861, hpExp := Block51712.hpExp638861, ht := by decide },
  { original := ⟨51874, by norm_num⟩, p := 638861, hp := Block51712.hp638861, r := 510418, t := 302448, hrt := by decide, hc1 := Block51712.hc1638861, hpExp := Block51712.hpExp638861, ht := by decide },
  { original := ⟨51875, by norm_num⟩, p := 638893, hp := Block51712.hp638893, r := 94883, t := 207132, hrt := by decide, hc1 := Block51712.hc1638893, hpExp := Block51712.hpExp638893, ht := by decide },
  { original := ⟨51876, by norm_num⟩, p := 638933, hp := Block51712.hp638933, r := 258752, t := 568502, hrt := by decide, hc1 := Block51712.hc1638933, hpExp := Block51712.hpExp638933, ht := by decide },
  { original := ⟨51877, by norm_num⟩, p := 638959, hp := Block51712.hp638959, r := 149039, t := 591930, hrt := by decide, hc1 := Block51712.hc1638959, hpExp := Block51712.hpExp638959, ht := by decide },
  { original := ⟨51878, by norm_num⟩, p := 638971, hp := Block51712.hp638971, r := 62352, t := 234287, hrt := by decide, hc1 := Block51712.hc1638971, hpExp := Block51712.hpExp638971, ht := by decide },
  { original := ⟨51879, by norm_num⟩, p := 638977, hp := Block51712.hp638977, r := 9835, t := 4348, hrt := by decide, hc1 := Block51712.hc1638977, hpExp := Block51712.hpExp638977, ht := by decide },
  { original := ⟨51880, by norm_num⟩, p := 638993, hp := Block51712.hp638993, r := 41469, t := 275331, hrt := by decide, hc1 := Block51712.hc1638993, hpExp := Block51712.hpExp638993, ht := by decide },
  { original := ⟨51881, by norm_num⟩, p := 638999, hp := Block51712.hp638999, r := 376629, t := 330925, hrt := by decide, hc1 := Block51712.hc1638999, hpExp := Block51712.hpExp638999, ht := by decide },
  { original := ⟨51882, by norm_num⟩, p := 639011, hp := Block51712.hp639011, r := 606913, t := 198167, hrt := by decide, hc1 := Block51712.hc1639011, hpExp := Block51712.hpExp639011, ht := by decide },
  { original := ⟨51883, by norm_num⟩, p := 639043, hp := Block51712.hp639043, r := 15300, t := 430310, hrt := by decide, hc1 := Block51712.hc1639043, hpExp := Block51712.hpExp639043, ht := by decide },
  { original := ⟨51884, by norm_num⟩, p := 639043, hp := Block51712.hp639043, r := 241071, t := 35184, hrt := by decide, hc1 := Block51712.hc1639043, hpExp := Block51712.hpExp639043, ht := by decide },
  { original := ⟨51885, by norm_num⟩, p := 639043, hp := Block51712.hp639043, r := 259656, t := 173549, hrt := by decide, hc1 := Block51712.hc1639043, hpExp := Block51712.hpExp639043, ht := by decide },
  { original := ⟨51886, by norm_num⟩, p := 639053, hp := Block51712.hp639053, r := 499260, t := 97446, hrt := by decide, hc1 := Block51712.hc1639053, hpExp := Block51712.hpExp639053, ht := by decide },
  { original := ⟨51887, by norm_num⟩, p := 639137, hp := Block51712.hp639137, r := 240111, t := 429468, hrt := by decide, hc1 := Block51712.hc1639137, hpExp := Block51712.hpExp639137, ht := by decide },
  { original := ⟨51888, by norm_num⟩, p := 639157, hp := Block51712.hp639157, r := 219201, t := 324433, hrt := by decide, hc1 := Block51712.hc1639157, hpExp := Block51712.hpExp639157, ht := by decide },
  { original := ⟨51889, by norm_num⟩, p := 639167, hp := Block51712.hp639167, r := 49317, t := 572122, hrt := by decide, hc1 := Block51712.hc1639167, hpExp := Block51712.hpExp639167, ht := by decide },
  { original := ⟨51890, by norm_num⟩, p := 639167, hp := Block51712.hp639167, r := 273745, t := 73280, hrt := by decide, hc1 := Block51712.hc1639167, hpExp := Block51712.hpExp639167, ht := by decide },
  { original := ⟨51891, by norm_num⟩, p := 639167, hp := Block51712.hp639167, r := 418091, t := 632932, hrt := by decide, hc1 := Block51712.hc1639167, hpExp := Block51712.hpExp639167, ht := by decide },
  { original := ⟨51892, by norm_num⟩, p := 639169, hp := Block51712.hp639169, r := 596897, t := 190324, hrt := by decide, hc1 := Block51712.hc1639169, hpExp := Block51712.hpExp639169, ht := by decide },
  { original := ⟨51893, by norm_num⟩, p := 639181, hp := Block51712.hp639181, r := 92045, t := 84116, hrt := by decide, hc1 := Block51712.hc1639181, hpExp := Block51712.hpExp639181, ht := by decide },
  { original := ⟨51894, by norm_num⟩, p := 639263, hp := Block51712.hp639263, r := 530127, t := 184779, hrt := by decide, hc1 := Block51712.hc1639263, hpExp := Block51712.hpExp639263, ht := by decide },
  { original := ⟨51895, by norm_num⟩, p := 639299, hp := Block51712.hp639299, r := 211826, t := 272613, hrt := by decide, hc1 := Block51712.hc1639299, hpExp := Block51712.hpExp639299, ht := by decide },
  { original := ⟨51896, by norm_num⟩, p := 639299, hp := Block51712.hp639299, r := 224938, t := 255477, hrt := by decide, hc1 := Block51712.hc1639299, hpExp := Block51712.hpExp639299, ht := by decide },
  { original := ⟨51897, by norm_num⟩, p := 639299, hp := Block51712.hp639299, r := 451130, t := 111209, hrt := by decide, hc1 := Block51712.hc1639299, hpExp := Block51712.hpExp639299, ht := by decide },
  { original := ⟨51898, by norm_num⟩, p := 639307, hp := Block51712.hp639307, r := 585137, t := 607555, hrt := by decide, hc1 := Block51712.hc1639307, hpExp := Block51712.hpExp639307, ht := by decide },
  { original := ⟨51899, by norm_num⟩, p := 639311, hp := Block51712.hp639311, r := 574164, t := 126916, hrt := by decide, hc1 := Block51712.hc1639311, hpExp := Block51712.hpExp639311, ht := by decide },
  { original := ⟨51900, by norm_num⟩, p := 639337, hp := Block51712.hp639337, r := 581012, t := 522012, hrt := by decide, hc1 := Block51712.hc1639337, hpExp := Block51712.hpExp639337, ht := by decide },
  { original := ⟨51901, by norm_num⟩, p := 639371, hp := Block51712.hp639371, r := 222601, t := 454105, hrt := by decide, hc1 := Block51712.hc1639371, hpExp := Block51712.hpExp639371, ht := by decide },
  { original := ⟨51902, by norm_num⟩, p := 639371, hp := Block51712.hp639371, r := 496486, t := 250510, hrt := by decide, hc1 := Block51712.hc1639371, hpExp := Block51712.hpExp639371, ht := by decide },
  { original := ⟨51903, by norm_num⟩, p := 639371, hp := Block51712.hp639371, r := 626321, t := 574127, hrt := by decide, hc1 := Block51712.hc1639371, hpExp := Block51712.hpExp639371, ht := by decide },
  { original := ⟨51904, by norm_num⟩, p := 639391, hp := Block51712.hp639391, r := 420472, t := 53890, hrt := by decide, hc1 := Block51712.hc1639391, hpExp := Block51712.hpExp639391, ht := by decide },
  { original := ⟨51905, by norm_num⟩, p := 639487, hp := Block51712.hp639487, r := 539899, t := 289612, hrt := by decide, hc1 := Block51712.hc1639487, hpExp := Block51712.hpExp639487, ht := by decide },
  { original := ⟨51906, by norm_num⟩, p := 639491, hp := Block51712.hp639491, r := 197363, t := 199117, hrt := by decide, hc1 := Block51712.hc1639491, hpExp := Block51712.hpExp639491, ht := by decide },
  { original := ⟨51907, by norm_num⟩, p := 639491, hp := Block51712.hp639491, r := 421459, t := 177178, hrt := by decide, hc1 := Block51712.hc1639491, hpExp := Block51712.hpExp639491, ht := by decide },
  { original := ⟨51908, by norm_num⟩, p := 639491, hp := Block51712.hp639491, r := 633335, t := 263196, hrt := by decide, hc1 := Block51712.hc1639491, hpExp := Block51712.hpExp639491, ht := by decide },
  { original := ⟨51909, by norm_num⟩, p := 639493, hp := Block51712.hp639493, r := 31674, t := 592405, hrt := by decide, hc1 := Block51712.hc1639493, hpExp := Block51712.hpExp639493, ht := by decide },
  { original := ⟨51910, by norm_num⟩, p := 639517, hp := Block51712.hp639517, r := 102369, t := 559442, hrt := by decide, hc1 := Block51712.hc1639517, hpExp := Block51712.hpExp639517, ht := by decide },
  { original := ⟨51911, by norm_num⟩, p := 639547, hp := Block51712.hp639547, r := 65368, t := 85234, hrt := by decide, hc1 := Block51712.hc1639547, hpExp := Block51712.hpExp639547, ht := by decide },
  { original := ⟨51912, by norm_num⟩, p := 639547, hp := Block51712.hp639547, r := 148393, t := 250748, hrt := by decide, hc1 := Block51712.hc1639547, hpExp := Block51712.hpExp639547, ht := by decide },
  { original := ⟨51913, by norm_num⟩, p := 639547, hp := Block51712.hp639547, r := 476832, t := 303565, hrt := by decide, hc1 := Block51712.hc1639547, hpExp := Block51712.hpExp639547, ht := by decide },
  { original := ⟨51914, by norm_num⟩, p := 639571, hp := Block51712.hp639571, r := 309952, t := 465964, hrt := by decide, hc1 := Block51712.hc1639571, hpExp := Block51712.hpExp639571, ht := by decide },
  { original := ⟨51915, by norm_num⟩, p := 639577, hp := Block51712.hp639577, r := 608843, t := 96710, hrt := by decide, hc1 := Block51712.hc1639577, hpExp := Block51712.hpExp639577, ht := by decide },
  { original := ⟨51916, by norm_num⟩, p := 639589, hp := Block51712.hp639589, r := 385700, t := 176201, hrt := by decide, hc1 := Block51712.hc1639589, hpExp := Block51712.hpExp639589, ht := by decide },
  { original := ⟨51917, by norm_num⟩, p := 639599, hp := Block51712.hp639599, r := 538255, t := 242466, hrt := by decide, hc1 := Block51712.hc1639599, hpExp := Block51712.hpExp639599, ht := by decide },
  { original := ⟨51918, by norm_num⟩, p := 639671, hp := Block51712.hp639671, r := 108785, t := 532784, hrt := by decide, hc1 := Block51712.hc1639671, hpExp := Block51712.hpExp639671, ht := by decide },
  { original := ⟨51919, by norm_num⟩, p := 639671, hp := Block51712.hp639671, r := 409753, t := 404781, hrt := by decide, hc1 := Block51712.hc1639671, hpExp := Block51712.hpExp639671, ht := by decide },
  { original := ⟨51920, by norm_num⟩, p := 639671, hp := Block51712.hp639671, r := 577641, t := 341777, hrt := by decide, hc1 := Block51712.hc1639671, hpExp := Block51712.hpExp639671, ht := by decide },
  { original := ⟨51921, by norm_num⟩, p := 639679, hp := Block51712.hp639679, r := 633193, t := 126288, hrt := by decide, hc1 := Block51712.hc1639679, hpExp := Block51712.hpExp639679, ht := by decide },
  { original := ⟨51922, by norm_num⟩, p := 639697, hp := Block51712.hp639697, r := 439769, t := 2425, hrt := by decide, hc1 := Block51712.hc1639697, hpExp := Block51712.hpExp639697, ht := by decide },
  { original := ⟨51923, by norm_num⟩, p := 639703, hp := Block51712.hp639703, r := 368610, t := 219678, hrt := by decide, hc1 := Block51712.hc1639703, hpExp := Block51712.hpExp639703, ht := by decide },
  { original := ⟨51924, by norm_num⟩, p := 639703, hp := Block51712.hp639703, r := 442482, t := 573089, hrt := by decide, hc1 := Block51712.hc1639703, hpExp := Block51712.hpExp639703, ht := by decide },
  { original := ⟨51925, by norm_num⟩, p := 639703, hp := Block51712.hp639703, r := 600473, t := 486639, hrt := by decide, hc1 := Block51712.hc1639703, hpExp := Block51712.hpExp639703, ht := by decide },
  { original := ⟨51926, by norm_num⟩, p := 639713, hp := Block51712.hp639713, r := 577501, t := 299281, hrt := by decide, hc1 := Block51712.hc1639713, hpExp := Block51712.hpExp639713, ht := by decide },
  { original := ⟨51927, by norm_num⟩, p := 639719, hp := Block51712.hp639719, r := 123368, t := 48739, hrt := by decide, hc1 := Block51712.hc1639719, hpExp := Block51712.hpExp639719, ht := by decide },
  { original := ⟨51928, by norm_num⟩, p := 639739, hp := Block51712.hp639739, r := 228342, t := 304202, hrt := by decide, hc1 := Block51712.hc1639739, hpExp := Block51712.hpExp639739, ht := by decide },
  { original := ⟨51929, by norm_num⟩, p := 639757, hp := Block51712.hp639757, r := 203969, t := 106253, hrt := by decide, hc1 := Block51712.hc1639757, hpExp := Block51712.hpExp639757, ht := by decide },
  { original := ⟨51930, by norm_num⟩, p := 639757, hp := Block51712.hp639757, r := 388035, t := 140209, hrt := by decide, hc1 := Block51712.hc1639757, hpExp := Block51712.hpExp639757, ht := by decide },
  { original := ⟨51931, by norm_num⟩, p := 639757, hp := Block51712.hp639757, r := 638692, t := 393295, hrt := by decide, hc1 := Block51712.hc1639757, hpExp := Block51712.hpExp639757, ht := by decide },
  { original := ⟨51932, by norm_num⟩, p := 639839, hp := Block51712.hp639839, r := 192743, t := 100216, hrt := by decide, hc1 := Block51712.hc1639839, hpExp := Block51712.hpExp639839, ht := by decide },
  { original := ⟨51933, by norm_num⟩, p := 639839, hp := Block51712.hp639839, r := 230109, t := 346402, hrt := by decide, hc1 := Block51712.hc1639839, hpExp := Block51712.hpExp639839, ht := by decide },
  { original := ⟨51934, by norm_num⟩, p := 639839, hp := Block51712.hp639839, r := 273451, t := 193221, hrt := by decide, hc1 := Block51712.hc1639839, hpExp := Block51712.hpExp639839, ht := by decide },
  { original := ⟨51935, by norm_num⟩, p := 639853, hp := Block51712.hp639853, r := 269375, t := 245549, hrt := by decide, hc1 := Block51712.hc1639853, hpExp := Block51712.hpExp639853, ht := by decide },
  { original := ⟨51936, by norm_num⟩, p := 639857, hp := Block51712.hp639857, r := 55629, t := 26018, hrt := by decide, hc1 := Block51712.hc1639857, hpExp := Block51712.hpExp639857, ht := by decide },
  { original := ⟨51937, by norm_num⟩, p := 639857, hp := Block51712.hp639857, r := 153350, t := 98252, hrt := by decide, hc1 := Block51712.hc1639857, hpExp := Block51712.hpExp639857, ht := by decide },
  { original := ⟨51938, by norm_num⟩, p := 639857, hp := Block51712.hp639857, r := 386192, t := 515587, hrt := by decide, hc1 := Block51712.hc1639857, hpExp := Block51712.hpExp639857, ht := by decide },
  { original := ⟨51939, by norm_num⟩, p := 639907, hp := Block51712.hp639907, r := 265222, t := 62065, hrt := by decide, hc1 := Block51712.hc1639907, hpExp := Block51712.hpExp639907, ht := by decide },
  { original := ⟨51940, by norm_num⟩, p := 639907, hp := Block51712.hp639907, r := 355341, t := 461310, hrt := by decide, hc1 := Block51712.hc1639907, hpExp := Block51712.hpExp639907, ht := by decide },
  { original := ⟨51941, by norm_num⟩, p := 639907, hp := Block51712.hp639907, r := 425536, t := 116532, hrt := by decide, hc1 := Block51712.hc1639907, hpExp := Block51712.hpExp639907, ht := by decide },
  { original := ⟨51942, by norm_num⟩, p := 639911, hp := Block51712.hp639911, r := 137986, t := 113238, hrt := by decide, hc1 := Block51712.hc1639911, hpExp := Block51712.hpExp639911, ht := by decide },
  { original := ⟨51943, by norm_num⟩, p := 639937, hp := Block51712.hp639937, r := 488356, t := 372638, hrt := by decide, hc1 := Block51712.hc1639937, hpExp := Block51712.hpExp639937, ht := by decide },
  { original := ⟨51944, by norm_num⟩, p := 639949, hp := Block51712.hp639949, r := 128346, t := 304151, hrt := by decide, hc1 := Block51712.hc1639949, hpExp := Block51712.hpExp639949, ht := by decide },
  { original := ⟨51945, by norm_num⟩, p := 639983, hp := Block51712.hp639983, r := 367276, t := 604343, hrt := by decide, hc1 := Block51712.hc1639983, hpExp := Block51712.hpExp639983, ht := by decide },
  { original := ⟨51946, by norm_num⟩, p := 639997, hp := Block51712.hp639997, r := 63374, t := 20345, hrt := by decide, hc1 := Block51712.hc1639997, hpExp := Block51712.hpExp639997, ht := by decide },
  { original := ⟨51947, by norm_num⟩, p := 640027, hp := Block51712.hp640027, r := 194721, t := 145532, hrt := by decide, hc1 := Block51712.hc1640027, hpExp := Block51712.hpExp640027, ht := by decide },
  { original := ⟨51948, by norm_num⟩, p := 640039, hp := Block51712.hp640039, r := 471760, t := 143948, hrt := by decide, hc1 := Block51712.hc1640039, hpExp := Block51712.hpExp640039, ht := by decide },
  { original := ⟨51949, by norm_num⟩, p := 640043, hp := Block51712.hp640043, r := 593394, t := 510716, hrt := by decide, hc1 := Block51712.hc1640043, hpExp := Block51712.hpExp640043, ht := by decide },
  { original := ⟨51950, by norm_num⟩, p := 640109, hp := Block51712.hp640109, r := 542768, t := 135861, hrt := by decide, hc1 := Block51712.hc1640109, hpExp := Block51712.hpExp640109, ht := by decide },
  { original := ⟨51951, by norm_num⟩, p := 640121, hp := Block51712.hp640121, r := 106297, t := 11101, hrt := by decide, hc1 := Block51712.hc1640121, hpExp := Block51712.hpExp640121, ht := by decide },
  { original := ⟨51952, by norm_num⟩, p := 640121, hp := Block51712.hp640121, r := 218476, t := 116664, hrt := by decide, hc1 := Block51712.hc1640121, hpExp := Block51712.hpExp640121, ht := by decide },
  { original := ⟨51953, by norm_num⟩, p := 640121, hp := Block51712.hp640121, r := 408722, t := 512356, hrt := by decide, hc1 := Block51712.hc1640121, hpExp := Block51712.hpExp640121, ht := by decide },
  { original := ⟨51954, by norm_num⟩, p := 640127, hp := Block51712.hp640127, r := 437957, t := 365067, hrt := by decide, hc1 := Block51712.hc1640127, hpExp := Block51712.hpExp640127, ht := by decide },
  { original := ⟨51955, by norm_num⟩, p := 640139, hp := Block51712.hp640139, r := 34109, t := 468735, hrt := by decide, hc1 := Block51712.hc1640139, hpExp := Block51712.hpExp640139, ht := by decide },
  { original := ⟨51956, by norm_num⟩, p := 640151, hp := Block51712.hp640151, r := 144194, t := 71469, hrt := by decide, hc1 := Block51712.hc1640151, hpExp := Block51712.hpExp640151, ht := by decide },
  { original := ⟨51957, by norm_num⟩, p := 640151, hp := Block51712.hp640151, r := 241593, t := 22748, hrt := by decide, hc1 := Block51712.hc1640151, hpExp := Block51712.hpExp640151, ht := by decide },
  { original := ⟨51958, by norm_num⟩, p := 640151, hp := Block51712.hp640151, r := 509253, t := 545934, hrt := by decide, hc1 := Block51712.hc1640151, hpExp := Block51712.hpExp640151, ht := by decide },
  { original := ⟨51959, by norm_num⟩, p := 640193, hp := Block51712.hp640193, r := 247333, t := 431486, hrt := by decide, hc1 := Block51712.hc1640193, hpExp := Block51712.hpExp640193, ht := by decide },
  { original := ⟨51960, by norm_num⟩, p := 640219, hp := Block51712.hp640219, r := 333161, t := 460371, hrt := by decide, hc1 := Block51712.hc1640219, hpExp := Block51712.hpExp640219, ht := by decide },
  { original := ⟨51961, by norm_num⟩, p := 640219, hp := Block51712.hp640219, r := 518645, t := 273655, hrt := by decide, hc1 := Block51712.hc1640219, hpExp := Block51712.hpExp640219, ht := by decide },
  { original := ⟨51962, by norm_num⟩, p := 640219, hp := Block51712.hp640219, r := 564965, t := 546412, hrt := by decide, hc1 := Block51712.hc1640219, hpExp := Block51712.hpExp640219, ht := by decide },
  { original := ⟨51963, by norm_num⟩, p := 640223, hp := Block51712.hp640223, r := 425409, t := 65361, hrt := by decide, hc1 := Block51712.hc1640223, hpExp := Block51712.hpExp640223, ht := by decide },
  { original := ⟨51964, by norm_num⟩, p := 640223, hp := Block51712.hp640223, r := 475471, t := 110546, hrt := by decide, hc1 := Block51712.hc1640223, hpExp := Block51712.hpExp640223, ht := by decide },
  { original := ⟨51965, by norm_num⟩, p := 640223, hp := Block51712.hp640223, r := 622019, t := 464316, hrt := by decide, hc1 := Block51712.hc1640223, hpExp := Block51712.hpExp640223, ht := by decide },
  { original := ⟨51966, by norm_num⟩, p := 640231, hp := Block51712.hp640231, r := 174385, t := 573417, hrt := by decide, hc1 := Block51712.hc1640231, hpExp := Block51712.hpExp640231, ht := by decide },
  { original := ⟨51967, by norm_num⟩, p := 640247, hp := Block51712.hp640247, r := 34043, t := 537043, hrt := by decide, hc1 := Block51712.hc1640247, hpExp := Block51712.hpExp640247, ht := by decide },
  { original := ⟨51968, by norm_num⟩, p := 640247, hp := Block51712.hp640247, r := 502983, t := 169237, hrt := by decide, hc1 := Block51712.hc1640247, hpExp := Block51712.hpExp640247, ht := by decide },
  { original := ⟨51969, by norm_num⟩, p := 640247, hp := Block51712.hp640247, r := 542261, t := 574214, hrt := by decide, hc1 := Block51712.hc1640247, hpExp := Block51712.hpExp640247, ht := by decide },
  { original := ⟨51970, by norm_num⟩, p := 640259, hp := Block51712.hp640259, r := 504608, t := 452683, hrt := by decide, hc1 := Block51712.hc1640259, hpExp := Block51712.hpExp640259, ht := by decide },
  { original := ⟨51971, by norm_num⟩, p := 640261, hp := Block51712.hp640261, r := 224651, t := 229342, hrt := by decide, hc1 := Block51712.hc1640261, hpExp := Block51712.hpExp640261, ht := by decide },
  { original := ⟨51972, by norm_num⟩, p := 640279, hp := Block51712.hp640279, r := 622348, t := 61745, hrt := by decide, hc1 := Block51712.hc1640279, hpExp := Block51712.hpExp640279, ht := by decide },
  { original := ⟨51973, by norm_num⟩, p := 640303, hp := Block51712.hp640303, r := 225731, t := 475120, hrt := by decide, hc1 := Block51712.hc1640303, hpExp := Block51712.hpExp640303, ht := by decide },
  { original := ⟨51974, by norm_num⟩, p := 640363, hp := Block51712.hp640363, r := 196966, t := 144389, hrt := by decide, hc1 := Block51712.hc1640363, hpExp := Block51712.hpExp640363, ht := by decide },
  { original := ⟨51975, by norm_num⟩, p := 640363, hp := Block51712.hp640363, r := 200466, t := 518445, hrt := by decide, hc1 := Block51712.hc1640363, hpExp := Block51712.hpExp640363, ht := by decide },
  { original := ⟨51976, by norm_num⟩, p := 640363, hp := Block51712.hp640363, r := 451087, t := 617892, hrt := by decide, hc1 := Block51712.hc1640363, hpExp := Block51712.hpExp640363, ht := by decide },
  { original := ⟨51977, by norm_num⟩, p := 640369, hp := Block51712.hp640369, r := 288991, t := 495667, hrt := by decide, hc1 := Block51712.hc1640369, hpExp := Block51712.hpExp640369, ht := by decide },
  { original := ⟨51978, by norm_num⟩, p := 640411, hp := Block51712.hp640411, r := 32258, t := 167355, hrt := by decide, hc1 := Block51712.hc1640411, hpExp := Block51712.hpExp640411, ht := by decide },
  { original := ⟨51979, by norm_num⟩, p := 640411, hp := Block51712.hp640411, r := 50324, t := 428105, hrt := by decide, hc1 := Block51712.hc1640411, hpExp := Block51712.hpExp640411, ht := by decide },
  { original := ⟨51980, by norm_num⟩, p := 640411, hp := Block51712.hp640411, r := 165181, t := 44951, hrt := by decide, hc1 := Block51712.hc1640411, hpExp := Block51712.hpExp640411, ht := by decide },
  { original := ⟨51981, by norm_num⟩, p := 640421, hp := Block51712.hp640421, r := 5666, t := 543764, hrt := by decide, hc1 := Block51712.hc1640421, hpExp := Block51712.hpExp640421, ht := by decide },
  { original := ⟨51982, by norm_num⟩, p := 640457, hp := Block51712.hp640457, r := 189117, t := 635059, hrt := by decide, hc1 := Block51712.hc1640457, hpExp := Block51712.hpExp640457, ht := by decide },
  { original := ⟨51983, by norm_num⟩, p := 640457, hp := Block51712.hp640457, r := 536197, t := 348484, hrt := by decide, hc1 := Block51712.hc1640457, hpExp := Block51712.hpExp640457, ht := by decide },
  { original := ⟨51984, by norm_num⟩, p := 640457, hp := Block51712.hp640457, r := 583195, t := 297371, hrt := by decide, hc1 := Block51712.hc1640457, hpExp := Block51712.hpExp640457, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime51712 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert51712 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert51712_original : CertSeq 51712 cert51712 := by intro i; fin_cases i <;> rfl

theorem cert51712_rawRoot (i : Fin 256) : rawEval (cert51712 i).p (cert51712 i).r = 0 := by
  exact cert_rawRoot (cert51712 i)

@[simp] theorem prime51712_absNorm (i : Fin 256) :
    (prime51712 i).asIdeal.absNorm = (cert51712 i).p := by
  simp [prime51712]

@[simp] theorem prime51712_inertiaDeg (i : Fin 256) :
    (prime51712 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime51712]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert51712_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert51712_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51712_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51712_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
