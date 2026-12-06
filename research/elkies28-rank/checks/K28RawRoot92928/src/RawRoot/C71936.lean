import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block71936
theorem hp910307 : Nat.Prime 910307 := by norm_num
theorem hc1910307 : (K28Cubic.c1 : ZMod 910307) ≠ 0 := by decide
theorem hpExp910307 : ¬ 910307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910361 : Nat.Prime 910361 := by norm_num
theorem hc1910361 : (K28Cubic.c1 : ZMod 910361) ≠ 0 := by decide
theorem hpExp910361 : ¬ 910361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910369 : Nat.Prime 910369 := by norm_num
theorem hc1910369 : (K28Cubic.c1 : ZMod 910369) ≠ 0 := by decide
theorem hpExp910369 : ¬ 910369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910447 : Nat.Prime 910447 := by norm_num
theorem hc1910447 : (K28Cubic.c1 : ZMod 910447) ≠ 0 := by decide
theorem hpExp910447 : ¬ 910447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910451 : Nat.Prime 910451 := by norm_num
theorem hc1910451 : (K28Cubic.c1 : ZMod 910451) ≠ 0 := by decide
theorem hpExp910451 : ¬ 910451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910471 : Nat.Prime 910471 := by norm_num
theorem hc1910471 : (K28Cubic.c1 : ZMod 910471) ≠ 0 := by decide
theorem hpExp910471 : ¬ 910471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910519 : Nat.Prime 910519 := by norm_num
theorem hc1910519 : (K28Cubic.c1 : ZMod 910519) ≠ 0 := by decide
theorem hpExp910519 : ¬ 910519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910523 : Nat.Prime 910523 := by norm_num
theorem hc1910523 : (K28Cubic.c1 : ZMod 910523) ≠ 0 := by decide
theorem hpExp910523 : ¬ 910523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910561 : Nat.Prime 910561 := by norm_num
theorem hc1910561 : (K28Cubic.c1 : ZMod 910561) ≠ 0 := by decide
theorem hpExp910561 : ¬ 910561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910577 : Nat.Prime 910577 := by norm_num
theorem hc1910577 : (K28Cubic.c1 : ZMod 910577) ≠ 0 := by decide
theorem hpExp910577 : ¬ 910577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910583 : Nat.Prime 910583 := by norm_num
theorem hc1910583 : (K28Cubic.c1 : ZMod 910583) ≠ 0 := by decide
theorem hpExp910583 : ¬ 910583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910619 : Nat.Prime 910619 := by norm_num
theorem hc1910619 : (K28Cubic.c1 : ZMod 910619) ≠ 0 := by decide
theorem hpExp910619 : ¬ 910619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910631 : Nat.Prime 910631 := by norm_num
theorem hc1910631 : (K28Cubic.c1 : ZMod 910631) ≠ 0 := by decide
theorem hpExp910631 : ¬ 910631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910643 : Nat.Prime 910643 := by norm_num
theorem hc1910643 : (K28Cubic.c1 : ZMod 910643) ≠ 0 := by decide
theorem hpExp910643 : ¬ 910643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910691 : Nat.Prime 910691 := by norm_num
theorem hc1910691 : (K28Cubic.c1 : ZMod 910691) ≠ 0 := by decide
theorem hpExp910691 : ¬ 910691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910747 : Nat.Prime 910747 := by norm_num
theorem hc1910747 : (K28Cubic.c1 : ZMod 910747) ≠ 0 := by decide
theorem hpExp910747 : ¬ 910747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910751 : Nat.Prime 910751 := by norm_num
theorem hc1910751 : (K28Cubic.c1 : ZMod 910751) ≠ 0 := by decide
theorem hpExp910751 : ¬ 910751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910781 : Nat.Prime 910781 := by norm_num
theorem hc1910781 : (K28Cubic.c1 : ZMod 910781) ≠ 0 := by decide
theorem hpExp910781 : ¬ 910781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910799 : Nat.Prime 910799 := by norm_num
theorem hc1910799 : (K28Cubic.c1 : ZMod 910799) ≠ 0 := by decide
theorem hpExp910799 : ¬ 910799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910807 : Nat.Prime 910807 := by norm_num
theorem hc1910807 : (K28Cubic.c1 : ZMod 910807) ≠ 0 := by decide
theorem hpExp910807 : ¬ 910807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910817 : Nat.Prime 910817 := by norm_num
theorem hc1910817 : (K28Cubic.c1 : ZMod 910817) ≠ 0 := by decide
theorem hpExp910817 : ¬ 910817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910849 : Nat.Prime 910849 := by norm_num
theorem hc1910849 : (K28Cubic.c1 : ZMod 910849) ≠ 0 := by decide
theorem hpExp910849 : ¬ 910849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910883 : Nat.Prime 910883 := by norm_num
theorem hc1910883 : (K28Cubic.c1 : ZMod 910883) ≠ 0 := by decide
theorem hpExp910883 : ¬ 910883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910909 : Nat.Prime 910909 := by norm_num
theorem hc1910909 : (K28Cubic.c1 : ZMod 910909) ≠ 0 := by decide
theorem hpExp910909 : ¬ 910909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910939 : Nat.Prime 910939 := by norm_num
theorem hc1910939 : (K28Cubic.c1 : ZMod 910939) ≠ 0 := by decide
theorem hpExp910939 : ¬ 910939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910957 : Nat.Prime 910957 := by norm_num
theorem hc1910957 : (K28Cubic.c1 : ZMod 910957) ≠ 0 := by decide
theorem hpExp910957 : ¬ 910957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp910981 : Nat.Prime 910981 := by norm_num
theorem hc1910981 : (K28Cubic.c1 : ZMod 910981) ≠ 0 := by decide
theorem hpExp910981 : ¬ 910981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 910981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911003 : Nat.Prime 911003 := by norm_num
theorem hc1911003 : (K28Cubic.c1 : ZMod 911003) ≠ 0 := by decide
theorem hpExp911003 : ¬ 911003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911023 : Nat.Prime 911023 := by norm_num
theorem hc1911023 : (K28Cubic.c1 : ZMod 911023) ≠ 0 := by decide
theorem hpExp911023 : ¬ 911023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911033 : Nat.Prime 911033 := by norm_num
theorem hc1911033 : (K28Cubic.c1 : ZMod 911033) ≠ 0 := by decide
theorem hpExp911033 : ¬ 911033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911039 : Nat.Prime 911039 := by norm_num
theorem hc1911039 : (K28Cubic.c1 : ZMod 911039) ≠ 0 := by decide
theorem hpExp911039 : ¬ 911039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911077 : Nat.Prime 911077 := by norm_num
theorem hc1911077 : (K28Cubic.c1 : ZMod 911077) ≠ 0 := by decide
theorem hpExp911077 : ¬ 911077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911087 : Nat.Prime 911087 := by norm_num
theorem hc1911087 : (K28Cubic.c1 : ZMod 911087) ≠ 0 := by decide
theorem hpExp911087 : ¬ 911087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911089 : Nat.Prime 911089 := by norm_num
theorem hc1911089 : (K28Cubic.c1 : ZMod 911089) ≠ 0 := by decide
theorem hpExp911089 : ¬ 911089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911101 : Nat.Prime 911101 := by norm_num
theorem hc1911101 : (K28Cubic.c1 : ZMod 911101) ≠ 0 := by decide
theorem hpExp911101 : ¬ 911101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911111 : Nat.Prime 911111 := by norm_num
theorem hc1911111 : (K28Cubic.c1 : ZMod 911111) ≠ 0 := by decide
theorem hpExp911111 : ¬ 911111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911129 : Nat.Prime 911129 := by norm_num
theorem hc1911129 : (K28Cubic.c1 : ZMod 911129) ≠ 0 := by decide
theorem hpExp911129 : ¬ 911129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911147 : Nat.Prime 911147 := by norm_num
theorem hc1911147 : (K28Cubic.c1 : ZMod 911147) ≠ 0 := by decide
theorem hpExp911147 : ¬ 911147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911159 : Nat.Prime 911159 := by norm_num
theorem hc1911159 : (K28Cubic.c1 : ZMod 911159) ≠ 0 := by decide
theorem hpExp911159 : ¬ 911159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911167 : Nat.Prime 911167 := by norm_num
theorem hc1911167 : (K28Cubic.c1 : ZMod 911167) ≠ 0 := by decide
theorem hpExp911167 : ¬ 911167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911171 : Nat.Prime 911171 := by norm_num
theorem hc1911171 : (K28Cubic.c1 : ZMod 911171) ≠ 0 := by decide
theorem hpExp911171 : ¬ 911171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911173 : Nat.Prime 911173 := by norm_num
theorem hc1911173 : (K28Cubic.c1 : ZMod 911173) ≠ 0 := by decide
theorem hpExp911173 : ¬ 911173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911179 : Nat.Prime 911179 := by norm_num
theorem hc1911179 : (K28Cubic.c1 : ZMod 911179) ≠ 0 := by decide
theorem hpExp911179 : ¬ 911179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911227 : Nat.Prime 911227 := by norm_num
theorem hc1911227 : (K28Cubic.c1 : ZMod 911227) ≠ 0 := by decide
theorem hpExp911227 : ¬ 911227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911231 : Nat.Prime 911231 := by norm_num
theorem hc1911231 : (K28Cubic.c1 : ZMod 911231) ≠ 0 := by decide
theorem hpExp911231 : ¬ 911231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911233 : Nat.Prime 911233 := by norm_num
theorem hc1911233 : (K28Cubic.c1 : ZMod 911233) ≠ 0 := by decide
theorem hpExp911233 : ¬ 911233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911269 : Nat.Prime 911269 := by norm_num
theorem hc1911269 : (K28Cubic.c1 : ZMod 911269) ≠ 0 := by decide
theorem hpExp911269 : ¬ 911269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911291 : Nat.Prime 911291 := by norm_num
theorem hc1911291 : (K28Cubic.c1 : ZMod 911291) ≠ 0 := by decide
theorem hpExp911291 : ¬ 911291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911293 : Nat.Prime 911293 := by norm_num
theorem hc1911293 : (K28Cubic.c1 : ZMod 911293) ≠ 0 := by decide
theorem hpExp911293 : ¬ 911293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911303 : Nat.Prime 911303 := by norm_num
theorem hc1911303 : (K28Cubic.c1 : ZMod 911303) ≠ 0 := by decide
theorem hpExp911303 : ¬ 911303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911311 : Nat.Prime 911311 := by norm_num
theorem hc1911311 : (K28Cubic.c1 : ZMod 911311) ≠ 0 := by decide
theorem hpExp911311 : ¬ 911311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911321 : Nat.Prime 911321 := by norm_num
theorem hc1911321 : (K28Cubic.c1 : ZMod 911321) ≠ 0 := by decide
theorem hpExp911321 : ¬ 911321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911327 : Nat.Prime 911327 := by norm_num
theorem hc1911327 : (K28Cubic.c1 : ZMod 911327) ≠ 0 := by decide
theorem hpExp911327 : ¬ 911327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911341 : Nat.Prime 911341 := by norm_num
theorem hc1911341 : (K28Cubic.c1 : ZMod 911341) ≠ 0 := by decide
theorem hpExp911341 : ¬ 911341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911357 : Nat.Prime 911357 := by norm_num
theorem hc1911357 : (K28Cubic.c1 : ZMod 911357) ≠ 0 := by decide
theorem hpExp911357 : ¬ 911357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911413 : Nat.Prime 911413 := by norm_num
theorem hc1911413 : (K28Cubic.c1 : ZMod 911413) ≠ 0 := by decide
theorem hpExp911413 : ¬ 911413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911419 : Nat.Prime 911419 := by norm_num
theorem hc1911419 : (K28Cubic.c1 : ZMod 911419) ≠ 0 := by decide
theorem hpExp911419 : ¬ 911419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911459 : Nat.Prime 911459 := by norm_num
theorem hc1911459 : (K28Cubic.c1 : ZMod 911459) ≠ 0 := by decide
theorem hpExp911459 : ¬ 911459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911549 : Nat.Prime 911549 := by norm_num
theorem hc1911549 : (K28Cubic.c1 : ZMod 911549) ≠ 0 := by decide
theorem hpExp911549 : ¬ 911549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911597 : Nat.Prime 911597 := by norm_num
theorem hc1911597 : (K28Cubic.c1 : ZMod 911597) ≠ 0 := by decide
theorem hpExp911597 : ¬ 911597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911663 : Nat.Prime 911663 := by norm_num
theorem hc1911663 : (K28Cubic.c1 : ZMod 911663) ≠ 0 := by decide
theorem hpExp911663 : ¬ 911663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911681 : Nat.Prime 911681 := by norm_num
theorem hc1911681 : (K28Cubic.c1 : ZMod 911681) ≠ 0 := by decide
theorem hpExp911681 : ¬ 911681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911683 : Nat.Prime 911683 := by norm_num
theorem hc1911683 : (K28Cubic.c1 : ZMod 911683) ≠ 0 := by decide
theorem hpExp911683 : ¬ 911683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911689 : Nat.Prime 911689 := by norm_num
theorem hc1911689 : (K28Cubic.c1 : ZMod 911689) ≠ 0 := by decide
theorem hpExp911689 : ¬ 911689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911707 : Nat.Prime 911707 := by norm_num
theorem hc1911707 : (K28Cubic.c1 : ZMod 911707) ≠ 0 := by decide
theorem hpExp911707 : ¬ 911707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911723 : Nat.Prime 911723 := by norm_num
theorem hc1911723 : (K28Cubic.c1 : ZMod 911723) ≠ 0 := by decide
theorem hpExp911723 : ¬ 911723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911749 : Nat.Prime 911749 := by norm_num
theorem hc1911749 : (K28Cubic.c1 : ZMod 911749) ≠ 0 := by decide
theorem hpExp911749 : ¬ 911749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911773 : Nat.Prime 911773 := by norm_num
theorem hc1911773 : (K28Cubic.c1 : ZMod 911773) ≠ 0 := by decide
theorem hpExp911773 : ¬ 911773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911819 : Nat.Prime 911819 := by norm_num
theorem hc1911819 : (K28Cubic.c1 : ZMod 911819) ≠ 0 := by decide
theorem hpExp911819 : ¬ 911819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911831 : Nat.Prime 911831 := by norm_num
theorem hc1911831 : (K28Cubic.c1 : ZMod 911831) ≠ 0 := by decide
theorem hpExp911831 : ¬ 911831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911873 : Nat.Prime 911873 := by norm_num
theorem hc1911873 : (K28Cubic.c1 : ZMod 911873) ≠ 0 := by decide
theorem hpExp911873 : ¬ 911873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911893 : Nat.Prime 911893 := by norm_num
theorem hc1911893 : (K28Cubic.c1 : ZMod 911893) ≠ 0 := by decide
theorem hpExp911893 : ¬ 911893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911899 : Nat.Prime 911899 := by norm_num
theorem hc1911899 : (K28Cubic.c1 : ZMod 911899) ≠ 0 := by decide
theorem hpExp911899 : ¬ 911899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911917 : Nat.Prime 911917 := by norm_num
theorem hc1911917 : (K28Cubic.c1 : ZMod 911917) ≠ 0 := by decide
theorem hpExp911917 : ¬ 911917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp911959 : Nat.Prime 911959 := by norm_num
theorem hc1911959 : (K28Cubic.c1 : ZMod 911959) ≠ 0 := by decide
theorem hpExp911959 : ¬ 911959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 911959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912007 : Nat.Prime 912007 := by norm_num
theorem hc1912007 : (K28Cubic.c1 : ZMod 912007) ≠ 0 := by decide
theorem hpExp912007 : ¬ 912007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912031 : Nat.Prime 912031 := by norm_num
theorem hc1912031 : (K28Cubic.c1 : ZMod 912031) ≠ 0 := by decide
theorem hpExp912031 : ¬ 912031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912047 : Nat.Prime 912047 := by norm_num
theorem hc1912047 : (K28Cubic.c1 : ZMod 912047) ≠ 0 := by decide
theorem hpExp912047 : ¬ 912047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912049 : Nat.Prime 912049 := by norm_num
theorem hc1912049 : (K28Cubic.c1 : ZMod 912049) ≠ 0 := by decide
theorem hpExp912049 : ¬ 912049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912053 : Nat.Prime 912053 := by norm_num
theorem hc1912053 : (K28Cubic.c1 : ZMod 912053) ≠ 0 := by decide
theorem hpExp912053 : ¬ 912053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912061 : Nat.Prime 912061 := by norm_num
theorem hc1912061 : (K28Cubic.c1 : ZMod 912061) ≠ 0 := by decide
theorem hpExp912061 : ¬ 912061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912083 : Nat.Prime 912083 := by norm_num
theorem hc1912083 : (K28Cubic.c1 : ZMod 912083) ≠ 0 := by decide
theorem hpExp912083 : ¬ 912083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912089 : Nat.Prime 912089 := by norm_num
theorem hc1912089 : (K28Cubic.c1 : ZMod 912089) ≠ 0 := by decide
theorem hpExp912089 : ¬ 912089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912103 : Nat.Prime 912103 := by norm_num
theorem hc1912103 : (K28Cubic.c1 : ZMod 912103) ≠ 0 := by decide
theorem hpExp912103 : ¬ 912103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912173 : Nat.Prime 912173 := by norm_num
theorem hc1912173 : (K28Cubic.c1 : ZMod 912173) ≠ 0 := by decide
theorem hpExp912173 : ¬ 912173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912187 : Nat.Prime 912187 := by norm_num
theorem hc1912187 : (K28Cubic.c1 : ZMod 912187) ≠ 0 := by decide
theorem hpExp912187 : ¬ 912187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912193 : Nat.Prime 912193 := by norm_num
theorem hc1912193 : (K28Cubic.c1 : ZMod 912193) ≠ 0 := by decide
theorem hpExp912193 : ¬ 912193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912217 : Nat.Prime 912217 := by norm_num
theorem hc1912217 : (K28Cubic.c1 : ZMod 912217) ≠ 0 := by decide
theorem hpExp912217 : ¬ 912217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912239 : Nat.Prime 912239 := by norm_num
theorem hc1912239 : (K28Cubic.c1 : ZMod 912239) ≠ 0 := by decide
theorem hpExp912239 : ¬ 912239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912287 : Nat.Prime 912287 := by norm_num
theorem hc1912287 : (K28Cubic.c1 : ZMod 912287) ≠ 0 := by decide
theorem hpExp912287 : ¬ 912287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912337 : Nat.Prime 912337 := by norm_num
theorem hc1912337 : (K28Cubic.c1 : ZMod 912337) ≠ 0 := by decide
theorem hpExp912337 : ¬ 912337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912367 : Nat.Prime 912367 := by norm_num
theorem hc1912367 : (K28Cubic.c1 : ZMod 912367) ≠ 0 := by decide
theorem hpExp912367 : ¬ 912367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912391 : Nat.Prime 912391 := by norm_num
theorem hc1912391 : (K28Cubic.c1 : ZMod 912391) ≠ 0 := by decide
theorem hpExp912391 : ¬ 912391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912403 : Nat.Prime 912403 := by norm_num
theorem hc1912403 : (K28Cubic.c1 : ZMod 912403) ≠ 0 := by decide
theorem hpExp912403 : ¬ 912403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912449 : Nat.Prime 912449 := by norm_num
theorem hc1912449 : (K28Cubic.c1 : ZMod 912449) ≠ 0 := by decide
theorem hpExp912449 : ¬ 912449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912451 : Nat.Prime 912451 := by norm_num
theorem hc1912451 : (K28Cubic.c1 : ZMod 912451) ≠ 0 := by decide
theorem hpExp912451 : ¬ 912451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912481 : Nat.Prime 912481 := by norm_num
theorem hc1912481 : (K28Cubic.c1 : ZMod 912481) ≠ 0 := by decide
theorem hpExp912481 : ¬ 912481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912487 : Nat.Prime 912487 := by norm_num
theorem hc1912487 : (K28Cubic.c1 : ZMod 912487) ≠ 0 := by decide
theorem hpExp912487 : ¬ 912487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912491 : Nat.Prime 912491 := by norm_num
theorem hc1912491 : (K28Cubic.c1 : ZMod 912491) ≠ 0 := by decide
theorem hpExp912491 : ¬ 912491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912497 : Nat.Prime 912497 := by norm_num
theorem hc1912497 : (K28Cubic.c1 : ZMod 912497) ≠ 0 := by decide
theorem hpExp912497 : ¬ 912497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912511 : Nat.Prime 912511 := by norm_num
theorem hc1912511 : (K28Cubic.c1 : ZMod 912511) ≠ 0 := by decide
theorem hpExp912511 : ¬ 912511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912559 : Nat.Prime 912559 := by norm_num
theorem hc1912559 : (K28Cubic.c1 : ZMod 912559) ≠ 0 := by decide
theorem hpExp912559 : ¬ 912559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912581 : Nat.Prime 912581 := by norm_num
theorem hc1912581 : (K28Cubic.c1 : ZMod 912581) ≠ 0 := by decide
theorem hpExp912581 : ¬ 912581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912631 : Nat.Prime 912631 := by norm_num
theorem hc1912631 : (K28Cubic.c1 : ZMod 912631) ≠ 0 := by decide
theorem hpExp912631 : ¬ 912631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912649 : Nat.Prime 912649 := by norm_num
theorem hc1912649 : (K28Cubic.c1 : ZMod 912649) ≠ 0 := by decide
theorem hpExp912649 : ¬ 912649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912773 : Nat.Prime 912773 := by norm_num
theorem hc1912773 : (K28Cubic.c1 : ZMod 912773) ≠ 0 := by decide
theorem hpExp912773 : ¬ 912773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912797 : Nat.Prime 912797 := by norm_num
theorem hc1912797 : (K28Cubic.c1 : ZMod 912797) ≠ 0 := by decide
theorem hpExp912797 : ¬ 912797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912809 : Nat.Prime 912809 := by norm_num
theorem hc1912809 : (K28Cubic.c1 : ZMod 912809) ≠ 0 := by decide
theorem hpExp912809 : ¬ 912809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912823 : Nat.Prime 912823 := by norm_num
theorem hc1912823 : (K28Cubic.c1 : ZMod 912823) ≠ 0 := by decide
theorem hpExp912823 : ¬ 912823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912839 : Nat.Prime 912839 := by norm_num
theorem hc1912839 : (K28Cubic.c1 : ZMod 912839) ≠ 0 := by decide
theorem hpExp912839 : ¬ 912839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912853 : Nat.Prime 912853 := by norm_num
theorem hc1912853 : (K28Cubic.c1 : ZMod 912853) ≠ 0 := by decide
theorem hpExp912853 : ¬ 912853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912871 : Nat.Prime 912871 := by norm_num
theorem hc1912871 : (K28Cubic.c1 : ZMod 912871) ≠ 0 := by decide
theorem hpExp912871 : ¬ 912871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912911 : Nat.Prime 912911 := by norm_num
theorem hc1912911 : (K28Cubic.c1 : ZMod 912911) ≠ 0 := by decide
theorem hpExp912911 : ¬ 912911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912929 : Nat.Prime 912929 := by norm_num
theorem hc1912929 : (K28Cubic.c1 : ZMod 912929) ≠ 0 := by decide
theorem hpExp912929 : ¬ 912929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912941 : Nat.Prime 912941 := by norm_num
theorem hc1912941 : (K28Cubic.c1 : ZMod 912941) ≠ 0 := by decide
theorem hpExp912941 : ¬ 912941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912953 : Nat.Prime 912953 := by norm_num
theorem hc1912953 : (K28Cubic.c1 : ZMod 912953) ≠ 0 := by decide
theorem hpExp912953 : ¬ 912953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912959 : Nat.Prime 912959 := by norm_num
theorem hc1912959 : (K28Cubic.c1 : ZMod 912959) ≠ 0 := by decide
theorem hpExp912959 : ¬ 912959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912971 : Nat.Prime 912971 := by norm_num
theorem hc1912971 : (K28Cubic.c1 : ZMod 912971) ≠ 0 := by decide
theorem hpExp912971 : ¬ 912971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912973 : Nat.Prime 912973 := by norm_num
theorem hc1912973 : (K28Cubic.c1 : ZMod 912973) ≠ 0 := by decide
theorem hpExp912973 : ¬ 912973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912979 : Nat.Prime 912979 := by norm_num
theorem hc1912979 : (K28Cubic.c1 : ZMod 912979) ≠ 0 := by decide
theorem hpExp912979 : ¬ 912979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp912991 : Nat.Prime 912991 := by norm_num
theorem hc1912991 : (K28Cubic.c1 : ZMod 912991) ≠ 0 := by decide
theorem hpExp912991 : ¬ 912991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 912991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913027 : Nat.Prime 913027 := by norm_num
theorem hc1913027 : (K28Cubic.c1 : ZMod 913027) ≠ 0 := by decide
theorem hpExp913027 : ¬ 913027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913037 : Nat.Prime 913037 := by norm_num
theorem hc1913037 : (K28Cubic.c1 : ZMod 913037) ≠ 0 := by decide
theorem hpExp913037 : ¬ 913037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913039 : Nat.Prime 913039 := by norm_num
theorem hc1913039 : (K28Cubic.c1 : ZMod 913039) ≠ 0 := by decide
theorem hpExp913039 : ¬ 913039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913063 : Nat.Prime 913063 := by norm_num
theorem hc1913063 : (K28Cubic.c1 : ZMod 913063) ≠ 0 := by decide
theorem hpExp913063 : ¬ 913063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913103 : Nat.Prime 913103 := by norm_num
theorem hc1913103 : (K28Cubic.c1 : ZMod 913103) ≠ 0 := by decide
theorem hpExp913103 : ¬ 913103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913139 : Nat.Prime 913139 := by norm_num
theorem hc1913139 : (K28Cubic.c1 : ZMod 913139) ≠ 0 := by decide
theorem hpExp913139 : ¬ 913139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913177 : Nat.Prime 913177 := by norm_num
theorem hc1913177 : (K28Cubic.c1 : ZMod 913177) ≠ 0 := by decide
theorem hpExp913177 : ¬ 913177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913183 : Nat.Prime 913183 := by norm_num
theorem hc1913183 : (K28Cubic.c1 : ZMod 913183) ≠ 0 := by decide
theorem hpExp913183 : ¬ 913183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913217 : Nat.Prime 913217 := by norm_num
theorem hc1913217 : (K28Cubic.c1 : ZMod 913217) ≠ 0 := by decide
theorem hpExp913217 : ¬ 913217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913247 : Nat.Prime 913247 := by norm_num
theorem hc1913247 : (K28Cubic.c1 : ZMod 913247) ≠ 0 := by decide
theorem hpExp913247 : ¬ 913247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913279 : Nat.Prime 913279 := by norm_num
theorem hc1913279 : (K28Cubic.c1 : ZMod 913279) ≠ 0 := by decide
theorem hpExp913279 : ¬ 913279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913321 : Nat.Prime 913321 := by norm_num
theorem hc1913321 : (K28Cubic.c1 : ZMod 913321) ≠ 0 := by decide
theorem hpExp913321 : ¬ 913321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913331 : Nat.Prime 913331 := by norm_num
theorem hc1913331 : (K28Cubic.c1 : ZMod 913331) ≠ 0 := by decide
theorem hpExp913331 : ¬ 913331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913337 : Nat.Prime 913337 := by norm_num
theorem hc1913337 : (K28Cubic.c1 : ZMod 913337) ≠ 0 := by decide
theorem hpExp913337 : ¬ 913337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913417 : Nat.Prime 913417 := by norm_num
theorem hc1913417 : (K28Cubic.c1 : ZMod 913417) ≠ 0 := by decide
theorem hpExp913417 : ¬ 913417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913433 : Nat.Prime 913433 := by norm_num
theorem hc1913433 : (K28Cubic.c1 : ZMod 913433) ≠ 0 := by decide
theorem hpExp913433 : ¬ 913433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913441 : Nat.Prime 913441 := by norm_num
theorem hc1913441 : (K28Cubic.c1 : ZMod 913441) ≠ 0 := by decide
theorem hpExp913441 : ¬ 913441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913447 : Nat.Prime 913447 := by norm_num
theorem hc1913447 : (K28Cubic.c1 : ZMod 913447) ≠ 0 := by decide
theorem hpExp913447 : ¬ 913447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913457 : Nat.Prime 913457 := by norm_num
theorem hc1913457 : (K28Cubic.c1 : ZMod 913457) ≠ 0 := by decide
theorem hpExp913457 : ¬ 913457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913483 : Nat.Prime 913483 := by norm_num
theorem hc1913483 : (K28Cubic.c1 : ZMod 913483) ≠ 0 := by decide
theorem hpExp913483 : ¬ 913483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913487 : Nat.Prime 913487 := by norm_num
theorem hc1913487 : (K28Cubic.c1 : ZMod 913487) ≠ 0 := by decide
theorem hpExp913487 : ¬ 913487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913513 : Nat.Prime 913513 := by norm_num
theorem hc1913513 : (K28Cubic.c1 : ZMod 913513) ≠ 0 := by decide
theorem hpExp913513 : ¬ 913513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913571 : Nat.Prime 913571 := by norm_num
theorem hc1913571 : (K28Cubic.c1 : ZMod 913571) ≠ 0 := by decide
theorem hpExp913571 : ¬ 913571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913573 : Nat.Prime 913573 := by norm_num
theorem hc1913573 : (K28Cubic.c1 : ZMod 913573) ≠ 0 := by decide
theorem hpExp913573 : ¬ 913573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913579 : Nat.Prime 913579 := by norm_num
theorem hc1913579 : (K28Cubic.c1 : ZMod 913579) ≠ 0 := by decide
theorem hpExp913579 : ¬ 913579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913637 : Nat.Prime 913637 := by norm_num
theorem hc1913637 : (K28Cubic.c1 : ZMod 913637) ≠ 0 := by decide
theorem hpExp913637 : ¬ 913637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913639 : Nat.Prime 913639 := by norm_num
theorem hc1913639 : (K28Cubic.c1 : ZMod 913639) ≠ 0 := by decide
theorem hpExp913639 : ¬ 913639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913687 : Nat.Prime 913687 := by norm_num
theorem hc1913687 : (K28Cubic.c1 : ZMod 913687) ≠ 0 := by decide
theorem hpExp913687 : ¬ 913687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913709 : Nat.Prime 913709 := by norm_num
theorem hc1913709 : (K28Cubic.c1 : ZMod 913709) ≠ 0 := by decide
theorem hpExp913709 : ¬ 913709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913723 : Nat.Prime 913723 := by norm_num
theorem hc1913723 : (K28Cubic.c1 : ZMod 913723) ≠ 0 := by decide
theorem hpExp913723 : ¬ 913723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913739 : Nat.Prime 913739 := by norm_num
theorem hc1913739 : (K28Cubic.c1 : ZMod 913739) ≠ 0 := by decide
theorem hpExp913739 : ¬ 913739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913771 : Nat.Prime 913771 := by norm_num
theorem hc1913771 : (K28Cubic.c1 : ZMod 913771) ≠ 0 := by decide
theorem hpExp913771 : ¬ 913771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913799 : Nat.Prime 913799 := by norm_num
theorem hc1913799 : (K28Cubic.c1 : ZMod 913799) ≠ 0 := by decide
theorem hpExp913799 : ¬ 913799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913811 : Nat.Prime 913811 := by norm_num
theorem hc1913811 : (K28Cubic.c1 : ZMod 913811) ≠ 0 := by decide
theorem hpExp913811 : ¬ 913811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913853 : Nat.Prime 913853 := by norm_num
theorem hc1913853 : (K28Cubic.c1 : ZMod 913853) ≠ 0 := by decide
theorem hpExp913853 : ¬ 913853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913873 : Nat.Prime 913873 := by norm_num
theorem hc1913873 : (K28Cubic.c1 : ZMod 913873) ≠ 0 := by decide
theorem hpExp913873 : ¬ 913873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913907 : Nat.Prime 913907 := by norm_num
theorem hc1913907 : (K28Cubic.c1 : ZMod 913907) ≠ 0 := by decide
theorem hpExp913907 : ¬ 913907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913921 : Nat.Prime 913921 := by norm_num
theorem hc1913921 : (K28Cubic.c1 : ZMod 913921) ≠ 0 := by decide
theorem hpExp913921 : ¬ 913921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913943 : Nat.Prime 913943 := by norm_num
theorem hc1913943 : (K28Cubic.c1 : ZMod 913943) ≠ 0 := by decide
theorem hpExp913943 : ¬ 913943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913981 : Nat.Prime 913981 := by norm_num
theorem hc1913981 : (K28Cubic.c1 : ZMod 913981) ≠ 0 := by decide
theorem hpExp913981 : ¬ 913981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp913999 : Nat.Prime 913999 := by norm_num
theorem hc1913999 : (K28Cubic.c1 : ZMod 913999) ≠ 0 := by decide
theorem hpExp913999 : ¬ 913999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 913999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914021 : Nat.Prime 914021 := by norm_num
theorem hc1914021 : (K28Cubic.c1 : ZMod 914021) ≠ 0 := by decide
theorem hpExp914021 : ¬ 914021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914027 : Nat.Prime 914027 := by norm_num
theorem hc1914027 : (K28Cubic.c1 : ZMod 914027) ≠ 0 := by decide
theorem hpExp914027 : ¬ 914027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914117 : Nat.Prime 914117 := by norm_num
theorem hc1914117 : (K28Cubic.c1 : ZMod 914117) ≠ 0 := by decide
theorem hpExp914117 : ¬ 914117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914131 : Nat.Prime 914131 := by norm_num
theorem hc1914131 : (K28Cubic.c1 : ZMod 914131) ≠ 0 := by decide
theorem hpExp914131 : ¬ 914131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block71936

/-- Raw-root certificates 71936 through 72191; original columns are stored explicitly. -/
def cert71936 : Fin 256 → RootCert := ![
  { original := ⟨71953, by norm_num⟩, p := 910307, hp := Block71936.hp910307, r := 377395, t := 312694, hrt := by decide, hc1 := Block71936.hc1910307, hpExp := Block71936.hpExp910307, ht := by decide },
  { original := ⟨71954, by norm_num⟩, p := 910307, hp := Block71936.hp910307, r := 446166, t := 627099, hrt := by decide, hc1 := Block71936.hc1910307, hpExp := Block71936.hpExp910307, ht := by decide },
  { original := ⟨71955, by norm_num⟩, p := 910307, hp := Block71936.hp910307, r := 835811, t := 880821, hrt := by decide, hc1 := Block71936.hc1910307, hpExp := Block71936.hpExp910307, ht := by decide },
  { original := ⟨71956, by norm_num⟩, p := 910361, hp := Block71936.hp910361, r := 660872, t := 295601, hrt := by decide, hc1 := Block71936.hc1910361, hpExp := Block71936.hpExp910361, ht := by decide },
  { original := ⟨71957, by norm_num⟩, p := 910369, hp := Block71936.hp910369, r := 98229, t := 478755, hrt := by decide, hc1 := Block71936.hc1910369, hpExp := Block71936.hpExp910369, ht := by decide },
  { original := ⟨71958, by norm_num⟩, p := 910447, hp := Block71936.hp910447, r := 541811, t := 883329, hrt := by decide, hc1 := Block71936.hc1910447, hpExp := Block71936.hpExp910447, ht := by decide },
  { original := ⟨71959, by norm_num⟩, p := 910451, hp := Block71936.hp910451, r := 233563, t := 59677, hrt := by decide, hc1 := Block71936.hc1910451, hpExp := Block71936.hpExp910451, ht := by decide },
  { original := ⟨71960, by norm_num⟩, p := 910451, hp := Block71936.hp910451, r := 290518, t := 165640, hrt := by decide, hc1 := Block71936.hc1910451, hpExp := Block71936.hpExp910451, ht := by decide },
  { original := ⟨71961, by norm_num⟩, p := 910451, hp := Block71936.hp910451, r := 826041, t := 685134, hrt := by decide, hc1 := Block71936.hc1910451, hpExp := Block71936.hpExp910451, ht := by decide },
  { original := ⟨71962, by norm_num⟩, p := 910471, hp := Block71936.hp910471, r := 290282, t := 570198, hrt := by decide, hc1 := Block71936.hc1910471, hpExp := Block71936.hpExp910471, ht := by decide },
  { original := ⟨71963, by norm_num⟩, p := 910471, hp := Block71936.hp910471, r := 763030, t := 257842, hrt := by decide, hc1 := Block71936.hc1910471, hpExp := Block71936.hpExp910471, ht := by decide },
  { original := ⟨71964, by norm_num⟩, p := 910471, hp := Block71936.hp910471, r := 818772, t := 82431, hrt := by decide, hc1 := Block71936.hc1910471, hpExp := Block71936.hpExp910471, ht := by decide },
  { original := ⟨71965, by norm_num⟩, p := 910519, hp := Block71936.hp910519, r := 361244, t := 480044, hrt := by decide, hc1 := Block71936.hc1910519, hpExp := Block71936.hpExp910519, ht := by decide },
  { original := ⟨71966, by norm_num⟩, p := 910523, hp := Block71936.hp910523, r := 549804, t := 907638, hrt := by decide, hc1 := Block71936.hc1910523, hpExp := Block71936.hpExp910523, ht := by decide },
  { original := ⟨71967, by norm_num⟩, p := 910561, hp := Block71936.hp910561, r := 819195, t := 139041, hrt := by decide, hc1 := Block71936.hc1910561, hpExp := Block71936.hpExp910561, ht := by decide },
  { original := ⟨71968, by norm_num⟩, p := 910577, hp := Block71936.hp910577, r := 108002, t := 271701, hrt := by decide, hc1 := Block71936.hc1910577, hpExp := Block71936.hpExp910577, ht := by decide },
  { original := ⟨71969, by norm_num⟩, p := 910583, hp := Block71936.hp910583, r := 246357, t := 396696, hrt := by decide, hc1 := Block71936.hc1910583, hpExp := Block71936.hpExp910583, ht := by decide },
  { original := ⟨71970, by norm_num⟩, p := 910619, hp := Block71936.hp910619, r := 799562, t := 800766, hrt := by decide, hc1 := Block71936.hc1910619, hpExp := Block71936.hpExp910619, ht := by decide },
  { original := ⟨71971, by norm_num⟩, p := 910631, hp := Block71936.hp910631, r := 488142, t := 320631, hrt := by decide, hc1 := Block71936.hc1910631, hpExp := Block71936.hpExp910631, ht := by decide },
  { original := ⟨71972, by norm_num⟩, p := 910631, hp := Block71936.hp910631, r := 661251, t := 309647, hrt := by decide, hc1 := Block71936.hc1910631, hpExp := Block71936.hpExp910631, ht := by decide },
  { original := ⟨71973, by norm_num⟩, p := 910631, hp := Block71936.hp910631, r := 695634, t := 280353, hrt := by decide, hc1 := Block71936.hc1910631, hpExp := Block71936.hpExp910631, ht := by decide },
  { original := ⟨71974, by norm_num⟩, p := 910643, hp := Block71936.hp910643, r := 345255, t := 544803, hrt := by decide, hc1 := Block71936.hc1910643, hpExp := Block71936.hpExp910643, ht := by decide },
  { original := ⟨71975, by norm_num⟩, p := 910691, hp := Block71936.hp910691, r := 450567, t := 192634, hrt := by decide, hc1 := Block71936.hc1910691, hpExp := Block71936.hpExp910691, ht := by decide },
  { original := ⟨71976, by norm_num⟩, p := 910691, hp := Block71936.hp910691, r := 490677, t := 353723, hrt := by decide, hc1 := Block71936.hc1910691, hpExp := Block71936.hpExp910691, ht := by decide },
  { original := ⟨71977, by norm_num⟩, p := 910691, hp := Block71936.hp910691, r := 772775, t := 364334, hrt := by decide, hc1 := Block71936.hc1910691, hpExp := Block71936.hpExp910691, ht := by decide },
  { original := ⟨71978, by norm_num⟩, p := 910747, hp := Block71936.hp910747, r := 653569, t := 386931, hrt := by decide, hc1 := Block71936.hc1910747, hpExp := Block71936.hpExp910747, ht := by decide },
  { original := ⟨71979, by norm_num⟩, p := 910747, hp := Block71936.hp910747, r := 710447, t := 5187, hrt := by decide, hc1 := Block71936.hc1910747, hpExp := Block71936.hpExp910747, ht := by decide },
  { original := ⟨71980, by norm_num⟩, p := 910747, hp := Block71936.hp910747, r := 813403, t := 518629, hrt := by decide, hc1 := Block71936.hc1910747, hpExp := Block71936.hpExp910747, ht := by decide },
  { original := ⟨71981, by norm_num⟩, p := 910751, hp := Block71936.hp910751, r := 646383, t := 358256, hrt := by decide, hc1 := Block71936.hc1910751, hpExp := Block71936.hpExp910751, ht := by decide },
  { original := ⟨71982, by norm_num⟩, p := 910781, hp := Block71936.hp910781, r := 243330, t := 590244, hrt := by decide, hc1 := Block71936.hc1910781, hpExp := Block71936.hpExp910781, ht := by decide },
  { original := ⟨71983, by norm_num⟩, p := 910799, hp := Block71936.hp910799, r := 686801, t := 694098, hrt := by decide, hc1 := Block71936.hc1910799, hpExp := Block71936.hpExp910799, ht := by decide },
  { original := ⟨71984, by norm_num⟩, p := 910807, hp := Block71936.hp910807, r := 536965, t := 382866, hrt := by decide, hc1 := Block71936.hc1910807, hpExp := Block71936.hpExp910807, ht := by decide },
  { original := ⟨71985, by norm_num⟩, p := 910817, hp := Block71936.hp910817, r := 12864, t := 854723, hrt := by decide, hc1 := Block71936.hc1910817, hpExp := Block71936.hpExp910817, ht := by decide },
  { original := ⟨71986, by norm_num⟩, p := 910817, hp := Block71936.hp910817, r := 90527, t := 262629, hrt := by decide, hc1 := Block71936.hc1910817, hpExp := Block71936.hpExp910817, ht := by decide },
  { original := ⟨71987, by norm_num⟩, p := 910817, hp := Block71936.hp910817, r := 151235, t := 704282, hrt := by decide, hc1 := Block71936.hc1910817, hpExp := Block71936.hpExp910817, ht := by decide },
  { original := ⟨71988, by norm_num⟩, p := 910849, hp := Block71936.hp910849, r := 650735, t := 55358, hrt := by decide, hc1 := Block71936.hc1910849, hpExp := Block71936.hpExp910849, ht := by decide },
  { original := ⟨71989, by norm_num⟩, p := 910883, hp := Block71936.hp910883, r := 125540, t := 810116, hrt := by decide, hc1 := Block71936.hc1910883, hpExp := Block71936.hpExp910883, ht := by decide },
  { original := ⟨71990, by norm_num⟩, p := 910909, hp := Block71936.hp910909, r := 414858, t := 556632, hrt := by decide, hc1 := Block71936.hc1910909, hpExp := Block71936.hpExp910909, ht := by decide },
  { original := ⟨71991, by norm_num⟩, p := 910939, hp := Block71936.hp910939, r := 358038, t := 446313, hrt := by decide, hc1 := Block71936.hc1910939, hpExp := Block71936.hpExp910939, ht := by decide },
  { original := ⟨71992, by norm_num⟩, p := 910939, hp := Block71936.hp910939, r := 359082, t := 478381, hrt := by decide, hc1 := Block71936.hc1910939, hpExp := Block71936.hpExp910939, ht := by decide },
  { original := ⟨71993, by norm_num⟩, p := 910939, hp := Block71936.hp910939, r := 453050, t := 897184, hrt := by decide, hc1 := Block71936.hc1910939, hpExp := Block71936.hpExp910939, ht := by decide },
  { original := ⟨71994, by norm_num⟩, p := 910957, hp := Block71936.hp910957, r := 94786, t := 815706, hrt := by decide, hc1 := Block71936.hc1910957, hpExp := Block71936.hpExp910957, ht := by decide },
  { original := ⟨71995, by norm_num⟩, p := 910981, hp := Block71936.hp910981, r := 762778, t := 177220, hrt := by decide, hc1 := Block71936.hc1910981, hpExp := Block71936.hpExp910981, ht := by decide },
  { original := ⟨71996, by norm_num⟩, p := 911003, hp := Block71936.hp911003, r := 358837, t := 784731, hrt := by decide, hc1 := Block71936.hc1911003, hpExp := Block71936.hpExp911003, ht := by decide },
  { original := ⟨71997, by norm_num⟩, p := 911023, hp := Block71936.hp911023, r := 82627, t := 288342, hrt := by decide, hc1 := Block71936.hc1911023, hpExp := Block71936.hpExp911023, ht := by decide },
  { original := ⟨71998, by norm_num⟩, p := 911023, hp := Block71936.hp911023, r := 477215, t := 266026, hrt := by decide, hc1 := Block71936.hc1911023, hpExp := Block71936.hpExp911023, ht := by decide },
  { original := ⟨71999, by norm_num⟩, p := 911023, hp := Block71936.hp911023, r := 604185, t := 356655, hrt := by decide, hc1 := Block71936.hc1911023, hpExp := Block71936.hpExp911023, ht := by decide },
  { original := ⟨72000, by norm_num⟩, p := 911033, hp := Block71936.hp911033, r := 334159, t := 332491, hrt := by decide, hc1 := Block71936.hc1911033, hpExp := Block71936.hpExp911033, ht := by decide },
  { original := ⟨72001, by norm_num⟩, p := 911033, hp := Block71936.hp911033, r := 514402, t := 385813, hrt := by decide, hc1 := Block71936.hc1911033, hpExp := Block71936.hpExp911033, ht := by decide },
  { original := ⟨72002, by norm_num⟩, p := 911033, hp := Block71936.hp911033, r := 748565, t := 192729, hrt := by decide, hc1 := Block71936.hc1911033, hpExp := Block71936.hpExp911033, ht := by decide },
  { original := ⟨72003, by norm_num⟩, p := 911039, hp := Block71936.hp911039, r := 483873, t := 70869, hrt := by decide, hc1 := Block71936.hc1911039, hpExp := Block71936.hpExp911039, ht := by decide },
  { original := ⟨72004, by norm_num⟩, p := 911077, hp := Block71936.hp911077, r := 811771, t := 274282, hrt := by decide, hc1 := Block71936.hc1911077, hpExp := Block71936.hpExp911077, ht := by decide },
  { original := ⟨72005, by norm_num⟩, p := 911087, hp := Block71936.hp911087, r := 532165, t := 272270, hrt := by decide, hc1 := Block71936.hc1911087, hpExp := Block71936.hpExp911087, ht := by decide },
  { original := ⟨72006, by norm_num⟩, p := 911089, hp := Block71936.hp911089, r := 32533, t := 269295, hrt := by decide, hc1 := Block71936.hc1911089, hpExp := Block71936.hpExp911089, ht := by decide },
  { original := ⟨72007, by norm_num⟩, p := 911101, hp := Block71936.hp911101, r := 278757, t := 169543, hrt := by decide, hc1 := Block71936.hc1911101, hpExp := Block71936.hpExp911101, ht := by decide },
  { original := ⟨72008, by norm_num⟩, p := 911101, hp := Block71936.hp911101, r := 307358, t := 681843, hrt := by decide, hc1 := Block71936.hc1911101, hpExp := Block71936.hpExp911101, ht := by decide },
  { original := ⟨72009, by norm_num⟩, p := 911101, hp := Block71936.hp911101, r := 421176, t := 59715, hrt := by decide, hc1 := Block71936.hc1911101, hpExp := Block71936.hpExp911101, ht := by decide },
  { original := ⟨72010, by norm_num⟩, p := 911111, hp := Block71936.hp911111, r := 785098, t := 44130, hrt := by decide, hc1 := Block71936.hc1911111, hpExp := Block71936.hpExp911111, ht := by decide },
  { original := ⟨72011, by norm_num⟩, p := 911129, hp := Block71936.hp911129, r := 692070, t := 150338, hrt := by decide, hc1 := Block71936.hc1911129, hpExp := Block71936.hpExp911129, ht := by decide },
  { original := ⟨72012, by norm_num⟩, p := 911147, hp := Block71936.hp911147, r := 478765, t := 845490, hrt := by decide, hc1 := Block71936.hc1911147, hpExp := Block71936.hpExp911147, ht := by decide },
  { original := ⟨72013, by norm_num⟩, p := 911159, hp := Block71936.hp911159, r := 157939, t := 167470, hrt := by decide, hc1 := Block71936.hc1911159, hpExp := Block71936.hpExp911159, ht := by decide },
  { original := ⟨72014, by norm_num⟩, p := 911159, hp := Block71936.hp911159, r := 196430, t := 549956, hrt := by decide, hc1 := Block71936.hc1911159, hpExp := Block71936.hpExp911159, ht := by decide },
  { original := ⟨72015, by norm_num⟩, p := 911159, hp := Block71936.hp911159, r := 231755, t := 193733, hrt := by decide, hc1 := Block71936.hc1911159, hpExp := Block71936.hpExp911159, ht := by decide },
  { original := ⟨72016, by norm_num⟩, p := 911167, hp := Block71936.hp911167, r := 848413, t := 390068, hrt := by decide, hc1 := Block71936.hc1911167, hpExp := Block71936.hpExp911167, ht := by decide },
  { original := ⟨72017, by norm_num⟩, p := 911171, hp := Block71936.hp911171, r := 138631, t := 178409, hrt := by decide, hc1 := Block71936.hc1911171, hpExp := Block71936.hpExp911171, ht := by decide },
  { original := ⟨72018, by norm_num⟩, p := 911171, hp := Block71936.hp911171, r := 421359, t := 444237, hrt := by decide, hc1 := Block71936.hc1911171, hpExp := Block71936.hpExp911171, ht := by decide },
  { original := ⟨72019, by norm_num⟩, p := 911171, hp := Block71936.hp911171, r := 747687, t := 288525, hrt := by decide, hc1 := Block71936.hc1911171, hpExp := Block71936.hpExp911171, ht := by decide },
  { original := ⟨72020, by norm_num⟩, p := 911173, hp := Block71936.hp911173, r := 53090, t := 883191, hrt := by decide, hc1 := Block71936.hc1911173, hpExp := Block71936.hpExp911173, ht := by decide },
  { original := ⟨72021, by norm_num⟩, p := 911173, hp := Block71936.hp911173, r := 333437, t := 375958, hrt := by decide, hc1 := Block71936.hc1911173, hpExp := Block71936.hpExp911173, ht := by decide },
  { original := ⟨72022, by norm_num⟩, p := 911173, hp := Block71936.hp911173, r := 398059, t := 563197, hrt := by decide, hc1 := Block71936.hc1911173, hpExp := Block71936.hpExp911173, ht := by decide },
  { original := ⟨72023, by norm_num⟩, p := 911179, hp := Block71936.hp911179, r := 697313, t := 50649, hrt := by decide, hc1 := Block71936.hc1911179, hpExp := Block71936.hpExp911179, ht := by decide },
  { original := ⟨72024, by norm_num⟩, p := 911227, hp := Block71936.hp911227, r := 26645, t := 801052, hrt := by decide, hc1 := Block71936.hc1911227, hpExp := Block71936.hpExp911227, ht := by decide },
  { original := ⟨72025, by norm_num⟩, p := 911227, hp := Block71936.hp911227, r := 39685, t := 657511, hrt := by decide, hc1 := Block71936.hc1911227, hpExp := Block71936.hpExp911227, ht := by decide },
  { original := ⟨72026, by norm_num⟩, p := 911227, hp := Block71936.hp911227, r := 884807, t := 363891, hrt := by decide, hc1 := Block71936.hc1911227, hpExp := Block71936.hpExp911227, ht := by decide },
  { original := ⟨72027, by norm_num⟩, p := 911231, hp := Block71936.hp911231, r := 30240, t := 539395, hrt := by decide, hc1 := Block71936.hc1911231, hpExp := Block71936.hpExp911231, ht := by decide },
  { original := ⟨72028, by norm_num⟩, p := 911233, hp := Block71936.hp911233, r := 44167, t := 754002, hrt := by decide, hc1 := Block71936.hc1911233, hpExp := Block71936.hpExp911233, ht := by decide },
  { original := ⟨72029, by norm_num⟩, p := 911269, hp := Block71936.hp911269, r := 144421, t := 691093, hrt := by decide, hc1 := Block71936.hc1911269, hpExp := Block71936.hpExp911269, ht := by decide },
  { original := ⟨72030, by norm_num⟩, p := 911291, hp := Block71936.hp911291, r := 282930, t := 667202, hrt := by decide, hc1 := Block71936.hc1911291, hpExp := Block71936.hpExp911291, ht := by decide },
  { original := ⟨72031, by norm_num⟩, p := 911293, hp := Block71936.hp911293, r := 477248, t := 565795, hrt := by decide, hc1 := Block71936.hc1911293, hpExp := Block71936.hpExp911293, ht := by decide },
  { original := ⟨72032, by norm_num⟩, p := 911303, hp := Block71936.hp911303, r := 545672, t := 64776, hrt := by decide, hc1 := Block71936.hc1911303, hpExp := Block71936.hpExp911303, ht := by decide },
  { original := ⟨72033, by norm_num⟩, p := 911311, hp := Block71936.hp911311, r := 266202, t := 498247, hrt := by decide, hc1 := Block71936.hc1911311, hpExp := Block71936.hpExp911311, ht := by decide },
  { original := ⟨72034, by norm_num⟩, p := 911311, hp := Block71936.hp911311, r := 781113, t := 668899, hrt := by decide, hc1 := Block71936.hc1911311, hpExp := Block71936.hpExp911311, ht := by decide },
  { original := ⟨72035, by norm_num⟩, p := 911311, hp := Block71936.hp911311, r := 841685, t := 655476, hrt := by decide, hc1 := Block71936.hc1911311, hpExp := Block71936.hpExp911311, ht := by decide },
  { original := ⟨72036, by norm_num⟩, p := 911321, hp := Block71936.hp911321, r := 777688, t := 250340, hrt := by decide, hc1 := Block71936.hc1911321, hpExp := Block71936.hpExp911321, ht := by decide },
  { original := ⟨72037, by norm_num⟩, p := 911327, hp := Block71936.hp911327, r := 592893, t := 294197, hrt := by decide, hc1 := Block71936.hc1911327, hpExp := Block71936.hpExp911327, ht := by decide },
  { original := ⟨72038, by norm_num⟩, p := 911341, hp := Block71936.hp911341, r := 553064, t := 83205, hrt := by decide, hc1 := Block71936.hc1911341, hpExp := Block71936.hpExp911341, ht := by decide },
  { original := ⟨72039, by norm_num⟩, p := 911341, hp := Block71936.hp911341, r := 777738, t := 160811, hrt := by decide, hc1 := Block71936.hc1911341, hpExp := Block71936.hpExp911341, ht := by decide },
  { original := ⟨72040, by norm_num⟩, p := 911341, hp := Block71936.hp911341, r := 868507, t := 667325, hrt := by decide, hc1 := Block71936.hc1911341, hpExp := Block71936.hpExp911341, ht := by decide },
  { original := ⟨72041, by norm_num⟩, p := 911357, hp := Block71936.hp911357, r := 265416, t := 765351, hrt := by decide, hc1 := Block71936.hc1911357, hpExp := Block71936.hpExp911357, ht := by decide },
  { original := ⟨72042, by norm_num⟩, p := 911413, hp := Block71936.hp911413, r := 34455, t := 77649, hrt := by decide, hc1 := Block71936.hc1911413, hpExp := Block71936.hpExp911413, ht := by decide },
  { original := ⟨72043, by norm_num⟩, p := 911413, hp := Block71936.hp911413, r := 636058, t := 603869, hrt := by decide, hc1 := Block71936.hc1911413, hpExp := Block71936.hpExp911413, ht := by decide },
  { original := ⟨72044, by norm_num⟩, p := 911413, hp := Block71936.hp911413, r := 705238, t := 229895, hrt := by decide, hc1 := Block71936.hc1911413, hpExp := Block71936.hpExp911413, ht := by decide },
  { original := ⟨72045, by norm_num⟩, p := 911419, hp := Block71936.hp911419, r := 73998, t := 99936, hrt := by decide, hc1 := Block71936.hc1911419, hpExp := Block71936.hpExp911419, ht := by decide },
  { original := ⟨72046, by norm_num⟩, p := 911459, hp := Block71936.hp911459, r := 666868, t := 561278, hrt := by decide, hc1 := Block71936.hc1911459, hpExp := Block71936.hpExp911459, ht := by decide },
  { original := ⟨72047, by norm_num⟩, p := 911549, hp := Block71936.hp911549, r := 166107, t := 269875, hrt := by decide, hc1 := Block71936.hc1911549, hpExp := Block71936.hpExp911549, ht := by decide },
  { original := ⟨72048, by norm_num⟩, p := 911549, hp := Block71936.hp911549, r := 495922, t := 236786, hrt := by decide, hc1 := Block71936.hc1911549, hpExp := Block71936.hpExp911549, ht := by decide },
  { original := ⟨72049, by norm_num⟩, p := 911549, hp := Block71936.hp911549, r := 857292, t := 404888, hrt := by decide, hc1 := Block71936.hc1911549, hpExp := Block71936.hpExp911549, ht := by decide },
  { original := ⟨72050, by norm_num⟩, p := 911597, hp := Block71936.hp911597, r := 276615, t := 818194, hrt := by decide, hc1 := Block71936.hc1911597, hpExp := Block71936.hpExp911597, ht := by decide },
  { original := ⟨72051, by norm_num⟩, p := 911663, hp := Block71936.hp911663, r := 120984, t := 222706, hrt := by decide, hc1 := Block71936.hc1911663, hpExp := Block71936.hpExp911663, ht := by decide },
  { original := ⟨72052, by norm_num⟩, p := 911681, hp := Block71936.hp911681, r := 331026, t := 785915, hrt := by decide, hc1 := Block71936.hc1911681, hpExp := Block71936.hpExp911681, ht := by decide },
  { original := ⟨72053, by norm_num⟩, p := 911683, hp := Block71936.hp911683, r := 319891, t := 807382, hrt := by decide, hc1 := Block71936.hc1911683, hpExp := Block71936.hpExp911683, ht := by decide },
  { original := ⟨72054, by norm_num⟩, p := 911683, hp := Block71936.hp911683, r := 790132, t := 133770, hrt := by decide, hc1 := Block71936.hc1911683, hpExp := Block71936.hpExp911683, ht := by decide },
  { original := ⟨72055, by norm_num⟩, p := 911683, hp := Block71936.hp911683, r := 892322, t := 882214, hrt := by decide, hc1 := Block71936.hc1911683, hpExp := Block71936.hpExp911683, ht := by decide },
  { original := ⟨72056, by norm_num⟩, p := 911689, hp := Block71936.hp911689, r := 563890, t := 889055, hrt := by decide, hc1 := Block71936.hc1911689, hpExp := Block71936.hpExp911689, ht := by decide },
  { original := ⟨72057, by norm_num⟩, p := 911707, hp := Block71936.hp911707, r := 545282, t := 542705, hrt := by decide, hc1 := Block71936.hc1911707, hpExp := Block71936.hpExp911707, ht := by decide },
  { original := ⟨72058, by norm_num⟩, p := 911723, hp := Block71936.hp911723, r := 379081, t := 184770, hrt := by decide, hc1 := Block71936.hc1911723, hpExp := Block71936.hpExp911723, ht := by decide },
  { original := ⟨72059, by norm_num⟩, p := 911749, hp := Block71936.hp911749, r := 277037, t := 101236, hrt := by decide, hc1 := Block71936.hc1911749, hpExp := Block71936.hpExp911749, ht := by decide },
  { original := ⟨72060, by norm_num⟩, p := 911773, hp := Block71936.hp911773, r := 818698, t := 199173, hrt := by decide, hc1 := Block71936.hc1911773, hpExp := Block71936.hpExp911773, ht := by decide },
  { original := ⟨72061, by norm_num⟩, p := 911819, hp := Block71936.hp911819, r := 627559, t := 99161, hrt := by decide, hc1 := Block71936.hc1911819, hpExp := Block71936.hpExp911819, ht := by decide },
  { original := ⟨72062, by norm_num⟩, p := 911831, hp := Block71936.hp911831, r := 63933, t := 587600, hrt := by decide, hc1 := Block71936.hc1911831, hpExp := Block71936.hpExp911831, ht := by decide },
  { original := ⟨72063, by norm_num⟩, p := 911873, hp := Block71936.hp911873, r := 823099, t := 299984, hrt := by decide, hc1 := Block71936.hc1911873, hpExp := Block71936.hpExp911873, ht := by decide },
  { original := ⟨72064, by norm_num⟩, p := 911893, hp := Block71936.hp911893, r := 814938, t := 331918, hrt := by decide, hc1 := Block71936.hc1911893, hpExp := Block71936.hpExp911893, ht := by decide },
  { original := ⟨72065, by norm_num⟩, p := 911899, hp := Block71936.hp911899, r := 94750, t := 231340, hrt := by decide, hc1 := Block71936.hc1911899, hpExp := Block71936.hpExp911899, ht := by decide },
  { original := ⟨72066, by norm_num⟩, p := 911917, hp := Block71936.hp911917, r := 506656, t := 130075, hrt := by decide, hc1 := Block71936.hc1911917, hpExp := Block71936.hpExp911917, ht := by decide },
  { original := ⟨72067, by norm_num⟩, p := 911959, hp := Block71936.hp911959, r := 110338, t := 791641, hrt := by decide, hc1 := Block71936.hc1911959, hpExp := Block71936.hpExp911959, ht := by decide },
  { original := ⟨72068, by norm_num⟩, p := 912007, hp := Block71936.hp912007, r := 206287, t := 708949, hrt := by decide, hc1 := Block71936.hc1912007, hpExp := Block71936.hpExp912007, ht := by decide },
  { original := ⟨72069, by norm_num⟩, p := 912031, hp := Block71936.hp912031, r := 39157, t := 136225, hrt := by decide, hc1 := Block71936.hc1912031, hpExp := Block71936.hpExp912031, ht := by decide },
  { original := ⟨72070, by norm_num⟩, p := 912031, hp := Block71936.hp912031, r := 210582, t := 855632, hrt := by decide, hc1 := Block71936.hc1912031, hpExp := Block71936.hpExp912031, ht := by decide },
  { original := ⟨72071, by norm_num⟩, p := 912031, hp := Block71936.hp912031, r := 424851, t := 832205, hrt := by decide, hc1 := Block71936.hc1912031, hpExp := Block71936.hpExp912031, ht := by decide },
  { original := ⟨72072, by norm_num⟩, p := 912047, hp := Block71936.hp912047, r := 113037, t := 646557, hrt := by decide, hc1 := Block71936.hc1912047, hpExp := Block71936.hpExp912047, ht := by decide },
  { original := ⟨72073, by norm_num⟩, p := 912047, hp := Block71936.hp912047, r := 126280, t := 82241, hrt := by decide, hc1 := Block71936.hc1912047, hpExp := Block71936.hpExp912047, ht := by decide },
  { original := ⟨72074, by norm_num⟩, p := 912047, hp := Block71936.hp912047, r := 528121, t := 183249, hrt := by decide, hc1 := Block71936.hc1912047, hpExp := Block71936.hpExp912047, ht := by decide },
  { original := ⟨72075, by norm_num⟩, p := 912049, hp := Block71936.hp912049, r := 818995, t := 335886, hrt := by decide, hc1 := Block71936.hc1912049, hpExp := Block71936.hpExp912049, ht := by decide },
  { original := ⟨72076, by norm_num⟩, p := 912053, hp := Block71936.hp912053, r := 133863, t := 584529, hrt := by decide, hc1 := Block71936.hc1912053, hpExp := Block71936.hpExp912053, ht := by decide },
  { original := ⟨72077, by norm_num⟩, p := 912053, hp := Block71936.hp912053, r := 448177, t := 288872, hrt := by decide, hc1 := Block71936.hc1912053, hpExp := Block71936.hpExp912053, ht := by decide },
  { original := ⟨72078, by norm_num⟩, p := 912053, hp := Block71936.hp912053, r := 871501, t := 38652, hrt := by decide, hc1 := Block71936.hc1912053, hpExp := Block71936.hpExp912053, ht := by decide },
  { original := ⟨72079, by norm_num⟩, p := 912061, hp := Block71936.hp912061, r := 875651, t := 420557, hrt := by decide, hc1 := Block71936.hc1912061, hpExp := Block71936.hpExp912061, ht := by decide },
  { original := ⟨72080, by norm_num⟩, p := 912083, hp := Block71936.hp912083, r := 845415, t := 765074, hrt := by decide, hc1 := Block71936.hc1912083, hpExp := Block71936.hpExp912083, ht := by decide },
  { original := ⟨72081, by norm_num⟩, p := 912089, hp := Block71936.hp912089, r := 445929, t := 759265, hrt := by decide, hc1 := Block71936.hc1912089, hpExp := Block71936.hpExp912089, ht := by decide },
  { original := ⟨72082, by norm_num⟩, p := 912089, hp := Block71936.hp912089, r := 647734, t := 258558, hrt := by decide, hc1 := Block71936.hc1912089, hpExp := Block71936.hpExp912089, ht := by decide },
  { original := ⟨72083, by norm_num⟩, p := 912089, hp := Block71936.hp912089, r := 826409, t := 806355, hrt := by decide, hc1 := Block71936.hc1912089, hpExp := Block71936.hpExp912089, ht := by decide },
  { original := ⟨72084, by norm_num⟩, p := 912103, hp := Block71936.hp912103, r := 170872, t := 541768, hrt := by decide, hc1 := Block71936.hc1912103, hpExp := Block71936.hpExp912103, ht := by decide },
  { original := ⟨72085, by norm_num⟩, p := 912173, hp := Block71936.hp912173, r := 682266, t := 167089, hrt := by decide, hc1 := Block71936.hc1912173, hpExp := Block71936.hpExp912173, ht := by decide },
  { original := ⟨72086, by norm_num⟩, p := 912173, hp := Block71936.hp912173, r := 860154, t := 433246, hrt := by decide, hc1 := Block71936.hc1912173, hpExp := Block71936.hpExp912173, ht := by decide },
  { original := ⟨72087, by norm_num⟩, p := 912173, hp := Block71936.hp912173, r := 901176, t := 311838, hrt := by decide, hc1 := Block71936.hc1912173, hpExp := Block71936.hpExp912173, ht := by decide },
  { original := ⟨72088, by norm_num⟩, p := 912187, hp := Block71936.hp912187, r := 852172, t := 682752, hrt := by decide, hc1 := Block71936.hc1912187, hpExp := Block71936.hpExp912187, ht := by decide },
  { original := ⟨72089, by norm_num⟩, p := 912193, hp := Block71936.hp912193, r := 178255, t := 611324, hrt := by decide, hc1 := Block71936.hc1912193, hpExp := Block71936.hpExp912193, ht := by decide },
  { original := ⟨72090, by norm_num⟩, p := 912217, hp := Block71936.hp912217, r := 526975, t := 667058, hrt := by decide, hc1 := Block71936.hc1912217, hpExp := Block71936.hpExp912217, ht := by decide },
  { original := ⟨72091, by norm_num⟩, p := 912239, hp := Block71936.hp912239, r := 206239, t := 516825, hrt := by decide, hc1 := Block71936.hc1912239, hpExp := Block71936.hpExp912239, ht := by decide },
  { original := ⟨72092, by norm_num⟩, p := 912239, hp := Block71936.hp912239, r := 631966, t := 260051, hrt := by decide, hc1 := Block71936.hc1912239, hpExp := Block71936.hpExp912239, ht := by decide },
  { original := ⟨72093, by norm_num⟩, p := 912239, hp := Block71936.hp912239, r := 635980, t := 135363, hrt := by decide, hc1 := Block71936.hc1912239, hpExp := Block71936.hpExp912239, ht := by decide },
  { original := ⟨72094, by norm_num⟩, p := 912287, hp := Block71936.hp912287, r := 552594, t := 847230, hrt := by decide, hc1 := Block71936.hc1912287, hpExp := Block71936.hpExp912287, ht := by decide },
  { original := ⟨72095, by norm_num⟩, p := 912337, hp := Block71936.hp912337, r := 236119, t := 344883, hrt := by decide, hc1 := Block71936.hc1912337, hpExp := Block71936.hpExp912337, ht := by decide },
  { original := ⟨72096, by norm_num⟩, p := 912337, hp := Block71936.hp912337, r := 561375, t := 189318, hrt := by decide, hc1 := Block71936.hc1912337, hpExp := Block71936.hpExp912337, ht := by decide },
  { original := ⟨72097, by norm_num⟩, p := 912337, hp := Block71936.hp912337, r := 561485, t := 378136, hrt := by decide, hc1 := Block71936.hc1912337, hpExp := Block71936.hpExp912337, ht := by decide },
  { original := ⟨72098, by norm_num⟩, p := 912367, hp := Block71936.hp912367, r := 76319, t := 751656, hrt := by decide, hc1 := Block71936.hc1912367, hpExp := Block71936.hpExp912367, ht := by decide },
  { original := ⟨72099, by norm_num⟩, p := 912391, hp := Block71936.hp912391, r := 195705, t := 789124, hrt := by decide, hc1 := Block71936.hc1912391, hpExp := Block71936.hpExp912391, ht := by decide },
  { original := ⟨72100, by norm_num⟩, p := 912391, hp := Block71936.hp912391, r := 701707, t := 469228, hrt := by decide, hc1 := Block71936.hc1912391, hpExp := Block71936.hpExp912391, ht := by decide },
  { original := ⟨72101, by norm_num⟩, p := 912391, hp := Block71936.hp912391, r := 704630, t := 566430, hrt := by decide, hc1 := Block71936.hc1912391, hpExp := Block71936.hpExp912391, ht := by decide },
  { original := ⟨72102, by norm_num⟩, p := 912403, hp := Block71936.hp912403, r := 201968, t := 238676, hrt := by decide, hc1 := Block71936.hc1912403, hpExp := Block71936.hpExp912403, ht := by decide },
  { original := ⟨72103, by norm_num⟩, p := 912449, hp := Block71936.hp912449, r := 176485, t := 859144, hrt := by decide, hc1 := Block71936.hc1912449, hpExp := Block71936.hpExp912449, ht := by decide },
  { original := ⟨72104, by norm_num⟩, p := 912451, hp := Block71936.hp912451, r := 521119, t := 281059, hrt := by decide, hc1 := Block71936.hc1912451, hpExp := Block71936.hpExp912451, ht := by decide },
  { original := ⟨72105, by norm_num⟩, p := 912451, hp := Block71936.hp912451, r := 761527, t := 504026, hrt := by decide, hc1 := Block71936.hc1912451, hpExp := Block71936.hpExp912451, ht := by decide },
  { original := ⟨72106, by norm_num⟩, p := 912451, hp := Block71936.hp912451, r := 813346, t := 127366, hrt := by decide, hc1 := Block71936.hc1912451, hpExp := Block71936.hpExp912451, ht := by decide },
  { original := ⟨72107, by norm_num⟩, p := 912481, hp := Block71936.hp912481, r := 638944, t := 481753, hrt := by decide, hc1 := Block71936.hc1912481, hpExp := Block71936.hpExp912481, ht := by decide },
  { original := ⟨72108, by norm_num⟩, p := 912487, hp := Block71936.hp912487, r := 502065, t := 886348, hrt := by decide, hc1 := Block71936.hc1912487, hpExp := Block71936.hpExp912487, ht := by decide },
  { original := ⟨72109, by norm_num⟩, p := 912491, hp := Block71936.hp912491, r := 374930, t := 43683, hrt := by decide, hc1 := Block71936.hc1912491, hpExp := Block71936.hpExp912491, ht := by decide },
  { original := ⟨72110, by norm_num⟩, p := 912497, hp := Block71936.hp912497, r := 54054, t := 500437, hrt := by decide, hc1 := Block71936.hc1912497, hpExp := Block71936.hpExp912497, ht := by decide },
  { original := ⟨72111, by norm_num⟩, p := 912497, hp := Block71936.hp912497, r := 145203, t := 240462, hrt := by decide, hc1 := Block71936.hc1912497, hpExp := Block71936.hpExp912497, ht := by decide },
  { original := ⟨72112, by norm_num⟩, p := 912497, hp := Block71936.hp912497, r := 875765, t := 171598, hrt := by decide, hc1 := Block71936.hc1912497, hpExp := Block71936.hpExp912497, ht := by decide },
  { original := ⟨72113, by norm_num⟩, p := 912511, hp := Block71936.hp912511, r := 9564, t := 410443, hrt := by decide, hc1 := Block71936.hc1912511, hpExp := Block71936.hpExp912511, ht := by decide },
  { original := ⟨72114, by norm_num⟩, p := 912511, hp := Block71936.hp912511, r := 507468, t := 290949, hrt := by decide, hc1 := Block71936.hc1912511, hpExp := Block71936.hpExp912511, ht := by decide },
  { original := ⟨72115, by norm_num⟩, p := 912511, hp := Block71936.hp912511, r := 762469, t := 211119, hrt := by decide, hc1 := Block71936.hc1912511, hpExp := Block71936.hpExp912511, ht := by decide },
  { original := ⟨72116, by norm_num⟩, p := 912559, hp := Block71936.hp912559, r := 838616, t := 833768, hrt := by decide, hc1 := Block71936.hc1912559, hpExp := Block71936.hpExp912559, ht := by decide },
  { original := ⟨72117, by norm_num⟩, p := 912581, hp := Block71936.hp912581, r := 27530, t := 175236, hrt := by decide, hc1 := Block71936.hc1912581, hpExp := Block71936.hpExp912581, ht := by decide },
  { original := ⟨72118, by norm_num⟩, p := 912631, hp := Block71936.hp912631, r := 172016, t := 762924, hrt := by decide, hc1 := Block71936.hc1912631, hpExp := Block71936.hpExp912631, ht := by decide },
  { original := ⟨72119, by norm_num⟩, p := 912649, hp := Block71936.hp912649, r := 317832, t := 500472, hrt := by decide, hc1 := Block71936.hc1912649, hpExp := Block71936.hpExp912649, ht := by decide },
  { original := ⟨72120, by norm_num⟩, p := 912773, hp := Block71936.hp912773, r := 785543, t := 403617, hrt := by decide, hc1 := Block71936.hc1912773, hpExp := Block71936.hpExp912773, ht := by decide },
  { original := ⟨72121, by norm_num⟩, p := 912797, hp := Block71936.hp912797, r := 331687, t := 441858, hrt := by decide, hc1 := Block71936.hc1912797, hpExp := Block71936.hpExp912797, ht := by decide },
  { original := ⟨72122, by norm_num⟩, p := 912809, hp := Block71936.hp912809, r := 12195, t := 859409, hrt := by decide, hc1 := Block71936.hc1912809, hpExp := Block71936.hpExp912809, ht := by decide },
  { original := ⟨72123, by norm_num⟩, p := 912823, hp := Block71936.hp912823, r := 738189, t := 462702, hrt := by decide, hc1 := Block71936.hc1912823, hpExp := Block71936.hpExp912823, ht := by decide },
  { original := ⟨72124, by norm_num⟩, p := 912839, hp := Block71936.hp912839, r := 624430, t := 821264, hrt := by decide, hc1 := Block71936.hc1912839, hpExp := Block71936.hpExp912839, ht := by decide },
  { original := ⟨72125, by norm_num⟩, p := 912853, hp := Block71936.hp912853, r := 305595, t := 526378, hrt := by decide, hc1 := Block71936.hc1912853, hpExp := Block71936.hpExp912853, ht := by decide },
  { original := ⟨72126, by norm_num⟩, p := 912853, hp := Block71936.hp912853, r := 478447, t := 130426, hrt := by decide, hc1 := Block71936.hc1912853, hpExp := Block71936.hpExp912853, ht := by decide },
  { original := ⟨72127, by norm_num⟩, p := 912853, hp := Block71936.hp912853, r := 761191, t := 256049, hrt := by decide, hc1 := Block71936.hc1912853, hpExp := Block71936.hpExp912853, ht := by decide },
  { original := ⟨72128, by norm_num⟩, p := 912871, hp := Block71936.hp912871, r := 700662, t := 168037, hrt := by decide, hc1 := Block71936.hc1912871, hpExp := Block71936.hpExp912871, ht := by decide },
  { original := ⟨72129, by norm_num⟩, p := 912911, hp := Block71936.hp912911, r := 60360, t := 99205, hrt := by decide, hc1 := Block71936.hc1912911, hpExp := Block71936.hpExp912911, ht := by decide },
  { original := ⟨72130, by norm_num⟩, p := 912911, hp := Block71936.hp912911, r := 387186, t := 693441, hrt := by decide, hc1 := Block71936.hc1912911, hpExp := Block71936.hpExp912911, ht := by decide },
  { original := ⟨72131, by norm_num⟩, p := 912911, hp := Block71936.hp912911, r := 848285, t := 120265, hrt := by decide, hc1 := Block71936.hc1912911, hpExp := Block71936.hpExp912911, ht := by decide },
  { original := ⟨72132, by norm_num⟩, p := 912929, hp := Block71936.hp912929, r := 536917, t := 83729, hrt := by decide, hc1 := Block71936.hc1912929, hpExp := Block71936.hpExp912929, ht := by decide },
  { original := ⟨72133, by norm_num⟩, p := 912941, hp := Block71936.hp912941, r := 497835, t := 261943, hrt := by decide, hc1 := Block71936.hc1912941, hpExp := Block71936.hpExp912941, ht := by decide },
  { original := ⟨72134, by norm_num⟩, p := 912953, hp := Block71936.hp912953, r := 501138, t := 313559, hrt := by decide, hc1 := Block71936.hc1912953, hpExp := Block71936.hpExp912953, ht := by decide },
  { original := ⟨72135, by norm_num⟩, p := 912959, hp := Block71936.hp912959, r := 125589, t := 629637, hrt := by decide, hc1 := Block71936.hc1912959, hpExp := Block71936.hpExp912959, ht := by decide },
  { original := ⟨72136, by norm_num⟩, p := 912971, hp := Block71936.hp912971, r := 594516, t := 536700, hrt := by decide, hc1 := Block71936.hc1912971, hpExp := Block71936.hpExp912971, ht := by decide },
  { original := ⟨72137, by norm_num⟩, p := 912973, hp := Block71936.hp912973, r := 72964, t := 546904, hrt := by decide, hc1 := Block71936.hc1912973, hpExp := Block71936.hpExp912973, ht := by decide },
  { original := ⟨72138, by norm_num⟩, p := 912973, hp := Block71936.hp912973, r := 229244, t := 96536, hrt := by decide, hc1 := Block71936.hc1912973, hpExp := Block71936.hpExp912973, ht := by decide },
  { original := ⟨72139, by norm_num⟩, p := 912973, hp := Block71936.hp912973, r := 250673, t := 269533, hrt := by decide, hc1 := Block71936.hc1912973, hpExp := Block71936.hpExp912973, ht := by decide },
  { original := ⟨72140, by norm_num⟩, p := 912979, hp := Block71936.hp912979, r := 55365, t := 149574, hrt := by decide, hc1 := Block71936.hc1912979, hpExp := Block71936.hpExp912979, ht := by decide },
  { original := ⟨72141, by norm_num⟩, p := 912979, hp := Block71936.hp912979, r := 114887, t := 715190, hrt := by decide, hc1 := Block71936.hc1912979, hpExp := Block71936.hpExp912979, ht := by decide },
  { original := ⟨72142, by norm_num⟩, p := 912979, hp := Block71936.hp912979, r := 485644, t := 48215, hrt := by decide, hc1 := Block71936.hc1912979, hpExp := Block71936.hpExp912979, ht := by decide },
  { original := ⟨72143, by norm_num⟩, p := 912991, hp := Block71936.hp912991, r := 129988, t := 166241, hrt := by decide, hc1 := Block71936.hc1912991, hpExp := Block71936.hpExp912991, ht := by decide },
  { original := ⟨72144, by norm_num⟩, p := 913027, hp := Block71936.hp913027, r := 289063, t := 879300, hrt := by decide, hc1 := Block71936.hc1913027, hpExp := Block71936.hpExp913027, ht := by decide },
  { original := ⟨72145, by norm_num⟩, p := 913037, hp := Block71936.hp913037, r := 74287, t := 461581, hrt := by decide, hc1 := Block71936.hc1913037, hpExp := Block71936.hpExp913037, ht := by decide },
  { original := ⟨72146, by norm_num⟩, p := 913039, hp := Block71936.hp913039, r := 772500, t := 649460, hrt := by decide, hc1 := Block71936.hc1913039, hpExp := Block71936.hpExp913039, ht := by decide },
  { original := ⟨72147, by norm_num⟩, p := 913063, hp := Block71936.hp913063, r := 783579, t := 125372, hrt := by decide, hc1 := Block71936.hc1913063, hpExp := Block71936.hpExp913063, ht := by decide },
  { original := ⟨72148, by norm_num⟩, p := 913103, hp := Block71936.hp913103, r := 279441, t := 118335, hrt := by decide, hc1 := Block71936.hc1913103, hpExp := Block71936.hpExp913103, ht := by decide },
  { original := ⟨72149, by norm_num⟩, p := 913139, hp := Block71936.hp913139, r := 250529, t := 344827, hrt := by decide, hc1 := Block71936.hc1913139, hpExp := Block71936.hpExp913139, ht := by decide },
  { original := ⟨72150, by norm_num⟩, p := 913177, hp := Block71936.hp913177, r := 45706, t := 29022, hrt := by decide, hc1 := Block71936.hc1913177, hpExp := Block71936.hpExp913177, ht := by decide },
  { original := ⟨72151, by norm_num⟩, p := 913177, hp := Block71936.hp913177, r := 284040, t := 324779, hrt := by decide, hc1 := Block71936.hc1913177, hpExp := Block71936.hpExp913177, ht := by decide },
  { original := ⟨72152, by norm_num⟩, p := 913177, hp := Block71936.hp913177, r := 624430, t := 559376, hrt := by decide, hc1 := Block71936.hc1913177, hpExp := Block71936.hpExp913177, ht := by decide },
  { original := ⟨72153, by norm_num⟩, p := 913183, hp := Block71936.hp913183, r := 208345, t := 152170, hrt := by decide, hc1 := Block71936.hc1913183, hpExp := Block71936.hpExp913183, ht := by decide },
  { original := ⟨72154, by norm_num⟩, p := 913183, hp := Block71936.hp913183, r := 519653, t := 41342, hrt := by decide, hc1 := Block71936.hc1913183, hpExp := Block71936.hpExp913183, ht := by decide },
  { original := ⟨72155, by norm_num⟩, p := 913183, hp := Block71936.hp913183, r := 726128, t := 719671, hrt := by decide, hc1 := Block71936.hc1913183, hpExp := Block71936.hpExp913183, ht := by decide },
  { original := ⟨72156, by norm_num⟩, p := 913217, hp := Block71936.hp913217, r := 102846, t := 159894, hrt := by decide, hc1 := Block71936.hc1913217, hpExp := Block71936.hpExp913217, ht := by decide },
  { original := ⟨72157, by norm_num⟩, p := 913247, hp := Block71936.hp913247, r := 571269, t := 95969, hrt := by decide, hc1 := Block71936.hc1913247, hpExp := Block71936.hpExp913247, ht := by decide },
  { original := ⟨72158, by norm_num⟩, p := 913279, hp := Block71936.hp913279, r := 912418, t := 320245, hrt := by decide, hc1 := Block71936.hc1913279, hpExp := Block71936.hpExp913279, ht := by decide },
  { original := ⟨72159, by norm_num⟩, p := 913321, hp := Block71936.hp913321, r := 617622, t := 622528, hrt := by decide, hc1 := Block71936.hc1913321, hpExp := Block71936.hpExp913321, ht := by decide },
  { original := ⟨72160, by norm_num⟩, p := 913331, hp := Block71936.hp913331, r := 687504, t := 753159, hrt := by decide, hc1 := Block71936.hc1913331, hpExp := Block71936.hpExp913331, ht := by decide },
  { original := ⟨72161, by norm_num⟩, p := 913337, hp := Block71936.hp913337, r := 593107, t := 691549, hrt := by decide, hc1 := Block71936.hc1913337, hpExp := Block71936.hpExp913337, ht := by decide },
  { original := ⟨72162, by norm_num⟩, p := 913417, hp := Block71936.hp913417, r := 30654, t := 1028, hrt := by decide, hc1 := Block71936.hc1913417, hpExp := Block71936.hpExp913417, ht := by decide },
  { original := ⟨72163, by norm_num⟩, p := 913417, hp := Block71936.hp913417, r := 69190, t := 94666, hrt := by decide, hc1 := Block71936.hc1913417, hpExp := Block71936.hpExp913417, ht := by decide },
  { original := ⟨72164, by norm_num⟩, p := 913417, hp := Block71936.hp913417, r := 791130, t := 817723, hrt := by decide, hc1 := Block71936.hc1913417, hpExp := Block71936.hpExp913417, ht := by decide },
  { original := ⟨72165, by norm_num⟩, p := 913433, hp := Block71936.hp913433, r := 746111, t := 634945, hrt := by decide, hc1 := Block71936.hc1913433, hpExp := Block71936.hpExp913433, ht := by decide },
  { original := ⟨72166, by norm_num⟩, p := 913441, hp := Block71936.hp913441, r := 880850, t := 74149, hrt := by decide, hc1 := Block71936.hc1913441, hpExp := Block71936.hpExp913441, ht := by decide },
  { original := ⟨72167, by norm_num⟩, p := 913447, hp := Block71936.hp913447, r := 298790, t := 393814, hrt := by decide, hc1 := Block71936.hc1913447, hpExp := Block71936.hpExp913447, ht := by decide },
  { original := ⟨72168, by norm_num⟩, p := 913457, hp := Block71936.hp913457, r := 233915, t := 341479, hrt := by decide, hc1 := Block71936.hc1913457, hpExp := Block71936.hpExp913457, ht := by decide },
  { original := ⟨72169, by norm_num⟩, p := 913483, hp := Block71936.hp913483, r := 93214, t := 580839, hrt := by decide, hc1 := Block71936.hc1913483, hpExp := Block71936.hpExp913483, ht := by decide },
  { original := ⟨72170, by norm_num⟩, p := 913487, hp := Block71936.hp913487, r := 825790, t := 270677, hrt := by decide, hc1 := Block71936.hc1913487, hpExp := Block71936.hpExp913487, ht := by decide },
  { original := ⟨72171, by norm_num⟩, p := 913513, hp := Block71936.hp913513, r := 795854, t := 50517, hrt := by decide, hc1 := Block71936.hc1913513, hpExp := Block71936.hpExp913513, ht := by decide },
  { original := ⟨72172, by norm_num⟩, p := 913571, hp := Block71936.hp913571, r := 772393, t := 814832, hrt := by decide, hc1 := Block71936.hc1913571, hpExp := Block71936.hpExp913571, ht := by decide },
  { original := ⟨72173, by norm_num⟩, p := 913573, hp := Block71936.hp913573, r := 5997, t := 827718, hrt := by decide, hc1 := Block71936.hc1913573, hpExp := Block71936.hpExp913573, ht := by decide },
  { original := ⟨72174, by norm_num⟩, p := 913573, hp := Block71936.hp913573, r := 142153, t := 273830, hrt := by decide, hc1 := Block71936.hc1913573, hpExp := Block71936.hpExp913573, ht := by decide },
  { original := ⟨72175, by norm_num⟩, p := 913573, hp := Block71936.hp913573, r := 485485, t := 725598, hrt := by decide, hc1 := Block71936.hc1913573, hpExp := Block71936.hpExp913573, ht := by decide },
  { original := ⟨72176, by norm_num⟩, p := 913579, hp := Block71936.hp913579, r := 480913, t := 409670, hrt := by decide, hc1 := Block71936.hc1913579, hpExp := Block71936.hpExp913579, ht := by decide },
  { original := ⟨72177, by norm_num⟩, p := 913637, hp := Block71936.hp913637, r := 95559, t := 230279, hrt := by decide, hc1 := Block71936.hc1913637, hpExp := Block71936.hpExp913637, ht := by decide },
  { original := ⟨72178, by norm_num⟩, p := 913639, hp := Block71936.hp913639, r := 151881, t := 804057, hrt := by decide, hc1 := Block71936.hc1913639, hpExp := Block71936.hpExp913639, ht := by decide },
  { original := ⟨72179, by norm_num⟩, p := 913687, hp := Block71936.hp913687, r := 647626, t := 390736, hrt := by decide, hc1 := Block71936.hc1913687, hpExp := Block71936.hpExp913687, ht := by decide },
  { original := ⟨72180, by norm_num⟩, p := 913709, hp := Block71936.hp913709, r := 476147, t := 496808, hrt := by decide, hc1 := Block71936.hc1913709, hpExp := Block71936.hpExp913709, ht := by decide },
  { original := ⟨72181, by norm_num⟩, p := 913723, hp := Block71936.hp913723, r := 189127, t := 504361, hrt := by decide, hc1 := Block71936.hc1913723, hpExp := Block71936.hpExp913723, ht := by decide },
  { original := ⟨72182, by norm_num⟩, p := 913723, hp := Block71936.hp913723, r := 427095, t := 852703, hrt := by decide, hc1 := Block71936.hc1913723, hpExp := Block71936.hpExp913723, ht := by decide },
  { original := ⟨72183, by norm_num⟩, p := 913723, hp := Block71936.hp913723, r := 670917, t := 470382, hrt := by decide, hc1 := Block71936.hc1913723, hpExp := Block71936.hpExp913723, ht := by decide },
  { original := ⟨72184, by norm_num⟩, p := 913739, hp := Block71936.hp913739, r := 104540, t := 680994, hrt := by decide, hc1 := Block71936.hc1913739, hpExp := Block71936.hpExp913739, ht := by decide },
  { original := ⟨72185, by norm_num⟩, p := 913739, hp := Block71936.hp913739, r := 536886, t := 328952, hrt := by decide, hc1 := Block71936.hc1913739, hpExp := Block71936.hpExp913739, ht := by decide },
  { original := ⟨72186, by norm_num⟩, p := 913739, hp := Block71936.hp913739, r := 592822, t := 817532, hrt := by decide, hc1 := Block71936.hc1913739, hpExp := Block71936.hpExp913739, ht := by decide },
  { original := ⟨72187, by norm_num⟩, p := 913771, hp := Block71936.hp913771, r := 797818, t := 857635, hrt := by decide, hc1 := Block71936.hc1913771, hpExp := Block71936.hpExp913771, ht := by decide },
  { original := ⟨72188, by norm_num⟩, p := 913799, hp := Block71936.hp913799, r := 498678, t := 696688, hrt := by decide, hc1 := Block71936.hc1913799, hpExp := Block71936.hpExp913799, ht := by decide },
  { original := ⟨72189, by norm_num⟩, p := 913811, hp := Block71936.hp913811, r := 204014, t := 901607, hrt := by decide, hc1 := Block71936.hc1913811, hpExp := Block71936.hpExp913811, ht := by decide },
  { original := ⟨72190, by norm_num⟩, p := 913811, hp := Block71936.hp913811, r := 304802, t := 834265, hrt := by decide, hc1 := Block71936.hc1913811, hpExp := Block71936.hpExp913811, ht := by decide },
  { original := ⟨72191, by norm_num⟩, p := 913811, hp := Block71936.hp913811, r := 892873, t := 91750, hrt := by decide, hc1 := Block71936.hc1913811, hpExp := Block71936.hpExp913811, ht := by decide },
  { original := ⟨72192, by norm_num⟩, p := 913853, hp := Block71936.hp913853, r := 619225, t := 637667, hrt := by decide, hc1 := Block71936.hc1913853, hpExp := Block71936.hpExp913853, ht := by decide },
  { original := ⟨72193, by norm_num⟩, p := 913873, hp := Block71936.hp913873, r := 163488, t := 562370, hrt := by decide, hc1 := Block71936.hc1913873, hpExp := Block71936.hpExp913873, ht := by decide },
  { original := ⟨72194, by norm_num⟩, p := 913907, hp := Block71936.hp913907, r := 290270, t := 571023, hrt := by decide, hc1 := Block71936.hc1913907, hpExp := Block71936.hpExp913907, ht := by decide },
  { original := ⟨72195, by norm_num⟩, p := 913921, hp := Block71936.hp913921, r := 462704, t := 759471, hrt := by decide, hc1 := Block71936.hc1913921, hpExp := Block71936.hpExp913921, ht := by decide },
  { original := ⟨72196, by norm_num⟩, p := 913943, hp := Block71936.hp913943, r := 427462, t := 468002, hrt := by decide, hc1 := Block71936.hc1913943, hpExp := Block71936.hpExp913943, ht := by decide },
  { original := ⟨72197, by norm_num⟩, p := 913981, hp := Block71936.hp913981, r := 705662, t := 726989, hrt := by decide, hc1 := Block71936.hc1913981, hpExp := Block71936.hpExp913981, ht := by decide },
  { original := ⟨72198, by norm_num⟩, p := 913999, hp := Block71936.hp913999, r := 510735, t := 2629, hrt := by decide, hc1 := Block71936.hc1913999, hpExp := Block71936.hpExp913999, ht := by decide },
  { original := ⟨72199, by norm_num⟩, p := 914021, hp := Block71936.hp914021, r := 327391, t := 69110, hrt := by decide, hc1 := Block71936.hc1914021, hpExp := Block71936.hpExp914021, ht := by decide },
  { original := ⟨72200, by norm_num⟩, p := 914021, hp := Block71936.hp914021, r := 460684, t := 393149, hrt := by decide, hc1 := Block71936.hc1914021, hpExp := Block71936.hpExp914021, ht := by decide },
  { original := ⟨72201, by norm_num⟩, p := 914021, hp := Block71936.hp914021, r := 703913, t := 451762, hrt := by decide, hc1 := Block71936.hc1914021, hpExp := Block71936.hpExp914021, ht := by decide },
  { original := ⟨72202, by norm_num⟩, p := 914027, hp := Block71936.hp914027, r := 1577, t := 683109, hrt := by decide, hc1 := Block71936.hc1914027, hpExp := Block71936.hpExp914027, ht := by decide },
  { original := ⟨72203, by norm_num⟩, p := 914027, hp := Block71936.hp914027, r := 553449, t := 209693, hrt := by decide, hc1 := Block71936.hc1914027, hpExp := Block71936.hpExp914027, ht := by decide },
  { original := ⟨72204, by norm_num⟩, p := 914027, hp := Block71936.hp914027, r := 588019, t := 21225, hrt := by decide, hc1 := Block71936.hc1914027, hpExp := Block71936.hpExp914027, ht := by decide },
  { original := ⟨72205, by norm_num⟩, p := 914117, hp := Block71936.hp914117, r := 134272, t := 341251, hrt := by decide, hc1 := Block71936.hc1914117, hpExp := Block71936.hpExp914117, ht := by decide },
  { original := ⟨72206, by norm_num⟩, p := 914117, hp := Block71936.hp914117, r := 165266, t := 402524, hrt := by decide, hc1 := Block71936.hc1914117, hpExp := Block71936.hpExp914117, ht := by decide },
  { original := ⟨72207, by norm_num⟩, p := 914117, hp := Block71936.hp914117, r := 261994, t := 170342, hrt := by decide, hc1 := Block71936.hc1914117, hpExp := Block71936.hpExp914117, ht := by decide },
  { original := ⟨72208, by norm_num⟩, p := 914131, hp := Block71936.hp914131, r := 252752, t := 472334, hrt := by decide, hc1 := Block71936.hc1914131, hpExp := Block71936.hpExp914131, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime71936 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert71936 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert71936_original : CertSeq 71936 cert71936 := by intro i; fin_cases i <;> rfl

theorem cert71936_rawRoot (i : Fin 256) : rawEval (cert71936 i).p (cert71936 i).r = 0 := by
  exact cert_rawRoot (cert71936 i)

@[simp] theorem prime71936_absNorm (i : Fin 256) :
    (prime71936 i).asIdeal.absNorm = (cert71936 i).p := by
  simp [prime71936]

@[simp] theorem prime71936_inertiaDeg (i : Fin 256) :
    (prime71936 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime71936]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert71936_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert71936_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71936_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime71936_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
