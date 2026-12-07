import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block48384
theorem hp591079 : Nat.Prime 591079 := by norm_num
theorem hc1591079 : (K28Cubic.c1 : ZMod 591079) ≠ 0 := by decide
theorem hpExp591079 : ¬ 591079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591113 : Nat.Prime 591113 := by norm_num
theorem hc1591113 : (K28Cubic.c1 : ZMod 591113) ≠ 0 := by decide
theorem hpExp591113 : ¬ 591113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591127 : Nat.Prime 591127 := by norm_num
theorem hc1591127 : (K28Cubic.c1 : ZMod 591127) ≠ 0 := by decide
theorem hpExp591127 : ¬ 591127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591137 : Nat.Prime 591137 := by norm_num
theorem hc1591137 : (K28Cubic.c1 : ZMod 591137) ≠ 0 := by decide
theorem hpExp591137 : ¬ 591137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591161 : Nat.Prime 591161 := by norm_num
theorem hc1591161 : (K28Cubic.c1 : ZMod 591161) ≠ 0 := by decide
theorem hpExp591161 : ¬ 591161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591163 : Nat.Prime 591163 := by norm_num
theorem hc1591163 : (K28Cubic.c1 : ZMod 591163) ≠ 0 := by decide
theorem hpExp591163 : ¬ 591163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591181 : Nat.Prime 591181 := by norm_num
theorem hc1591181 : (K28Cubic.c1 : ZMod 591181) ≠ 0 := by decide
theorem hpExp591181 : ¬ 591181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591193 : Nat.Prime 591193 := by norm_num
theorem hc1591193 : (K28Cubic.c1 : ZMod 591193) ≠ 0 := by decide
theorem hpExp591193 : ¬ 591193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591233 : Nat.Prime 591233 := by norm_num
theorem hc1591233 : (K28Cubic.c1 : ZMod 591233) ≠ 0 := by decide
theorem hpExp591233 : ¬ 591233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591259 : Nat.Prime 591259 := by norm_num
theorem hc1591259 : (K28Cubic.c1 : ZMod 591259) ≠ 0 := by decide
theorem hpExp591259 : ¬ 591259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591289 : Nat.Prime 591289 := by norm_num
theorem hc1591289 : (K28Cubic.c1 : ZMod 591289) ≠ 0 := by decide
theorem hpExp591289 : ¬ 591289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591301 : Nat.Prime 591301 := by norm_num
theorem hc1591301 : (K28Cubic.c1 : ZMod 591301) ≠ 0 := by decide
theorem hpExp591301 : ¬ 591301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591317 : Nat.Prime 591317 := by norm_num
theorem hc1591317 : (K28Cubic.c1 : ZMod 591317) ≠ 0 := by decide
theorem hpExp591317 : ¬ 591317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591341 : Nat.Prime 591341 := by norm_num
theorem hc1591341 : (K28Cubic.c1 : ZMod 591341) ≠ 0 := by decide
theorem hpExp591341 : ¬ 591341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591407 : Nat.Prime 591407 := by norm_num
theorem hc1591407 : (K28Cubic.c1 : ZMod 591407) ≠ 0 := by decide
theorem hpExp591407 : ¬ 591407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591421 : Nat.Prime 591421 := by norm_num
theorem hc1591421 : (K28Cubic.c1 : ZMod 591421) ≠ 0 := by decide
theorem hpExp591421 : ¬ 591421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591443 : Nat.Prime 591443 := by norm_num
theorem hc1591443 : (K28Cubic.c1 : ZMod 591443) ≠ 0 := by decide
theorem hpExp591443 : ¬ 591443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591457 : Nat.Prime 591457 := by norm_num
theorem hc1591457 : (K28Cubic.c1 : ZMod 591457) ≠ 0 := by decide
theorem hpExp591457 : ¬ 591457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591499 : Nat.Prime 591499 := by norm_num
theorem hc1591499 : (K28Cubic.c1 : ZMod 591499) ≠ 0 := by decide
theorem hpExp591499 : ¬ 591499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591523 : Nat.Prime 591523 := by norm_num
theorem hc1591523 : (K28Cubic.c1 : ZMod 591523) ≠ 0 := by decide
theorem hpExp591523 : ¬ 591523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591581 : Nat.Prime 591581 := by norm_num
theorem hc1591581 : (K28Cubic.c1 : ZMod 591581) ≠ 0 := by decide
theorem hpExp591581 : ¬ 591581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591599 : Nat.Prime 591599 := by norm_num
theorem hc1591599 : (K28Cubic.c1 : ZMod 591599) ≠ 0 := by decide
theorem hpExp591599 : ¬ 591599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591611 : Nat.Prime 591611 := by norm_num
theorem hc1591611 : (K28Cubic.c1 : ZMod 591611) ≠ 0 := by decide
theorem hpExp591611 : ¬ 591611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591649 : Nat.Prime 591649 := by norm_num
theorem hc1591649 : (K28Cubic.c1 : ZMod 591649) ≠ 0 := by decide
theorem hpExp591649 : ¬ 591649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591653 : Nat.Prime 591653 := by norm_num
theorem hc1591653 : (K28Cubic.c1 : ZMod 591653) ≠ 0 := by decide
theorem hpExp591653 : ¬ 591653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591659 : Nat.Prime 591659 := by norm_num
theorem hc1591659 : (K28Cubic.c1 : ZMod 591659) ≠ 0 := by decide
theorem hpExp591659 : ¬ 591659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591673 : Nat.Prime 591673 := by norm_num
theorem hc1591673 : (K28Cubic.c1 : ZMod 591673) ≠ 0 := by decide
theorem hpExp591673 : ¬ 591673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591709 : Nat.Prime 591709 := by norm_num
theorem hc1591709 : (K28Cubic.c1 : ZMod 591709) ≠ 0 := by decide
theorem hpExp591709 : ¬ 591709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591751 : Nat.Prime 591751 := by norm_num
theorem hc1591751 : (K28Cubic.c1 : ZMod 591751) ≠ 0 := by decide
theorem hpExp591751 : ¬ 591751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591779 : Nat.Prime 591779 := by norm_num
theorem hc1591779 : (K28Cubic.c1 : ZMod 591779) ≠ 0 := by decide
theorem hpExp591779 : ¬ 591779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591827 : Nat.Prime 591827 := by norm_num
theorem hc1591827 : (K28Cubic.c1 : ZMod 591827) ≠ 0 := by decide
theorem hpExp591827 : ¬ 591827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591841 : Nat.Prime 591841 := by norm_num
theorem hc1591841 : (K28Cubic.c1 : ZMod 591841) ≠ 0 := by decide
theorem hpExp591841 : ¬ 591841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591847 : Nat.Prime 591847 := by norm_num
theorem hc1591847 : (K28Cubic.c1 : ZMod 591847) ≠ 0 := by decide
theorem hpExp591847 : ¬ 591847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591887 : Nat.Prime 591887 := by norm_num
theorem hc1591887 : (K28Cubic.c1 : ZMod 591887) ≠ 0 := by decide
theorem hpExp591887 : ¬ 591887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591893 : Nat.Prime 591893 := by norm_num
theorem hc1591893 : (K28Cubic.c1 : ZMod 591893) ≠ 0 := by decide
theorem hpExp591893 : ¬ 591893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp591959 : Nat.Prime 591959 := by norm_num
theorem hc1591959 : (K28Cubic.c1 : ZMod 591959) ≠ 0 := by decide
theorem hpExp591959 : ¬ 591959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 591959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592019 : Nat.Prime 592019 := by norm_num
theorem hc1592019 : (K28Cubic.c1 : ZMod 592019) ≠ 0 := by decide
theorem hpExp592019 : ¬ 592019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592027 : Nat.Prime 592027 := by norm_num
theorem hc1592027 : (K28Cubic.c1 : ZMod 592027) ≠ 0 := by decide
theorem hpExp592027 : ¬ 592027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592049 : Nat.Prime 592049 := by norm_num
theorem hc1592049 : (K28Cubic.c1 : ZMod 592049) ≠ 0 := by decide
theorem hpExp592049 : ¬ 592049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592061 : Nat.Prime 592061 := by norm_num
theorem hc1592061 : (K28Cubic.c1 : ZMod 592061) ≠ 0 := by decide
theorem hpExp592061 : ¬ 592061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592099 : Nat.Prime 592099 := by norm_num
theorem hc1592099 : (K28Cubic.c1 : ZMod 592099) ≠ 0 := by decide
theorem hpExp592099 : ¬ 592099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592129 : Nat.Prime 592129 := by norm_num
theorem hc1592129 : (K28Cubic.c1 : ZMod 592129) ≠ 0 := by decide
theorem hpExp592129 : ¬ 592129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592139 : Nat.Prime 592139 := by norm_num
theorem hc1592139 : (K28Cubic.c1 : ZMod 592139) ≠ 0 := by decide
theorem hpExp592139 : ¬ 592139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592157 : Nat.Prime 592157 := by norm_num
theorem hc1592157 : (K28Cubic.c1 : ZMod 592157) ≠ 0 := by decide
theorem hpExp592157 : ¬ 592157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592199 : Nat.Prime 592199 := by norm_num
theorem hc1592199 : (K28Cubic.c1 : ZMod 592199) ≠ 0 := by decide
theorem hpExp592199 : ¬ 592199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592217 : Nat.Prime 592217 := by norm_num
theorem hc1592217 : (K28Cubic.c1 : ZMod 592217) ≠ 0 := by decide
theorem hpExp592217 : ¬ 592217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592219 : Nat.Prime 592219 := by norm_num
theorem hc1592219 : (K28Cubic.c1 : ZMod 592219) ≠ 0 := by decide
theorem hpExp592219 : ¬ 592219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592223 : Nat.Prime 592223 := by norm_num
theorem hc1592223 : (K28Cubic.c1 : ZMod 592223) ≠ 0 := by decide
theorem hpExp592223 : ¬ 592223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592237 : Nat.Prime 592237 := by norm_num
theorem hc1592237 : (K28Cubic.c1 : ZMod 592237) ≠ 0 := by decide
theorem hpExp592237 : ¬ 592237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592261 : Nat.Prime 592261 := by norm_num
theorem hc1592261 : (K28Cubic.c1 : ZMod 592261) ≠ 0 := by decide
theorem hpExp592261 : ¬ 592261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592289 : Nat.Prime 592289 := by norm_num
theorem hc1592289 : (K28Cubic.c1 : ZMod 592289) ≠ 0 := by decide
theorem hpExp592289 : ¬ 592289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592303 : Nat.Prime 592303 := by norm_num
theorem hc1592303 : (K28Cubic.c1 : ZMod 592303) ≠ 0 := by decide
theorem hpExp592303 : ¬ 592303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592321 : Nat.Prime 592321 := by norm_num
theorem hc1592321 : (K28Cubic.c1 : ZMod 592321) ≠ 0 := by decide
theorem hpExp592321 : ¬ 592321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592337 : Nat.Prime 592337 := by norm_num
theorem hc1592337 : (K28Cubic.c1 : ZMod 592337) ≠ 0 := by decide
theorem hpExp592337 : ¬ 592337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592343 : Nat.Prime 592343 := by norm_num
theorem hc1592343 : (K28Cubic.c1 : ZMod 592343) ≠ 0 := by decide
theorem hpExp592343 : ¬ 592343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592351 : Nat.Prime 592351 := by norm_num
theorem hc1592351 : (K28Cubic.c1 : ZMod 592351) ≠ 0 := by decide
theorem hpExp592351 : ¬ 592351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592357 : Nat.Prime 592357 := by norm_num
theorem hc1592357 : (K28Cubic.c1 : ZMod 592357) ≠ 0 := by decide
theorem hpExp592357 : ¬ 592357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592367 : Nat.Prime 592367 := by norm_num
theorem hc1592367 : (K28Cubic.c1 : ZMod 592367) ≠ 0 := by decide
theorem hpExp592367 : ¬ 592367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592387 : Nat.Prime 592387 := by norm_num
theorem hc1592387 : (K28Cubic.c1 : ZMod 592387) ≠ 0 := by decide
theorem hpExp592387 : ¬ 592387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592391 : Nat.Prime 592391 := by norm_num
theorem hc1592391 : (K28Cubic.c1 : ZMod 592391) ≠ 0 := by decide
theorem hpExp592391 : ¬ 592391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592429 : Nat.Prime 592429 := by norm_num
theorem hc1592429 : (K28Cubic.c1 : ZMod 592429) ≠ 0 := by decide
theorem hpExp592429 : ¬ 592429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592451 : Nat.Prime 592451 := by norm_num
theorem hc1592451 : (K28Cubic.c1 : ZMod 592451) ≠ 0 := by decide
theorem hpExp592451 : ¬ 592451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592463 : Nat.Prime 592463 := by norm_num
theorem hc1592463 : (K28Cubic.c1 : ZMod 592463) ≠ 0 := by decide
theorem hpExp592463 : ¬ 592463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592483 : Nat.Prime 592483 := by norm_num
theorem hc1592483 : (K28Cubic.c1 : ZMod 592483) ≠ 0 := by decide
theorem hpExp592483 : ¬ 592483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592489 : Nat.Prime 592489 := by norm_num
theorem hc1592489 : (K28Cubic.c1 : ZMod 592489) ≠ 0 := by decide
theorem hpExp592489 : ¬ 592489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592507 : Nat.Prime 592507 := by norm_num
theorem hc1592507 : (K28Cubic.c1 : ZMod 592507) ≠ 0 := by decide
theorem hpExp592507 : ¬ 592507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592517 : Nat.Prime 592517 := by norm_num
theorem hc1592517 : (K28Cubic.c1 : ZMod 592517) ≠ 0 := by decide
theorem hpExp592517 : ¬ 592517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592547 : Nat.Prime 592547 := by norm_num
theorem hc1592547 : (K28Cubic.c1 : ZMod 592547) ≠ 0 := by decide
theorem hpExp592547 : ¬ 592547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592577 : Nat.Prime 592577 := by norm_num
theorem hc1592577 : (K28Cubic.c1 : ZMod 592577) ≠ 0 := by decide
theorem hpExp592577 : ¬ 592577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592597 : Nat.Prime 592597 := by norm_num
theorem hc1592597 : (K28Cubic.c1 : ZMod 592597) ≠ 0 := by decide
theorem hpExp592597 : ¬ 592597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592601 : Nat.Prime 592601 := by norm_num
theorem hc1592601 : (K28Cubic.c1 : ZMod 592601) ≠ 0 := by decide
theorem hpExp592601 : ¬ 592601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592621 : Nat.Prime 592621 := by norm_num
theorem hc1592621 : (K28Cubic.c1 : ZMod 592621) ≠ 0 := by decide
theorem hpExp592621 : ¬ 592621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592643 : Nat.Prime 592643 := by norm_num
theorem hc1592643 : (K28Cubic.c1 : ZMod 592643) ≠ 0 := by decide
theorem hpExp592643 : ¬ 592643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592649 : Nat.Prime 592649 := by norm_num
theorem hc1592649 : (K28Cubic.c1 : ZMod 592649) ≠ 0 := by decide
theorem hpExp592649 : ¬ 592649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592663 : Nat.Prime 592663 := by norm_num
theorem hc1592663 : (K28Cubic.c1 : ZMod 592663) ≠ 0 := by decide
theorem hpExp592663 : ¬ 592663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592681 : Nat.Prime 592681 := by norm_num
theorem hc1592681 : (K28Cubic.c1 : ZMod 592681) ≠ 0 := by decide
theorem hpExp592681 : ¬ 592681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592723 : Nat.Prime 592723 := by norm_num
theorem hc1592723 : (K28Cubic.c1 : ZMod 592723) ≠ 0 := by decide
theorem hpExp592723 : ¬ 592723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592727 : Nat.Prime 592727 := by norm_num
theorem hc1592727 : (K28Cubic.c1 : ZMod 592727) ≠ 0 := by decide
theorem hpExp592727 : ¬ 592727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592741 : Nat.Prime 592741 := by norm_num
theorem hc1592741 : (K28Cubic.c1 : ZMod 592741) ≠ 0 := by decide
theorem hpExp592741 : ¬ 592741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592747 : Nat.Prime 592747 := by norm_num
theorem hc1592747 : (K28Cubic.c1 : ZMod 592747) ≠ 0 := by decide
theorem hpExp592747 : ¬ 592747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592759 : Nat.Prime 592759 := by norm_num
theorem hc1592759 : (K28Cubic.c1 : ZMod 592759) ≠ 0 := by decide
theorem hpExp592759 : ¬ 592759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592793 : Nat.Prime 592793 := by norm_num
theorem hc1592793 : (K28Cubic.c1 : ZMod 592793) ≠ 0 := by decide
theorem hpExp592793 : ¬ 592793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592843 : Nat.Prime 592843 := by norm_num
theorem hc1592843 : (K28Cubic.c1 : ZMod 592843) ≠ 0 := by decide
theorem hpExp592843 : ¬ 592843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592849 : Nat.Prime 592849 := by norm_num
theorem hc1592849 : (K28Cubic.c1 : ZMod 592849) ≠ 0 := by decide
theorem hpExp592849 : ¬ 592849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592861 : Nat.Prime 592861 := by norm_num
theorem hc1592861 : (K28Cubic.c1 : ZMod 592861) ≠ 0 := by decide
theorem hpExp592861 : ¬ 592861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592873 : Nat.Prime 592873 := by norm_num
theorem hc1592873 : (K28Cubic.c1 : ZMod 592873) ≠ 0 := by decide
theorem hpExp592873 : ¬ 592873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592877 : Nat.Prime 592877 := by norm_num
theorem hc1592877 : (K28Cubic.c1 : ZMod 592877) ≠ 0 := by decide
theorem hpExp592877 : ¬ 592877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592919 : Nat.Prime 592919 := by norm_num
theorem hc1592919 : (K28Cubic.c1 : ZMod 592919) ≠ 0 := by decide
theorem hpExp592919 : ¬ 592919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592939 : Nat.Prime 592939 := by norm_num
theorem hc1592939 : (K28Cubic.c1 : ZMod 592939) ≠ 0 := by decide
theorem hpExp592939 : ¬ 592939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592987 : Nat.Prime 592987 := by norm_num
theorem hc1592987 : (K28Cubic.c1 : ZMod 592987) ≠ 0 := by decide
theorem hpExp592987 : ¬ 592987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp592993 : Nat.Prime 592993 := by norm_num
theorem hc1592993 : (K28Cubic.c1 : ZMod 592993) ≠ 0 := by decide
theorem hpExp592993 : ¬ 592993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 592993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593003 : Nat.Prime 593003 := by norm_num
theorem hc1593003 : (K28Cubic.c1 : ZMod 593003) ≠ 0 := by decide
theorem hpExp593003 : ¬ 593003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593029 : Nat.Prime 593029 := by norm_num
theorem hc1593029 : (K28Cubic.c1 : ZMod 593029) ≠ 0 := by decide
theorem hpExp593029 : ¬ 593029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593041 : Nat.Prime 593041 := by norm_num
theorem hc1593041 : (K28Cubic.c1 : ZMod 593041) ≠ 0 := by decide
theorem hpExp593041 : ¬ 593041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593051 : Nat.Prime 593051 := by norm_num
theorem hc1593051 : (K28Cubic.c1 : ZMod 593051) ≠ 0 := by decide
theorem hpExp593051 : ¬ 593051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593059 : Nat.Prime 593059 := by norm_num
theorem hc1593059 : (K28Cubic.c1 : ZMod 593059) ≠ 0 := by decide
theorem hpExp593059 : ¬ 593059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593071 : Nat.Prime 593071 := by norm_num
theorem hc1593071 : (K28Cubic.c1 : ZMod 593071) ≠ 0 := by decide
theorem hpExp593071 : ¬ 593071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593081 : Nat.Prime 593081 := by norm_num
theorem hc1593081 : (K28Cubic.c1 : ZMod 593081) ≠ 0 := by decide
theorem hpExp593081 : ¬ 593081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593119 : Nat.Prime 593119 := by norm_num
theorem hc1593119 : (K28Cubic.c1 : ZMod 593119) ≠ 0 := by decide
theorem hpExp593119 : ¬ 593119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593141 : Nat.Prime 593141 := by norm_num
theorem hc1593141 : (K28Cubic.c1 : ZMod 593141) ≠ 0 := by decide
theorem hpExp593141 : ¬ 593141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593143 : Nat.Prime 593143 := by norm_num
theorem hc1593143 : (K28Cubic.c1 : ZMod 593143) ≠ 0 := by decide
theorem hpExp593143 : ¬ 593143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593149 : Nat.Prime 593149 := by norm_num
theorem hc1593149 : (K28Cubic.c1 : ZMod 593149) ≠ 0 := by decide
theorem hpExp593149 : ¬ 593149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593179 : Nat.Prime 593179 := by norm_num
theorem hc1593179 : (K28Cubic.c1 : ZMod 593179) ≠ 0 := by decide
theorem hpExp593179 : ¬ 593179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593183 : Nat.Prime 593183 := by norm_num
theorem hc1593183 : (K28Cubic.c1 : ZMod 593183) ≠ 0 := by decide
theorem hpExp593183 : ¬ 593183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593207 : Nat.Prime 593207 := by norm_num
theorem hc1593207 : (K28Cubic.c1 : ZMod 593207) ≠ 0 := by decide
theorem hpExp593207 : ¬ 593207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593209 : Nat.Prime 593209 := by norm_num
theorem hc1593209 : (K28Cubic.c1 : ZMod 593209) ≠ 0 := by decide
theorem hpExp593209 : ¬ 593209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593213 : Nat.Prime 593213 := by norm_num
theorem hc1593213 : (K28Cubic.c1 : ZMod 593213) ≠ 0 := by decide
theorem hpExp593213 : ¬ 593213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593227 : Nat.Prime 593227 := by norm_num
theorem hc1593227 : (K28Cubic.c1 : ZMod 593227) ≠ 0 := by decide
theorem hpExp593227 : ¬ 593227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593231 : Nat.Prime 593231 := by norm_num
theorem hc1593231 : (K28Cubic.c1 : ZMod 593231) ≠ 0 := by decide
theorem hpExp593231 : ¬ 593231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593233 : Nat.Prime 593233 := by norm_num
theorem hc1593233 : (K28Cubic.c1 : ZMod 593233) ≠ 0 := by decide
theorem hpExp593233 : ¬ 593233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593261 : Nat.Prime 593261 := by norm_num
theorem hc1593261 : (K28Cubic.c1 : ZMod 593261) ≠ 0 := by decide
theorem hpExp593261 : ¬ 593261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593273 : Nat.Prime 593273 := by norm_num
theorem hc1593273 : (K28Cubic.c1 : ZMod 593273) ≠ 0 := by decide
theorem hpExp593273 : ¬ 593273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593293 : Nat.Prime 593293 := by norm_num
theorem hc1593293 : (K28Cubic.c1 : ZMod 593293) ≠ 0 := by decide
theorem hpExp593293 : ¬ 593293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593297 : Nat.Prime 593297 := by norm_num
theorem hc1593297 : (K28Cubic.c1 : ZMod 593297) ≠ 0 := by decide
theorem hpExp593297 : ¬ 593297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593321 : Nat.Prime 593321 := by norm_num
theorem hc1593321 : (K28Cubic.c1 : ZMod 593321) ≠ 0 := by decide
theorem hpExp593321 : ¬ 593321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593323 : Nat.Prime 593323 := by norm_num
theorem hc1593323 : (K28Cubic.c1 : ZMod 593323) ≠ 0 := by decide
theorem hpExp593323 : ¬ 593323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593387 : Nat.Prime 593387 := by norm_num
theorem hc1593387 : (K28Cubic.c1 : ZMod 593387) ≠ 0 := by decide
theorem hpExp593387 : ¬ 593387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593399 : Nat.Prime 593399 := by norm_num
theorem hc1593399 : (K28Cubic.c1 : ZMod 593399) ≠ 0 := by decide
theorem hpExp593399 : ¬ 593399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593429 : Nat.Prime 593429 := by norm_num
theorem hc1593429 : (K28Cubic.c1 : ZMod 593429) ≠ 0 := by decide
theorem hpExp593429 : ¬ 593429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593449 : Nat.Prime 593449 := by norm_num
theorem hc1593449 : (K28Cubic.c1 : ZMod 593449) ≠ 0 := by decide
theorem hpExp593449 : ¬ 593449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593473 : Nat.Prime 593473 := by norm_num
theorem hc1593473 : (K28Cubic.c1 : ZMod 593473) ≠ 0 := by decide
theorem hpExp593473 : ¬ 593473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593491 : Nat.Prime 593491 := by norm_num
theorem hc1593491 : (K28Cubic.c1 : ZMod 593491) ≠ 0 := by decide
theorem hpExp593491 : ¬ 593491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593497 : Nat.Prime 593497 := by norm_num
theorem hc1593497 : (K28Cubic.c1 : ZMod 593497) ≠ 0 := by decide
theorem hpExp593497 : ¬ 593497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593513 : Nat.Prime 593513 := by norm_num
theorem hc1593513 : (K28Cubic.c1 : ZMod 593513) ≠ 0 := by decide
theorem hpExp593513 : ¬ 593513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593519 : Nat.Prime 593519 := by norm_num
theorem hc1593519 : (K28Cubic.c1 : ZMod 593519) ≠ 0 := by decide
theorem hpExp593519 : ¬ 593519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593573 : Nat.Prime 593573 := by norm_num
theorem hc1593573 : (K28Cubic.c1 : ZMod 593573) ≠ 0 := by decide
theorem hpExp593573 : ¬ 593573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593587 : Nat.Prime 593587 := by norm_num
theorem hc1593587 : (K28Cubic.c1 : ZMod 593587) ≠ 0 := by decide
theorem hpExp593587 : ¬ 593587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593629 : Nat.Prime 593629 := by norm_num
theorem hc1593629 : (K28Cubic.c1 : ZMod 593629) ≠ 0 := by decide
theorem hpExp593629 : ¬ 593629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593633 : Nat.Prime 593633 := by norm_num
theorem hc1593633 : (K28Cubic.c1 : ZMod 593633) ≠ 0 := by decide
theorem hpExp593633 : ¬ 593633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593777 : Nat.Prime 593777 := by norm_num
theorem hc1593777 : (K28Cubic.c1 : ZMod 593777) ≠ 0 := by decide
theorem hpExp593777 : ¬ 593777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593839 : Nat.Prime 593839 := by norm_num
theorem hc1593839 : (K28Cubic.c1 : ZMod 593839) ≠ 0 := by decide
theorem hpExp593839 : ¬ 593839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593851 : Nat.Prime 593851 := by norm_num
theorem hc1593851 : (K28Cubic.c1 : ZMod 593851) ≠ 0 := by decide
theorem hpExp593851 : ¬ 593851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593903 : Nat.Prime 593903 := by norm_num
theorem hc1593903 : (K28Cubic.c1 : ZMod 593903) ≠ 0 := by decide
theorem hpExp593903 : ¬ 593903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593933 : Nat.Prime 593933 := by norm_num
theorem hc1593933 : (K28Cubic.c1 : ZMod 593933) ≠ 0 := by decide
theorem hpExp593933 : ¬ 593933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593951 : Nat.Prime 593951 := by norm_num
theorem hc1593951 : (K28Cubic.c1 : ZMod 593951) ≠ 0 := by decide
theorem hpExp593951 : ¬ 593951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593969 : Nat.Prime 593969 := by norm_num
theorem hc1593969 : (K28Cubic.c1 : ZMod 593969) ≠ 0 := by decide
theorem hpExp593969 : ¬ 593969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593977 : Nat.Prime 593977 := by norm_num
theorem hc1593977 : (K28Cubic.c1 : ZMod 593977) ≠ 0 := by decide
theorem hpExp593977 : ¬ 593977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp593987 : Nat.Prime 593987 := by norm_num
theorem hc1593987 : (K28Cubic.c1 : ZMod 593987) ≠ 0 := by decide
theorem hpExp593987 : ¬ 593987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594023 : Nat.Prime 594023 := by norm_num
theorem hc1594023 : (K28Cubic.c1 : ZMod 594023) ≠ 0 := by decide
theorem hpExp594023 : ¬ 594023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594037 : Nat.Prime 594037 := by norm_num
theorem hc1594037 : (K28Cubic.c1 : ZMod 594037) ≠ 0 := by decide
theorem hpExp594037 : ¬ 594037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594047 : Nat.Prime 594047 := by norm_num
theorem hc1594047 : (K28Cubic.c1 : ZMod 594047) ≠ 0 := by decide
theorem hpExp594047 : ¬ 594047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594103 : Nat.Prime 594103 := by norm_num
theorem hc1594103 : (K28Cubic.c1 : ZMod 594103) ≠ 0 := by decide
theorem hpExp594103 : ¬ 594103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594107 : Nat.Prime 594107 := by norm_num
theorem hc1594107 : (K28Cubic.c1 : ZMod 594107) ≠ 0 := by decide
theorem hpExp594107 : ¬ 594107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594119 : Nat.Prime 594119 := by norm_num
theorem hc1594119 : (K28Cubic.c1 : ZMod 594119) ≠ 0 := by decide
theorem hpExp594119 : ¬ 594119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594151 : Nat.Prime 594151 := by norm_num
theorem hc1594151 : (K28Cubic.c1 : ZMod 594151) ≠ 0 := by decide
theorem hpExp594151 : ¬ 594151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594161 : Nat.Prime 594161 := by norm_num
theorem hc1594161 : (K28Cubic.c1 : ZMod 594161) ≠ 0 := by decide
theorem hpExp594161 : ¬ 594161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594163 : Nat.Prime 594163 := by norm_num
theorem hc1594163 : (K28Cubic.c1 : ZMod 594163) ≠ 0 := by decide
theorem hpExp594163 : ¬ 594163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594179 : Nat.Prime 594179 := by norm_num
theorem hc1594179 : (K28Cubic.c1 : ZMod 594179) ≠ 0 := by decide
theorem hpExp594179 : ¬ 594179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594203 : Nat.Prime 594203 := by norm_num
theorem hc1594203 : (K28Cubic.c1 : ZMod 594203) ≠ 0 := by decide
theorem hpExp594203 : ¬ 594203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594211 : Nat.Prime 594211 := by norm_num
theorem hc1594211 : (K28Cubic.c1 : ZMod 594211) ≠ 0 := by decide
theorem hpExp594211 : ¬ 594211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594227 : Nat.Prime 594227 := by norm_num
theorem hc1594227 : (K28Cubic.c1 : ZMod 594227) ≠ 0 := by decide
theorem hpExp594227 : ¬ 594227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594241 : Nat.Prime 594241 := by norm_num
theorem hc1594241 : (K28Cubic.c1 : ZMod 594241) ≠ 0 := by decide
theorem hpExp594241 : ¬ 594241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594281 : Nat.Prime 594281 := by norm_num
theorem hc1594281 : (K28Cubic.c1 : ZMod 594281) ≠ 0 := by decide
theorem hpExp594281 : ¬ 594281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594283 : Nat.Prime 594283 := by norm_num
theorem hc1594283 : (K28Cubic.c1 : ZMod 594283) ≠ 0 := by decide
theorem hpExp594283 : ¬ 594283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594299 : Nat.Prime 594299 := by norm_num
theorem hc1594299 : (K28Cubic.c1 : ZMod 594299) ≠ 0 := by decide
theorem hpExp594299 : ¬ 594299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594313 : Nat.Prime 594313 := by norm_num
theorem hc1594313 : (K28Cubic.c1 : ZMod 594313) ≠ 0 := by decide
theorem hpExp594313 : ¬ 594313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594329 : Nat.Prime 594329 := by norm_num
theorem hc1594329 : (K28Cubic.c1 : ZMod 594329) ≠ 0 := by decide
theorem hpExp594329 : ¬ 594329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594359 : Nat.Prime 594359 := by norm_num
theorem hc1594359 : (K28Cubic.c1 : ZMod 594359) ≠ 0 := by decide
theorem hpExp594359 : ¬ 594359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594367 : Nat.Prime 594367 := by norm_num
theorem hc1594367 : (K28Cubic.c1 : ZMod 594367) ≠ 0 := by decide
theorem hpExp594367 : ¬ 594367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594397 : Nat.Prime 594397 := by norm_num
theorem hc1594397 : (K28Cubic.c1 : ZMod 594397) ≠ 0 := by decide
theorem hpExp594397 : ¬ 594397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594403 : Nat.Prime 594403 := by norm_num
theorem hc1594403 : (K28Cubic.c1 : ZMod 594403) ≠ 0 := by decide
theorem hpExp594403 : ¬ 594403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594421 : Nat.Prime 594421 := by norm_num
theorem hc1594421 : (K28Cubic.c1 : ZMod 594421) ≠ 0 := by decide
theorem hpExp594421 : ¬ 594421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594449 : Nat.Prime 594449 := by norm_num
theorem hc1594449 : (K28Cubic.c1 : ZMod 594449) ≠ 0 := by decide
theorem hpExp594449 : ¬ 594449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594457 : Nat.Prime 594457 := by norm_num
theorem hc1594457 : (K28Cubic.c1 : ZMod 594457) ≠ 0 := by decide
theorem hpExp594457 : ¬ 594457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594469 : Nat.Prime 594469 := by norm_num
theorem hc1594469 : (K28Cubic.c1 : ZMod 594469) ≠ 0 := by decide
theorem hpExp594469 : ¬ 594469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594499 : Nat.Prime 594499 := by norm_num
theorem hc1594499 : (K28Cubic.c1 : ZMod 594499) ≠ 0 := by decide
theorem hpExp594499 : ¬ 594499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594521 : Nat.Prime 594521 := by norm_num
theorem hc1594521 : (K28Cubic.c1 : ZMod 594521) ≠ 0 := by decide
theorem hpExp594521 : ¬ 594521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594533 : Nat.Prime 594533 := by norm_num
theorem hc1594533 : (K28Cubic.c1 : ZMod 594533) ≠ 0 := by decide
theorem hpExp594533 : ¬ 594533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594551 : Nat.Prime 594551 := by norm_num
theorem hc1594551 : (K28Cubic.c1 : ZMod 594551) ≠ 0 := by decide
theorem hpExp594551 : ¬ 594551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594563 : Nat.Prime 594563 := by norm_num
theorem hc1594563 : (K28Cubic.c1 : ZMod 594563) ≠ 0 := by decide
theorem hpExp594563 : ¬ 594563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594569 : Nat.Prime 594569 := by norm_num
theorem hc1594569 : (K28Cubic.c1 : ZMod 594569) ≠ 0 := by decide
theorem hpExp594569 : ¬ 594569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594571 : Nat.Prime 594571 := by norm_num
theorem hc1594571 : (K28Cubic.c1 : ZMod 594571) ≠ 0 := by decide
theorem hpExp594571 : ¬ 594571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594577 : Nat.Prime 594577 := by norm_num
theorem hc1594577 : (K28Cubic.c1 : ZMod 594577) ≠ 0 := by decide
theorem hpExp594577 : ¬ 594577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594637 : Nat.Prime 594637 := by norm_num
theorem hc1594637 : (K28Cubic.c1 : ZMod 594637) ≠ 0 := by decide
theorem hpExp594637 : ¬ 594637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594641 : Nat.Prime 594641 := by norm_num
theorem hc1594641 : (K28Cubic.c1 : ZMod 594641) ≠ 0 := by decide
theorem hpExp594641 : ¬ 594641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594653 : Nat.Prime 594653 := by norm_num
theorem hc1594653 : (K28Cubic.c1 : ZMod 594653) ≠ 0 := by decide
theorem hpExp594653 : ¬ 594653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594697 : Nat.Prime 594697 := by norm_num
theorem hc1594697 : (K28Cubic.c1 : ZMod 594697) ≠ 0 := by decide
theorem hpExp594697 : ¬ 594697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594709 : Nat.Prime 594709 := by norm_num
theorem hc1594709 : (K28Cubic.c1 : ZMod 594709) ≠ 0 := by decide
theorem hpExp594709 : ¬ 594709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594721 : Nat.Prime 594721 := by norm_num
theorem hc1594721 : (K28Cubic.c1 : ZMod 594721) ≠ 0 := by decide
theorem hpExp594721 : ¬ 594721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp594749 : Nat.Prime 594749 := by norm_num
theorem hc1594749 : (K28Cubic.c1 : ZMod 594749) ≠ 0 := by decide
theorem hpExp594749 : ¬ 594749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 594749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block48384

/-- Raw-root certificates 48384 through 48639; original columns are stored explicitly. -/
def cert48384 : Fin 256 → RootCert := ![
  { original := ⟨48401, by norm_num⟩, p := 591079, hp := Block48384.hp591079, r := 21128, t := 482874, hrt := by decide, hc1 := Block48384.hc1591079, hpExp := Block48384.hpExp591079, ht := by decide },
  { original := ⟨48402, by norm_num⟩, p := 591113, hp := Block48384.hp591113, r := 122647, t := 130160, hrt := by decide, hc1 := Block48384.hc1591113, hpExp := Block48384.hpExp591113, ht := by decide },
  { original := ⟨48403, by norm_num⟩, p := 591113, hp := Block48384.hp591113, r := 164168, t := 567684, hrt := by decide, hc1 := Block48384.hc1591113, hpExp := Block48384.hpExp591113, ht := by decide },
  { original := ⟨48404, by norm_num⟩, p := 591113, hp := Block48384.hp591113, r := 418416, t := 484382, hrt := by decide, hc1 := Block48384.hc1591113, hpExp := Block48384.hpExp591113, ht := by decide },
  { original := ⟨48405, by norm_num⟩, p := 591127, hp := Block48384.hp591127, r := 560214, t := 261555, hrt := by decide, hc1 := Block48384.hc1591127, hpExp := Block48384.hpExp591127, ht := by decide },
  { original := ⟨48406, by norm_num⟩, p := 591137, hp := Block48384.hp591137, r := 60573, t := 429014, hrt := by decide, hc1 := Block48384.hc1591137, hpExp := Block48384.hpExp591137, ht := by decide },
  { original := ⟨48407, by norm_num⟩, p := 591161, hp := Block48384.hp591161, r := 410972, t := 330785, hrt := by decide, hc1 := Block48384.hc1591161, hpExp := Block48384.hpExp591161, ht := by decide },
  { original := ⟨48408, by norm_num⟩, p := 591163, hp := Block48384.hp591163, r := 134085, t := 387845, hrt := by decide, hc1 := Block48384.hc1591163, hpExp := Block48384.hpExp591163, ht := by decide },
  { original := ⟨48409, by norm_num⟩, p := 591163, hp := Block48384.hp591163, r := 185449, t := 494301, hrt := by decide, hc1 := Block48384.hc1591163, hpExp := Block48384.hpExp591163, ht := by decide },
  { original := ⟨48410, by norm_num⟩, p := 591163, hp := Block48384.hp591163, r := 577108, t := 300180, hrt := by decide, hc1 := Block48384.hc1591163, hpExp := Block48384.hpExp591163, ht := by decide },
  { original := ⟨48411, by norm_num⟩, p := 591181, hp := Block48384.hp591181, r := 12621, t := 572007, hrt := by decide, hc1 := Block48384.hc1591181, hpExp := Block48384.hpExp591181, ht := by decide },
  { original := ⟨48412, by norm_num⟩, p := 591193, hp := Block48384.hp591193, r := 314434, t := 308041, hrt := by decide, hc1 := Block48384.hc1591193, hpExp := Block48384.hpExp591193, ht := by decide },
  { original := ⟨48413, by norm_num⟩, p := 591233, hp := Block48384.hp591233, r := 452106, t := 351424, hrt := by decide, hc1 := Block48384.hc1591233, hpExp := Block48384.hpExp591233, ht := by decide },
  { original := ⟨48414, by norm_num⟩, p := 591259, hp := Block48384.hp591259, r := 78355, t := 404648, hrt := by decide, hc1 := Block48384.hc1591259, hpExp := Block48384.hpExp591259, ht := by decide },
  { original := ⟨48415, by norm_num⟩, p := 591259, hp := Block48384.hp591259, r := 123826, t := 9470, hrt := by decide, hc1 := Block48384.hc1591259, hpExp := Block48384.hpExp591259, ht := by decide },
  { original := ⟨48416, by norm_num⟩, p := 591259, hp := Block48384.hp591259, r := 488578, t := 177141, hrt := by decide, hc1 := Block48384.hc1591259, hpExp := Block48384.hpExp591259, ht := by decide },
  { original := ⟨48417, by norm_num⟩, p := 591289, hp := Block48384.hp591289, r := 442405, t := 357703, hrt := by decide, hc1 := Block48384.hc1591289, hpExp := Block48384.hpExp591289, ht := by decide },
  { original := ⟨48418, by norm_num⟩, p := 591301, hp := Block48384.hp591301, r := 434602, t := 407430, hrt := by decide, hc1 := Block48384.hc1591301, hpExp := Block48384.hpExp591301, ht := by decide },
  { original := ⟨48419, by norm_num⟩, p := 591317, hp := Block48384.hp591317, r := 6371, t := 36319, hrt := by decide, hc1 := Block48384.hc1591317, hpExp := Block48384.hpExp591317, ht := by decide },
  { original := ⟨48420, by norm_num⟩, p := 591317, hp := Block48384.hp591317, r := 408940, t := 156589, hrt := by decide, hc1 := Block48384.hc1591317, hpExp := Block48384.hpExp591317, ht := by decide },
  { original := ⟨48421, by norm_num⟩, p := 591317, hp := Block48384.hp591317, r := 435348, t := 398409, hrt := by decide, hc1 := Block48384.hc1591317, hpExp := Block48384.hpExp591317, ht := by decide },
  { original := ⟨48422, by norm_num⟩, p := 591341, hp := Block48384.hp591341, r := 72714, t := 516453, hrt := by decide, hc1 := Block48384.hc1591341, hpExp := Block48384.hpExp591341, ht := by decide },
  { original := ⟨48423, by norm_num⟩, p := 591407, hp := Block48384.hp591407, r := 540640, t := 554590, hrt := by decide, hc1 := Block48384.hc1591407, hpExp := Block48384.hpExp591407, ht := by decide },
  { original := ⟨48424, by norm_num⟩, p := 591421, hp := Block48384.hp591421, r := 522699, t := 383972, hrt := by decide, hc1 := Block48384.hc1591421, hpExp := Block48384.hpExp591421, ht := by decide },
  { original := ⟨48425, by norm_num⟩, p := 591443, hp := Block48384.hp591443, r := 64096, t := 198745, hrt := by decide, hc1 := Block48384.hc1591443, hpExp := Block48384.hpExp591443, ht := by decide },
  { original := ⟨48426, by norm_num⟩, p := 591457, hp := Block48384.hp591457, r := 330355, t := 309831, hrt := by decide, hc1 := Block48384.hc1591457, hpExp := Block48384.hpExp591457, ht := by decide },
  { original := ⟨48427, by norm_num⟩, p := 591499, hp := Block48384.hp591499, r := 135164, t := 583837, hrt := by decide, hc1 := Block48384.hc1591499, hpExp := Block48384.hpExp591499, ht := by decide },
  { original := ⟨48428, by norm_num⟩, p := 591523, hp := Block48384.hp591523, r := 111704, t := 380266, hrt := by decide, hc1 := Block48384.hc1591523, hpExp := Block48384.hpExp591523, ht := by decide },
  { original := ⟨48429, by norm_num⟩, p := 591581, hp := Block48384.hp591581, r := 69101, t := 138106, hrt := by decide, hc1 := Block48384.hc1591581, hpExp := Block48384.hpExp591581, ht := by decide },
  { original := ⟨48430, by norm_num⟩, p := 591599, hp := Block48384.hp591599, r := 370645, t := 414500, hrt := by decide, hc1 := Block48384.hc1591599, hpExp := Block48384.hpExp591599, ht := by decide },
  { original := ⟨48431, by norm_num⟩, p := 591599, hp := Block48384.hp591599, r := 439809, t := 320332, hrt := by decide, hc1 := Block48384.hc1591599, hpExp := Block48384.hpExp591599, ht := by decide },
  { original := ⟨48432, by norm_num⟩, p := 591599, hp := Block48384.hp591599, r := 447194, t := 448366, hrt := by decide, hc1 := Block48384.hc1591599, hpExp := Block48384.hpExp591599, ht := by decide },
  { original := ⟨48433, by norm_num⟩, p := 591611, hp := Block48384.hp591611, r := 528173, t := 464351, hrt := by decide, hc1 := Block48384.hc1591611, hpExp := Block48384.hpExp591611, ht := by decide },
  { original := ⟨48434, by norm_num⟩, p := 591649, hp := Block48384.hp591649, r := 380544, t := 117740, hrt := by decide, hc1 := Block48384.hc1591649, hpExp := Block48384.hpExp591649, ht := by decide },
  { original := ⟨48435, by norm_num⟩, p := 591653, hp := Block48384.hp591653, r := 458411, t := 587767, hrt := by decide, hc1 := Block48384.hc1591653, hpExp := Block48384.hpExp591653, ht := by decide },
  { original := ⟨48436, by norm_num⟩, p := 591659, hp := Block48384.hp591659, r := 325735, t := 410433, hrt := by decide, hc1 := Block48384.hc1591659, hpExp := Block48384.hpExp591659, ht := by decide },
  { original := ⟨48437, by norm_num⟩, p := 591673, hp := Block48384.hp591673, r := 512294, t := 337754, hrt := by decide, hc1 := Block48384.hc1591673, hpExp := Block48384.hpExp591673, ht := by decide },
  { original := ⟨48438, by norm_num⟩, p := 591709, hp := Block48384.hp591709, r := 158139, t := 521482, hrt := by decide, hc1 := Block48384.hc1591709, hpExp := Block48384.hpExp591709, ht := by decide },
  { original := ⟨48439, by norm_num⟩, p := 591751, hp := Block48384.hp591751, r := 129545, t := 377004, hrt := by decide, hc1 := Block48384.hc1591751, hpExp := Block48384.hpExp591751, ht := by decide },
  { original := ⟨48440, by norm_num⟩, p := 591751, hp := Block48384.hp591751, r := 317575, t := 58890, hrt := by decide, hc1 := Block48384.hc1591751, hpExp := Block48384.hpExp591751, ht := by decide },
  { original := ⟨48441, by norm_num⟩, p := 591751, hp := Block48384.hp591751, r := 454601, t := 155857, hrt := by decide, hc1 := Block48384.hc1591751, hpExp := Block48384.hpExp591751, ht := by decide },
  { original := ⟨48442, by norm_num⟩, p := 591779, hp := Block48384.hp591779, r := 257546, t := 93919, hrt := by decide, hc1 := Block48384.hc1591779, hpExp := Block48384.hpExp591779, ht := by decide },
  { original := ⟨48443, by norm_num⟩, p := 591827, hp := Block48384.hp591827, r := 270085, t := 171379, hrt := by decide, hc1 := Block48384.hc1591827, hpExp := Block48384.hpExp591827, ht := by decide },
  { original := ⟨48444, by norm_num⟩, p := 591841, hp := Block48384.hp591841, r := 410008, t := 225219, hrt := by decide, hc1 := Block48384.hc1591841, hpExp := Block48384.hpExp591841, ht := by decide },
  { original := ⟨48445, by norm_num⟩, p := 591847, hp := Block48384.hp591847, r := 571590, t := 233991, hrt := by decide, hc1 := Block48384.hc1591847, hpExp := Block48384.hpExp591847, ht := by decide },
  { original := ⟨48446, by norm_num⟩, p := 591887, hp := Block48384.hp591887, r := 383280, t := 315570, hrt := by decide, hc1 := Block48384.hc1591887, hpExp := Block48384.hpExp591887, ht := by decide },
  { original := ⟨48447, by norm_num⟩, p := 591893, hp := Block48384.hp591893, r := 580578, t := 494631, hrt := by decide, hc1 := Block48384.hc1591893, hpExp := Block48384.hpExp591893, ht := by decide },
  { original := ⟨48448, by norm_num⟩, p := 591959, hp := Block48384.hp591959, r := 5762, t := 373480, hrt := by decide, hc1 := Block48384.hc1591959, hpExp := Block48384.hpExp591959, ht := by decide },
  { original := ⟨48449, by norm_num⟩, p := 591959, hp := Block48384.hp591959, r := 272487, t := 260485, hrt := by decide, hc1 := Block48384.hc1591959, hpExp := Block48384.hpExp591959, ht := by decide },
  { original := ⟨48450, by norm_num⟩, p := 591959, hp := Block48384.hp591959, r := 274302, t := 549953, hrt := by decide, hc1 := Block48384.hc1591959, hpExp := Block48384.hpExp591959, ht := by decide },
  { original := ⟨48451, by norm_num⟩, p := 592019, hp := Block48384.hp592019, r := 253901, t := 19040, hrt := by decide, hc1 := Block48384.hc1592019, hpExp := Block48384.hpExp592019, ht := by decide },
  { original := ⟨48452, by norm_num⟩, p := 592027, hp := Block48384.hp592027, r := 530570, t := 47801, hrt := by decide, hc1 := Block48384.hc1592027, hpExp := Block48384.hpExp592027, ht := by decide },
  { original := ⟨48453, by norm_num⟩, p := 592049, hp := Block48384.hp592049, r := 151594, t := 260411, hrt := by decide, hc1 := Block48384.hc1592049, hpExp := Block48384.hpExp592049, ht := by decide },
  { original := ⟨48454, by norm_num⟩, p := 592061, hp := Block48384.hp592061, r := 42307, t := 379730, hrt := by decide, hc1 := Block48384.hc1592061, hpExp := Block48384.hpExp592061, ht := by decide },
  { original := ⟨48455, by norm_num⟩, p := 592061, hp := Block48384.hp592061, r := 106977, t := 186812, hrt := by decide, hc1 := Block48384.hc1592061, hpExp := Block48384.hpExp592061, ht := by decide },
  { original := ⟨48456, by norm_num⟩, p := 592061, hp := Block48384.hp592061, r := 503697, t := 25519, hrt := by decide, hc1 := Block48384.hc1592061, hpExp := Block48384.hpExp592061, ht := by decide },
  { original := ⟨48457, by norm_num⟩, p := 592099, hp := Block48384.hp592099, r := 474779, t := 580049, hrt := by decide, hc1 := Block48384.hc1592099, hpExp := Block48384.hpExp592099, ht := by decide },
  { original := ⟨48458, by norm_num⟩, p := 592129, hp := Block48384.hp592129, r := 18439, t := 563546, hrt := by decide, hc1 := Block48384.hc1592129, hpExp := Block48384.hpExp592129, ht := by decide },
  { original := ⟨48459, by norm_num⟩, p := 592129, hp := Block48384.hp592129, r := 250737, t := 100690, hrt := by decide, hc1 := Block48384.hc1592129, hpExp := Block48384.hpExp592129, ht := by decide },
  { original := ⟨48460, by norm_num⟩, p := 592129, hp := Block48384.hp592129, r := 316027, t := 520022, hrt := by decide, hc1 := Block48384.hc1592129, hpExp := Block48384.hpExp592129, ht := by decide },
  { original := ⟨48461, by norm_num⟩, p := 592139, hp := Block48384.hp592139, r := 390581, t := 582731, hrt := by decide, hc1 := Block48384.hc1592139, hpExp := Block48384.hpExp592139, ht := by decide },
  { original := ⟨48462, by norm_num⟩, p := 592157, hp := Block48384.hp592157, r := 70089, t := 278444, hrt := by decide, hc1 := Block48384.hc1592157, hpExp := Block48384.hpExp592157, ht := by decide },
  { original := ⟨48463, by norm_num⟩, p := 592157, hp := Block48384.hp592157, r := 370407, t := 81532, hrt := by decide, hc1 := Block48384.hc1592157, hpExp := Block48384.hpExp592157, ht := by decide },
  { original := ⟨48464, by norm_num⟩, p := 592157, hp := Block48384.hp592157, r := 372148, t := 232181, hrt := by decide, hc1 := Block48384.hc1592157, hpExp := Block48384.hpExp592157, ht := by decide },
  { original := ⟨48465, by norm_num⟩, p := 592199, hp := Block48384.hp592199, r := 272698, t := 27943, hrt := by decide, hc1 := Block48384.hc1592199, hpExp := Block48384.hpExp592199, ht := by decide },
  { original := ⟨48466, by norm_num⟩, p := 592217, hp := Block48384.hp592217, r := 376484, t := 184980, hrt := by decide, hc1 := Block48384.hc1592217, hpExp := Block48384.hpExp592217, ht := by decide },
  { original := ⟨48467, by norm_num⟩, p := 592219, hp := Block48384.hp592219, r := 88259, t := 467739, hrt := by decide, hc1 := Block48384.hc1592219, hpExp := Block48384.hpExp592219, ht := by decide },
  { original := ⟨48468, by norm_num⟩, p := 592223, hp := Block48384.hp592223, r := 481653, t := 99057, hrt := by decide, hc1 := Block48384.hc1592223, hpExp := Block48384.hpExp592223, ht := by decide },
  { original := ⟨48469, by norm_num⟩, p := 592237, hp := Block48384.hp592237, r := 138041, t := 470094, hrt := by decide, hc1 := Block48384.hc1592237, hpExp := Block48384.hpExp592237, ht := by decide },
  { original := ⟨48470, by norm_num⟩, p := 592261, hp := Block48384.hp592261, r := 226206, t := 224439, hrt := by decide, hc1 := Block48384.hc1592261, hpExp := Block48384.hpExp592261, ht := by decide },
  { original := ⟨48471, by norm_num⟩, p := 592261, hp := Block48384.hp592261, r := 322301, t := 364826, hrt := by decide, hc1 := Block48384.hc1592261, hpExp := Block48384.hpExp592261, ht := by decide },
  { original := ⟨48472, by norm_num⟩, p := 592261, hp := Block48384.hp592261, r := 591854, t := 2996, hrt := by decide, hc1 := Block48384.hc1592261, hpExp := Block48384.hpExp592261, ht := by decide },
  { original := ⟨48473, by norm_num⟩, p := 592289, hp := Block48384.hp592289, r := 205851, t := 278711, hrt := by decide, hc1 := Block48384.hc1592289, hpExp := Block48384.hpExp592289, ht := by decide },
  { original := ⟨48474, by norm_num⟩, p := 592289, hp := Block48384.hp592289, r := 206596, t := 176609, hrt := by decide, hc1 := Block48384.hc1592289, hpExp := Block48384.hpExp592289, ht := by decide },
  { original := ⟨48475, by norm_num⟩, p := 592289, hp := Block48384.hp592289, r := 305165, t := 136969, hrt := by decide, hc1 := Block48384.hc1592289, hpExp := Block48384.hpExp592289, ht := by decide },
  { original := ⟨48476, by norm_num⟩, p := 592303, hp := Block48384.hp592303, r := 5372, t := 286753, hrt := by decide, hc1 := Block48384.hc1592303, hpExp := Block48384.hpExp592303, ht := by decide },
  { original := ⟨48477, by norm_num⟩, p := 592321, hp := Block48384.hp592321, r := 583010, t := 298713, hrt := by decide, hc1 := Block48384.hc1592321, hpExp := Block48384.hpExp592321, ht := by decide },
  { original := ⟨48478, by norm_num⟩, p := 592337, hp := Block48384.hp592337, r := 84680, t := 255331, hrt := by decide, hc1 := Block48384.hc1592337, hpExp := Block48384.hpExp592337, ht := by decide },
  { original := ⟨48479, by norm_num⟩, p := 592343, hp := Block48384.hp592343, r := 344348, t := 524483, hrt := by decide, hc1 := Block48384.hc1592343, hpExp := Block48384.hpExp592343, ht := by decide },
  { original := ⟨48480, by norm_num⟩, p := 592351, hp := Block48384.hp592351, r := 26783, t := 178380, hrt := by decide, hc1 := Block48384.hc1592351, hpExp := Block48384.hpExp592351, ht := by decide },
  { original := ⟨48481, by norm_num⟩, p := 592357, hp := Block48384.hp592357, r := 327724, t := 296804, hrt := by decide, hc1 := Block48384.hc1592357, hpExp := Block48384.hpExp592357, ht := by decide },
  { original := ⟨48482, by norm_num⟩, p := 592367, hp := Block48384.hp592367, r := 51842, t := 364279, hrt := by decide, hc1 := Block48384.hc1592367, hpExp := Block48384.hpExp592367, ht := by decide },
  { original := ⟨48483, by norm_num⟩, p := 592387, hp := Block48384.hp592387, r := 248219, t := 120433, hrt := by decide, hc1 := Block48384.hc1592387, hpExp := Block48384.hpExp592387, ht := by decide },
  { original := ⟨48484, by norm_num⟩, p := 592387, hp := Block48384.hp592387, r := 535517, t := 395150, hrt := by decide, hc1 := Block48384.hc1592387, hpExp := Block48384.hpExp592387, ht := by decide },
  { original := ⟨48485, by norm_num⟩, p := 592387, hp := Block48384.hp592387, r := 585845, t := 76804, hrt := by decide, hc1 := Block48384.hc1592387, hpExp := Block48384.hpExp592387, ht := by decide },
  { original := ⟨48486, by norm_num⟩, p := 592391, hp := Block48384.hp592391, r := 243181, t := 428889, hrt := by decide, hc1 := Block48384.hc1592391, hpExp := Block48384.hpExp592391, ht := by decide },
  { original := ⟨48487, by norm_num⟩, p := 592429, hp := Block48384.hp592429, r := 183826, t := 208467, hrt := by decide, hc1 := Block48384.hc1592429, hpExp := Block48384.hpExp592429, ht := by decide },
  { original := ⟨48488, by norm_num⟩, p := 592429, hp := Block48384.hp592429, r := 296542, t := 428853, hrt := by decide, hc1 := Block48384.hc1592429, hpExp := Block48384.hpExp592429, ht := by decide },
  { original := ⟨48489, by norm_num⟩, p := 592429, hp := Block48384.hp592429, r := 577515, t := 547538, hrt := by decide, hc1 := Block48384.hc1592429, hpExp := Block48384.hpExp592429, ht := by decide },
  { original := ⟨48490, by norm_num⟩, p := 592451, hp := Block48384.hp592451, r := 3043, t := 87748, hrt := by decide, hc1 := Block48384.hc1592451, hpExp := Block48384.hpExp592451, ht := by decide },
  { original := ⟨48491, by norm_num⟩, p := 592463, hp := Block48384.hp592463, r := 252699, t := 348788, hrt := by decide, hc1 := Block48384.hc1592463, hpExp := Block48384.hpExp592463, ht := by decide },
  { original := ⟨48492, by norm_num⟩, p := 592483, hp := Block48384.hp592483, r := 254581, t := 423653, hrt := by decide, hc1 := Block48384.hc1592483, hpExp := Block48384.hpExp592483, ht := by decide },
  { original := ⟨48493, by norm_num⟩, p := 592489, hp := Block48384.hp592489, r := 32452, t := 557892, hrt := by decide, hc1 := Block48384.hc1592489, hpExp := Block48384.hpExp592489, ht := by decide },
  { original := ⟨48494, by norm_num⟩, p := 592507, hp := Block48384.hp592507, r := 268834, t := 326605, hrt := by decide, hc1 := Block48384.hc1592507, hpExp := Block48384.hpExp592507, ht := by decide },
  { original := ⟨48495, by norm_num⟩, p := 592507, hp := Block48384.hp592507, r := 286921, t := 429248, hrt := by decide, hc1 := Block48384.hc1592507, hpExp := Block48384.hpExp592507, ht := by decide },
  { original := ⟨48496, by norm_num⟩, p := 592507, hp := Block48384.hp592507, r := 555379, t := 429161, hrt := by decide, hc1 := Block48384.hc1592507, hpExp := Block48384.hpExp592507, ht := by decide },
  { original := ⟨48497, by norm_num⟩, p := 592517, hp := Block48384.hp592517, r := 40344, t := 180247, hrt := by decide, hc1 := Block48384.hc1592517, hpExp := Block48384.hpExp592517, ht := by decide },
  { original := ⟨48498, by norm_num⟩, p := 592547, hp := Block48384.hp592547, r := 455621, t := 290064, hrt := by decide, hc1 := Block48384.hc1592547, hpExp := Block48384.hpExp592547, ht := by decide },
  { original := ⟨48499, by norm_num⟩, p := 592577, hp := Block48384.hp592577, r := 348667, t := 241591, hrt := by decide, hc1 := Block48384.hc1592577, hpExp := Block48384.hpExp592577, ht := by decide },
  { original := ⟨48500, by norm_num⟩, p := 592597, hp := Block48384.hp592597, r := 372973, t := 166020, hrt := by decide, hc1 := Block48384.hc1592597, hpExp := Block48384.hpExp592597, ht := by decide },
  { original := ⟨48501, by norm_num⟩, p := 592601, hp := Block48384.hp592601, r := 352881, t := 312019, hrt := by decide, hc1 := Block48384.hc1592601, hpExp := Block48384.hpExp592601, ht := by decide },
  { original := ⟨48502, by norm_num⟩, p := 592621, hp := Block48384.hp592621, r := 418634, t := 81194, hrt := by decide, hc1 := Block48384.hc1592621, hpExp := Block48384.hpExp592621, ht := by decide },
  { original := ⟨48503, by norm_num⟩, p := 592621, hp := Block48384.hp592621, r := 552601, t := 476039, hrt := by decide, hc1 := Block48384.hc1592621, hpExp := Block48384.hpExp592621, ht := by decide },
  { original := ⟨48504, by norm_num⟩, p := 592621, hp := Block48384.hp592621, r := 586700, t := 35388, hrt := by decide, hc1 := Block48384.hc1592621, hpExp := Block48384.hpExp592621, ht := by decide },
  { original := ⟨48505, by norm_num⟩, p := 592643, hp := Block48384.hp592643, r := 347055, t := 113675, hrt := by decide, hc1 := Block48384.hc1592643, hpExp := Block48384.hpExp592643, ht := by decide },
  { original := ⟨48506, by norm_num⟩, p := 592649, hp := Block48384.hp592649, r := 103852, t := 169642, hrt := by decide, hc1 := Block48384.hc1592649, hpExp := Block48384.hpExp592649, ht := by decide },
  { original := ⟨48507, by norm_num⟩, p := 592663, hp := Block48384.hp592663, r := 270757, t := 363444, hrt := by decide, hc1 := Block48384.hc1592663, hpExp := Block48384.hpExp592663, ht := by decide },
  { original := ⟨48508, by norm_num⟩, p := 592663, hp := Block48384.hp592663, r := 386440, t := 426674, hrt := by decide, hc1 := Block48384.hc1592663, hpExp := Block48384.hpExp592663, ht := by decide },
  { original := ⟨48509, by norm_num⟩, p := 592663, hp := Block48384.hp592663, r := 390790, t := 395208, hrt := by decide, hc1 := Block48384.hc1592663, hpExp := Block48384.hpExp592663, ht := by decide },
  { original := ⟨48510, by norm_num⟩, p := 592681, hp := Block48384.hp592681, r := 192877, t := 449024, hrt := by decide, hc1 := Block48384.hc1592681, hpExp := Block48384.hpExp592681, ht := by decide },
  { original := ⟨48511, by norm_num⟩, p := 592723, hp := Block48384.hp592723, r := 62284, t := 258518, hrt := by decide, hc1 := Block48384.hc1592723, hpExp := Block48384.hpExp592723, ht := by decide },
  { original := ⟨48512, by norm_num⟩, p := 592723, hp := Block48384.hp592723, r := 280595, t := 32732, hrt := by decide, hc1 := Block48384.hc1592723, hpExp := Block48384.hpExp592723, ht := by decide },
  { original := ⟨48513, by norm_num⟩, p := 592723, hp := Block48384.hp592723, r := 486099, t := 301473, hrt := by decide, hc1 := Block48384.hc1592723, hpExp := Block48384.hpExp592723, ht := by decide },
  { original := ⟨48514, by norm_num⟩, p := 592727, hp := Block48384.hp592727, r := 29815, t := 177539, hrt := by decide, hc1 := Block48384.hc1592727, hpExp := Block48384.hpExp592727, ht := by decide },
  { original := ⟨48515, by norm_num⟩, p := 592741, hp := Block48384.hp592741, r := 486062, t := 269311, hrt := by decide, hc1 := Block48384.hc1592741, hpExp := Block48384.hpExp592741, ht := by decide },
  { original := ⟨48516, by norm_num⟩, p := 592747, hp := Block48384.hp592747, r := 183890, t := 112558, hrt := by decide, hc1 := Block48384.hc1592747, hpExp := Block48384.hpExp592747, ht := by decide },
  { original := ⟨48517, by norm_num⟩, p := 592759, hp := Block48384.hp592759, r := 178202, t := 344291, hrt := by decide, hc1 := Block48384.hc1592759, hpExp := Block48384.hpExp592759, ht := by decide },
  { original := ⟨48518, by norm_num⟩, p := 592759, hp := Block48384.hp592759, r := 318490, t := 111451, hrt := by decide, hc1 := Block48384.hc1592759, hpExp := Block48384.hpExp592759, ht := by decide },
  { original := ⟨48519, by norm_num⟩, p := 592759, hp := Block48384.hp592759, r := 437483, t := 137017, hrt := by decide, hc1 := Block48384.hc1592759, hpExp := Block48384.hpExp592759, ht := by decide },
  { original := ⟨48520, by norm_num⟩, p := 592793, hp := Block48384.hp592793, r := 124393, t := 307886, hrt := by decide, hc1 := Block48384.hc1592793, hpExp := Block48384.hpExp592793, ht := by decide },
  { original := ⟨48521, by norm_num⟩, p := 592793, hp := Block48384.hp592793, r := 270071, t := 387541, hrt := by decide, hc1 := Block48384.hc1592793, hpExp := Block48384.hpExp592793, ht := by decide },
  { original := ⟨48522, by norm_num⟩, p := 592793, hp := Block48384.hp592793, r := 298836, t := 490159, hrt := by decide, hc1 := Block48384.hc1592793, hpExp := Block48384.hpExp592793, ht := by decide },
  { original := ⟨48523, by norm_num⟩, p := 592843, hp := Block48384.hp592843, r := 396417, t := 66079, hrt := by decide, hc1 := Block48384.hc1592843, hpExp := Block48384.hpExp592843, ht := by decide },
  { original := ⟨48524, by norm_num⟩, p := 592849, hp := Block48384.hp592849, r := 6838, t := 409052, hrt := by decide, hc1 := Block48384.hc1592849, hpExp := Block48384.hpExp592849, ht := by decide },
  { original := ⟨48525, by norm_num⟩, p := 592861, hp := Block48384.hp592861, r := 317427, t := 402396, hrt := by decide, hc1 := Block48384.hc1592861, hpExp := Block48384.hpExp592861, ht := by decide },
  { original := ⟨48526, by norm_num⟩, p := 592873, hp := Block48384.hp592873, r := 353680, t := 33642, hrt := by decide, hc1 := Block48384.hc1592873, hpExp := Block48384.hpExp592873, ht := by decide },
  { original := ⟨48527, by norm_num⟩, p := 592873, hp := Block48384.hp592873, r := 497420, t := 99897, hrt := by decide, hc1 := Block48384.hc1592873, hpExp := Block48384.hpExp592873, ht := by decide },
  { original := ⟨48528, by norm_num⟩, p := 592873, hp := Block48384.hp592873, r := 542513, t := 459334, hrt := by decide, hc1 := Block48384.hc1592873, hpExp := Block48384.hpExp592873, ht := by decide },
  { original := ⟨48529, by norm_num⟩, p := 592877, hp := Block48384.hp592877, r := 210071, t := 29023, hrt := by decide, hc1 := Block48384.hc1592877, hpExp := Block48384.hpExp592877, ht := by decide },
  { original := ⟨48530, by norm_num⟩, p := 592919, hp := Block48384.hp592919, r := 349758, t := 573196, hrt := by decide, hc1 := Block48384.hc1592919, hpExp := Block48384.hpExp592919, ht := by decide },
  { original := ⟨48531, by norm_num⟩, p := 592939, hp := Block48384.hp592939, r := 223991, t := 429050, hrt := by decide, hc1 := Block48384.hc1592939, hpExp := Block48384.hpExp592939, ht := by decide },
  { original := ⟨48532, by norm_num⟩, p := 592987, hp := Block48384.hp592987, r := 173780, t := 270676, hrt := by decide, hc1 := Block48384.hc1592987, hpExp := Block48384.hpExp592987, ht := by decide },
  { original := ⟨48533, by norm_num⟩, p := 592993, hp := Block48384.hp592993, r := 466729, t := 175353, hrt := by decide, hc1 := Block48384.hc1592993, hpExp := Block48384.hpExp592993, ht := by decide },
  { original := ⟨48534, by norm_num⟩, p := 593003, hp := Block48384.hp593003, r := 101143, t := 171307, hrt := by decide, hc1 := Block48384.hc1593003, hpExp := Block48384.hpExp593003, ht := by decide },
  { original := ⟨48535, by norm_num⟩, p := 593029, hp := Block48384.hp593029, r := 325069, t := 579569, hrt := by decide, hc1 := Block48384.hc1593029, hpExp := Block48384.hpExp593029, ht := by decide },
  { original := ⟨48536, by norm_num⟩, p := 593029, hp := Block48384.hp593029, r := 501657, t := 446890, hrt := by decide, hc1 := Block48384.hc1593029, hpExp := Block48384.hpExp593029, ht := by decide },
  { original := ⟨48537, by norm_num⟩, p := 593029, hp := Block48384.hp593029, r := 531807, t := 159599, hrt := by decide, hc1 := Block48384.hc1593029, hpExp := Block48384.hpExp593029, ht := by decide },
  { original := ⟨48538, by norm_num⟩, p := 593041, hp := Block48384.hp593041, r := 357855, t := 266068, hrt := by decide, hc1 := Block48384.hc1593041, hpExp := Block48384.hpExp593041, ht := by decide },
  { original := ⟨48539, by norm_num⟩, p := 593051, hp := Block48384.hp593051, r := 200502, t := 148781, hrt := by decide, hc1 := Block48384.hc1593051, hpExp := Block48384.hpExp593051, ht := by decide },
  { original := ⟨48540, by norm_num⟩, p := 593051, hp := Block48384.hp593051, r := 359834, t := 355539, hrt := by decide, hc1 := Block48384.hc1593051, hpExp := Block48384.hpExp593051, ht := by decide },
  { original := ⟨48541, by norm_num⟩, p := 593051, hp := Block48384.hp593051, r := 463381, t := 88731, hrt := by decide, hc1 := Block48384.hc1593051, hpExp := Block48384.hpExp593051, ht := by decide },
  { original := ⟨48542, by norm_num⟩, p := 593059, hp := Block48384.hp593059, r := 250367, t := 289587, hrt := by decide, hc1 := Block48384.hc1593059, hpExp := Block48384.hpExp593059, ht := by decide },
  { original := ⟨48543, by norm_num⟩, p := 593071, hp := Block48384.hp593071, r := 77578, t := 528068, hrt := by decide, hc1 := Block48384.hc1593071, hpExp := Block48384.hpExp593071, ht := by decide },
  { original := ⟨48544, by norm_num⟩, p := 593081, hp := Block48384.hp593081, r := 75192, t := 590638, hrt := by decide, hc1 := Block48384.hc1593081, hpExp := Block48384.hpExp593081, ht := by decide },
  { original := ⟨48545, by norm_num⟩, p := 593119, hp := Block48384.hp593119, r := 310159, t := 70428, hrt := by decide, hc1 := Block48384.hc1593119, hpExp := Block48384.hpExp593119, ht := by decide },
  { original := ⟨48546, by norm_num⟩, p := 593141, hp := Block48384.hp593141, r := 279046, t := 534641, hrt := by decide, hc1 := Block48384.hc1593141, hpExp := Block48384.hpExp593141, ht := by decide },
  { original := ⟨48547, by norm_num⟩, p := 593141, hp := Block48384.hp593141, r := 294996, t := 461899, hrt := by decide, hc1 := Block48384.hc1593141, hpExp := Block48384.hpExp593141, ht := by decide },
  { original := ⟨48548, by norm_num⟩, p := 593141, hp := Block48384.hp593141, r := 425057, t := 189742, hrt := by decide, hc1 := Block48384.hc1593141, hpExp := Block48384.hpExp593141, ht := by decide },
  { original := ⟨48549, by norm_num⟩, p := 593143, hp := Block48384.hp593143, r := 208602, t := 56546, hrt := by decide, hc1 := Block48384.hc1593143, hpExp := Block48384.hpExp593143, ht := by decide },
  { original := ⟨48550, by norm_num⟩, p := 593149, hp := Block48384.hp593149, r := 496683, t := 459009, hrt := by decide, hc1 := Block48384.hc1593149, hpExp := Block48384.hpExp593149, ht := by decide },
  { original := ⟨48551, by norm_num⟩, p := 593179, hp := Block48384.hp593179, r := 95205, t := 514506, hrt := by decide, hc1 := Block48384.hc1593179, hpExp := Block48384.hpExp593179, ht := by decide },
  { original := ⟨48552, by norm_num⟩, p := 593183, hp := Block48384.hp593183, r := 27672, t := 212457, hrt := by decide, hc1 := Block48384.hc1593183, hpExp := Block48384.hpExp593183, ht := by decide },
  { original := ⟨48553, by norm_num⟩, p := 593207, hp := Block48384.hp593207, r := 11521, t := 191450, hrt := by decide, hc1 := Block48384.hc1593207, hpExp := Block48384.hpExp593207, ht := by decide },
  { original := ⟨48554, by norm_num⟩, p := 593209, hp := Block48384.hp593209, r := 529643, t := 254104, hrt := by decide, hc1 := Block48384.hc1593209, hpExp := Block48384.hpExp593209, ht := by decide },
  { original := ⟨48555, by norm_num⟩, p := 593213, hp := Block48384.hp593213, r := 11812, t := 579161, hrt := by decide, hc1 := Block48384.hc1593213, hpExp := Block48384.hpExp593213, ht := by decide },
  { original := ⟨48556, by norm_num⟩, p := 593227, hp := Block48384.hp593227, r := 276735, t := 577131, hrt := by decide, hc1 := Block48384.hc1593227, hpExp := Block48384.hpExp593227, ht := by decide },
  { original := ⟨48557, by norm_num⟩, p := 593231, hp := Block48384.hp593231, r := 573371, t := 387399, hrt := by decide, hc1 := Block48384.hc1593231, hpExp := Block48384.hpExp593231, ht := by decide },
  { original := ⟨48558, by norm_num⟩, p := 593233, hp := Block48384.hp593233, r := 289201, t := 515968, hrt := by decide, hc1 := Block48384.hc1593233, hpExp := Block48384.hpExp593233, ht := by decide },
  { original := ⟨48559, by norm_num⟩, p := 593261, hp := Block48384.hp593261, r := 152816, t := 14269, hrt := by decide, hc1 := Block48384.hc1593261, hpExp := Block48384.hpExp593261, ht := by decide },
  { original := ⟨48560, by norm_num⟩, p := 593261, hp := Block48384.hp593261, r := 443324, t := 19699, hrt := by decide, hc1 := Block48384.hc1593261, hpExp := Block48384.hpExp593261, ht := by decide },
  { original := ⟨48561, by norm_num⟩, p := 593261, hp := Block48384.hp593261, r := 470239, t := 559293, hrt := by decide, hc1 := Block48384.hc1593261, hpExp := Block48384.hpExp593261, ht := by decide },
  { original := ⟨48562, by norm_num⟩, p := 593273, hp := Block48384.hp593273, r := 52425, t := 420133, hrt := by decide, hc1 := Block48384.hc1593273, hpExp := Block48384.hpExp593273, ht := by decide },
  { original := ⟨48563, by norm_num⟩, p := 593293, hp := Block48384.hp593293, r := 554312, t := 362727, hrt := by decide, hc1 := Block48384.hc1593293, hpExp := Block48384.hpExp593293, ht := by decide },
  { original := ⟨48564, by norm_num⟩, p := 593297, hp := Block48384.hp593297, r := 578363, t := 420788, hrt := by decide, hc1 := Block48384.hc1593297, hpExp := Block48384.hpExp593297, ht := by decide },
  { original := ⟨48565, by norm_num⟩, p := 593321, hp := Block48384.hp593321, r := 85405, t := 191333, hrt := by decide, hc1 := Block48384.hc1593321, hpExp := Block48384.hpExp593321, ht := by decide },
  { original := ⟨48566, by norm_num⟩, p := 593323, hp := Block48384.hp593323, r := 20039, t := 406199, hrt := by decide, hc1 := Block48384.hc1593323, hpExp := Block48384.hpExp593323, ht := by decide },
  { original := ⟨48567, by norm_num⟩, p := 593387, hp := Block48384.hp593387, r := 66707, t := 37318, hrt := by decide, hc1 := Block48384.hc1593387, hpExp := Block48384.hpExp593387, ht := by decide },
  { original := ⟨48568, by norm_num⟩, p := 593387, hp := Block48384.hp593387, r := 78626, t := 591800, hrt := by decide, hc1 := Block48384.hc1593387, hpExp := Block48384.hpExp593387, ht := by decide },
  { original := ⟨48569, by norm_num⟩, p := 593387, hp := Block48384.hp593387, r := 504892, t := 557656, hrt := by decide, hc1 := Block48384.hc1593387, hpExp := Block48384.hpExp593387, ht := by decide },
  { original := ⟨48570, by norm_num⟩, p := 593399, hp := Block48384.hp593399, r := 464424, t := 55848, hrt := by decide, hc1 := Block48384.hc1593399, hpExp := Block48384.hpExp593399, ht := by decide },
  { original := ⟨48571, by norm_num⟩, p := 593429, hp := Block48384.hp593429, r := 484452, t := 18907, hrt := by decide, hc1 := Block48384.hc1593429, hpExp := Block48384.hpExp593429, ht := by decide },
  { original := ⟨48572, by norm_num⟩, p := 593449, hp := Block48384.hp593449, r := 409393, t := 350493, hrt := by decide, hc1 := Block48384.hc1593449, hpExp := Block48384.hpExp593449, ht := by decide },
  { original := ⟨48573, by norm_num⟩, p := 593473, hp := Block48384.hp593473, r := 7050, t := 518644, hrt := by decide, hc1 := Block48384.hc1593473, hpExp := Block48384.hpExp593473, ht := by decide },
  { original := ⟨48574, by norm_num⟩, p := 593473, hp := Block48384.hp593473, r := 142592, t := 437619, hrt := by decide, hc1 := Block48384.hc1593473, hpExp := Block48384.hpExp593473, ht := by decide },
  { original := ⟨48575, by norm_num⟩, p := 593473, hp := Block48384.hp593473, r := 201501, t := 230683, hrt := by decide, hc1 := Block48384.hc1593473, hpExp := Block48384.hpExp593473, ht := by decide },
  { original := ⟨48576, by norm_num⟩, p := 593491, hp := Block48384.hp593491, r := 32684, t := 297089, hrt := by decide, hc1 := Block48384.hc1593491, hpExp := Block48384.hpExp593491, ht := by decide },
  { original := ⟨48577, by norm_num⟩, p := 593491, hp := Block48384.hp593491, r := 169296, t := 155795, hrt := by decide, hc1 := Block48384.hc1593491, hpExp := Block48384.hpExp593491, ht := by decide },
  { original := ⟨48578, by norm_num⟩, p := 593491, hp := Block48384.hp593491, r := 294636, t := 140607, hrt := by decide, hc1 := Block48384.hc1593491, hpExp := Block48384.hpExp593491, ht := by decide },
  { original := ⟨48579, by norm_num⟩, p := 593497, hp := Block48384.hp593497, r := 150419, t := 557602, hrt := by decide, hc1 := Block48384.hc1593497, hpExp := Block48384.hpExp593497, ht := by decide },
  { original := ⟨48580, by norm_num⟩, p := 593513, hp := Block48384.hp593513, r := 302460, t := 246829, hrt := by decide, hc1 := Block48384.hc1593513, hpExp := Block48384.hpExp593513, ht := by decide },
  { original := ⟨48581, by norm_num⟩, p := 593519, hp := Block48384.hp593519, r := 284677, t := 449978, hrt := by decide, hc1 := Block48384.hc1593519, hpExp := Block48384.hpExp593519, ht := by decide },
  { original := ⟨48582, by norm_num⟩, p := 593519, hp := Block48384.hp593519, r := 504892, t := 397096, hrt := by decide, hc1 := Block48384.hc1593519, hpExp := Block48384.hpExp593519, ht := by decide },
  { original := ⟨48583, by norm_num⟩, p := 593519, hp := Block48384.hp593519, r := 509649, t := 339964, hrt := by decide, hc1 := Block48384.hc1593519, hpExp := Block48384.hpExp593519, ht := by decide },
  { original := ⟨48584, by norm_num⟩, p := 593573, hp := Block48384.hp593573, r := 58255, t := 78667, hrt := by decide, hc1 := Block48384.hc1593573, hpExp := Block48384.hpExp593573, ht := by decide },
  { original := ⟨48585, by norm_num⟩, p := 593573, hp := Block48384.hp593573, r := 109773, t := 404745, hrt := by decide, hc1 := Block48384.hc1593573, hpExp := Block48384.hpExp593573, ht := by decide },
  { original := ⟨48586, by norm_num⟩, p := 593573, hp := Block48384.hp593573, r := 142412, t := 110161, hrt := by decide, hc1 := Block48384.hc1593573, hpExp := Block48384.hpExp593573, ht := by decide },
  { original := ⟨48587, by norm_num⟩, p := 593587, hp := Block48384.hp593587, r := 309156, t := 391589, hrt := by decide, hc1 := Block48384.hc1593587, hpExp := Block48384.hpExp593587, ht := by decide },
  { original := ⟨48588, by norm_num⟩, p := 593629, hp := Block48384.hp593629, r := 226665, t := 364355, hrt := by decide, hc1 := Block48384.hc1593629, hpExp := Block48384.hpExp593629, ht := by decide },
  { original := ⟨48589, by norm_num⟩, p := 593633, hp := Block48384.hp593633, r := 529449, t := 54198, hrt := by decide, hc1 := Block48384.hc1593633, hpExp := Block48384.hpExp593633, ht := by decide },
  { original := ⟨48590, by norm_num⟩, p := 593777, hp := Block48384.hp593777, r := 341911, t := 44201, hrt := by decide, hc1 := Block48384.hc1593777, hpExp := Block48384.hpExp593777, ht := by decide },
  { original := ⟨48591, by norm_num⟩, p := 593839, hp := Block48384.hp593839, r := 52372, t := 247935, hrt := by decide, hc1 := Block48384.hc1593839, hpExp := Block48384.hpExp593839, ht := by decide },
  { original := ⟨48592, by norm_num⟩, p := 593851, hp := Block48384.hp593851, r := 194931, t := 585911, hrt := by decide, hc1 := Block48384.hc1593851, hpExp := Block48384.hpExp593851, ht := by decide },
  { original := ⟨48593, by norm_num⟩, p := 593851, hp := Block48384.hp593851, r := 312627, t := 332915, hrt := by decide, hc1 := Block48384.hc1593851, hpExp := Block48384.hpExp593851, ht := by decide },
  { original := ⟨48594, by norm_num⟩, p := 593851, hp := Block48384.hp593851, r := 394359, t := 268876, hrt := by decide, hc1 := Block48384.hc1593851, hpExp := Block48384.hpExp593851, ht := by decide },
  { original := ⟨48595, by norm_num⟩, p := 593903, hp := Block48384.hp593903, r := 38422, t := 534510, hrt := by decide, hc1 := Block48384.hc1593903, hpExp := Block48384.hpExp593903, ht := by decide },
  { original := ⟨48596, by norm_num⟩, p := 593933, hp := Block48384.hp593933, r := 296350, t := 246806, hrt := by decide, hc1 := Block48384.hc1593933, hpExp := Block48384.hpExp593933, ht := by decide },
  { original := ⟨48597, by norm_num⟩, p := 593933, hp := Block48384.hp593933, r := 389398, t := 426650, hrt := by decide, hc1 := Block48384.hc1593933, hpExp := Block48384.hpExp593933, ht := by decide },
  { original := ⟨48598, by norm_num⟩, p := 593933, hp := Block48384.hp593933, r := 497379, t := 514410, hrt := by decide, hc1 := Block48384.hc1593933, hpExp := Block48384.hpExp593933, ht := by decide },
  { original := ⟨48599, by norm_num⟩, p := 593951, hp := Block48384.hp593951, r := 181108, t := 72753, hrt := by decide, hc1 := Block48384.hc1593951, hpExp := Block48384.hpExp593951, ht := by decide },
  { original := ⟨48600, by norm_num⟩, p := 593969, hp := Block48384.hp593969, r := 524833, t := 510866, hrt := by decide, hc1 := Block48384.hc1593969, hpExp := Block48384.hpExp593969, ht := by decide },
  { original := ⟨48601, by norm_num⟩, p := 593977, hp := Block48384.hp593977, r := 539893, t := 194566, hrt := by decide, hc1 := Block48384.hc1593977, hpExp := Block48384.hpExp593977, ht := by decide },
  { original := ⟨48602, by norm_num⟩, p := 593987, hp := Block48384.hp593987, r := 514540, t := 411685, hrt := by decide, hc1 := Block48384.hc1593987, hpExp := Block48384.hpExp593987, ht := by decide },
  { original := ⟨48603, by norm_num⟩, p := 594023, hp := Block48384.hp594023, r := 509857, t := 200791, hrt := by decide, hc1 := Block48384.hc1594023, hpExp := Block48384.hpExp594023, ht := by decide },
  { original := ⟨48604, by norm_num⟩, p := 594037, hp := Block48384.hp594037, r := 16216, t := 150307, hrt := by decide, hc1 := Block48384.hc1594037, hpExp := Block48384.hpExp594037, ht := by decide },
  { original := ⟨48605, by norm_num⟩, p := 594047, hp := Block48384.hp594047, r := 444231, t := 486444, hrt := by decide, hc1 := Block48384.hc1594047, hpExp := Block48384.hpExp594047, ht := by decide },
  { original := ⟨48606, by norm_num⟩, p := 594103, hp := Block48384.hp594103, r := 533967, t := 166491, hrt := by decide, hc1 := Block48384.hc1594103, hpExp := Block48384.hpExp594103, ht := by decide },
  { original := ⟨48607, by norm_num⟩, p := 594107, hp := Block48384.hp594107, r := 539467, t := 123966, hrt := by decide, hc1 := Block48384.hc1594107, hpExp := Block48384.hpExp594107, ht := by decide },
  { original := ⟨48608, by norm_num⟩, p := 594119, hp := Block48384.hp594119, r := 417135, t := 340067, hrt := by decide, hc1 := Block48384.hc1594119, hpExp := Block48384.hpExp594119, ht := by decide },
  { original := ⟨48609, by norm_num⟩, p := 594151, hp := Block48384.hp594151, r := 354349, t := 192861, hrt := by decide, hc1 := Block48384.hc1594151, hpExp := Block48384.hpExp594151, ht := by decide },
  { original := ⟨48610, by norm_num⟩, p := 594161, hp := Block48384.hp594161, r := 532781, t := 45060, hrt := by decide, hc1 := Block48384.hc1594161, hpExp := Block48384.hpExp594161, ht := by decide },
  { original := ⟨48611, by norm_num⟩, p := 594163, hp := Block48384.hp594163, r := 281927, t := 180941, hrt := by decide, hc1 := Block48384.hc1594163, hpExp := Block48384.hpExp594163, ht := by decide },
  { original := ⟨48612, by norm_num⟩, p := 594179, hp := Block48384.hp594179, r := 139819, t := 202990, hrt := by decide, hc1 := Block48384.hc1594179, hpExp := Block48384.hpExp594179, ht := by decide },
  { original := ⟨48613, by norm_num⟩, p := 594203, hp := Block48384.hp594203, r := 105613, t := 462042, hrt := by decide, hc1 := Block48384.hc1594203, hpExp := Block48384.hpExp594203, ht := by decide },
  { original := ⟨48614, by norm_num⟩, p := 594203, hp := Block48384.hp594203, r := 210274, t := 123122, hrt := by decide, hc1 := Block48384.hc1594203, hpExp := Block48384.hpExp594203, ht := by decide },
  { original := ⟨48615, by norm_num⟩, p := 594203, hp := Block48384.hp594203, r := 544006, t := 9039, hrt := by decide, hc1 := Block48384.hc1594203, hpExp := Block48384.hpExp594203, ht := by decide },
  { original := ⟨48616, by norm_num⟩, p := 594211, hp := Block48384.hp594211, r := 394655, t := 570793, hrt := by decide, hc1 := Block48384.hc1594211, hpExp := Block48384.hpExp594211, ht := by decide },
  { original := ⟨48617, by norm_num⟩, p := 594227, hp := Block48384.hp594227, r := 375610, t := 122506, hrt := by decide, hc1 := Block48384.hc1594227, hpExp := Block48384.hpExp594227, ht := by decide },
  { original := ⟨48618, by norm_num⟩, p := 594241, hp := Block48384.hp594241, r := 420910, t := 82342, hrt := by decide, hc1 := Block48384.hc1594241, hpExp := Block48384.hpExp594241, ht := by decide },
  { original := ⟨48619, by norm_num⟩, p := 594281, hp := Block48384.hp594281, r := 301356, t := 427734, hrt := by decide, hc1 := Block48384.hc1594281, hpExp := Block48384.hpExp594281, ht := by decide },
  { original := ⟨48620, by norm_num⟩, p := 594281, hp := Block48384.hp594281, r := 402295, t := 9271, hrt := by decide, hc1 := Block48384.hc1594281, hpExp := Block48384.hpExp594281, ht := by decide },
  { original := ⟨48621, by norm_num⟩, p := 594281, hp := Block48384.hp594281, r := 507922, t := 157276, hrt := by decide, hc1 := Block48384.hc1594281, hpExp := Block48384.hpExp594281, ht := by decide },
  { original := ⟨48622, by norm_num⟩, p := 594283, hp := Block48384.hp594283, r := 1693, t := 473278, hrt := by decide, hc1 := Block48384.hc1594283, hpExp := Block48384.hpExp594283, ht := by decide },
  { original := ⟨48623, by norm_num⟩, p := 594283, hp := Block48384.hp594283, r := 407824, t := 391388, hrt := by decide, hc1 := Block48384.hc1594283, hpExp := Block48384.hpExp594283, ht := by decide },
  { original := ⟨48624, by norm_num⟩, p := 594283, hp := Block48384.hp594283, r := 554454, t := 323900, hrt := by decide, hc1 := Block48384.hc1594283, hpExp := Block48384.hpExp594283, ht := by decide },
  { original := ⟨48625, by norm_num⟩, p := 594299, hp := Block48384.hp594299, r := 350253, t := 480423, hrt := by decide, hc1 := Block48384.hc1594299, hpExp := Block48384.hpExp594299, ht := by decide },
  { original := ⟨48626, by norm_num⟩, p := 594313, hp := Block48384.hp594313, r := 124720, t := 216145, hrt := by decide, hc1 := Block48384.hc1594313, hpExp := Block48384.hpExp594313, ht := by decide },
  { original := ⟨48627, by norm_num⟩, p := 594313, hp := Block48384.hp594313, r := 177545, t := 74038, hrt := by decide, hc1 := Block48384.hc1594313, hpExp := Block48384.hpExp594313, ht := by decide },
  { original := ⟨48628, by norm_num⟩, p := 594313, hp := Block48384.hp594313, r := 328531, t := 304130, hrt := by decide, hc1 := Block48384.hc1594313, hpExp := Block48384.hpExp594313, ht := by decide },
  { original := ⟨48629, by norm_num⟩, p := 594329, hp := Block48384.hp594329, r := 371931, t := 518638, hrt := by decide, hc1 := Block48384.hc1594329, hpExp := Block48384.hpExp594329, ht := by decide },
  { original := ⟨48630, by norm_num⟩, p := 594359, hp := Block48384.hp594359, r := 69059, t := 255979, hrt := by decide, hc1 := Block48384.hc1594359, hpExp := Block48384.hpExp594359, ht := by decide },
  { original := ⟨48631, by norm_num⟩, p := 594367, hp := Block48384.hp594367, r := 352593, t := 301090, hrt := by decide, hc1 := Block48384.hc1594367, hpExp := Block48384.hpExp594367, ht := by decide },
  { original := ⟨48632, by norm_num⟩, p := 594397, hp := Block48384.hp594397, r := 123651, t := 275794, hrt := by decide, hc1 := Block48384.hc1594397, hpExp := Block48384.hpExp594397, ht := by decide },
  { original := ⟨48633, by norm_num⟩, p := 594403, hp := Block48384.hp594403, r := 142433, t := 374874, hrt := by decide, hc1 := Block48384.hc1594403, hpExp := Block48384.hpExp594403, ht := by decide },
  { original := ⟨48634, by norm_num⟩, p := 594421, hp := Block48384.hp594421, r := 205185, t := 307733, hrt := by decide, hc1 := Block48384.hc1594421, hpExp := Block48384.hpExp594421, ht := by decide },
  { original := ⟨48635, by norm_num⟩, p := 594449, hp := Block48384.hp594449, r := 281488, t := 526470, hrt := by decide, hc1 := Block48384.hc1594449, hpExp := Block48384.hpExp594449, ht := by decide },
  { original := ⟨48636, by norm_num⟩, p := 594457, hp := Block48384.hp594457, r := 106065, t := 569282, hrt := by decide, hc1 := Block48384.hc1594457, hpExp := Block48384.hpExp594457, ht := by decide },
  { original := ⟨48637, by norm_num⟩, p := 594469, hp := Block48384.hp594469, r := 524740, t := 101044, hrt := by decide, hc1 := Block48384.hc1594469, hpExp := Block48384.hpExp594469, ht := by decide },
  { original := ⟨48638, by norm_num⟩, p := 594499, hp := Block48384.hp594499, r := 349998, t := 584042, hrt := by decide, hc1 := Block48384.hc1594499, hpExp := Block48384.hpExp594499, ht := by decide },
  { original := ⟨48639, by norm_num⟩, p := 594521, hp := Block48384.hp594521, r := 26900, t := 420436, hrt := by decide, hc1 := Block48384.hc1594521, hpExp := Block48384.hpExp594521, ht := by decide },
  { original := ⟨48640, by norm_num⟩, p := 594533, hp := Block48384.hp594533, r := 89060, t := 468436, hrt := by decide, hc1 := Block48384.hc1594533, hpExp := Block48384.hpExp594533, ht := by decide },
  { original := ⟨48641, by norm_num⟩, p := 594533, hp := Block48384.hp594533, r := 258906, t := 66632, hrt := by decide, hc1 := Block48384.hc1594533, hpExp := Block48384.hpExp594533, ht := by decide },
  { original := ⟨48642, by norm_num⟩, p := 594533, hp := Block48384.hp594533, r := 506976, t := 59465, hrt := by decide, hc1 := Block48384.hc1594533, hpExp := Block48384.hpExp594533, ht := by decide },
  { original := ⟨48643, by norm_num⟩, p := 594551, hp := Block48384.hp594551, r := 299697, t := 211227, hrt := by decide, hc1 := Block48384.hc1594551, hpExp := Block48384.hpExp594551, ht := by decide },
  { original := ⟨48644, by norm_num⟩, p := 594551, hp := Block48384.hp594551, r := 375409, t := 439236, hrt := by decide, hc1 := Block48384.hc1594551, hpExp := Block48384.hpExp594551, ht := by decide },
  { original := ⟨48645, by norm_num⟩, p := 594551, hp := Block48384.hp594551, r := 452375, t := 538639, hrt := by decide, hc1 := Block48384.hc1594551, hpExp := Block48384.hpExp594551, ht := by decide },
  { original := ⟨48646, by norm_num⟩, p := 594563, hp := Block48384.hp594563, r := 420961, t := 44503, hrt := by decide, hc1 := Block48384.hc1594563, hpExp := Block48384.hpExp594563, ht := by decide },
  { original := ⟨48647, by norm_num⟩, p := 594569, hp := Block48384.hp594569, r := 235062, t := 239914, hrt := by decide, hc1 := Block48384.hc1594569, hpExp := Block48384.hpExp594569, ht := by decide },
  { original := ⟨48648, by norm_num⟩, p := 594571, hp := Block48384.hp594571, r := 528524, t := 534229, hrt := by decide, hc1 := Block48384.hc1594571, hpExp := Block48384.hpExp594571, ht := by decide },
  { original := ⟨48649, by norm_num⟩, p := 594577, hp := Block48384.hp594577, r := 320445, t := 562674, hrt := by decide, hc1 := Block48384.hc1594577, hpExp := Block48384.hpExp594577, ht := by decide },
  { original := ⟨48650, by norm_num⟩, p := 594637, hp := Block48384.hp594637, r := 291879, t := 579822, hrt := by decide, hc1 := Block48384.hc1594637, hpExp := Block48384.hpExp594637, ht := by decide },
  { original := ⟨48651, by norm_num⟩, p := 594641, hp := Block48384.hp594641, r := 410248, t := 73612, hrt := by decide, hc1 := Block48384.hc1594641, hpExp := Block48384.hpExp594641, ht := by decide },
  { original := ⟨48652, by norm_num⟩, p := 594653, hp := Block48384.hp594653, r := 396135, t := 160357, hrt := by decide, hc1 := Block48384.hc1594653, hpExp := Block48384.hpExp594653, ht := by decide },
  { original := ⟨48653, by norm_num⟩, p := 594697, hp := Block48384.hp594697, r := 106334, t := 439725, hrt := by decide, hc1 := Block48384.hc1594697, hpExp := Block48384.hpExp594697, ht := by decide },
  { original := ⟨48654, by norm_num⟩, p := 594709, hp := Block48384.hp594709, r := 184430, t := 511731, hrt := by decide, hc1 := Block48384.hc1594709, hpExp := Block48384.hpExp594709, ht := by decide },
  { original := ⟨48655, by norm_num⟩, p := 594721, hp := Block48384.hp594721, r := 570418, t := 115305, hrt := by decide, hc1 := Block48384.hc1594721, hpExp := Block48384.hpExp594721, ht := by decide },
  { original := ⟨48656, by norm_num⟩, p := 594749, hp := Block48384.hp594749, r := 570925, t := 386040, hrt := by decide, hc1 := Block48384.hc1594749, hpExp := Block48384.hpExp594749, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime48384 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert48384 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert48384_original : CertSeq 48384 cert48384 := by intro i; fin_cases i <;> rfl

theorem cert48384_rawRoot (i : Fin 256) : rawEval (cert48384 i).p (cert48384 i).r = 0 := by
  exact cert_rawRoot (cert48384 i)

@[simp] theorem prime48384_absNorm (i : Fin 256) :
    (prime48384 i).asIdeal.absNorm = (cert48384 i).p := by
  simp [prime48384]

@[simp] theorem prime48384_inertiaDeg (i : Fin 256) :
    (prime48384 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime48384]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert48384_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert48384_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48384_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime48384_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
