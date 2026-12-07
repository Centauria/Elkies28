import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block91648
theorem hp1184411 : Nat.Prime 1184411 := by norm_num
theorem hc11184411 : (K28Cubic.c1 : ZMod 1184411) ≠ 0 := by decide
theorem hpExp1184411 : ¬ 1184411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184423 : Nat.Prime 1184423 := by norm_num
theorem hc11184423 : (K28Cubic.c1 : ZMod 1184423) ≠ 0 := by decide
theorem hpExp1184423 : ¬ 1184423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184429 : Nat.Prime 1184429 := by norm_num
theorem hc11184429 : (K28Cubic.c1 : ZMod 1184429) ≠ 0 := by decide
theorem hpExp1184429 : ¬ 1184429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184453 : Nat.Prime 1184453 := by norm_num
theorem hc11184453 : (K28Cubic.c1 : ZMod 1184453) ≠ 0 := by decide
theorem hpExp1184453 : ¬ 1184453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184471 : Nat.Prime 1184471 := by norm_num
theorem hc11184471 : (K28Cubic.c1 : ZMod 1184471) ≠ 0 := by decide
theorem hpExp1184471 : ¬ 1184471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184473 : Nat.Prime 1184473 := by norm_num
theorem hc11184473 : (K28Cubic.c1 : ZMod 1184473) ≠ 0 := by decide
theorem hpExp1184473 : ¬ 1184473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184483 : Nat.Prime 1184483 := by norm_num
theorem hc11184483 : (K28Cubic.c1 : ZMod 1184483) ≠ 0 := by decide
theorem hpExp1184483 : ¬ 1184483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184489 : Nat.Prime 1184489 := by norm_num
theorem hc11184489 : (K28Cubic.c1 : ZMod 1184489) ≠ 0 := by decide
theorem hpExp1184489 : ¬ 1184489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184507 : Nat.Prime 1184507 := by norm_num
theorem hc11184507 : (K28Cubic.c1 : ZMod 1184507) ≠ 0 := by decide
theorem hpExp1184507 : ¬ 1184507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184527 : Nat.Prime 1184527 := by norm_num
theorem hc11184527 : (K28Cubic.c1 : ZMod 1184527) ≠ 0 := by decide
theorem hpExp1184527 : ¬ 1184527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184537 : Nat.Prime 1184537 := by norm_num
theorem hc11184537 : (K28Cubic.c1 : ZMod 1184537) ≠ 0 := by decide
theorem hpExp1184537 : ¬ 1184537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184539 : Nat.Prime 1184539 := by norm_num
theorem hc11184539 : (K28Cubic.c1 : ZMod 1184539) ≠ 0 := by decide
theorem hpExp1184539 : ¬ 1184539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184609 : Nat.Prime 1184609 := by norm_num
theorem hc11184609 : (K28Cubic.c1 : ZMod 1184609) ≠ 0 := by decide
theorem hpExp1184609 : ¬ 1184609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184653 : Nat.Prime 1184653 := by norm_num
theorem hc11184653 : (K28Cubic.c1 : ZMod 1184653) ≠ 0 := by decide
theorem hpExp1184653 : ¬ 1184653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184663 : Nat.Prime 1184663 := by norm_num
theorem hc11184663 : (K28Cubic.c1 : ZMod 1184663) ≠ 0 := by decide
theorem hpExp1184663 : ¬ 1184663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184671 : Nat.Prime 1184671 := by norm_num
theorem hc11184671 : (K28Cubic.c1 : ZMod 1184671) ≠ 0 := by decide
theorem hpExp1184671 : ¬ 1184671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184683 : Nat.Prime 1184683 := by norm_num
theorem hc11184683 : (K28Cubic.c1 : ZMod 1184683) ≠ 0 := by decide
theorem hpExp1184683 : ¬ 1184683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184731 : Nat.Prime 1184731 := by norm_num
theorem hc11184731 : (K28Cubic.c1 : ZMod 1184731) ≠ 0 := by decide
theorem hpExp1184731 : ¬ 1184731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184749 : Nat.Prime 1184749 := by norm_num
theorem hc11184749 : (K28Cubic.c1 : ZMod 1184749) ≠ 0 := by decide
theorem hpExp1184749 : ¬ 1184749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184759 : Nat.Prime 1184759 := by norm_num
theorem hc11184759 : (K28Cubic.c1 : ZMod 1184759) ≠ 0 := by decide
theorem hpExp1184759 : ¬ 1184759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184767 : Nat.Prime 1184767 := by norm_num
theorem hc11184767 : (K28Cubic.c1 : ZMod 1184767) ≠ 0 := by decide
theorem hpExp1184767 : ¬ 1184767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184837 : Nat.Prime 1184837 := by norm_num
theorem hc11184837 : (K28Cubic.c1 : ZMod 1184837) ≠ 0 := by decide
theorem hpExp1184837 : ¬ 1184837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184867 : Nat.Prime 1184867 := by norm_num
theorem hc11184867 : (K28Cubic.c1 : ZMod 1184867) ≠ 0 := by decide
theorem hpExp1184867 : ¬ 1184867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184881 : Nat.Prime 1184881 := by norm_num
theorem hc11184881 : (K28Cubic.c1 : ZMod 1184881) ≠ 0 := by decide
theorem hpExp1184881 : ¬ 1184881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184893 : Nat.Prime 1184893 := by norm_num
theorem hc11184893 : (K28Cubic.c1 : ZMod 1184893) ≠ 0 := by decide
theorem hpExp1184893 : ¬ 1184893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184903 : Nat.Prime 1184903 := by norm_num
theorem hc11184903 : (K28Cubic.c1 : ZMod 1184903) ≠ 0 := by decide
theorem hpExp1184903 : ¬ 1184903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184923 : Nat.Prime 1184923 := by norm_num
theorem hc11184923 : (K28Cubic.c1 : ZMod 1184923) ≠ 0 := by decide
theorem hpExp1184923 : ¬ 1184923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184927 : Nat.Prime 1184927 := by norm_num
theorem hc11184927 : (K28Cubic.c1 : ZMod 1184927) ≠ 0 := by decide
theorem hpExp1184927 : ¬ 1184927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184933 : Nat.Prime 1184933 := by norm_num
theorem hc11184933 : (K28Cubic.c1 : ZMod 1184933) ≠ 0 := by decide
theorem hpExp1184933 : ¬ 1184933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184947 : Nat.Prime 1184947 := by norm_num
theorem hc11184947 : (K28Cubic.c1 : ZMod 1184947) ≠ 0 := by decide
theorem hpExp1184947 : ¬ 1184947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184957 : Nat.Prime 1184957 := by norm_num
theorem hc11184957 : (K28Cubic.c1 : ZMod 1184957) ≠ 0 := by decide
theorem hpExp1184957 : ¬ 1184957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184959 : Nat.Prime 1184959 := by norm_num
theorem hc11184959 : (K28Cubic.c1 : ZMod 1184959) ≠ 0 := by decide
theorem hpExp1184959 : ¬ 1184959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184987 : Nat.Prime 1184987 := by norm_num
theorem hc11184987 : (K28Cubic.c1 : ZMod 1184987) ≠ 0 := by decide
theorem hpExp1184987 : ¬ 1184987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184993 : Nat.Prime 1184993 := by norm_num
theorem hc11184993 : (K28Cubic.c1 : ZMod 1184993) ≠ 0 := by decide
theorem hpExp1184993 : ¬ 1184993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185013 : Nat.Prime 1185013 := by norm_num
theorem hc11185013 : (K28Cubic.c1 : ZMod 1185013) ≠ 0 := by decide
theorem hpExp1185013 : ¬ 1185013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185071 : Nat.Prime 1185071 := by norm_num
theorem hc11185071 : (K28Cubic.c1 : ZMod 1185071) ≠ 0 := by decide
theorem hpExp1185071 : ¬ 1185071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185077 : Nat.Prime 1185077 := by norm_num
theorem hc11185077 : (K28Cubic.c1 : ZMod 1185077) ≠ 0 := by decide
theorem hpExp1185077 : ¬ 1185077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185089 : Nat.Prime 1185089 := by norm_num
theorem hc11185089 : (K28Cubic.c1 : ZMod 1185089) ≠ 0 := by decide
theorem hpExp1185089 : ¬ 1185089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185103 : Nat.Prime 1185103 := by norm_num
theorem hc11185103 : (K28Cubic.c1 : ZMod 1185103) ≠ 0 := by decide
theorem hpExp1185103 : ¬ 1185103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185109 : Nat.Prime 1185109 := by norm_num
theorem hc11185109 : (K28Cubic.c1 : ZMod 1185109) ≠ 0 := by decide
theorem hpExp1185109 : ¬ 1185109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185127 : Nat.Prime 1185127 := by norm_num
theorem hc11185127 : (K28Cubic.c1 : ZMod 1185127) ≠ 0 := by decide
theorem hpExp1185127 : ¬ 1185127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185179 : Nat.Prime 1185179 := by norm_num
theorem hc11185179 : (K28Cubic.c1 : ZMod 1185179) ≠ 0 := by decide
theorem hpExp1185179 : ¬ 1185179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185181 : Nat.Prime 1185181 := by norm_num
theorem hc11185181 : (K28Cubic.c1 : ZMod 1185181) ≠ 0 := by decide
theorem hpExp1185181 : ¬ 1185181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185241 : Nat.Prime 1185241 := by norm_num
theorem hc11185241 : (K28Cubic.c1 : ZMod 1185241) ≠ 0 := by decide
theorem hpExp1185241 : ¬ 1185241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185281 : Nat.Prime 1185281 := by norm_num
theorem hc11185281 : (K28Cubic.c1 : ZMod 1185281) ≠ 0 := by decide
theorem hpExp1185281 : ¬ 1185281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185287 : Nat.Prime 1185287 := by norm_num
theorem hc11185287 : (K28Cubic.c1 : ZMod 1185287) ≠ 0 := by decide
theorem hpExp1185287 : ¬ 1185287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185307 : Nat.Prime 1185307 := by norm_num
theorem hc11185307 : (K28Cubic.c1 : ZMod 1185307) ≠ 0 := by decide
theorem hpExp1185307 : ¬ 1185307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185313 : Nat.Prime 1185313 := by norm_num
theorem hc11185313 : (K28Cubic.c1 : ZMod 1185313) ≠ 0 := by decide
theorem hpExp1185313 : ¬ 1185313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185319 : Nat.Prime 1185319 := by norm_num
theorem hc11185319 : (K28Cubic.c1 : ZMod 1185319) ≠ 0 := by decide
theorem hpExp1185319 : ¬ 1185319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185337 : Nat.Prime 1185337 := by norm_num
theorem hc11185337 : (K28Cubic.c1 : ZMod 1185337) ≠ 0 := by decide
theorem hpExp1185337 : ¬ 1185337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185343 : Nat.Prime 1185343 := by norm_num
theorem hc11185343 : (K28Cubic.c1 : ZMod 1185343) ≠ 0 := by decide
theorem hpExp1185343 : ¬ 1185343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185361 : Nat.Prime 1185361 := by norm_num
theorem hc11185361 : (K28Cubic.c1 : ZMod 1185361) ≠ 0 := by decide
theorem hpExp1185361 : ¬ 1185361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185377 : Nat.Prime 1185377 := by norm_num
theorem hc11185377 : (K28Cubic.c1 : ZMod 1185377) ≠ 0 := by decide
theorem hpExp1185377 : ¬ 1185377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185403 : Nat.Prime 1185403 := by norm_num
theorem hc11185403 : (K28Cubic.c1 : ZMod 1185403) ≠ 0 := by decide
theorem hpExp1185403 : ¬ 1185403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185439 : Nat.Prime 1185439 := by norm_num
theorem hc11185439 : (K28Cubic.c1 : ZMod 1185439) ≠ 0 := by decide
theorem hpExp1185439 : ¬ 1185439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185469 : Nat.Prime 1185469 := by norm_num
theorem hc11185469 : (K28Cubic.c1 : ZMod 1185469) ≠ 0 := by decide
theorem hpExp1185469 : ¬ 1185469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185493 : Nat.Prime 1185493 := by norm_num
theorem hc11185493 : (K28Cubic.c1 : ZMod 1185493) ≠ 0 := by decide
theorem hpExp1185493 : ¬ 1185493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185511 : Nat.Prime 1185511 := by norm_num
theorem hc11185511 : (K28Cubic.c1 : ZMod 1185511) ≠ 0 := by decide
theorem hpExp1185511 : ¬ 1185511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185551 : Nat.Prime 1185551 := by norm_num
theorem hc11185551 : (K28Cubic.c1 : ZMod 1185551) ≠ 0 := by decide
theorem hpExp1185551 : ¬ 1185551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185559 : Nat.Prime 1185559 := by norm_num
theorem hc11185559 : (K28Cubic.c1 : ZMod 1185559) ≠ 0 := by decide
theorem hpExp1185559 : ¬ 1185559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185601 : Nat.Prime 1185601 := by norm_num
theorem hc11185601 : (K28Cubic.c1 : ZMod 1185601) ≠ 0 := by decide
theorem hpExp1185601 : ¬ 1185601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185617 : Nat.Prime 1185617 := by norm_num
theorem hc11185617 : (K28Cubic.c1 : ZMod 1185617) ≠ 0 := by decide
theorem hpExp1185617 : ¬ 1185617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185637 : Nat.Prime 1185637 := by norm_num
theorem hc11185637 : (K28Cubic.c1 : ZMod 1185637) ≠ 0 := by decide
theorem hpExp1185637 : ¬ 1185637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185643 : Nat.Prime 1185643 := by norm_num
theorem hc11185643 : (K28Cubic.c1 : ZMod 1185643) ≠ 0 := by decide
theorem hpExp1185643 : ¬ 1185643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185647 : Nat.Prime 1185647 := by norm_num
theorem hc11185647 : (K28Cubic.c1 : ZMod 1185647) ≠ 0 := by decide
theorem hpExp1185647 : ¬ 1185647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185661 : Nat.Prime 1185661 := by norm_num
theorem hc11185661 : (K28Cubic.c1 : ZMod 1185661) ≠ 0 := by decide
theorem hpExp1185661 : ¬ 1185661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185677 : Nat.Prime 1185677 := by norm_num
theorem hc11185677 : (K28Cubic.c1 : ZMod 1185677) ≠ 0 := by decide
theorem hpExp1185677 : ¬ 1185677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185683 : Nat.Prime 1185683 := by norm_num
theorem hc11185683 : (K28Cubic.c1 : ZMod 1185683) ≠ 0 := by decide
theorem hpExp1185683 : ¬ 1185683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185697 : Nat.Prime 1185697 := by norm_num
theorem hc11185697 : (K28Cubic.c1 : ZMod 1185697) ≠ 0 := by decide
theorem hpExp1185697 : ¬ 1185697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185703 : Nat.Prime 1185703 := by norm_num
theorem hc11185703 : (K28Cubic.c1 : ZMod 1185703) ≠ 0 := by decide
theorem hpExp1185703 : ¬ 1185703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185721 : Nat.Prime 1185721 := by norm_num
theorem hc11185721 : (K28Cubic.c1 : ZMod 1185721) ≠ 0 := by decide
theorem hpExp1185721 : ¬ 1185721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185787 : Nat.Prime 1185787 := by norm_num
theorem hc11185787 : (K28Cubic.c1 : ZMod 1185787) ≠ 0 := by decide
theorem hpExp1185787 : ¬ 1185787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185791 : Nat.Prime 1185791 := by norm_num
theorem hc11185791 : (K28Cubic.c1 : ZMod 1185791) ≠ 0 := by decide
theorem hpExp1185791 : ¬ 1185791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185797 : Nat.Prime 1185797 := by norm_num
theorem hc11185797 : (K28Cubic.c1 : ZMod 1185797) ≠ 0 := by decide
theorem hpExp1185797 : ¬ 1185797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185817 : Nat.Prime 1185817 := by norm_num
theorem hc11185817 : (K28Cubic.c1 : ZMod 1185817) ≠ 0 := by decide
theorem hpExp1185817 : ¬ 1185817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185823 : Nat.Prime 1185823 := by norm_num
theorem hc11185823 : (K28Cubic.c1 : ZMod 1185823) ≠ 0 := by decide
theorem hpExp1185823 : ¬ 1185823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185827 : Nat.Prime 1185827 := by norm_num
theorem hc11185827 : (K28Cubic.c1 : ZMod 1185827) ≠ 0 := by decide
theorem hpExp1185827 : ¬ 1185827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185871 : Nat.Prime 1185871 := by norm_num
theorem hc11185871 : (K28Cubic.c1 : ZMod 1185871) ≠ 0 := by decide
theorem hpExp1185871 : ¬ 1185871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185883 : Nat.Prime 1185883 := by norm_num
theorem hc11185883 : (K28Cubic.c1 : ZMod 1185883) ≠ 0 := by decide
theorem hpExp1185883 : ¬ 1185883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185889 : Nat.Prime 1185889 := by norm_num
theorem hc11185889 : (K28Cubic.c1 : ZMod 1185889) ≠ 0 := by decide
theorem hpExp1185889 : ¬ 1185889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185893 : Nat.Prime 1185893 := by norm_num
theorem hc11185893 : (K28Cubic.c1 : ZMod 1185893) ≠ 0 := by decide
theorem hpExp1185893 : ¬ 1185893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185907 : Nat.Prime 1185907 := by norm_num
theorem hc11185907 : (K28Cubic.c1 : ZMod 1185907) ≠ 0 := by decide
theorem hpExp1185907 : ¬ 1185907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185929 : Nat.Prime 1185929 := by norm_num
theorem hc11185929 : (K28Cubic.c1 : ZMod 1185929) ≠ 0 := by decide
theorem hpExp1185929 : ¬ 1185929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185931 : Nat.Prime 1185931 := by norm_num
theorem hc11185931 : (K28Cubic.c1 : ZMod 1185931) ≠ 0 := by decide
theorem hpExp1185931 : ¬ 1185931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1185979 : Nat.Prime 1185979 := by norm_num
theorem hc11185979 : (K28Cubic.c1 : ZMod 1185979) ≠ 0 := by decide
theorem hpExp1185979 : ¬ 1185979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1185979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186001 : Nat.Prime 1186001 := by norm_num
theorem hc11186001 : (K28Cubic.c1 : ZMod 1186001) ≠ 0 := by decide
theorem hpExp1186001 : ¬ 1186001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186033 : Nat.Prime 1186033 := by norm_num
theorem hc11186033 : (K28Cubic.c1 : ZMod 1186033) ≠ 0 := by decide
theorem hpExp1186033 : ¬ 1186033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186057 : Nat.Prime 1186057 := by norm_num
theorem hc11186057 : (K28Cubic.c1 : ZMod 1186057) ≠ 0 := by decide
theorem hpExp1186057 : ¬ 1186057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186067 : Nat.Prime 1186067 := by norm_num
theorem hc11186067 : (K28Cubic.c1 : ZMod 1186067) ≠ 0 := by decide
theorem hpExp1186067 : ¬ 1186067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186079 : Nat.Prime 1186079 := by norm_num
theorem hc11186079 : (K28Cubic.c1 : ZMod 1186079) ≠ 0 := by decide
theorem hpExp1186079 : ¬ 1186079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186111 : Nat.Prime 1186111 := by norm_num
theorem hc11186111 : (K28Cubic.c1 : ZMod 1186111) ≠ 0 := by decide
theorem hpExp1186111 : ¬ 1186111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186121 : Nat.Prime 1186121 := by norm_num
theorem hc11186121 : (K28Cubic.c1 : ZMod 1186121) ≠ 0 := by decide
theorem hpExp1186121 : ¬ 1186121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186147 : Nat.Prime 1186147 := by norm_num
theorem hc11186147 : (K28Cubic.c1 : ZMod 1186147) ≠ 0 := by decide
theorem hpExp1186147 : ¬ 1186147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186169 : Nat.Prime 1186169 := by norm_num
theorem hc11186169 : (K28Cubic.c1 : ZMod 1186169) ≠ 0 := by decide
theorem hpExp1186169 : ¬ 1186169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186231 : Nat.Prime 1186231 := by norm_num
theorem hc11186231 : (K28Cubic.c1 : ZMod 1186231) ≠ 0 := by decide
theorem hpExp1186231 : ¬ 1186231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186249 : Nat.Prime 1186249 := by norm_num
theorem hc11186249 : (K28Cubic.c1 : ZMod 1186249) ≠ 0 := by decide
theorem hpExp1186249 : ¬ 1186249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186259 : Nat.Prime 1186259 := by norm_num
theorem hc11186259 : (K28Cubic.c1 : ZMod 1186259) ≠ 0 := by decide
theorem hpExp1186259 : ¬ 1186259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186291 : Nat.Prime 1186291 := by norm_num
theorem hc11186291 : (K28Cubic.c1 : ZMod 1186291) ≠ 0 := by decide
theorem hpExp1186291 : ¬ 1186291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186321 : Nat.Prime 1186321 := by norm_num
theorem hc11186321 : (K28Cubic.c1 : ZMod 1186321) ≠ 0 := by decide
theorem hpExp1186321 : ¬ 1186321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186351 : Nat.Prime 1186351 := by norm_num
theorem hc11186351 : (K28Cubic.c1 : ZMod 1186351) ≠ 0 := by decide
theorem hpExp1186351 : ¬ 1186351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186373 : Nat.Prime 1186373 := by norm_num
theorem hc11186373 : (K28Cubic.c1 : ZMod 1186373) ≠ 0 := by decide
theorem hpExp1186373 : ¬ 1186373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186403 : Nat.Prime 1186403 := by norm_num
theorem hc11186403 : (K28Cubic.c1 : ZMod 1186403) ≠ 0 := by decide
theorem hpExp1186403 : ¬ 1186403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186411 : Nat.Prime 1186411 := by norm_num
theorem hc11186411 : (K28Cubic.c1 : ZMod 1186411) ≠ 0 := by decide
theorem hpExp1186411 : ¬ 1186411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186439 : Nat.Prime 1186439 := by norm_num
theorem hc11186439 : (K28Cubic.c1 : ZMod 1186439) ≠ 0 := by decide
theorem hpExp1186439 : ¬ 1186439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186441 : Nat.Prime 1186441 := by norm_num
theorem hc11186441 : (K28Cubic.c1 : ZMod 1186441) ≠ 0 := by decide
theorem hpExp1186441 : ¬ 1186441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186489 : Nat.Prime 1186489 := by norm_num
theorem hc11186489 : (K28Cubic.c1 : ZMod 1186489) ≠ 0 := by decide
theorem hpExp1186489 : ¬ 1186489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186517 : Nat.Prime 1186517 := by norm_num
theorem hc11186517 : (K28Cubic.c1 : ZMod 1186517) ≠ 0 := by decide
theorem hpExp1186517 : ¬ 1186517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186519 : Nat.Prime 1186519 := by norm_num
theorem hc11186519 : (K28Cubic.c1 : ZMod 1186519) ≠ 0 := by decide
theorem hpExp1186519 : ¬ 1186519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186541 : Nat.Prime 1186541 := by norm_num
theorem hc11186541 : (K28Cubic.c1 : ZMod 1186541) ≠ 0 := by decide
theorem hpExp1186541 : ¬ 1186541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186573 : Nat.Prime 1186573 := by norm_num
theorem hc11186573 : (K28Cubic.c1 : ZMod 1186573) ≠ 0 := by decide
theorem hpExp1186573 : ¬ 1186573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186621 : Nat.Prime 1186621 := by norm_num
theorem hc11186621 : (K28Cubic.c1 : ZMod 1186621) ≠ 0 := by decide
theorem hpExp1186621 : ¬ 1186621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186657 : Nat.Prime 1186657 := by norm_num
theorem hc11186657 : (K28Cubic.c1 : ZMod 1186657) ≠ 0 := by decide
theorem hpExp1186657 : ¬ 1186657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186693 : Nat.Prime 1186693 := by norm_num
theorem hc11186693 : (K28Cubic.c1 : ZMod 1186693) ≠ 0 := by decide
theorem hpExp1186693 : ¬ 1186693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186697 : Nat.Prime 1186697 := by norm_num
theorem hc11186697 : (K28Cubic.c1 : ZMod 1186697) ≠ 0 := by decide
theorem hpExp1186697 : ¬ 1186697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186739 : Nat.Prime 1186739 := by norm_num
theorem hc11186739 : (K28Cubic.c1 : ZMod 1186739) ≠ 0 := by decide
theorem hpExp1186739 : ¬ 1186739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186741 : Nat.Prime 1186741 := by norm_num
theorem hc11186741 : (K28Cubic.c1 : ZMod 1186741) ≠ 0 := by decide
theorem hpExp1186741 : ¬ 1186741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186751 : Nat.Prime 1186751 := by norm_num
theorem hc11186751 : (K28Cubic.c1 : ZMod 1186751) ≠ 0 := by decide
theorem hpExp1186751 : ¬ 1186751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186769 : Nat.Prime 1186769 := by norm_num
theorem hc11186769 : (K28Cubic.c1 : ZMod 1186769) ≠ 0 := by decide
theorem hpExp1186769 : ¬ 1186769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186789 : Nat.Prime 1186789 := by norm_num
theorem hc11186789 : (K28Cubic.c1 : ZMod 1186789) ≠ 0 := by decide
theorem hpExp1186789 : ¬ 1186789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186807 : Nat.Prime 1186807 := by norm_num
theorem hc11186807 : (K28Cubic.c1 : ZMod 1186807) ≠ 0 := by decide
theorem hpExp1186807 : ¬ 1186807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186811 : Nat.Prime 1186811 := by norm_num
theorem hc11186811 : (K28Cubic.c1 : ZMod 1186811) ≠ 0 := by decide
theorem hpExp1186811 : ¬ 1186811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186813 : Nat.Prime 1186813 := by norm_num
theorem hc11186813 : (K28Cubic.c1 : ZMod 1186813) ≠ 0 := by decide
theorem hpExp1186813 : ¬ 1186813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186837 : Nat.Prime 1186837 := by norm_num
theorem hc11186837 : (K28Cubic.c1 : ZMod 1186837) ≠ 0 := by decide
theorem hpExp1186837 : ¬ 1186837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186841 : Nat.Prime 1186841 := by norm_num
theorem hc11186841 : (K28Cubic.c1 : ZMod 1186841) ≠ 0 := by decide
theorem hpExp1186841 : ¬ 1186841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186879 : Nat.Prime 1186879 := by norm_num
theorem hc11186879 : (K28Cubic.c1 : ZMod 1186879) ≠ 0 := by decide
theorem hpExp1186879 : ¬ 1186879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186931 : Nat.Prime 1186931 := by norm_num
theorem hc11186931 : (K28Cubic.c1 : ZMod 1186931) ≠ 0 := by decide
theorem hpExp1186931 : ¬ 1186931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186937 : Nat.Prime 1186937 := by norm_num
theorem hc11186937 : (K28Cubic.c1 : ZMod 1186937) ≠ 0 := by decide
theorem hpExp1186937 : ¬ 1186937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186963 : Nat.Prime 1186963 := by norm_num
theorem hc11186963 : (K28Cubic.c1 : ZMod 1186963) ≠ 0 := by decide
theorem hpExp1186963 : ¬ 1186963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1186981 : Nat.Prime 1186981 := by norm_num
theorem hc11186981 : (K28Cubic.c1 : ZMod 1186981) ≠ 0 := by decide
theorem hpExp1186981 : ¬ 1186981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1186981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187003 : Nat.Prime 1187003 := by norm_num
theorem hc11187003 : (K28Cubic.c1 : ZMod 1187003) ≠ 0 := by decide
theorem hpExp1187003 : ¬ 1187003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187009 : Nat.Prime 1187009 := by norm_num
theorem hc11187009 : (K28Cubic.c1 : ZMod 1187009) ≠ 0 := by decide
theorem hpExp1187009 : ¬ 1187009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187047 : Nat.Prime 1187047 := by norm_num
theorem hc11187047 : (K28Cubic.c1 : ZMod 1187047) ≠ 0 := by decide
theorem hpExp1187047 : ¬ 1187047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187051 : Nat.Prime 1187051 := by norm_num
theorem hc11187051 : (K28Cubic.c1 : ZMod 1187051) ≠ 0 := by decide
theorem hpExp1187051 : ¬ 1187051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187089 : Nat.Prime 1187089 := by norm_num
theorem hc11187089 : (K28Cubic.c1 : ZMod 1187089) ≠ 0 := by decide
theorem hpExp1187089 : ¬ 1187089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187107 : Nat.Prime 1187107 := by norm_num
theorem hc11187107 : (K28Cubic.c1 : ZMod 1187107) ≠ 0 := by decide
theorem hpExp1187107 : ¬ 1187107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187117 : Nat.Prime 1187117 := by norm_num
theorem hc11187117 : (K28Cubic.c1 : ZMod 1187117) ≠ 0 := by decide
theorem hpExp1187117 : ¬ 1187117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187141 : Nat.Prime 1187141 := by norm_num
theorem hc11187141 : (K28Cubic.c1 : ZMod 1187141) ≠ 0 := by decide
theorem hpExp1187141 : ¬ 1187141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187167 : Nat.Prime 1187167 := by norm_num
theorem hc11187167 : (K28Cubic.c1 : ZMod 1187167) ≠ 0 := by decide
theorem hpExp1187167 : ¬ 1187167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187189 : Nat.Prime 1187189 := by norm_num
theorem hc11187189 : (K28Cubic.c1 : ZMod 1187189) ≠ 0 := by decide
theorem hpExp1187189 : ¬ 1187189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187201 : Nat.Prime 1187201 := by norm_num
theorem hc11187201 : (K28Cubic.c1 : ZMod 1187201) ≠ 0 := by decide
theorem hpExp1187201 : ¬ 1187201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187227 : Nat.Prime 1187227 := by norm_num
theorem hc11187227 : (K28Cubic.c1 : ZMod 1187227) ≠ 0 := by decide
theorem hpExp1187227 : ¬ 1187227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187233 : Nat.Prime 1187233 := by norm_num
theorem hc11187233 : (K28Cubic.c1 : ZMod 1187233) ≠ 0 := by decide
theorem hpExp1187233 : ¬ 1187233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187239 : Nat.Prime 1187239 := by norm_num
theorem hc11187239 : (K28Cubic.c1 : ZMod 1187239) ≠ 0 := by decide
theorem hpExp1187239 : ¬ 1187239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187261 : Nat.Prime 1187261 := by norm_num
theorem hc11187261 : (K28Cubic.c1 : ZMod 1187261) ≠ 0 := by decide
theorem hpExp1187261 : ¬ 1187261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187279 : Nat.Prime 1187279 := by norm_num
theorem hc11187279 : (K28Cubic.c1 : ZMod 1187279) ≠ 0 := by decide
theorem hpExp1187279 : ¬ 1187279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187309 : Nat.Prime 1187309 := by norm_num
theorem hc11187309 : (K28Cubic.c1 : ZMod 1187309) ≠ 0 := by decide
theorem hpExp1187309 : ¬ 1187309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187311 : Nat.Prime 1187311 := by norm_num
theorem hc11187311 : (K28Cubic.c1 : ZMod 1187311) ≠ 0 := by decide
theorem hpExp1187311 : ¬ 1187311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187339 : Nat.Prime 1187339 := by norm_num
theorem hc11187339 : (K28Cubic.c1 : ZMod 1187339) ≠ 0 := by decide
theorem hpExp1187339 : ¬ 1187339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187341 : Nat.Prime 1187341 := by norm_num
theorem hc11187341 : (K28Cubic.c1 : ZMod 1187341) ≠ 0 := by decide
theorem hpExp1187341 : ¬ 1187341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187357 : Nat.Prime 1187357 := by norm_num
theorem hc11187357 : (K28Cubic.c1 : ZMod 1187357) ≠ 0 := by decide
theorem hpExp1187357 : ¬ 1187357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187363 : Nat.Prime 1187363 := by norm_num
theorem hc11187363 : (K28Cubic.c1 : ZMod 1187363) ≠ 0 := by decide
theorem hpExp1187363 : ¬ 1187363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187369 : Nat.Prime 1187369 := by norm_num
theorem hc11187369 : (K28Cubic.c1 : ZMod 1187369) ≠ 0 := by decide
theorem hpExp1187369 : ¬ 1187369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187383 : Nat.Prime 1187383 := by norm_num
theorem hc11187383 : (K28Cubic.c1 : ZMod 1187383) ≠ 0 := by decide
theorem hpExp1187383 : ¬ 1187383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187387 : Nat.Prime 1187387 := by norm_num
theorem hc11187387 : (K28Cubic.c1 : ZMod 1187387) ≠ 0 := by decide
theorem hpExp1187387 : ¬ 1187387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187413 : Nat.Prime 1187413 := by norm_num
theorem hc11187413 : (K28Cubic.c1 : ZMod 1187413) ≠ 0 := by decide
theorem hpExp1187413 : ¬ 1187413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187429 : Nat.Prime 1187429 := by norm_num
theorem hc11187429 : (K28Cubic.c1 : ZMod 1187429) ≠ 0 := by decide
theorem hpExp1187429 : ¬ 1187429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187453 : Nat.Prime 1187453 := by norm_num
theorem hc11187453 : (K28Cubic.c1 : ZMod 1187453) ≠ 0 := by decide
theorem hpExp1187453 : ¬ 1187453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187471 : Nat.Prime 1187471 := by norm_num
theorem hc11187471 : (K28Cubic.c1 : ZMod 1187471) ≠ 0 := by decide
theorem hpExp1187471 : ¬ 1187471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187479 : Nat.Prime 1187479 := by norm_num
theorem hc11187479 : (K28Cubic.c1 : ZMod 1187479) ≠ 0 := by decide
theorem hpExp1187479 : ¬ 1187479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187507 : Nat.Prime 1187507 := by norm_num
theorem hc11187507 : (K28Cubic.c1 : ZMod 1187507) ≠ 0 := by decide
theorem hpExp1187507 : ¬ 1187507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187509 : Nat.Prime 1187509 := by norm_num
theorem hc11187509 : (K28Cubic.c1 : ZMod 1187509) ≠ 0 := by decide
theorem hpExp1187509 : ¬ 1187509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187539 : Nat.Prime 1187539 := by norm_num
theorem hc11187539 : (K28Cubic.c1 : ZMod 1187539) ≠ 0 := by decide
theorem hpExp1187539 : ¬ 1187539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187587 : Nat.Prime 1187587 := by norm_num
theorem hc11187587 : (K28Cubic.c1 : ZMod 1187587) ≠ 0 := by decide
theorem hpExp1187587 : ¬ 1187587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187629 : Nat.Prime 1187629 := by norm_num
theorem hc11187629 : (K28Cubic.c1 : ZMod 1187629) ≠ 0 := by decide
theorem hpExp1187629 : ¬ 1187629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187639 : Nat.Prime 1187639 := by norm_num
theorem hc11187639 : (K28Cubic.c1 : ZMod 1187639) ≠ 0 := by decide
theorem hpExp1187639 : ¬ 1187639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187687 : Nat.Prime 1187687 := by norm_num
theorem hc11187687 : (K28Cubic.c1 : ZMod 1187687) ≠ 0 := by decide
theorem hpExp1187687 : ¬ 1187687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187699 : Nat.Prime 1187699 := by norm_num
theorem hc11187699 : (K28Cubic.c1 : ZMod 1187699) ≠ 0 := by decide
theorem hpExp1187699 : ¬ 1187699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187707 : Nat.Prime 1187707 := by norm_num
theorem hc11187707 : (K28Cubic.c1 : ZMod 1187707) ≠ 0 := by decide
theorem hpExp1187707 : ¬ 1187707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187717 : Nat.Prime 1187717 := by norm_num
theorem hc11187717 : (K28Cubic.c1 : ZMod 1187717) ≠ 0 := by decide
theorem hpExp1187717 : ¬ 1187717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187723 : Nat.Prime 1187723 := by norm_num
theorem hc11187723 : (K28Cubic.c1 : ZMod 1187723) ≠ 0 := by decide
theorem hpExp1187723 : ¬ 1187723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187741 : Nat.Prime 1187741 := by norm_num
theorem hc11187741 : (K28Cubic.c1 : ZMod 1187741) ≠ 0 := by decide
theorem hpExp1187741 : ¬ 1187741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187761 : Nat.Prime 1187761 := by norm_num
theorem hc11187761 : (K28Cubic.c1 : ZMod 1187761) ≠ 0 := by decide
theorem hpExp1187761 : ¬ 1187761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187801 : Nat.Prime 1187801 := by norm_num
theorem hc11187801 : (K28Cubic.c1 : ZMod 1187801) ≠ 0 := by decide
theorem hpExp1187801 : ¬ 1187801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187803 : Nat.Prime 1187803 := by norm_num
theorem hc11187803 : (K28Cubic.c1 : ZMod 1187803) ≠ 0 := by decide
theorem hpExp1187803 : ¬ 1187803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block91648

/-- Raw-root certificates 91648 through 91903; original columns are stored explicitly. -/
def cert91648 : Fin 256 → RootCert := ![
  { original := ⟨91665, by norm_num⟩, p := 1184411, hp := Block91648.hp1184411, r := 414489, t := 500741, hrt := by decide, hc1 := Block91648.hc11184411, hpExp := Block91648.hpExp1184411, ht := by decide },
  { original := ⟨91666, by norm_num⟩, p := 1184423, hp := Block91648.hp1184423, r := 1118729, t := 8589, hrt := by decide, hc1 := Block91648.hc11184423, hpExp := Block91648.hpExp1184423, ht := by decide },
  { original := ⟨91667, by norm_num⟩, p := 1184429, hp := Block91648.hp1184429, r := 658296, t := 969235, hrt := by decide, hc1 := Block91648.hc11184429, hpExp := Block91648.hpExp1184429, ht := by decide },
  { original := ⟨91668, by norm_num⟩, p := 1184429, hp := Block91648.hp1184429, r := 798737, t := 212113, hrt := by decide, hc1 := Block91648.hc11184429, hpExp := Block91648.hpExp1184429, ht := by decide },
  { original := ⟨91669, by norm_num⟩, p := 1184429, hp := Block91648.hp1184429, r := 1069459, t := 3081, hrt := by decide, hc1 := Block91648.hc11184429, hpExp := Block91648.hpExp1184429, ht := by decide },
  { original := ⟨91670, by norm_num⟩, p := 1184453, hp := Block91648.hp1184453, r := 255983, t := 1152987, hrt := by decide, hc1 := Block91648.hc11184453, hpExp := Block91648.hpExp1184453, ht := by decide },
  { original := ⟨91671, by norm_num⟩, p := 1184471, hp := Block91648.hp1184471, r := 457949, t := 244424, hrt := by decide, hc1 := Block91648.hc11184471, hpExp := Block91648.hpExp1184471, ht := by decide },
  { original := ⟨91672, by norm_num⟩, p := 1184473, hp := Block91648.hp1184473, r := 448281, t := 545709, hrt := by decide, hc1 := Block91648.hc11184473, hpExp := Block91648.hpExp1184473, ht := by decide },
  { original := ⟨91673, by norm_num⟩, p := 1184483, hp := Block91648.hp1184483, r := 668262, t := 761156, hrt := by decide, hc1 := Block91648.hc11184483, hpExp := Block91648.hpExp1184483, ht := by decide },
  { original := ⟨91674, by norm_num⟩, p := 1184489, hp := Block91648.hp1184489, r := 837714, t := 337210, hrt := by decide, hc1 := Block91648.hc11184489, hpExp := Block91648.hpExp1184489, ht := by decide },
  { original := ⟨91675, by norm_num⟩, p := 1184507, hp := Block91648.hp1184507, r := 1022644, t := 295169, hrt := by decide, hc1 := Block91648.hc11184507, hpExp := Block91648.hpExp1184507, ht := by decide },
  { original := ⟨91676, by norm_num⟩, p := 1184527, hp := Block91648.hp1184527, r := 266921, t := 825443, hrt := by decide, hc1 := Block91648.hc11184527, hpExp := Block91648.hpExp1184527, ht := by decide },
  { original := ⟨91677, by norm_num⟩, p := 1184527, hp := Block91648.hp1184527, r := 828083, t := 141034, hrt := by decide, hc1 := Block91648.hc11184527, hpExp := Block91648.hpExp1184527, ht := by decide },
  { original := ⟨91678, by norm_num⟩, p := 1184527, hp := Block91648.hp1184527, r := 933528, t := 218050, hrt := by decide, hc1 := Block91648.hc11184527, hpExp := Block91648.hpExp1184527, ht := by decide },
  { original := ⟨91679, by norm_num⟩, p := 1184537, hp := Block91648.hp1184537, r := 348810, t := 261774, hrt := by decide, hc1 := Block91648.hc11184537, hpExp := Block91648.hpExp1184537, ht := by decide },
  { original := ⟨91680, by norm_num⟩, p := 1184539, hp := Block91648.hp1184539, r := 42162, t := 690231, hrt := by decide, hc1 := Block91648.hc11184539, hpExp := Block91648.hpExp1184539, ht := by decide },
  { original := ⟨91681, by norm_num⟩, p := 1184609, hp := Block91648.hp1184609, r := 1109496, t := 134363, hrt := by decide, hc1 := Block91648.hc11184609, hpExp := Block91648.hpExp1184609, ht := by decide },
  { original := ⟨91682, by norm_num⟩, p := 1184653, hp := Block91648.hp1184653, r := 572950, t := 771704, hrt := by decide, hc1 := Block91648.hc11184653, hpExp := Block91648.hpExp1184653, ht := by decide },
  { original := ⟨91683, by norm_num⟩, p := 1184663, hp := Block91648.hp1184663, r := 314726, t := 980908, hrt := by decide, hc1 := Block91648.hc11184663, hpExp := Block91648.hpExp1184663, ht := by decide },
  { original := ⟨91684, by norm_num⟩, p := 1184671, hp := Block91648.hp1184671, r := 781098, t := 638719, hrt := by decide, hc1 := Block91648.hc11184671, hpExp := Block91648.hpExp1184671, ht := by decide },
  { original := ⟨91685, by norm_num⟩, p := 1184683, hp := Block91648.hp1184683, r := 725700, t := 302640, hrt := by decide, hc1 := Block91648.hc11184683, hpExp := Block91648.hpExp1184683, ht := by decide },
  { original := ⟨91686, by norm_num⟩, p := 1184731, hp := Block91648.hp1184731, r := 51219, t := 532888, hrt := by decide, hc1 := Block91648.hc11184731, hpExp := Block91648.hpExp1184731, ht := by decide },
  { original := ⟨91687, by norm_num⟩, p := 1184749, hp := Block91648.hp1184749, r := 233215, t := 379141, hrt := by decide, hc1 := Block91648.hc11184749, hpExp := Block91648.hpExp1184749, ht := by decide },
  { original := ⟨91688, by norm_num⟩, p := 1184759, hp := Block91648.hp1184759, r := 445712, t := 454007, hrt := by decide, hc1 := Block91648.hc11184759, hpExp := Block91648.hpExp1184759, ht := by decide },
  { original := ⟨91689, by norm_num⟩, p := 1184767, hp := Block91648.hp1184767, r := 600717, t := 1136181, hrt := by decide, hc1 := Block91648.hc11184767, hpExp := Block91648.hpExp1184767, ht := by decide },
  { original := ⟨91690, by norm_num⟩, p := 1184837, hp := Block91648.hp1184837, r := 566595, t := 1146281, hrt := by decide, hc1 := Block91648.hc11184837, hpExp := Block91648.hpExp1184837, ht := by decide },
  { original := ⟨91691, by norm_num⟩, p := 1184867, hp := Block91648.hp1184867, r := 454506, t := 169234, hrt := by decide, hc1 := Block91648.hc11184867, hpExp := Block91648.hpExp1184867, ht := by decide },
  { original := ⟨91692, by norm_num⟩, p := 1184867, hp := Block91648.hp1184867, r := 1043176, t := 981952, hrt := by decide, hc1 := Block91648.hc11184867, hpExp := Block91648.hpExp1184867, ht := by decide },
  { original := ⟨91693, by norm_num⟩, p := 1184867, hp := Block91648.hp1184867, r := 1148458, t := 33681, hrt := by decide, hc1 := Block91648.hc11184867, hpExp := Block91648.hpExp1184867, ht := by decide },
  { original := ⟨91694, by norm_num⟩, p := 1184881, hp := Block91648.hp1184881, r := 208438, t := 58816, hrt := by decide, hc1 := Block91648.hc11184881, hpExp := Block91648.hpExp1184881, ht := by decide },
  { original := ⟨91695, by norm_num⟩, p := 1184881, hp := Block91648.hp1184881, r := 298075, t := 282210, hrt := by decide, hc1 := Block91648.hc11184881, hpExp := Block91648.hpExp1184881, ht := by decide },
  { original := ⟨91696, by norm_num⟩, p := 1184881, hp := Block91648.hp1184881, r := 481030, t := 843855, hrt := by decide, hc1 := Block91648.hc11184881, hpExp := Block91648.hpExp1184881, ht := by decide },
  { original := ⟨91697, by norm_num⟩, p := 1184893, hp := Block91648.hp1184893, r := 1151650, t := 341668, hrt := by decide, hc1 := Block91648.hc11184893, hpExp := Block91648.hpExp1184893, ht := by decide },
  { original := ⟨91698, by norm_num⟩, p := 1184903, hp := Block91648.hp1184903, r := 551009, t := 572911, hrt := by decide, hc1 := Block91648.hc11184903, hpExp := Block91648.hpExp1184903, ht := by decide },
  { original := ⟨91699, by norm_num⟩, p := 1184923, hp := Block91648.hp1184923, r := 625352, t := 517026, hrt := by decide, hc1 := Block91648.hc11184923, hpExp := Block91648.hpExp1184923, ht := by decide },
  { original := ⟨91700, by norm_num⟩, p := 1184927, hp := Block91648.hp1184927, r := 484252, t := 596013, hrt := by decide, hc1 := Block91648.hc11184927, hpExp := Block91648.hpExp1184927, ht := by decide },
  { original := ⟨91701, by norm_num⟩, p := 1184933, hp := Block91648.hp1184933, r := 992557, t := 980457, hrt := by decide, hc1 := Block91648.hc11184933, hpExp := Block91648.hpExp1184933, ht := by decide },
  { original := ⟨91702, by norm_num⟩, p := 1184947, hp := Block91648.hp1184947, r := 678175, t := 878050, hrt := by decide, hc1 := Block91648.hc11184947, hpExp := Block91648.hpExp1184947, ht := by decide },
  { original := ⟨91703, by norm_num⟩, p := 1184957, hp := Block91648.hp1184957, r := 229092, t := 1121348, hrt := by decide, hc1 := Block91648.hc11184957, hpExp := Block91648.hpExp1184957, ht := by decide },
  { original := ⟨91704, by norm_num⟩, p := 1184959, hp := Block91648.hp1184959, r := 1000993, t := 49824, hrt := by decide, hc1 := Block91648.hc11184959, hpExp := Block91648.hpExp1184959, ht := by decide },
  { original := ⟨91705, by norm_num⟩, p := 1184987, hp := Block91648.hp1184987, r := 206174, t := 175111, hrt := by decide, hc1 := Block91648.hc11184987, hpExp := Block91648.hpExp1184987, ht := by decide },
  { original := ⟨91706, by norm_num⟩, p := 1184993, hp := Block91648.hp1184993, r := 279739, t := 78564, hrt := by decide, hc1 := Block91648.hc11184993, hpExp := Block91648.hpExp1184993, ht := by decide },
  { original := ⟨91707, by norm_num⟩, p := 1185013, hp := Block91648.hp1185013, r := 987172, t := 864440, hrt := by decide, hc1 := Block91648.hc11185013, hpExp := Block91648.hpExp1185013, ht := by decide },
  { original := ⟨91708, by norm_num⟩, p := 1185071, hp := Block91648.hp1185071, r := 133874, t := 1043456, hrt := by decide, hc1 := Block91648.hc11185071, hpExp := Block91648.hpExp1185071, ht := by decide },
  { original := ⟨91709, by norm_num⟩, p := 1185071, hp := Block91648.hp1185071, r := 397567, t := 298969, hrt := by decide, hc1 := Block91648.hc11185071, hpExp := Block91648.hpExp1185071, ht := by decide },
  { original := ⟨91710, by norm_num⟩, p := 1185071, hp := Block91648.hp1185071, r := 614017, t := 1027717, hrt := by decide, hc1 := Block91648.hc11185071, hpExp := Block91648.hpExp1185071, ht := by decide },
  { original := ⟨91711, by norm_num⟩, p := 1185077, hp := Block91648.hp1185077, r := 302115, t := 1163568, hrt := by decide, hc1 := Block91648.hc11185077, hpExp := Block91648.hpExp1185077, ht := by decide },
  { original := ⟨91712, by norm_num⟩, p := 1185089, hp := Block91648.hp1185089, r := 280361, t := 1083572, hrt := by decide, hc1 := Block91648.hc11185089, hpExp := Block91648.hpExp1185089, ht := by decide },
  { original := ⟨91713, by norm_num⟩, p := 1185103, hp := Block91648.hp1185103, r := 9712, t := 111457, hrt := by decide, hc1 := Block91648.hc11185103, hpExp := Block91648.hpExp1185103, ht := by decide },
  { original := ⟨91714, by norm_num⟩, p := 1185103, hp := Block91648.hp1185103, r := 198101, t := 466062, hrt := by decide, hc1 := Block91648.hc11185103, hpExp := Block91648.hpExp1185103, ht := by decide },
  { original := ⟨91715, by norm_num⟩, p := 1185103, hp := Block91648.hp1185103, r := 465818, t := 607584, hrt := by decide, hc1 := Block91648.hc11185103, hpExp := Block91648.hpExp1185103, ht := by decide },
  { original := ⟨91716, by norm_num⟩, p := 1185109, hp := Block91648.hp1185109, r := 476250, t := 412842, hrt := by decide, hc1 := Block91648.hc11185109, hpExp := Block91648.hpExp1185109, ht := by decide },
  { original := ⟨91717, by norm_num⟩, p := 1185127, hp := Block91648.hp1185127, r := 169368, t := 864988, hrt := by decide, hc1 := Block91648.hc11185127, hpExp := Block91648.hpExp1185127, ht := by decide },
  { original := ⟨91718, by norm_num⟩, p := 1185179, hp := Block91648.hp1185179, r := 979683, t := 991676, hrt := by decide, hc1 := Block91648.hc11185179, hpExp := Block91648.hpExp1185179, ht := by decide },
  { original := ⟨91719, by norm_num⟩, p := 1185181, hp := Block91648.hp1185181, r := 329143, t := 975627, hrt := by decide, hc1 := Block91648.hc11185181, hpExp := Block91648.hpExp1185181, ht := by decide },
  { original := ⟨91720, by norm_num⟩, p := 1185241, hp := Block91648.hp1185241, r := 520836, t := 156730, hrt := by decide, hc1 := Block91648.hc11185241, hpExp := Block91648.hpExp1185241, ht := by decide },
  { original := ⟨91721, by norm_num⟩, p := 1185281, hp := Block91648.hp1185281, r := 726450, t := 209250, hrt := by decide, hc1 := Block91648.hc11185281, hpExp := Block91648.hpExp1185281, ht := by decide },
  { original := ⟨91722, by norm_num⟩, p := 1185287, hp := Block91648.hp1185287, r := 562588, t := 559394, hrt := by decide, hc1 := Block91648.hc11185287, hpExp := Block91648.hpExp1185287, ht := by decide },
  { original := ⟨91723, by norm_num⟩, p := 1185307, hp := Block91648.hp1185307, r := 268911, t := 263016, hrt := by decide, hc1 := Block91648.hc11185307, hpExp := Block91648.hpExp1185307, ht := by decide },
  { original := ⟨91724, by norm_num⟩, p := 1185313, hp := Block91648.hp1185313, r := 389982, t := 920919, hrt := by decide, hc1 := Block91648.hc11185313, hpExp := Block91648.hpExp1185313, ht := by decide },
  { original := ⟨91725, by norm_num⟩, p := 1185313, hp := Block91648.hp1185313, r := 737247, t := 850694, hrt := by decide, hc1 := Block91648.hc11185313, hpExp := Block91648.hpExp1185313, ht := by decide },
  { original := ⟨91726, by norm_num⟩, p := 1185313, hp := Block91648.hp1185313, r := 833554, t := 599013, hrt := by decide, hc1 := Block91648.hc11185313, hpExp := Block91648.hpExp1185313, ht := by decide },
  { original := ⟨91727, by norm_num⟩, p := 1185319, hp := Block91648.hp1185319, r := 1136256, t := 216699, hrt := by decide, hc1 := Block91648.hc11185319, hpExp := Block91648.hpExp1185319, ht := by decide },
  { original := ⟨91728, by norm_num⟩, p := 1185337, hp := Block91648.hp1185337, r := 77084, t := 439205, hrt := by decide, hc1 := Block91648.hc11185337, hpExp := Block91648.hpExp1185337, ht := by decide },
  { original := ⟨91729, by norm_num⟩, p := 1185337, hp := Block91648.hp1185337, r := 193650, t := 415395, hrt := by decide, hc1 := Block91648.hc11185337, hpExp := Block91648.hpExp1185337, ht := by decide },
  { original := ⟨91730, by norm_num⟩, p := 1185337, hp := Block91648.hp1185337, r := 373928, t := 330737, hrt := by decide, hc1 := Block91648.hc11185337, hpExp := Block91648.hpExp1185337, ht := by decide },
  { original := ⟨91731, by norm_num⟩, p := 1185343, hp := Block91648.hp1185343, r := 173830, t := 1100238, hrt := by decide, hc1 := Block91648.hc11185343, hpExp := Block91648.hpExp1185343, ht := by decide },
  { original := ⟨91732, by norm_num⟩, p := 1185361, hp := Block91648.hp1185361, r := 761255, t := 958963, hrt := by decide, hc1 := Block91648.hc11185361, hpExp := Block91648.hpExp1185361, ht := by decide },
  { original := ⟨91733, by norm_num⟩, p := 1185377, hp := Block91648.hp1185377, r := 242999, t := 1111253, hrt := by decide, hc1 := Block91648.hc11185377, hpExp := Block91648.hpExp1185377, ht := by decide },
  { original := ⟨91734, by norm_num⟩, p := 1185403, hp := Block91648.hp1185403, r := 295822, t := 355574, hrt := by decide, hc1 := Block91648.hc11185403, hpExp := Block91648.hpExp1185403, ht := by decide },
  { original := ⟨91735, by norm_num⟩, p := 1185439, hp := Block91648.hp1185439, r := 810017, t := 1010378, hrt := by decide, hc1 := Block91648.hc11185439, hpExp := Block91648.hpExp1185439, ht := by decide },
  { original := ⟨91736, by norm_num⟩, p := 1185469, hp := Block91648.hp1185469, r := 610846, t := 554827, hrt := by decide, hc1 := Block91648.hc11185469, hpExp := Block91648.hpExp1185469, ht := by decide },
  { original := ⟨91737, by norm_num⟩, p := 1185493, hp := Block91648.hp1185493, r := 522844, t := 1030228, hrt := by decide, hc1 := Block91648.hc11185493, hpExp := Block91648.hpExp1185493, ht := by decide },
  { original := ⟨91738, by norm_num⟩, p := 1185493, hp := Block91648.hp1185493, r := 675317, t := 1184538, hrt := by decide, hc1 := Block91648.hc11185493, hpExp := Block91648.hpExp1185493, ht := by decide },
  { original := ⟨91739, by norm_num⟩, p := 1185493, hp := Block91648.hp1185493, r := 875679, t := 156220, hrt := by decide, hc1 := Block91648.hc11185493, hpExp := Block91648.hpExp1185493, ht := by decide },
  { original := ⟨91740, by norm_num⟩, p := 1185511, hp := Block91648.hp1185511, r := 496673, t := 413798, hrt := by decide, hc1 := Block91648.hc11185511, hpExp := Block91648.hpExp1185511, ht := by decide },
  { original := ⟨91741, by norm_num⟩, p := 1185551, hp := Block91648.hp1185551, r := 1062932, t := 81395, hrt := by decide, hc1 := Block91648.hc11185551, hpExp := Block91648.hpExp1185551, ht := by decide },
  { original := ⟨91742, by norm_num⟩, p := 1185559, hp := Block91648.hp1185559, r := 1000817, t := 1077194, hrt := by decide, hc1 := Block91648.hc11185559, hpExp := Block91648.hpExp1185559, ht := by decide },
  { original := ⟨91743, by norm_num⟩, p := 1185601, hp := Block91648.hp1185601, r := 551588, t := 377871, hrt := by decide, hc1 := Block91648.hc11185601, hpExp := Block91648.hpExp1185601, ht := by decide },
  { original := ⟨91744, by norm_num⟩, p := 1185617, hp := Block91648.hp1185617, r := 120446, t := 1049913, hrt := by decide, hc1 := Block91648.hc11185617, hpExp := Block91648.hpExp1185617, ht := by decide },
  { original := ⟨91745, by norm_num⟩, p := 1185637, hp := Block91648.hp1185637, r := 205909, t := 85530, hrt := by decide, hc1 := Block91648.hc11185637, hpExp := Block91648.hpExp1185637, ht := by decide },
  { original := ⟨91746, by norm_num⟩, p := 1185637, hp := Block91648.hp1185637, r := 209333, t := 751872, hrt := by decide, hc1 := Block91648.hc11185637, hpExp := Block91648.hpExp1185637, ht := by decide },
  { original := ⟨91747, by norm_num⟩, p := 1185637, hp := Block91648.hp1185637, r := 702946, t := 348235, hrt := by decide, hc1 := Block91648.hc11185637, hpExp := Block91648.hpExp1185637, ht := by decide },
  { original := ⟨91748, by norm_num⟩, p := 1185643, hp := Block91648.hp1185643, r := 270298, t := 292319, hrt := by decide, hc1 := Block91648.hc11185643, hpExp := Block91648.hpExp1185643, ht := by decide },
  { original := ⟨91749, by norm_num⟩, p := 1185647, hp := Block91648.hp1185647, r := 976058, t := 170950, hrt := by decide, hc1 := Block91648.hc11185647, hpExp := Block91648.hpExp1185647, ht := by decide },
  { original := ⟨91750, by norm_num⟩, p := 1185661, hp := Block91648.hp1185661, r := 579624, t := 4024, hrt := by decide, hc1 := Block91648.hc11185661, hpExp := Block91648.hpExp1185661, ht := by decide },
  { original := ⟨91751, by norm_num⟩, p := 1185661, hp := Block91648.hp1185661, r := 795249, t := 557542, hrt := by decide, hc1 := Block91648.hc11185661, hpExp := Block91648.hpExp1185661, ht := by decide },
  { original := ⟨91752, by norm_num⟩, p := 1185661, hp := Block91648.hp1185661, r := 925966, t := 624095, hrt := by decide, hc1 := Block91648.hc11185661, hpExp := Block91648.hpExp1185661, ht := by decide },
  { original := ⟨91753, by norm_num⟩, p := 1185677, hp := Block91648.hp1185677, r := 313186, t := 48969, hrt := by decide, hc1 := Block91648.hc11185677, hpExp := Block91648.hpExp1185677, ht := by decide },
  { original := ⟨91754, by norm_num⟩, p := 1185677, hp := Block91648.hp1185677, r := 553604, t := 527245, hrt := by decide, hc1 := Block91648.hc11185677, hpExp := Block91648.hpExp1185677, ht := by decide },
  { original := ⟨91755, by norm_num⟩, p := 1185677, hp := Block91648.hp1185677, r := 811990, t := 609463, hrt := by decide, hc1 := Block91648.hc11185677, hpExp := Block91648.hpExp1185677, ht := by decide },
  { original := ⟨91756, by norm_num⟩, p := 1185683, hp := Block91648.hp1185683, r := 330130, t := 871282, hrt := by decide, hc1 := Block91648.hc11185683, hpExp := Block91648.hpExp1185683, ht := by decide },
  { original := ⟨91757, by norm_num⟩, p := 1185683, hp := Block91648.hp1185683, r := 436645, t := 834231, hrt := by decide, hc1 := Block91648.hc11185683, hpExp := Block91648.hpExp1185683, ht := by decide },
  { original := ⟨91758, by norm_num⟩, p := 1185683, hp := Block91648.hp1185683, r := 1045251, t := 665853, hrt := by decide, hc1 := Block91648.hc11185683, hpExp := Block91648.hpExp1185683, ht := by decide },
  { original := ⟨91759, by norm_num⟩, p := 1185697, hp := Block91648.hp1185697, r := 272792, t := 202226, hrt := by decide, hc1 := Block91648.hc11185697, hpExp := Block91648.hpExp1185697, ht := by decide },
  { original := ⟨91760, by norm_num⟩, p := 1185703, hp := Block91648.hp1185703, r := 129110, t := 181288, hrt := by decide, hc1 := Block91648.hc11185703, hpExp := Block91648.hpExp1185703, ht := by decide },
  { original := ⟨91761, by norm_num⟩, p := 1185703, hp := Block91648.hp1185703, r := 480905, t := 133503, hrt := by decide, hc1 := Block91648.hc11185703, hpExp := Block91648.hpExp1185703, ht := by decide },
  { original := ⟨91762, by norm_num⟩, p := 1185703, hp := Block91648.hp1185703, r := 1037161, t := 870912, hrt := by decide, hc1 := Block91648.hc11185703, hpExp := Block91648.hpExp1185703, ht := by decide },
  { original := ⟨91763, by norm_num⟩, p := 1185721, hp := Block91648.hp1185721, r := 513374, t := 535335, hrt := by decide, hc1 := Block91648.hc11185721, hpExp := Block91648.hpExp1185721, ht := by decide },
  { original := ⟨91764, by norm_num⟩, p := 1185787, hp := Block91648.hp1185787, r := 569078, t := 626468, hrt := by decide, hc1 := Block91648.hc11185787, hpExp := Block91648.hpExp1185787, ht := by decide },
  { original := ⟨91765, by norm_num⟩, p := 1185791, hp := Block91648.hp1185791, r := 258117, t := 765841, hrt := by decide, hc1 := Block91648.hc11185791, hpExp := Block91648.hpExp1185791, ht := by decide },
  { original := ⟨91766, by norm_num⟩, p := 1185797, hp := Block91648.hp1185797, r := 893076, t := 785351, hrt := by decide, hc1 := Block91648.hc11185797, hpExp := Block91648.hpExp1185797, ht := by decide },
  { original := ⟨91767, by norm_num⟩, p := 1185817, hp := Block91648.hp1185817, r := 659067, t := 149294, hrt := by decide, hc1 := Block91648.hc11185817, hpExp := Block91648.hpExp1185817, ht := by decide },
  { original := ⟨91768, by norm_num⟩, p := 1185823, hp := Block91648.hp1185823, r := 699221, t := 701054, hrt := by decide, hc1 := Block91648.hc11185823, hpExp := Block91648.hpExp1185823, ht := by decide },
  { original := ⟨91769, by norm_num⟩, p := 1185827, hp := Block91648.hp1185827, r := 1061384, t := 327261, hrt := by decide, hc1 := Block91648.hc11185827, hpExp := Block91648.hpExp1185827, ht := by decide },
  { original := ⟨91770, by norm_num⟩, p := 1185871, hp := Block91648.hp1185871, r := 1088184, t := 1041270, hrt := by decide, hc1 := Block91648.hc11185871, hpExp := Block91648.hpExp1185871, ht := by decide },
  { original := ⟨91771, by norm_num⟩, p := 1185883, hp := Block91648.hp1185883, r := 479272, t := 748362, hrt := by decide, hc1 := Block91648.hc11185883, hpExp := Block91648.hpExp1185883, ht := by decide },
  { original := ⟨91772, by norm_num⟩, p := 1185883, hp := Block91648.hp1185883, r := 488097, t := 748269, hrt := by decide, hc1 := Block91648.hc11185883, hpExp := Block91648.hpExp1185883, ht := by decide },
  { original := ⟨91773, by norm_num⟩, p := 1185883, hp := Block91648.hp1185883, r := 856610, t := 875135, hrt := by decide, hc1 := Block91648.hc11185883, hpExp := Block91648.hpExp1185883, ht := by decide },
  { original := ⟨91774, by norm_num⟩, p := 1185889, hp := Block91648.hp1185889, r := 325030, t := 15064, hrt := by decide, hc1 := Block91648.hc11185889, hpExp := Block91648.hpExp1185889, ht := by decide },
  { original := ⟨91775, by norm_num⟩, p := 1185889, hp := Block91648.hp1185889, r := 375018, t := 382105, hrt := by decide, hc1 := Block91648.hc11185889, hpExp := Block91648.hpExp1185889, ht := by decide },
  { original := ⟨91776, by norm_num⟩, p := 1185889, hp := Block91648.hp1185889, r := 502058, t := 788720, hrt := by decide, hc1 := Block91648.hc11185889, hpExp := Block91648.hpExp1185889, ht := by decide },
  { original := ⟨91777, by norm_num⟩, p := 1185893, hp := Block91648.hp1185893, r := 409269, t := 829192, hrt := by decide, hc1 := Block91648.hc11185893, hpExp := Block91648.hpExp1185893, ht := by decide },
  { original := ⟨91778, by norm_num⟩, p := 1185893, hp := Block91648.hp1185893, r := 605069, t := 162098, hrt := by decide, hc1 := Block91648.hc11185893, hpExp := Block91648.hpExp1185893, ht := by decide },
  { original := ⟨91779, by norm_num⟩, p := 1185893, hp := Block91648.hp1185893, r := 853462, t := 194603, hrt := by decide, hc1 := Block91648.hc11185893, hpExp := Block91648.hpExp1185893, ht := by decide },
  { original := ⟨91780, by norm_num⟩, p := 1185907, hp := Block91648.hp1185907, r := 14154, t := 987568, hrt := by decide, hc1 := Block91648.hc11185907, hpExp := Block91648.hpExp1185907, ht := by decide },
  { original := ⟨91781, by norm_num⟩, p := 1185907, hp := Block91648.hp1185907, r := 222246, t := 35440, hrt := by decide, hc1 := Block91648.hc11185907, hpExp := Block91648.hpExp1185907, ht := by decide },
  { original := ⟨91782, by norm_num⟩, p := 1185907, hp := Block91648.hp1185907, r := 810136, t := 162899, hrt := by decide, hc1 := Block91648.hc11185907, hpExp := Block91648.hpExp1185907, ht := by decide },
  { original := ⟨91783, by norm_num⟩, p := 1185929, hp := Block91648.hp1185929, r := 287583, t := 588062, hrt := by decide, hc1 := Block91648.hc11185929, hpExp := Block91648.hpExp1185929, ht := by decide },
  { original := ⟨91784, by norm_num⟩, p := 1185929, hp := Block91648.hp1185929, r := 348974, t := 576044, hrt := by decide, hc1 := Block91648.hc11185929, hpExp := Block91648.hpExp1185929, ht := by decide },
  { original := ⟨91785, by norm_num⟩, p := 1185929, hp := Block91648.hp1185929, r := 938968, t := 21823, hrt := by decide, hc1 := Block91648.hc11185929, hpExp := Block91648.hpExp1185929, ht := by decide },
  { original := ⟨91786, by norm_num⟩, p := 1185931, hp := Block91648.hp1185931, r := 131993, t := 607906, hrt := by decide, hc1 := Block91648.hc11185931, hpExp := Block91648.hpExp1185931, ht := by decide },
  { original := ⟨91787, by norm_num⟩, p := 1185979, hp := Block91648.hp1185979, r := 625631, t := 679987, hrt := by decide, hc1 := Block91648.hc11185979, hpExp := Block91648.hpExp1185979, ht := by decide },
  { original := ⟨91788, by norm_num⟩, p := 1186001, hp := Block91648.hp1186001, r := 1008012, t := 580875, hrt := by decide, hc1 := Block91648.hc11186001, hpExp := Block91648.hpExp1186001, ht := by decide },
  { original := ⟨91789, by norm_num⟩, p := 1186033, hp := Block91648.hp1186033, r := 123593, t := 257167, hrt := by decide, hc1 := Block91648.hc11186033, hpExp := Block91648.hpExp1186033, ht := by decide },
  { original := ⟨91790, by norm_num⟩, p := 1186057, hp := Block91648.hp1186057, r := 826052, t := 722728, hrt := by decide, hc1 := Block91648.hc11186057, hpExp := Block91648.hpExp1186057, ht := by decide },
  { original := ⟨91791, by norm_num⟩, p := 1186067, hp := Block91648.hp1186067, r := 235154, t := 413590, hrt := by decide, hc1 := Block91648.hc11186067, hpExp := Block91648.hpExp1186067, ht := by decide },
  { original := ⟨91792, by norm_num⟩, p := 1186067, hp := Block91648.hp1186067, r := 526656, t := 87740, hrt := by decide, hc1 := Block91648.hc11186067, hpExp := Block91648.hpExp1186067, ht := by decide },
  { original := ⟨91793, by norm_num⟩, p := 1186067, hp := Block91648.hp1186067, r := 1144011, t := 684737, hrt := by decide, hc1 := Block91648.hc11186067, hpExp := Block91648.hpExp1186067, ht := by decide },
  { original := ⟨91794, by norm_num⟩, p := 1186079, hp := Block91648.hp1186079, r := 533889, t := 1041015, hrt := by decide, hc1 := Block91648.hc11186079, hpExp := Block91648.hpExp1186079, ht := by decide },
  { original := ⟨91795, by norm_num⟩, p := 1186111, hp := Block91648.hp1186111, r := 625899, t := 1164853, hrt := by decide, hc1 := Block91648.hc11186111, hpExp := Block91648.hpExp1186111, ht := by decide },
  { original := ⟨91796, by norm_num⟩, p := 1186121, hp := Block91648.hp1186121, r := 1043734, t := 597816, hrt := by decide, hc1 := Block91648.hc11186121, hpExp := Block91648.hpExp1186121, ht := by decide },
  { original := ⟨91797, by norm_num⟩, p := 1186147, hp := Block91648.hp1186147, r := 591, t := 652483, hrt := by decide, hc1 := Block91648.hc11186147, hpExp := Block91648.hpExp1186147, ht := by decide },
  { original := ⟨91798, by norm_num⟩, p := 1186169, hp := Block91648.hp1186169, r := 279881, t := 971838, hrt := by decide, hc1 := Block91648.hc11186169, hpExp := Block91648.hpExp1186169, ht := by decide },
  { original := ⟨91799, by norm_num⟩, p := 1186169, hp := Block91648.hp1186169, r := 571592, t := 301939, hrt := by decide, hc1 := Block91648.hc11186169, hpExp := Block91648.hpExp1186169, ht := by decide },
  { original := ⟨91800, by norm_num⟩, p := 1186169, hp := Block91648.hp1186169, r := 618584, t := 1098561, hrt := by decide, hc1 := Block91648.hc11186169, hpExp := Block91648.hpExp1186169, ht := by decide },
  { original := ⟨91801, by norm_num⟩, p := 1186231, hp := Block91648.hp1186231, r := 636753, t := 893235, hrt := by decide, hc1 := Block91648.hc11186231, hpExp := Block91648.hpExp1186231, ht := by decide },
  { original := ⟨91802, by norm_num⟩, p := 1186231, hp := Block91648.hp1186231, r := 730281, t := 681728, hrt := by decide, hc1 := Block91648.hc11186231, hpExp := Block91648.hpExp1186231, ht := by decide },
  { original := ⟨91803, by norm_num⟩, p := 1186231, hp := Block91648.hp1186231, r := 947290, t := 797499, hrt := by decide, hc1 := Block91648.hc11186231, hpExp := Block91648.hpExp1186231, ht := by decide },
  { original := ⟨91804, by norm_num⟩, p := 1186249, hp := Block91648.hp1186249, r := 49810, t := 1008024, hrt := by decide, hc1 := Block91648.hc11186249, hpExp := Block91648.hpExp1186249, ht := by decide },
  { original := ⟨91805, by norm_num⟩, p := 1186249, hp := Block91648.hp1186249, r := 50933, t := 838028, hrt := by decide, hc1 := Block91648.hc11186249, hpExp := Block91648.hpExp1186249, ht := by decide },
  { original := ⟨91806, by norm_num⟩, p := 1186249, hp := Block91648.hp1186249, r := 809515, t := 526446, hrt := by decide, hc1 := Block91648.hc11186249, hpExp := Block91648.hpExp1186249, ht := by decide },
  { original := ⟨91807, by norm_num⟩, p := 1186259, hp := Block91648.hp1186259, r := 110252, t := 800436, hrt := by decide, hc1 := Block91648.hc11186259, hpExp := Block91648.hpExp1186259, ht := by decide },
  { original := ⟨91808, by norm_num⟩, p := 1186291, hp := Block91648.hp1186291, r := 277248, t := 643026, hrt := by decide, hc1 := Block91648.hc11186291, hpExp := Block91648.hpExp1186291, ht := by decide },
  { original := ⟨91809, by norm_num⟩, p := 1186291, hp := Block91648.hp1186291, r := 350944, t := 334778, hrt := by decide, hc1 := Block91648.hc11186291, hpExp := Block91648.hpExp1186291, ht := by decide },
  { original := ⟨91810, by norm_num⟩, p := 1186291, hp := Block91648.hp1186291, r := 1119002, t := 208487, hrt := by decide, hc1 := Block91648.hc11186291, hpExp := Block91648.hpExp1186291, ht := by decide },
  { original := ⟨91811, by norm_num⟩, p := 1186321, hp := Block91648.hp1186321, r := 1073008, t := 1143216, hrt := by decide, hc1 := Block91648.hc11186321, hpExp := Block91648.hpExp1186321, ht := by decide },
  { original := ⟨91812, by norm_num⟩, p := 1186351, hp := Block91648.hp1186351, r := 308458, t := 364620, hrt := by decide, hc1 := Block91648.hc11186351, hpExp := Block91648.hpExp1186351, ht := by decide },
  { original := ⟨91813, by norm_num⟩, p := 1186373, hp := Block91648.hp1186373, r := 836656, t := 578654, hrt := by decide, hc1 := Block91648.hc11186373, hpExp := Block91648.hpExp1186373, ht := by decide },
  { original := ⟨91814, by norm_num⟩, p := 1186403, hp := Block91648.hp1186403, r := 795816, t := 464295, hrt := by decide, hc1 := Block91648.hc11186403, hpExp := Block91648.hpExp1186403, ht := by decide },
  { original := ⟨91815, by norm_num⟩, p := 1186403, hp := Block91648.hp1186403, r := 816582, t := 706841, hrt := by decide, hc1 := Block91648.hc11186403, hpExp := Block91648.hpExp1186403, ht := by decide },
  { original := ⟨91816, by norm_num⟩, p := 1186403, hp := Block91648.hp1186403, r := 1166855, t := 15267, hrt := by decide, hc1 := Block91648.hc11186403, hpExp := Block91648.hpExp1186403, ht := by decide },
  { original := ⟨91817, by norm_num⟩, p := 1186411, hp := Block91648.hp1186411, r := 435733, t := 1113253, hrt := by decide, hc1 := Block91648.hc11186411, hpExp := Block91648.hpExp1186411, ht := by decide },
  { original := ⟨91818, by norm_num⟩, p := 1186439, hp := Block91648.hp1186439, r := 164470, t := 693282, hrt := by decide, hc1 := Block91648.hc11186439, hpExp := Block91648.hpExp1186439, ht := by decide },
  { original := ⟨91819, by norm_num⟩, p := 1186441, hp := Block91648.hp1186441, r := 634928, t := 1091396, hrt := by decide, hc1 := Block91648.hc11186441, hpExp := Block91648.hpExp1186441, ht := by decide },
  { original := ⟨91820, by norm_num⟩, p := 1186489, hp := Block91648.hp1186489, r := 193121, t := 3746, hrt := by decide, hc1 := Block91648.hc11186489, hpExp := Block91648.hpExp1186489, ht := by decide },
  { original := ⟨91821, by norm_num⟩, p := 1186517, hp := Block91648.hp1186517, r := 200041, t := 269897, hrt := by decide, hc1 := Block91648.hc11186517, hpExp := Block91648.hpExp1186517, ht := by decide },
  { original := ⟨91822, by norm_num⟩, p := 1186517, hp := Block91648.hp1186517, r := 252167, t := 234592, hrt := by decide, hc1 := Block91648.hc11186517, hpExp := Block91648.hpExp1186517, ht := by decide },
  { original := ⟨91823, by norm_num⟩, p := 1186517, hp := Block91648.hp1186517, r := 470323, t := 682028, hrt := by decide, hc1 := Block91648.hc11186517, hpExp := Block91648.hpExp1186517, ht := by decide },
  { original := ⟨91824, by norm_num⟩, p := 1186519, hp := Block91648.hp1186519, r := 320513, t := 447411, hrt := by decide, hc1 := Block91648.hc11186519, hpExp := Block91648.hpExp1186519, ht := by decide },
  { original := ⟨91825, by norm_num⟩, p := 1186519, hp := Block91648.hp1186519, r := 357782, t := 13824, hrt := by decide, hc1 := Block91648.hc11186519, hpExp := Block91648.hpExp1186519, ht := by decide },
  { original := ⟨91826, by norm_num⟩, p := 1186519, hp := Block91648.hp1186519, r := 960839, t := 725284, hrt := by decide, hc1 := Block91648.hc11186519, hpExp := Block91648.hpExp1186519, ht := by decide },
  { original := ⟨91827, by norm_num⟩, p := 1186541, hp := Block91648.hp1186541, r := 192262, t := 797457, hrt := by decide, hc1 := Block91648.hc11186541, hpExp := Block91648.hpExp1186541, ht := by decide },
  { original := ⟨91828, by norm_num⟩, p := 1186573, hp := Block91648.hp1186573, r := 1150836, t := 458947, hrt := by decide, hc1 := Block91648.hc11186573, hpExp := Block91648.hpExp1186573, ht := by decide },
  { original := ⟨91829, by norm_num⟩, p := 1186621, hp := Block91648.hp1186621, r := 169107, t := 1057994, hrt := by decide, hc1 := Block91648.hc11186621, hpExp := Block91648.hpExp1186621, ht := by decide },
  { original := ⟨91830, by norm_num⟩, p := 1186621, hp := Block91648.hp1186621, r := 400117, t := 1083423, hrt := by decide, hc1 := Block91648.hc11186621, hpExp := Block91648.hpExp1186621, ht := by decide },
  { original := ⟨91831, by norm_num⟩, p := 1186621, hp := Block91648.hp1186621, r := 643885, t := 231825, hrt := by decide, hc1 := Block91648.hc11186621, hpExp := Block91648.hpExp1186621, ht := by decide },
  { original := ⟨91832, by norm_num⟩, p := 1186657, hp := Block91648.hp1186657, r := 709493, t := 347067, hrt := by decide, hc1 := Block91648.hc11186657, hpExp := Block91648.hpExp1186657, ht := by decide },
  { original := ⟨91833, by norm_num⟩, p := 1186693, hp := Block91648.hp1186693, r := 379859, t := 813032, hrt := by decide, hc1 := Block91648.hc11186693, hpExp := Block91648.hpExp1186693, ht := by decide },
  { original := ⟨91834, by norm_num⟩, p := 1186697, hp := Block91648.hp1186697, r := 405146, t := 397458, hrt := by decide, hc1 := Block91648.hc11186697, hpExp := Block91648.hpExp1186697, ht := by decide },
  { original := ⟨91835, by norm_num⟩, p := 1186739, hp := Block91648.hp1186739, r := 1144854, t := 416724, hrt := by decide, hc1 := Block91648.hc11186739, hpExp := Block91648.hpExp1186739, ht := by decide },
  { original := ⟨91836, by norm_num⟩, p := 1186741, hp := Block91648.hp1186741, r := 677347, t := 181340, hrt := by decide, hc1 := Block91648.hc11186741, hpExp := Block91648.hpExp1186741, ht := by decide },
  { original := ⟨91837, by norm_num⟩, p := 1186751, hp := Block91648.hp1186751, r := 284584, t := 1024802, hrt := by decide, hc1 := Block91648.hc11186751, hpExp := Block91648.hpExp1186751, ht := by decide },
  { original := ⟨91838, by norm_num⟩, p := 1186751, hp := Block91648.hp1186751, r := 560676, t := 1016989, hrt := by decide, hc1 := Block91648.hc11186751, hpExp := Block91648.hpExp1186751, ht := by decide },
  { original := ⟨91839, by norm_num⟩, p := 1186751, hp := Block91648.hp1186751, r := 1033323, t := 331711, hrt := by decide, hc1 := Block91648.hc11186751, hpExp := Block91648.hpExp1186751, ht := by decide },
  { original := ⟨91840, by norm_num⟩, p := 1186769, hp := Block91648.hp1186769, r := 115369, t := 65630, hrt := by decide, hc1 := Block91648.hc11186769, hpExp := Block91648.hpExp1186769, ht := by decide },
  { original := ⟨91841, by norm_num⟩, p := 1186769, hp := Block91648.hp1186769, r := 238496, t := 990530, hrt := by decide, hc1 := Block91648.hc11186769, hpExp := Block91648.hpExp1186769, ht := by decide },
  { original := ⟨91842, by norm_num⟩, p := 1186769, hp := Block91648.hp1186769, r := 537628, t := 130609, hrt := by decide, hc1 := Block91648.hc11186769, hpExp := Block91648.hpExp1186769, ht := by decide },
  { original := ⟨91843, by norm_num⟩, p := 1186789, hp := Block91648.hp1186789, r := 799358, t := 206397, hrt := by decide, hc1 := Block91648.hc11186789, hpExp := Block91648.hpExp1186789, ht := by decide },
  { original := ⟨91844, by norm_num⟩, p := 1186807, hp := Block91648.hp1186807, r := 132447, t := 209090, hrt := by decide, hc1 := Block91648.hc11186807, hpExp := Block91648.hpExp1186807, ht := by decide },
  { original := ⟨91845, by norm_num⟩, p := 1186811, hp := Block91648.hp1186811, r := 572194, t := 338626, hrt := by decide, hc1 := Block91648.hc11186811, hpExp := Block91648.hpExp1186811, ht := by decide },
  { original := ⟨91846, by norm_num⟩, p := 1186811, hp := Block91648.hp1186811, r := 695945, t := 262312, hrt := by decide, hc1 := Block91648.hc11186811, hpExp := Block91648.hpExp1186811, ht := by decide },
  { original := ⟨91847, by norm_num⟩, p := 1186811, hp := Block91648.hp1186811, r := 736359, t := 585873, hrt := by decide, hc1 := Block91648.hc11186811, hpExp := Block91648.hpExp1186811, ht := by decide },
  { original := ⟨91848, by norm_num⟩, p := 1186813, hp := Block91648.hp1186813, r := 651374, t := 351386, hrt := by decide, hc1 := Block91648.hc11186813, hpExp := Block91648.hpExp1186813, ht := by decide },
  { original := ⟨91849, by norm_num⟩, p := 1186813, hp := Block91648.hp1186813, r := 1111974, t := 199047, hrt := by decide, hc1 := Block91648.hc11186813, hpExp := Block91648.hpExp1186813, ht := by decide },
  { original := ⟨91850, by norm_num⟩, p := 1186813, hp := Block91648.hp1186813, r := 1136186, t := 636380, hrt := by decide, hc1 := Block91648.hc11186813, hpExp := Block91648.hpExp1186813, ht := by decide },
  { original := ⟨91851, by norm_num⟩, p := 1186837, hp := Block91648.hp1186837, r := 919776, t := 241384, hrt := by decide, hc1 := Block91648.hc11186837, hpExp := Block91648.hpExp1186837, ht := by decide },
  { original := ⟨91852, by norm_num⟩, p := 1186841, hp := Block91648.hp1186841, r := 912092, t := 1056019, hrt := by decide, hc1 := Block91648.hc11186841, hpExp := Block91648.hpExp1186841, ht := by decide },
  { original := ⟨91853, by norm_num⟩, p := 1186879, hp := Block91648.hp1186879, r := 334754, t := 926114, hrt := by decide, hc1 := Block91648.hc11186879, hpExp := Block91648.hpExp1186879, ht := by decide },
  { original := ⟨91854, by norm_num⟩, p := 1186931, hp := Block91648.hp1186931, r := 414383, t := 734755, hrt := by decide, hc1 := Block91648.hc11186931, hpExp := Block91648.hpExp1186931, ht := by decide },
  { original := ⟨91855, by norm_num⟩, p := 1186931, hp := Block91648.hp1186931, r := 460893, t := 134863, hrt := by decide, hc1 := Block91648.hc11186931, hpExp := Block91648.hpExp1186931, ht := by decide },
  { original := ⟨91856, by norm_num⟩, p := 1186931, hp := Block91648.hp1186931, r := 635369, t := 317313, hrt := by decide, hc1 := Block91648.hc11186931, hpExp := Block91648.hpExp1186931, ht := by decide },
  { original := ⟨91857, by norm_num⟩, p := 1186937, hp := Block91648.hp1186937, r := 267266, t := 807751, hrt := by decide, hc1 := Block91648.hc11186937, hpExp := Block91648.hpExp1186937, ht := by decide },
  { original := ⟨91858, by norm_num⟩, p := 1186937, hp := Block91648.hp1186937, r := 350693, t := 185602, hrt := by decide, hc1 := Block91648.hc11186937, hpExp := Block91648.hpExp1186937, ht := by decide },
  { original := ⟨91859, by norm_num⟩, p := 1186937, hp := Block91648.hp1186937, r := 768347, t := 193584, hrt := by decide, hc1 := Block91648.hc11186937, hpExp := Block91648.hpExp1186937, ht := by decide },
  { original := ⟨91860, by norm_num⟩, p := 1186963, hp := Block91648.hp1186963, r := 515840, t := 549347, hrt := by decide, hc1 := Block91648.hc11186963, hpExp := Block91648.hpExp1186963, ht := by decide },
  { original := ⟨91861, by norm_num⟩, p := 1186981, hp := Block91648.hp1186981, r := 921289, t := 139775, hrt := by decide, hc1 := Block91648.hc11186981, hpExp := Block91648.hpExp1186981, ht := by decide },
  { original := ⟨91862, by norm_num⟩, p := 1187003, hp := Block91648.hp1187003, r := 1051785, t := 211783, hrt := by decide, hc1 := Block91648.hc11187003, hpExp := Block91648.hpExp1187003, ht := by decide },
  { original := ⟨91863, by norm_num⟩, p := 1187009, hp := Block91648.hp1187009, r := 1005360, t := 965864, hrt := by decide, hc1 := Block91648.hc11187009, hpExp := Block91648.hpExp1187009, ht := by decide },
  { original := ⟨91864, by norm_num⟩, p := 1187047, hp := Block91648.hp1187047, r := 455014, t := 830769, hrt := by decide, hc1 := Block91648.hc11187047, hpExp := Block91648.hpExp1187047, ht := by decide },
  { original := ⟨91865, by norm_num⟩, p := 1187047, hp := Block91648.hp1187047, r := 544553, t := 412756, hrt := by decide, hc1 := Block91648.hc11187047, hpExp := Block91648.hpExp1187047, ht := by decide },
  { original := ⟨91866, by norm_num⟩, p := 1187047, hp := Block91648.hp1187047, r := 919510, t := 1130569, hrt := by decide, hc1 := Block91648.hc11187047, hpExp := Block91648.hpExp1187047, ht := by decide },
  { original := ⟨91867, by norm_num⟩, p := 1187051, hp := Block91648.hp1187051, r := 318340, t := 1115418, hrt := by decide, hc1 := Block91648.hc11187051, hpExp := Block91648.hpExp1187051, ht := by decide },
  { original := ⟨91868, by norm_num⟩, p := 1187051, hp := Block91648.hp1187051, r := 347310, t := 420952, hrt := by decide, hc1 := Block91648.hc11187051, hpExp := Block91648.hpExp1187051, ht := by decide },
  { original := ⟨91869, by norm_num⟩, p := 1187051, hp := Block91648.hp1187051, r := 982921, t := 837732, hrt := by decide, hc1 := Block91648.hc11187051, hpExp := Block91648.hpExp1187051, ht := by decide },
  { original := ⟨91870, by norm_num⟩, p := 1187089, hp := Block91648.hp1187089, r := 911953, t := 104023, hrt := by decide, hc1 := Block91648.hc11187089, hpExp := Block91648.hpExp1187089, ht := by decide },
  { original := ⟨91871, by norm_num⟩, p := 1187107, hp := Block91648.hp1187107, r := 300079, t := 850196, hrt := by decide, hc1 := Block91648.hc11187107, hpExp := Block91648.hpExp1187107, ht := by decide },
  { original := ⟨91872, by norm_num⟩, p := 1187117, hp := Block91648.hp1187117, r := 718785, t := 309406, hrt := by decide, hc1 := Block91648.hc11187117, hpExp := Block91648.hpExp1187117, ht := by decide },
  { original := ⟨91873, by norm_num⟩, p := 1187141, hp := Block91648.hp1187141, r := 106102, t := 944280, hrt := by decide, hc1 := Block91648.hc11187141, hpExp := Block91648.hpExp1187141, ht := by decide },
  { original := ⟨91874, by norm_num⟩, p := 1187141, hp := Block91648.hp1187141, r := 232321, t := 746400, hrt := by decide, hc1 := Block91648.hc11187141, hpExp := Block91648.hpExp1187141, ht := by decide },
  { original := ⟨91875, by norm_num⟩, p := 1187141, hp := Block91648.hp1187141, r := 742950, t := 683602, hrt := by decide, hc1 := Block91648.hc11187141, hpExp := Block91648.hpExp1187141, ht := by decide },
  { original := ⟨91876, by norm_num⟩, p := 1187167, hp := Block91648.hp1187167, r := 1026734, t := 210450, hrt := by decide, hc1 := Block91648.hc11187167, hpExp := Block91648.hpExp1187167, ht := by decide },
  { original := ⟨91877, by norm_num⟩, p := 1187189, hp := Block91648.hp1187189, r := 234146, t := 956311, hrt := by decide, hc1 := Block91648.hc11187189, hpExp := Block91648.hpExp1187189, ht := by decide },
  { original := ⟨91878, by norm_num⟩, p := 1187201, hp := Block91648.hp1187201, r := 290032, t := 153159, hrt := by decide, hc1 := Block91648.hc11187201, hpExp := Block91648.hpExp1187201, ht := by decide },
  { original := ⟨91879, by norm_num⟩, p := 1187227, hp := Block91648.hp1187227, r := 64307, t := 2021, hrt := by decide, hc1 := Block91648.hc11187227, hpExp := Block91648.hpExp1187227, ht := by decide },
  { original := ⟨91880, by norm_num⟩, p := 1187233, hp := Block91648.hp1187233, r := 286872, t := 639479, hrt := by decide, hc1 := Block91648.hc11187233, hpExp := Block91648.hpExp1187233, ht := by decide },
  { original := ⟨91881, by norm_num⟩, p := 1187233, hp := Block91648.hp1187233, r := 316475, t := 55945, hrt := by decide, hc1 := Block91648.hc11187233, hpExp := Block91648.hpExp1187233, ht := by decide },
  { original := ⟨91882, by norm_num⟩, p := 1187233, hp := Block91648.hp1187233, r := 1099116, t := 491809, hrt := by decide, hc1 := Block91648.hc11187233, hpExp := Block91648.hpExp1187233, ht := by decide },
  { original := ⟨91883, by norm_num⟩, p := 1187239, hp := Block91648.hp1187239, r := 807015, t := 635966, hrt := by decide, hc1 := Block91648.hc11187239, hpExp := Block91648.hpExp1187239, ht := by decide },
  { original := ⟨91884, by norm_num⟩, p := 1187261, hp := Block91648.hp1187261, r := 248011, t := 1125717, hrt := by decide, hc1 := Block91648.hc11187261, hpExp := Block91648.hpExp1187261, ht := by decide },
  { original := ⟨91885, by norm_num⟩, p := 1187279, hp := Block91648.hp1187279, r := 699610, t := 340141, hrt := by decide, hc1 := Block91648.hc11187279, hpExp := Block91648.hpExp1187279, ht := by decide },
  { original := ⟨91886, by norm_num⟩, p := 1187309, hp := Block91648.hp1187309, r := 939973, t := 389242, hrt := by decide, hc1 := Block91648.hc11187309, hpExp := Block91648.hpExp1187309, ht := by decide },
  { original := ⟨91887, by norm_num⟩, p := 1187311, hp := Block91648.hp1187311, r := 133053, t := 69749, hrt := by decide, hc1 := Block91648.hc11187311, hpExp := Block91648.hpExp1187311, ht := by decide },
  { original := ⟨91888, by norm_num⟩, p := 1187339, hp := Block91648.hp1187339, r := 542319, t := 247290, hrt := by decide, hc1 := Block91648.hc11187339, hpExp := Block91648.hpExp1187339, ht := by decide },
  { original := ⟨91889, by norm_num⟩, p := 1187341, hp := Block91648.hp1187341, r := 975159, t := 918326, hrt := by decide, hc1 := Block91648.hc11187341, hpExp := Block91648.hpExp1187341, ht := by decide },
  { original := ⟨91890, by norm_num⟩, p := 1187357, hp := Block91648.hp1187357, r := 504732, t := 1177453, hrt := by decide, hc1 := Block91648.hc11187357, hpExp := Block91648.hpExp1187357, ht := by decide },
  { original := ⟨91891, by norm_num⟩, p := 1187357, hp := Block91648.hp1187357, r := 562909, t := 526352, hrt := by decide, hc1 := Block91648.hc11187357, hpExp := Block91648.hpExp1187357, ht := by decide },
  { original := ⟨91892, by norm_num⟩, p := 1187357, hp := Block91648.hp1187357, r := 651391, t := 670909, hrt := by decide, hc1 := Block91648.hc11187357, hpExp := Block91648.hpExp1187357, ht := by decide },
  { original := ⟨91893, by norm_num⟩, p := 1187363, hp := Block91648.hp1187363, r := 889177, t := 414236, hrt := by decide, hc1 := Block91648.hc11187363, hpExp := Block91648.hpExp1187363, ht := by decide },
  { original := ⟨91894, by norm_num⟩, p := 1187369, hp := Block91648.hp1187369, r := 350772, t := 214688, hrt := by decide, hc1 := Block91648.hc11187369, hpExp := Block91648.hpExp1187369, ht := by decide },
  { original := ⟨91895, by norm_num⟩, p := 1187383, hp := Block91648.hp1187383, r := 50305, t := 553264, hrt := by decide, hc1 := Block91648.hc11187383, hpExp := Block91648.hpExp1187383, ht := by decide },
  { original := ⟨91896, by norm_num⟩, p := 1187387, hp := Block91648.hp1187387, r := 373433, t := 331014, hrt := by decide, hc1 := Block91648.hc11187387, hpExp := Block91648.hpExp1187387, ht := by decide },
  { original := ⟨91897, by norm_num⟩, p := 1187387, hp := Block91648.hp1187387, r := 376768, t := 780635, hrt := by decide, hc1 := Block91648.hc11187387, hpExp := Block91648.hpExp1187387, ht := by decide },
  { original := ⟨91898, by norm_num⟩, p := 1187387, hp := Block91648.hp1187387, r := 605100, t := 75738, hrt := by decide, hc1 := Block91648.hc11187387, hpExp := Block91648.hpExp1187387, ht := by decide },
  { original := ⟨91899, by norm_num⟩, p := 1187413, hp := Block91648.hp1187413, r := 1028575, t := 1033121, hrt := by decide, hc1 := Block91648.hc11187413, hpExp := Block91648.hpExp1187413, ht := by decide },
  { original := ⟨91900, by norm_num⟩, p := 1187429, hp := Block91648.hp1187429, r := 1127732, t := 218426, hrt := by decide, hc1 := Block91648.hc11187429, hpExp := Block91648.hpExp1187429, ht := by decide },
  { original := ⟨91901, by norm_num⟩, p := 1187453, hp := Block91648.hp1187453, r := 570824, t := 40926, hrt := by decide, hc1 := Block91648.hc11187453, hpExp := Block91648.hpExp1187453, ht := by decide },
  { original := ⟨91902, by norm_num⟩, p := 1187471, hp := Block91648.hp1187471, r := 822438, t := 778871, hrt := by decide, hc1 := Block91648.hc11187471, hpExp := Block91648.hpExp1187471, ht := by decide },
  { original := ⟨91903, by norm_num⟩, p := 1187479, hp := Block91648.hp1187479, r := 624860, t := 303641, hrt := by decide, hc1 := Block91648.hc11187479, hpExp := Block91648.hpExp1187479, ht := by decide },
  { original := ⟨91904, by norm_num⟩, p := 1187507, hp := Block91648.hp1187507, r := 533844, t := 177723, hrt := by decide, hc1 := Block91648.hc11187507, hpExp := Block91648.hpExp1187507, ht := by decide },
  { original := ⟨91905, by norm_num⟩, p := 1187509, hp := Block91648.hp1187509, r := 662379, t := 445444, hrt := by decide, hc1 := Block91648.hc11187509, hpExp := Block91648.hpExp1187509, ht := by decide },
  { original := ⟨91906, by norm_num⟩, p := 1187539, hp := Block91648.hp1187539, r := 410560, t := 680759, hrt := by decide, hc1 := Block91648.hc11187539, hpExp := Block91648.hpExp1187539, ht := by decide },
  { original := ⟨91907, by norm_num⟩, p := 1187587, hp := Block91648.hp1187587, r := 217776, t := 42595, hrt := by decide, hc1 := Block91648.hc11187587, hpExp := Block91648.hpExp1187587, ht := by decide },
  { original := ⟨91908, by norm_num⟩, p := 1187629, hp := Block91648.hp1187629, r := 102647, t := 1181086, hrt := by decide, hc1 := Block91648.hc11187629, hpExp := Block91648.hpExp1187629, ht := by decide },
  { original := ⟨91909, by norm_num⟩, p := 1187629, hp := Block91648.hp1187629, r := 989794, t := 737000, hrt := by decide, hc1 := Block91648.hc11187629, hpExp := Block91648.hpExp1187629, ht := by decide },
  { original := ⟨91910, by norm_num⟩, p := 1187629, hp := Block91648.hp1187629, r := 1061901, t := 457172, hrt := by decide, hc1 := Block91648.hc11187629, hpExp := Block91648.hpExp1187629, ht := by decide },
  { original := ⟨91911, by norm_num⟩, p := 1187639, hp := Block91648.hp1187639, r := 962971, t := 1128939, hrt := by decide, hc1 := Block91648.hc11187639, hpExp := Block91648.hpExp1187639, ht := by decide },
  { original := ⟨91912, by norm_num⟩, p := 1187687, hp := Block91648.hp1187687, r := 611800, t := 629297, hrt := by decide, hc1 := Block91648.hc11187687, hpExp := Block91648.hpExp1187687, ht := by decide },
  { original := ⟨91913, by norm_num⟩, p := 1187699, hp := Block91648.hp1187699, r := 951951, t := 154813, hrt := by decide, hc1 := Block91648.hc11187699, hpExp := Block91648.hpExp1187699, ht := by decide },
  { original := ⟨91914, by norm_num⟩, p := 1187707, hp := Block91648.hp1187707, r := 1050510, t := 193393, hrt := by decide, hc1 := Block91648.hc11187707, hpExp := Block91648.hpExp1187707, ht := by decide },
  { original := ⟨91915, by norm_num⟩, p := 1187717, hp := Block91648.hp1187717, r := 737756, t := 982426, hrt := by decide, hc1 := Block91648.hc11187717, hpExp := Block91648.hpExp1187717, ht := by decide },
  { original := ⟨91916, by norm_num⟩, p := 1187723, hp := Block91648.hp1187723, r := 1085110, t := 339259, hrt := by decide, hc1 := Block91648.hc11187723, hpExp := Block91648.hpExp1187723, ht := by decide },
  { original := ⟨91917, by norm_num⟩, p := 1187741, hp := Block91648.hp1187741, r := 959923, t := 872905, hrt := by decide, hc1 := Block91648.hc11187741, hpExp := Block91648.hpExp1187741, ht := by decide },
  { original := ⟨91918, by norm_num⟩, p := 1187761, hp := Block91648.hp1187761, r := 337809, t := 1089209, hrt := by decide, hc1 := Block91648.hc11187761, hpExp := Block91648.hpExp1187761, ht := by decide },
  { original := ⟨91919, by norm_num⟩, p := 1187801, hp := Block91648.hp1187801, r := 865062, t := 1141256, hrt := by decide, hc1 := Block91648.hc11187801, hpExp := Block91648.hpExp1187801, ht := by decide },
  { original := ⟨91920, by norm_num⟩, p := 1187803, hp := Block91648.hp1187803, r := 915025, t := 322697, hrt := by decide, hc1 := Block91648.hc11187803, hpExp := Block91648.hpExp1187803, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime91648 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert91648 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert91648_original : CertSeq 91648 cert91648 := by intro i; fin_cases i <;> rfl

theorem cert91648_rawRoot (i : Fin 256) : rawEval (cert91648 i).p (cert91648 i).r = 0 := by
  exact cert_rawRoot (cert91648 i)

@[simp] theorem prime91648_absNorm (i : Fin 256) :
    (prime91648 i).asIdeal.absNorm = (cert91648 i).p := by
  simp [prime91648]

@[simp] theorem prime91648_inertiaDeg (i : Fin 256) :
    (prime91648 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime91648]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert91648_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert91648_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91648_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91648_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
