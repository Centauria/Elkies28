import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block86784
theorem hp1115327 : Nat.Prime 1115327 := by norm_num
theorem hc11115327 : (K28Cubic.c1 : ZMod 1115327) ≠ 0 := by decide
theorem hpExp1115327 : ¬ 1115327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115329 : Nat.Prime 1115329 := by norm_num
theorem hc11115329 : (K28Cubic.c1 : ZMod 1115329) ≠ 0 := by decide
theorem hpExp1115329 : ¬ 1115329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115351 : Nat.Prime 1115351 := by norm_num
theorem hc11115351 : (K28Cubic.c1 : ZMod 1115351) ≠ 0 := by decide
theorem hpExp1115351 : ¬ 1115351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115381 : Nat.Prime 1115381 := by norm_num
theorem hc11115381 : (K28Cubic.c1 : ZMod 1115381) ≠ 0 := by decide
theorem hpExp1115381 : ¬ 1115381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115399 : Nat.Prime 1115399 := by norm_num
theorem hc11115399 : (K28Cubic.c1 : ZMod 1115399) ≠ 0 := by decide
theorem hpExp1115399 : ¬ 1115399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115407 : Nat.Prime 1115407 := by norm_num
theorem hc11115407 : (K28Cubic.c1 : ZMod 1115407) ≠ 0 := by decide
theorem hpExp1115407 : ¬ 1115407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115417 : Nat.Prime 1115417 := by norm_num
theorem hc11115417 : (K28Cubic.c1 : ZMod 1115417) ≠ 0 := by decide
theorem hpExp1115417 : ¬ 1115417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115449 : Nat.Prime 1115449 := by norm_num
theorem hc11115449 : (K28Cubic.c1 : ZMod 1115449) ≠ 0 := by decide
theorem hpExp1115449 : ¬ 1115449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115497 : Nat.Prime 1115497 := by norm_num
theorem hc11115497 : (K28Cubic.c1 : ZMod 1115497) ≠ 0 := by decide
theorem hpExp1115497 : ¬ 1115497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115519 : Nat.Prime 1115519 := by norm_num
theorem hc11115519 : (K28Cubic.c1 : ZMod 1115519) ≠ 0 := by decide
theorem hpExp1115519 : ¬ 1115519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115531 : Nat.Prime 1115531 := by norm_num
theorem hc11115531 : (K28Cubic.c1 : ZMod 1115531) ≠ 0 := by decide
theorem hpExp1115531 : ¬ 1115531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115533 : Nat.Prime 1115533 := by norm_num
theorem hc11115533 : (K28Cubic.c1 : ZMod 1115533) ≠ 0 := by decide
theorem hpExp1115533 : ¬ 1115533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115551 : Nat.Prime 1115551 := by norm_num
theorem hc11115551 : (K28Cubic.c1 : ZMod 1115551) ≠ 0 := by decide
theorem hpExp1115551 : ¬ 1115551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115567 : Nat.Prime 1115567 := by norm_num
theorem hc11115567 : (K28Cubic.c1 : ZMod 1115567) ≠ 0 := by decide
theorem hpExp1115567 : ¬ 1115567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115579 : Nat.Prime 1115579 := by norm_num
theorem hc11115579 : (K28Cubic.c1 : ZMod 1115579) ≠ 0 := by decide
theorem hpExp1115579 : ¬ 1115579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115581 : Nat.Prime 1115581 := by norm_num
theorem hc11115581 : (K28Cubic.c1 : ZMod 1115581) ≠ 0 := by decide
theorem hpExp1115581 : ¬ 1115581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115599 : Nat.Prime 1115599 := by norm_num
theorem hc11115599 : (K28Cubic.c1 : ZMod 1115599) ≠ 0 := by decide
theorem hpExp1115599 : ¬ 1115599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115633 : Nat.Prime 1115633 := by norm_num
theorem hc11115633 : (K28Cubic.c1 : ZMod 1115633) ≠ 0 := by decide
theorem hpExp1115633 : ¬ 1115633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115641 : Nat.Prime 1115641 := by norm_num
theorem hc11115641 : (K28Cubic.c1 : ZMod 1115641) ≠ 0 := by decide
theorem hpExp1115641 : ¬ 1115641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115657 : Nat.Prime 1115657 := by norm_num
theorem hc11115657 : (K28Cubic.c1 : ZMod 1115657) ≠ 0 := by decide
theorem hpExp1115657 : ¬ 1115657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115683 : Nat.Prime 1115683 := by norm_num
theorem hc11115683 : (K28Cubic.c1 : ZMod 1115683) ≠ 0 := by decide
theorem hpExp1115683 : ¬ 1115683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115701 : Nat.Prime 1115701 := by norm_num
theorem hc11115701 : (K28Cubic.c1 : ZMod 1115701) ≠ 0 := by decide
theorem hpExp1115701 : ¬ 1115701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115711 : Nat.Prime 1115711 := by norm_num
theorem hc11115711 : (K28Cubic.c1 : ZMod 1115711) ≠ 0 := by decide
theorem hpExp1115711 : ¬ 1115711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115743 : Nat.Prime 1115743 := by norm_num
theorem hc11115743 : (K28Cubic.c1 : ZMod 1115743) ≠ 0 := by decide
theorem hpExp1115743 : ¬ 1115743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115771 : Nat.Prime 1115771 := by norm_num
theorem hc11115771 : (K28Cubic.c1 : ZMod 1115771) ≠ 0 := by decide
theorem hpExp1115771 : ¬ 1115771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115773 : Nat.Prime 1115773 := by norm_num
theorem hc11115773 : (K28Cubic.c1 : ZMod 1115773) ≠ 0 := by decide
theorem hpExp1115773 : ¬ 1115773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115831 : Nat.Prime 1115831 := by norm_num
theorem hc11115831 : (K28Cubic.c1 : ZMod 1115831) ≠ 0 := by decide
theorem hpExp1115831 : ¬ 1115831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115839 : Nat.Prime 1115839 := by norm_num
theorem hc11115839 : (K28Cubic.c1 : ZMod 1115839) ≠ 0 := by decide
theorem hpExp1115839 : ¬ 1115839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115857 : Nat.Prime 1115857 := by norm_num
theorem hc11115857 : (K28Cubic.c1 : ZMod 1115857) ≠ 0 := by decide
theorem hpExp1115857 : ¬ 1115857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115879 : Nat.Prime 1115879 := by norm_num
theorem hc11115879 : (K28Cubic.c1 : ZMod 1115879) ≠ 0 := by decide
theorem hpExp1115879 : ¬ 1115879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115911 : Nat.Prime 1115911 := by norm_num
theorem hc11115911 : (K28Cubic.c1 : ZMod 1115911) ≠ 0 := by decide
theorem hpExp1115911 : ¬ 1115911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115923 : Nat.Prime 1115923 := by norm_num
theorem hc11115923 : (K28Cubic.c1 : ZMod 1115923) ≠ 0 := by decide
theorem hpExp1115923 : ¬ 1115923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115929 : Nat.Prime 1115929 := by norm_num
theorem hc11115929 : (K28Cubic.c1 : ZMod 1115929) ≠ 0 := by decide
theorem hpExp1115929 : ¬ 1115929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116001 : Nat.Prime 1116001 := by norm_num
theorem hc11116001 : (K28Cubic.c1 : ZMod 1116001) ≠ 0 := by decide
theorem hpExp1116001 : ¬ 1116001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116053 : Nat.Prime 1116053 := by norm_num
theorem hc11116053 : (K28Cubic.c1 : ZMod 1116053) ≠ 0 := by decide
theorem hpExp1116053 : ¬ 1116053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116077 : Nat.Prime 1116077 := by norm_num
theorem hc11116077 : (K28Cubic.c1 : ZMod 1116077) ≠ 0 := by decide
theorem hpExp1116077 : ¬ 1116077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116091 : Nat.Prime 1116091 := by norm_num
theorem hc11116091 : (K28Cubic.c1 : ZMod 1116091) ≠ 0 := by decide
theorem hpExp1116091 : ¬ 1116091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116107 : Nat.Prime 1116107 := by norm_num
theorem hc11116107 : (K28Cubic.c1 : ZMod 1116107) ≠ 0 := by decide
theorem hpExp1116107 : ¬ 1116107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116133 : Nat.Prime 1116133 := by norm_num
theorem hc11116133 : (K28Cubic.c1 : ZMod 1116133) ≠ 0 := by decide
theorem hpExp1116133 : ¬ 1116133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116209 : Nat.Prime 1116209 := by norm_num
theorem hc11116209 : (K28Cubic.c1 : ZMod 1116209) ≠ 0 := by decide
theorem hpExp1116209 : ¬ 1116209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116223 : Nat.Prime 1116223 := by norm_num
theorem hc11116223 : (K28Cubic.c1 : ZMod 1116223) ≠ 0 := by decide
theorem hpExp1116223 : ¬ 1116223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116229 : Nat.Prime 1116229 := by norm_num
theorem hc11116229 : (K28Cubic.c1 : ZMod 1116229) ≠ 0 := by decide
theorem hpExp1116229 : ¬ 1116229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116257 : Nat.Prime 1116257 := by norm_num
theorem hc11116257 : (K28Cubic.c1 : ZMod 1116257) ≠ 0 := by decide
theorem hpExp1116257 : ¬ 1116257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116277 : Nat.Prime 1116277 := by norm_num
theorem hc11116277 : (K28Cubic.c1 : ZMod 1116277) ≠ 0 := by decide
theorem hpExp1116277 : ¬ 1116277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116281 : Nat.Prime 1116281 := by norm_num
theorem hc11116281 : (K28Cubic.c1 : ZMod 1116281) ≠ 0 := by decide
theorem hpExp1116281 : ¬ 1116281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116301 : Nat.Prime 1116301 := by norm_num
theorem hc11116301 : (K28Cubic.c1 : ZMod 1116301) ≠ 0 := by decide
theorem hpExp1116301 : ¬ 1116301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116317 : Nat.Prime 1116317 := by norm_num
theorem hc11116317 : (K28Cubic.c1 : ZMod 1116317) ≠ 0 := by decide
theorem hpExp1116317 : ¬ 1116317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116319 : Nat.Prime 1116319 := by norm_num
theorem hc11116319 : (K28Cubic.c1 : ZMod 1116319) ≠ 0 := by decide
theorem hpExp1116319 : ¬ 1116319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116329 : Nat.Prime 1116329 := by norm_num
theorem hc11116329 : (K28Cubic.c1 : ZMod 1116329) ≠ 0 := by decide
theorem hpExp1116329 : ¬ 1116329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116337 : Nat.Prime 1116337 := by norm_num
theorem hc11116337 : (K28Cubic.c1 : ZMod 1116337) ≠ 0 := by decide
theorem hpExp1116337 : ¬ 1116337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116347 : Nat.Prime 1116347 := by norm_num
theorem hc11116347 : (K28Cubic.c1 : ZMod 1116347) ≠ 0 := by decide
theorem hpExp1116347 : ¬ 1116347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116419 : Nat.Prime 1116419 := by norm_num
theorem hc11116419 : (K28Cubic.c1 : ZMod 1116419) ≠ 0 := by decide
theorem hpExp1116419 : ¬ 1116419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116431 : Nat.Prime 1116431 := by norm_num
theorem hc11116431 : (K28Cubic.c1 : ZMod 1116431) ≠ 0 := by decide
theorem hpExp1116431 : ¬ 1116431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116439 : Nat.Prime 1116439 := by norm_num
theorem hc11116439 : (K28Cubic.c1 : ZMod 1116439) ≠ 0 := by decide
theorem hpExp1116439 : ¬ 1116439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116449 : Nat.Prime 1116449 := by norm_num
theorem hc11116449 : (K28Cubic.c1 : ZMod 1116449) ≠ 0 := by decide
theorem hpExp1116449 : ¬ 1116449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116469 : Nat.Prime 1116469 := by norm_num
theorem hc11116469 : (K28Cubic.c1 : ZMod 1116469) ≠ 0 := by decide
theorem hpExp1116469 : ¬ 1116469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116499 : Nat.Prime 1116499 := by norm_num
theorem hc11116499 : (K28Cubic.c1 : ZMod 1116499) ≠ 0 := by decide
theorem hpExp1116499 : ¬ 1116499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116523 : Nat.Prime 1116523 := by norm_num
theorem hc11116523 : (K28Cubic.c1 : ZMod 1116523) ≠ 0 := by decide
theorem hpExp1116523 : ¬ 1116523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116541 : Nat.Prime 1116541 := by norm_num
theorem hc11116541 : (K28Cubic.c1 : ZMod 1116541) ≠ 0 := by decide
theorem hpExp1116541 : ¬ 1116541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116569 : Nat.Prime 1116569 := by norm_num
theorem hc11116569 : (K28Cubic.c1 : ZMod 1116569) ≠ 0 := by decide
theorem hpExp1116569 : ¬ 1116569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116593 : Nat.Prime 1116593 := by norm_num
theorem hc11116593 : (K28Cubic.c1 : ZMod 1116593) ≠ 0 := by decide
theorem hpExp1116593 : ¬ 1116593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116631 : Nat.Prime 1116631 := by norm_num
theorem hc11116631 : (K28Cubic.c1 : ZMod 1116631) ≠ 0 := by decide
theorem hpExp1116631 : ¬ 1116631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116637 : Nat.Prime 1116637 := by norm_num
theorem hc11116637 : (K28Cubic.c1 : ZMod 1116637) ≠ 0 := by decide
theorem hpExp1116637 : ¬ 1116637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116641 : Nat.Prime 1116641 := by norm_num
theorem hc11116641 : (K28Cubic.c1 : ZMod 1116641) ≠ 0 := by decide
theorem hpExp1116641 : ¬ 1116641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116653 : Nat.Prime 1116653 := by norm_num
theorem hc11116653 : (K28Cubic.c1 : ZMod 1116653) ≠ 0 := by decide
theorem hpExp1116653 : ¬ 1116653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116677 : Nat.Prime 1116677 := by norm_num
theorem hc11116677 : (K28Cubic.c1 : ZMod 1116677) ≠ 0 := by decide
theorem hpExp1116677 : ¬ 1116677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116701 : Nat.Prime 1116701 := by norm_num
theorem hc11116701 : (K28Cubic.c1 : ZMod 1116701) ≠ 0 := by decide
theorem hpExp1116701 : ¬ 1116701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116743 : Nat.Prime 1116743 := by norm_num
theorem hc11116743 : (K28Cubic.c1 : ZMod 1116743) ≠ 0 := by decide
theorem hpExp1116743 : ¬ 1116743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116749 : Nat.Prime 1116749 := by norm_num
theorem hc11116749 : (K28Cubic.c1 : ZMod 1116749) ≠ 0 := by decide
theorem hpExp1116749 : ¬ 1116749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116751 : Nat.Prime 1116751 := by norm_num
theorem hc11116751 : (K28Cubic.c1 : ZMod 1116751) ≠ 0 := by decide
theorem hpExp1116751 : ¬ 1116751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116809 : Nat.Prime 1116809 := by norm_num
theorem hc11116809 : (K28Cubic.c1 : ZMod 1116809) ≠ 0 := by decide
theorem hpExp1116809 : ¬ 1116809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116853 : Nat.Prime 1116853 := by norm_num
theorem hc11116853 : (K28Cubic.c1 : ZMod 1116853) ≠ 0 := by decide
theorem hpExp1116853 : ¬ 1116853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116859 : Nat.Prime 1116859 := by norm_num
theorem hc11116859 : (K28Cubic.c1 : ZMod 1116859) ≠ 0 := by decide
theorem hpExp1116859 : ¬ 1116859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116893 : Nat.Prime 1116893 := by norm_num
theorem hc11116893 : (K28Cubic.c1 : ZMod 1116893) ≠ 0 := by decide
theorem hpExp1116893 : ¬ 1116893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116911 : Nat.Prime 1116911 := by norm_num
theorem hc11116911 : (K28Cubic.c1 : ZMod 1116911) ≠ 0 := by decide
theorem hpExp1116911 : ¬ 1116911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116937 : Nat.Prime 1116937 := by norm_num
theorem hc11116937 : (K28Cubic.c1 : ZMod 1116937) ≠ 0 := by decide
theorem hpExp1116937 : ¬ 1116937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116943 : Nat.Prime 1116943 := by norm_num
theorem hc11116943 : (K28Cubic.c1 : ZMod 1116943) ≠ 0 := by decide
theorem hpExp1116943 : ¬ 1116943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116977 : Nat.Prime 1116977 := by norm_num
theorem hc11116977 : (K28Cubic.c1 : ZMod 1116977) ≠ 0 := by decide
theorem hpExp1116977 : ¬ 1116977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1116989 : Nat.Prime 1116989 := by norm_num
theorem hc11116989 : (K28Cubic.c1 : ZMod 1116989) ≠ 0 := by decide
theorem hpExp1116989 : ¬ 1116989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1116989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117009 : Nat.Prime 1117009 := by norm_num
theorem hc11117009 : (K28Cubic.c1 : ZMod 1117009) ≠ 0 := by decide
theorem hpExp1117009 : ¬ 1117009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117013 : Nat.Prime 1117013 := by norm_num
theorem hc11117013 : (K28Cubic.c1 : ZMod 1117013) ≠ 0 := by decide
theorem hpExp1117013 : ¬ 1117013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117027 : Nat.Prime 1117027 := by norm_num
theorem hc11117027 : (K28Cubic.c1 : ZMod 1117027) ≠ 0 := by decide
theorem hpExp1117027 : ¬ 1117027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117031 : Nat.Prime 1117031 := by norm_num
theorem hc11117031 : (K28Cubic.c1 : ZMod 1117031) ≠ 0 := by decide
theorem hpExp1117031 : ¬ 1117031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117033 : Nat.Prime 1117033 := by norm_num
theorem hc11117033 : (K28Cubic.c1 : ZMod 1117033) ≠ 0 := by decide
theorem hpExp1117033 : ¬ 1117033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117057 : Nat.Prime 1117057 := by norm_num
theorem hc11117057 : (K28Cubic.c1 : ZMod 1117057) ≠ 0 := by decide
theorem hpExp1117057 : ¬ 1117057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117111 : Nat.Prime 1117111 := by norm_num
theorem hc11117111 : (K28Cubic.c1 : ZMod 1117111) ≠ 0 := by decide
theorem hpExp1117111 : ¬ 1117111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117169 : Nat.Prime 1117169 := by norm_num
theorem hc11117169 : (K28Cubic.c1 : ZMod 1117169) ≠ 0 := by decide
theorem hpExp1117169 : ¬ 1117169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117243 : Nat.Prime 1117243 := by norm_num
theorem hc11117243 : (K28Cubic.c1 : ZMod 1117243) ≠ 0 := by decide
theorem hpExp1117243 : ¬ 1117243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117247 : Nat.Prime 1117247 := by norm_num
theorem hc11117247 : (K28Cubic.c1 : ZMod 1117247) ≠ 0 := by decide
theorem hpExp1117247 : ¬ 1117247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117253 : Nat.Prime 1117253 := by norm_num
theorem hc11117253 : (K28Cubic.c1 : ZMod 1117253) ≠ 0 := by decide
theorem hpExp1117253 : ¬ 1117253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117279 : Nat.Prime 1117279 := by norm_num
theorem hc11117279 : (K28Cubic.c1 : ZMod 1117279) ≠ 0 := by decide
theorem hpExp1117279 : ¬ 1117279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117301 : Nat.Prime 1117301 := by norm_num
theorem hc11117301 : (K28Cubic.c1 : ZMod 1117301) ≠ 0 := by decide
theorem hpExp1117301 : ¬ 1117301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117307 : Nat.Prime 1117307 := by norm_num
theorem hc11117307 : (K28Cubic.c1 : ZMod 1117307) ≠ 0 := by decide
theorem hpExp1117307 : ¬ 1117307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117321 : Nat.Prime 1117321 := by norm_num
theorem hc11117321 : (K28Cubic.c1 : ZMod 1117321) ≠ 0 := by decide
theorem hpExp1117321 : ¬ 1117321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117349 : Nat.Prime 1117349 := by norm_num
theorem hc11117349 : (K28Cubic.c1 : ZMod 1117349) ≠ 0 := by decide
theorem hpExp1117349 : ¬ 1117349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117367 : Nat.Prime 1117367 := by norm_num
theorem hc11117367 : (K28Cubic.c1 : ZMod 1117367) ≠ 0 := by decide
theorem hpExp1117367 : ¬ 1117367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117433 : Nat.Prime 1117433 := by norm_num
theorem hc11117433 : (K28Cubic.c1 : ZMod 1117433) ≠ 0 := by decide
theorem hpExp1117433 : ¬ 1117433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117439 : Nat.Prime 1117439 := by norm_num
theorem hc11117439 : (K28Cubic.c1 : ZMod 1117439) ≠ 0 := by decide
theorem hpExp1117439 : ¬ 1117439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117451 : Nat.Prime 1117451 := by norm_num
theorem hc11117451 : (K28Cubic.c1 : ZMod 1117451) ≠ 0 := by decide
theorem hpExp1117451 : ¬ 1117451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117463 : Nat.Prime 1117463 := by norm_num
theorem hc11117463 : (K28Cubic.c1 : ZMod 1117463) ≠ 0 := by decide
theorem hpExp1117463 : ¬ 1117463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117477 : Nat.Prime 1117477 := by norm_num
theorem hc11117477 : (K28Cubic.c1 : ZMod 1117477) ≠ 0 := by decide
theorem hpExp1117477 : ¬ 1117477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117481 : Nat.Prime 1117481 := by norm_num
theorem hc11117481 : (K28Cubic.c1 : ZMod 1117481) ≠ 0 := by decide
theorem hpExp1117481 : ¬ 1117481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117483 : Nat.Prime 1117483 := by norm_num
theorem hc11117483 : (K28Cubic.c1 : ZMod 1117483) ≠ 0 := by decide
theorem hpExp1117483 : ¬ 1117483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117513 : Nat.Prime 1117513 := by norm_num
theorem hc11117513 : (K28Cubic.c1 : ZMod 1117513) ≠ 0 := by decide
theorem hpExp1117513 : ¬ 1117513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117549 : Nat.Prime 1117549 := by norm_num
theorem hc11117549 : (K28Cubic.c1 : ZMod 1117549) ≠ 0 := by decide
theorem hpExp1117549 : ¬ 1117549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117553 : Nat.Prime 1117553 := by norm_num
theorem hc11117553 : (K28Cubic.c1 : ZMod 1117553) ≠ 0 := by decide
theorem hpExp1117553 : ¬ 1117553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117579 : Nat.Prime 1117579 := by norm_num
theorem hc11117579 : (K28Cubic.c1 : ZMod 1117579) ≠ 0 := by decide
theorem hpExp1117579 : ¬ 1117579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117591 : Nat.Prime 1117591 := by norm_num
theorem hc11117591 : (K28Cubic.c1 : ZMod 1117591) ≠ 0 := by decide
theorem hpExp1117591 : ¬ 1117591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117601 : Nat.Prime 1117601 := by norm_num
theorem hc11117601 : (K28Cubic.c1 : ZMod 1117601) ≠ 0 := by decide
theorem hpExp1117601 : ¬ 1117601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117609 : Nat.Prime 1117609 := by norm_num
theorem hc11117609 : (K28Cubic.c1 : ZMod 1117609) ≠ 0 := by decide
theorem hpExp1117609 : ¬ 1117609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117657 : Nat.Prime 1117657 := by norm_num
theorem hc11117657 : (K28Cubic.c1 : ZMod 1117657) ≠ 0 := by decide
theorem hpExp1117657 : ¬ 1117657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117673 : Nat.Prime 1117673 := by norm_num
theorem hc11117673 : (K28Cubic.c1 : ZMod 1117673) ≠ 0 := by decide
theorem hpExp1117673 : ¬ 1117673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117679 : Nat.Prime 1117679 := by norm_num
theorem hc11117679 : (K28Cubic.c1 : ZMod 1117679) ≠ 0 := by decide
theorem hpExp1117679 : ¬ 1117679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117681 : Nat.Prime 1117681 := by norm_num
theorem hc11117681 : (K28Cubic.c1 : ZMod 1117681) ≠ 0 := by decide
theorem hpExp1117681 : ¬ 1117681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117709 : Nat.Prime 1117709 := by norm_num
theorem hc11117709 : (K28Cubic.c1 : ZMod 1117709) ≠ 0 := by decide
theorem hpExp1117709 : ¬ 1117709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117729 : Nat.Prime 1117729 := by norm_num
theorem hc11117729 : (K28Cubic.c1 : ZMod 1117729) ≠ 0 := by decide
theorem hpExp1117729 : ¬ 1117729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117741 : Nat.Prime 1117741 := by norm_num
theorem hc11117741 : (K28Cubic.c1 : ZMod 1117741) ≠ 0 := by decide
theorem hpExp1117741 : ¬ 1117741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117759 : Nat.Prime 1117759 := by norm_num
theorem hc11117759 : (K28Cubic.c1 : ZMod 1117759) ≠ 0 := by decide
theorem hpExp1117759 : ¬ 1117759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117769 : Nat.Prime 1117769 := by norm_num
theorem hc11117769 : (K28Cubic.c1 : ZMod 1117769) ≠ 0 := by decide
theorem hpExp1117769 : ¬ 1117769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117799 : Nat.Prime 1117799 := by norm_num
theorem hc11117799 : (K28Cubic.c1 : ZMod 1117799) ≠ 0 := by decide
theorem hpExp1117799 : ¬ 1117799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117813 : Nat.Prime 1117813 := by norm_num
theorem hc11117813 : (K28Cubic.c1 : ZMod 1117813) ≠ 0 := by decide
theorem hpExp1117813 : ¬ 1117813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117817 : Nat.Prime 1117817 := by norm_num
theorem hc11117817 : (K28Cubic.c1 : ZMod 1117817) ≠ 0 := by decide
theorem hpExp1117817 : ¬ 1117817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117819 : Nat.Prime 1117819 := by norm_num
theorem hc11117819 : (K28Cubic.c1 : ZMod 1117819) ≠ 0 := by decide
theorem hpExp1117819 : ¬ 1117819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117861 : Nat.Prime 1117861 := by norm_num
theorem hc11117861 : (K28Cubic.c1 : ZMod 1117861) ≠ 0 := by decide
theorem hpExp1117861 : ¬ 1117861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117867 : Nat.Prime 1117867 := by norm_num
theorem hc11117867 : (K28Cubic.c1 : ZMod 1117867) ≠ 0 := by decide
theorem hpExp1117867 : ¬ 1117867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117877 : Nat.Prime 1117877 := by norm_num
theorem hc11117877 : (K28Cubic.c1 : ZMod 1117877) ≠ 0 := by decide
theorem hpExp1117877 : ¬ 1117877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117901 : Nat.Prime 1117901 := by norm_num
theorem hc11117901 : (K28Cubic.c1 : ZMod 1117901) ≠ 0 := by decide
theorem hpExp1117901 : ¬ 1117901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117913 : Nat.Prime 1117913 := by norm_num
theorem hc11117913 : (K28Cubic.c1 : ZMod 1117913) ≠ 0 := by decide
theorem hpExp1117913 : ¬ 1117913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117939 : Nat.Prime 1117939 := by norm_num
theorem hc11117939 : (K28Cubic.c1 : ZMod 1117939) ≠ 0 := by decide
theorem hpExp1117939 : ¬ 1117939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117943 : Nat.Prime 1117943 := by norm_num
theorem hc11117943 : (K28Cubic.c1 : ZMod 1117943) ≠ 0 := by decide
theorem hpExp1117943 : ¬ 1117943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1117973 : Nat.Prime 1117973 := by norm_num
theorem hc11117973 : (K28Cubic.c1 : ZMod 1117973) ≠ 0 := by decide
theorem hpExp1117973 : ¬ 1117973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118003 : Nat.Prime 1118003 := by norm_num
theorem hc11118003 : (K28Cubic.c1 : ZMod 1118003) ≠ 0 := by decide
theorem hpExp1118003 : ¬ 1118003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118023 : Nat.Prime 1118023 := by norm_num
theorem hc11118023 : (K28Cubic.c1 : ZMod 1118023) ≠ 0 := by decide
theorem hpExp1118023 : ¬ 1118023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118041 : Nat.Prime 1118041 := by norm_num
theorem hc11118041 : (K28Cubic.c1 : ZMod 1118041) ≠ 0 := by decide
theorem hpExp1118041 : ¬ 1118041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118063 : Nat.Prime 1118063 := by norm_num
theorem hc11118063 : (K28Cubic.c1 : ZMod 1118063) ≠ 0 := by decide
theorem hpExp1118063 : ¬ 1118063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118101 : Nat.Prime 1118101 := by norm_num
theorem hc11118101 : (K28Cubic.c1 : ZMod 1118101) ≠ 0 := by decide
theorem hpExp1118101 : ¬ 1118101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118113 : Nat.Prime 1118113 := by norm_num
theorem hc11118113 : (K28Cubic.c1 : ZMod 1118113) ≠ 0 := by decide
theorem hpExp1118113 : ¬ 1118113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118147 : Nat.Prime 1118147 := by norm_num
theorem hc11118147 : (K28Cubic.c1 : ZMod 1118147) ≠ 0 := by decide
theorem hpExp1118147 : ¬ 1118147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118149 : Nat.Prime 1118149 := by norm_num
theorem hc11118149 : (K28Cubic.c1 : ZMod 1118149) ≠ 0 := by decide
theorem hpExp1118149 : ¬ 1118149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118189 : Nat.Prime 1118189 := by norm_num
theorem hc11118189 : (K28Cubic.c1 : ZMod 1118189) ≠ 0 := by decide
theorem hpExp1118189 : ¬ 1118189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118197 : Nat.Prime 1118197 := by norm_num
theorem hc11118197 : (K28Cubic.c1 : ZMod 1118197) ≠ 0 := by decide
theorem hpExp1118197 : ¬ 1118197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118219 : Nat.Prime 1118219 := by norm_num
theorem hc11118219 : (K28Cubic.c1 : ZMod 1118219) ≠ 0 := by decide
theorem hpExp1118219 : ¬ 1118219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118261 : Nat.Prime 1118261 := by norm_num
theorem hc11118261 : (K28Cubic.c1 : ZMod 1118261) ≠ 0 := by decide
theorem hpExp1118261 : ¬ 1118261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118291 : Nat.Prime 1118291 := by norm_num
theorem hc11118291 : (K28Cubic.c1 : ZMod 1118291) ≠ 0 := by decide
theorem hpExp1118291 : ¬ 1118291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118317 : Nat.Prime 1118317 := by norm_num
theorem hc11118317 : (K28Cubic.c1 : ZMod 1118317) ≠ 0 := by decide
theorem hpExp1118317 : ¬ 1118317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118339 : Nat.Prime 1118339 := by norm_num
theorem hc11118339 : (K28Cubic.c1 : ZMod 1118339) ≠ 0 := by decide
theorem hpExp1118339 : ¬ 1118339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118371 : Nat.Prime 1118371 := by norm_num
theorem hc11118371 : (K28Cubic.c1 : ZMod 1118371) ≠ 0 := by decide
theorem hpExp1118371 : ¬ 1118371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118393 : Nat.Prime 1118393 := by norm_num
theorem hc11118393 : (K28Cubic.c1 : ZMod 1118393) ≠ 0 := by decide
theorem hpExp1118393 : ¬ 1118393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118419 : Nat.Prime 1118419 := by norm_num
theorem hc11118419 : (K28Cubic.c1 : ZMod 1118419) ≠ 0 := by decide
theorem hpExp1118419 : ¬ 1118419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118441 : Nat.Prime 1118441 := by norm_num
theorem hc11118441 : (K28Cubic.c1 : ZMod 1118441) ≠ 0 := by decide
theorem hpExp1118441 : ¬ 1118441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118483 : Nat.Prime 1118483 := by norm_num
theorem hc11118483 : (K28Cubic.c1 : ZMod 1118483) ≠ 0 := by decide
theorem hpExp1118483 : ¬ 1118483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118519 : Nat.Prime 1118519 := by norm_num
theorem hc11118519 : (K28Cubic.c1 : ZMod 1118519) ≠ 0 := by decide
theorem hpExp1118519 : ¬ 1118519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118563 : Nat.Prime 1118563 := by norm_num
theorem hc11118563 : (K28Cubic.c1 : ZMod 1118563) ≠ 0 := by decide
theorem hpExp1118563 : ¬ 1118563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118567 : Nat.Prime 1118567 := by norm_num
theorem hc11118567 : (K28Cubic.c1 : ZMod 1118567) ≠ 0 := by decide
theorem hpExp1118567 : ¬ 1118567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118569 : Nat.Prime 1118569 := by norm_num
theorem hc11118569 : (K28Cubic.c1 : ZMod 1118569) ≠ 0 := by decide
theorem hpExp1118569 : ¬ 1118569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118599 : Nat.Prime 1118599 := by norm_num
theorem hc11118599 : (K28Cubic.c1 : ZMod 1118599) ≠ 0 := by decide
theorem hpExp1118599 : ¬ 1118599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118629 : Nat.Prime 1118629 := by norm_num
theorem hc11118629 : (K28Cubic.c1 : ZMod 1118629) ≠ 0 := by decide
theorem hpExp1118629 : ¬ 1118629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118659 : Nat.Prime 1118659 := by norm_num
theorem hc11118659 : (K28Cubic.c1 : ZMod 1118659) ≠ 0 := by decide
theorem hpExp1118659 : ¬ 1118659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118717 : Nat.Prime 1118717 := by norm_num
theorem hc11118717 : (K28Cubic.c1 : ZMod 1118717) ≠ 0 := by decide
theorem hpExp1118717 : ¬ 1118717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118723 : Nat.Prime 1118723 := by norm_num
theorem hc11118723 : (K28Cubic.c1 : ZMod 1118723) ≠ 0 := by decide
theorem hpExp1118723 : ¬ 1118723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118737 : Nat.Prime 1118737 := by norm_num
theorem hc11118737 : (K28Cubic.c1 : ZMod 1118737) ≠ 0 := by decide
theorem hpExp1118737 : ¬ 1118737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118749 : Nat.Prime 1118749 := by norm_num
theorem hc11118749 : (K28Cubic.c1 : ZMod 1118749) ≠ 0 := by decide
theorem hpExp1118749 : ¬ 1118749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118773 : Nat.Prime 1118773 := by norm_num
theorem hc11118773 : (K28Cubic.c1 : ZMod 1118773) ≠ 0 := by decide
theorem hpExp1118773 : ¬ 1118773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118779 : Nat.Prime 1118779 := by norm_num
theorem hc11118779 : (K28Cubic.c1 : ZMod 1118779) ≠ 0 := by decide
theorem hpExp1118779 : ¬ 1118779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118783 : Nat.Prime 1118783 := by norm_num
theorem hc11118783 : (K28Cubic.c1 : ZMod 1118783) ≠ 0 := by decide
theorem hpExp1118783 : ¬ 1118783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118807 : Nat.Prime 1118807 := by norm_num
theorem hc11118807 : (K28Cubic.c1 : ZMod 1118807) ≠ 0 := by decide
theorem hpExp1118807 : ¬ 1118807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118837 : Nat.Prime 1118837 := by norm_num
theorem hc11118837 : (K28Cubic.c1 : ZMod 1118837) ≠ 0 := by decide
theorem hpExp1118837 : ¬ 1118837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118851 : Nat.Prime 1118851 := by norm_num
theorem hc11118851 : (K28Cubic.c1 : ZMod 1118851) ≠ 0 := by decide
theorem hpExp1118851 : ¬ 1118851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118869 : Nat.Prime 1118869 := by norm_num
theorem hc11118869 : (K28Cubic.c1 : ZMod 1118869) ≠ 0 := by decide
theorem hpExp1118869 : ¬ 1118869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118893 : Nat.Prime 1118893 := by norm_num
theorem hc11118893 : (K28Cubic.c1 : ZMod 1118893) ≠ 0 := by decide
theorem hpExp1118893 : ¬ 1118893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118911 : Nat.Prime 1118911 := by norm_num
theorem hc11118911 : (K28Cubic.c1 : ZMod 1118911) ≠ 0 := by decide
theorem hpExp1118911 : ¬ 1118911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118921 : Nat.Prime 1118921 := by norm_num
theorem hc11118921 : (K28Cubic.c1 : ZMod 1118921) ≠ 0 := by decide
theorem hpExp1118921 : ¬ 1118921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1118987 : Nat.Prime 1118987 := by norm_num
theorem hc11118987 : (K28Cubic.c1 : ZMod 1118987) ≠ 0 := by decide
theorem hpExp1118987 : ¬ 1118987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1118987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119037 : Nat.Prime 1119037 := by norm_num
theorem hc11119037 : (K28Cubic.c1 : ZMod 1119037) ≠ 0 := by decide
theorem hpExp1119037 : ¬ 1119037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119091 : Nat.Prime 1119091 := by norm_num
theorem hc11119091 : (K28Cubic.c1 : ZMod 1119091) ≠ 0 := by decide
theorem hpExp1119091 : ¬ 1119091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119121 : Nat.Prime 1119121 := by norm_num
theorem hc11119121 : (K28Cubic.c1 : ZMod 1119121) ≠ 0 := by decide
theorem hpExp1119121 : ¬ 1119121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119169 : Nat.Prime 1119169 := by norm_num
theorem hc11119169 : (K28Cubic.c1 : ZMod 1119169) ≠ 0 := by decide
theorem hpExp1119169 : ¬ 1119169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119179 : Nat.Prime 1119179 := by norm_num
theorem hc11119179 : (K28Cubic.c1 : ZMod 1119179) ≠ 0 := by decide
theorem hpExp1119179 : ¬ 1119179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119221 : Nat.Prime 1119221 := by norm_num
theorem hc11119221 : (K28Cubic.c1 : ZMod 1119221) ≠ 0 := by decide
theorem hpExp1119221 : ¬ 1119221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119227 : Nat.Prime 1119227 := by norm_num
theorem hc11119227 : (K28Cubic.c1 : ZMod 1119227) ≠ 0 := by decide
theorem hpExp1119227 : ¬ 1119227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119269 : Nat.Prime 1119269 := by norm_num
theorem hc11119269 : (K28Cubic.c1 : ZMod 1119269) ≠ 0 := by decide
theorem hpExp1119269 : ¬ 1119269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119281 : Nat.Prime 1119281 := by norm_num
theorem hc11119281 : (K28Cubic.c1 : ZMod 1119281) ≠ 0 := by decide
theorem hpExp1119281 : ¬ 1119281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119319 : Nat.Prime 1119319 := by norm_num
theorem hc11119319 : (K28Cubic.c1 : ZMod 1119319) ≠ 0 := by decide
theorem hpExp1119319 : ¬ 1119319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119323 : Nat.Prime 1119323 := by norm_num
theorem hc11119323 : (K28Cubic.c1 : ZMod 1119323) ≠ 0 := by decide
theorem hpExp1119323 : ¬ 1119323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block86784

/-- Raw-root certificates 86784 through 87039; original columns are stored explicitly. -/
def cert86784 : Fin 256 → RootCert := ![
  { original := ⟨86801, by norm_num⟩, p := 1115327, hp := Block86784.hp1115327, r := 749758, t := 21381, hrt := by decide, hc1 := Block86784.hc11115327, hpExp := Block86784.hpExp1115327, ht := by decide },
  { original := ⟨86802, by norm_num⟩, p := 1115329, hp := Block86784.hp1115329, r := 1018509, t := 119649, hrt := by decide, hc1 := Block86784.hc11115329, hpExp := Block86784.hpExp1115329, ht := by decide },
  { original := ⟨86803, by norm_num⟩, p := 1115351, hp := Block86784.hp1115351, r := 66841, t := 873431, hrt := by decide, hc1 := Block86784.hc11115351, hpExp := Block86784.hpExp1115351, ht := by decide },
  { original := ⟨86804, by norm_num⟩, p := 1115351, hp := Block86784.hp1115351, r := 458926, t := 970278, hrt := by decide, hc1 := Block86784.hc11115351, hpExp := Block86784.hpExp1115351, ht := by decide },
  { original := ⟨86805, by norm_num⟩, p := 1115351, hp := Block86784.hp1115351, r := 623117, t := 386993, hrt := by decide, hc1 := Block86784.hc11115351, hpExp := Block86784.hpExp1115351, ht := by decide },
  { original := ⟨86806, by norm_num⟩, p := 1115381, hp := Block86784.hp1115381, r := 618353, t := 497794, hrt := by decide, hc1 := Block86784.hc11115381, hpExp := Block86784.hpExp1115381, ht := by decide },
  { original := ⟨86807, by norm_num⟩, p := 1115399, hp := Block86784.hp1115399, r := 1025951, t := 1061787, hrt := by decide, hc1 := Block86784.hc11115399, hpExp := Block86784.hpExp1115399, ht := by decide },
  { original := ⟨86808, by norm_num⟩, p := 1115407, hp := Block86784.hp1115407, r := 55921, t := 830202, hrt := by decide, hc1 := Block86784.hc11115407, hpExp := Block86784.hpExp1115407, ht := by decide },
  { original := ⟨86809, by norm_num⟩, p := 1115407, hp := Block86784.hp1115407, r := 109139, t := 8378, hrt := by decide, hc1 := Block86784.hc11115407, hpExp := Block86784.hpExp1115407, ht := by decide },
  { original := ⟨86810, by norm_num⟩, p := 1115407, hp := Block86784.hp1115407, r := 422961, t := 276827, hrt := by decide, hc1 := Block86784.hc11115407, hpExp := Block86784.hpExp1115407, ht := by decide },
  { original := ⟨86811, by norm_num⟩, p := 1115417, hp := Block86784.hp1115417, r := 531611, t := 826028, hrt := by decide, hc1 := Block86784.hc11115417, hpExp := Block86784.hpExp1115417, ht := by decide },
  { original := ⟨86812, by norm_num⟩, p := 1115449, hp := Block86784.hp1115449, r := 1081501, t := 300164, hrt := by decide, hc1 := Block86784.hc11115449, hpExp := Block86784.hpExp1115449, ht := by decide },
  { original := ⟨86813, by norm_num⟩, p := 1115497, hp := Block86784.hp1115497, r := 71911, t := 867957, hrt := by decide, hc1 := Block86784.hc11115497, hpExp := Block86784.hpExp1115497, ht := by decide },
  { original := ⟨86814, by norm_num⟩, p := 1115497, hp := Block86784.hp1115497, r := 376941, t := 11224, hrt := by decide, hc1 := Block86784.hc11115497, hpExp := Block86784.hpExp1115497, ht := by decide },
  { original := ⟨86815, by norm_num⟩, p := 1115497, hp := Block86784.hp1115497, r := 748688, t := 236316, hrt := by decide, hc1 := Block86784.hc11115497, hpExp := Block86784.hpExp1115497, ht := by decide },
  { original := ⟨86816, by norm_num⟩, p := 1115519, hp := Block86784.hp1115519, r := 1099155, t := 672741, hrt := by decide, hc1 := Block86784.hc11115519, hpExp := Block86784.hpExp1115519, ht := by decide },
  { original := ⟨86817, by norm_num⟩, p := 1115531, hp := Block86784.hp1115531, r := 80014, t := 364675, hrt := by decide, hc1 := Block86784.hc11115531, hpExp := Block86784.hpExp1115531, ht := by decide },
  { original := ⟨86818, by norm_num⟩, p := 1115533, hp := Block86784.hp1115533, r := 169365, t := 438133, hrt := by decide, hc1 := Block86784.hc11115533, hpExp := Block86784.hpExp1115533, ht := by decide },
  { original := ⟨86819, by norm_num⟩, p := 1115533, hp := Block86784.hp1115533, r := 646706, t := 135937, hrt := by decide, hc1 := Block86784.hc11115533, hpExp := Block86784.hpExp1115533, ht := by decide },
  { original := ⟨86820, by norm_num⟩, p := 1115533, hp := Block86784.hp1115533, r := 984057, t := 541463, hrt := by decide, hc1 := Block86784.hc11115533, hpExp := Block86784.hpExp1115533, ht := by decide },
  { original := ⟨86821, by norm_num⟩, p := 1115551, hp := Block86784.hp1115551, r := 836667, t := 471768, hrt := by decide, hc1 := Block86784.hc11115551, hpExp := Block86784.hpExp1115551, ht := by decide },
  { original := ⟨86822, by norm_num⟩, p := 1115567, hp := Block86784.hp1115567, r := 266368, t := 1079074, hrt := by decide, hc1 := Block86784.hc11115567, hpExp := Block86784.hpExp1115567, ht := by decide },
  { original := ⟨86823, by norm_num⟩, p := 1115579, hp := Block86784.hp1115579, r := 399939, t := 231866, hrt := by decide, hc1 := Block86784.hc11115579, hpExp := Block86784.hpExp1115579, ht := by decide },
  { original := ⟨86824, by norm_num⟩, p := 1115581, hp := Block86784.hp1115581, r := 422550, t := 350074, hrt := by decide, hc1 := Block86784.hc11115581, hpExp := Block86784.hpExp1115581, ht := by decide },
  { original := ⟨86825, by norm_num⟩, p := 1115599, hp := Block86784.hp1115599, r := 770601, t := 393438, hrt := by decide, hc1 := Block86784.hc11115599, hpExp := Block86784.hpExp1115599, ht := by decide },
  { original := ⟨86826, by norm_num⟩, p := 1115633, hp := Block86784.hp1115633, r := 37713, t := 754454, hrt := by decide, hc1 := Block86784.hc11115633, hpExp := Block86784.hpExp1115633, ht := by decide },
  { original := ⟨86827, by norm_num⟩, p := 1115633, hp := Block86784.hp1115633, r := 894183, t := 931737, hrt := by decide, hc1 := Block86784.hc11115633, hpExp := Block86784.hpExp1115633, ht := by decide },
  { original := ⟨86828, by norm_num⟩, p := 1115633, hp := Block86784.hp1115633, r := 1106300, t := 545075, hrt := by decide, hc1 := Block86784.hc11115633, hpExp := Block86784.hpExp1115633, ht := by decide },
  { original := ⟨86829, by norm_num⟩, p := 1115641, hp := Block86784.hp1115641, r := 365421, t := 575913, hrt := by decide, hc1 := Block86784.hc11115641, hpExp := Block86784.hpExp1115641, ht := by decide },
  { original := ⟨86830, by norm_num⟩, p := 1115657, hp := Block86784.hp1115657, r := 595023, t := 301054, hrt := by decide, hc1 := Block86784.hc11115657, hpExp := Block86784.hpExp1115657, ht := by decide },
  { original := ⟨86831, by norm_num⟩, p := 1115683, hp := Block86784.hp1115683, r := 331994, t := 164315, hrt := by decide, hc1 := Block86784.hc11115683, hpExp := Block86784.hpExp1115683, ht := by decide },
  { original := ⟨86832, by norm_num⟩, p := 1115701, hp := Block86784.hp1115701, r := 801359, t := 1079349, hrt := by decide, hc1 := Block86784.hc11115701, hpExp := Block86784.hpExp1115701, ht := by decide },
  { original := ⟨86833, by norm_num⟩, p := 1115711, hp := Block86784.hp1115711, r := 261629, t := 43469, hrt := by decide, hc1 := Block86784.hc11115711, hpExp := Block86784.hpExp1115711, ht := by decide },
  { original := ⟨86834, by norm_num⟩, p := 1115711, hp := Block86784.hp1115711, r := 686811, t := 546500, hrt := by decide, hc1 := Block86784.hc11115711, hpExp := Block86784.hpExp1115711, ht := by decide },
  { original := ⟨86835, by norm_num⟩, p := 1115711, hp := Block86784.hp1115711, r := 1092746, t := 525742, hrt := by decide, hc1 := Block86784.hc11115711, hpExp := Block86784.hpExp1115711, ht := by decide },
  { original := ⟨86836, by norm_num⟩, p := 1115743, hp := Block86784.hp1115743, r := 776915, t := 970795, hrt := by decide, hc1 := Block86784.hc11115743, hpExp := Block86784.hpExp1115743, ht := by decide },
  { original := ⟨86837, by norm_num⟩, p := 1115771, hp := Block86784.hp1115771, r := 394869, t := 409191, hrt := by decide, hc1 := Block86784.hc11115771, hpExp := Block86784.hpExp1115771, ht := by decide },
  { original := ⟨86838, by norm_num⟩, p := 1115773, hp := Block86784.hp1115773, r := 228092, t := 425714, hrt := by decide, hc1 := Block86784.hc11115773, hpExp := Block86784.hpExp1115773, ht := by decide },
  { original := ⟨86839, by norm_num⟩, p := 1115831, hp := Block86784.hp1115831, r := 638755, t := 183281, hrt := by decide, hc1 := Block86784.hc11115831, hpExp := Block86784.hpExp1115831, ht := by decide },
  { original := ⟨86840, by norm_num⟩, p := 1115839, hp := Block86784.hp1115839, r := 831371, t := 151579, hrt := by decide, hc1 := Block86784.hc11115839, hpExp := Block86784.hpExp1115839, ht := by decide },
  { original := ⟨86841, by norm_num⟩, p := 1115857, hp := Block86784.hp1115857, r := 873259, t := 1009191, hrt := by decide, hc1 := Block86784.hc11115857, hpExp := Block86784.hpExp1115857, ht := by decide },
  { original := ⟨86842, by norm_num⟩, p := 1115879, hp := Block86784.hp1115879, r := 584178, t := 419821, hrt := by decide, hc1 := Block86784.hc11115879, hpExp := Block86784.hpExp1115879, ht := by decide },
  { original := ⟨86843, by norm_num⟩, p := 1115911, hp := Block86784.hp1115911, r := 432407, t := 342911, hrt := by decide, hc1 := Block86784.hc11115911, hpExp := Block86784.hpExp1115911, ht := by decide },
  { original := ⟨86844, by norm_num⟩, p := 1115911, hp := Block86784.hp1115911, r := 438381, t := 963024, hrt := by decide, hc1 := Block86784.hc11115911, hpExp := Block86784.hpExp1115911, ht := by decide },
  { original := ⟨86845, by norm_num⟩, p := 1115911, hp := Block86784.hp1115911, r := 550348, t := 925887, hrt := by decide, hc1 := Block86784.hc11115911, hpExp := Block86784.hpExp1115911, ht := by decide },
  { original := ⟨86846, by norm_num⟩, p := 1115923, hp := Block86784.hp1115923, r := 1086912, t := 709796, hrt := by decide, hc1 := Block86784.hc11115923, hpExp := Block86784.hpExp1115923, ht := by decide },
  { original := ⟨86847, by norm_num⟩, p := 1115929, hp := Block86784.hp1115929, r := 338609, t := 519533, hrt := by decide, hc1 := Block86784.hc11115929, hpExp := Block86784.hpExp1115929, ht := by decide },
  { original := ⟨86848, by norm_num⟩, p := 1116001, hp := Block86784.hp1116001, r := 900538, t := 834915, hrt := by decide, hc1 := Block86784.hc11116001, hpExp := Block86784.hpExp1116001, ht := by decide },
  { original := ⟨86849, by norm_num⟩, p := 1116053, hp := Block86784.hp1116053, r := 585282, t := 249737, hrt := by decide, hc1 := Block86784.hc11116053, hpExp := Block86784.hpExp1116053, ht := by decide },
  { original := ⟨86850, by norm_num⟩, p := 1116077, hp := Block86784.hp1116077, r := 634639, t := 220109, hrt := by decide, hc1 := Block86784.hc11116077, hpExp := Block86784.hpExp1116077, ht := by decide },
  { original := ⟨86851, by norm_num⟩, p := 1116091, hp := Block86784.hp1116091, r := 860814, t := 941540, hrt := by decide, hc1 := Block86784.hc11116091, hpExp := Block86784.hpExp1116091, ht := by decide },
  { original := ⟨86852, by norm_num⟩, p := 1116107, hp := Block86784.hp1116107, r := 914555, t := 178150, hrt := by decide, hc1 := Block86784.hc11116107, hpExp := Block86784.hpExp1116107, ht := by decide },
  { original := ⟨86853, by norm_num⟩, p := 1116107, hp := Block86784.hp1116107, r := 937161, t := 354456, hrt := by decide, hc1 := Block86784.hc11116107, hpExp := Block86784.hpExp1116107, ht := by decide },
  { original := ⟨86854, by norm_num⟩, p := 1116107, hp := Block86784.hp1116107, r := 1003626, t := 583501, hrt := by decide, hc1 := Block86784.hc11116107, hpExp := Block86784.hpExp1116107, ht := by decide },
  { original := ⟨86855, by norm_num⟩, p := 1116133, hp := Block86784.hp1116133, r := 635039, t := 373277, hrt := by decide, hc1 := Block86784.hc11116133, hpExp := Block86784.hpExp1116133, ht := by decide },
  { original := ⟨86856, by norm_num⟩, p := 1116209, hp := Block86784.hp1116209, r := 526106, t := 1079477, hrt := by decide, hc1 := Block86784.hc11116209, hpExp := Block86784.hpExp1116209, ht := by decide },
  { original := ⟨86857, by norm_num⟩, p := 1116223, hp := Block86784.hp1116223, r := 355320, t := 888803, hrt := by decide, hc1 := Block86784.hc11116223, hpExp := Block86784.hpExp1116223, ht := by decide },
  { original := ⟨86858, by norm_num⟩, p := 1116229, hp := Block86784.hp1116229, r := 130450, t := 141492, hrt := by decide, hc1 := Block86784.hc11116229, hpExp := Block86784.hpExp1116229, ht := by decide },
  { original := ⟨86859, by norm_num⟩, p := 1116229, hp := Block86784.hp1116229, r := 619502, t := 557387, hrt := by decide, hc1 := Block86784.hc11116229, hpExp := Block86784.hpExp1116229, ht := by decide },
  { original := ⟨86860, by norm_num⟩, p := 1116229, hp := Block86784.hp1116229, r := 1055523, t := 417350, hrt := by decide, hc1 := Block86784.hc11116229, hpExp := Block86784.hpExp1116229, ht := by decide },
  { original := ⟨86861, by norm_num⟩, p := 1116257, hp := Block86784.hp1116257, r := 556912, t := 340501, hrt := by decide, hc1 := Block86784.hc11116257, hpExp := Block86784.hpExp1116257, ht := by decide },
  { original := ⟨86862, by norm_num⟩, p := 1116277, hp := Block86784.hp1116277, r := 676477, t := 406974, hrt := by decide, hc1 := Block86784.hc11116277, hpExp := Block86784.hpExp1116277, ht := by decide },
  { original := ⟨86863, by norm_num⟩, p := 1116281, hp := Block86784.hp1116281, r := 532115, t := 163892, hrt := by decide, hc1 := Block86784.hc11116281, hpExp := Block86784.hpExp1116281, ht := by decide },
  { original := ⟨86864, by norm_num⟩, p := 1116301, hp := Block86784.hp1116301, r := 772771, t := 1097303, hrt := by decide, hc1 := Block86784.hc11116301, hpExp := Block86784.hpExp1116301, ht := by decide },
  { original := ⟨86865, by norm_num⟩, p := 1116317, hp := Block86784.hp1116317, r := 723209, t := 252394, hrt := by decide, hc1 := Block86784.hc11116317, hpExp := Block86784.hpExp1116317, ht := by decide },
  { original := ⟨86866, by norm_num⟩, p := 1116319, hp := Block86784.hp1116319, r := 465888, t := 416833, hrt := by decide, hc1 := Block86784.hc11116319, hpExp := Block86784.hpExp1116319, ht := by decide },
  { original := ⟨86867, by norm_num⟩, p := 1116329, hp := Block86784.hp1116329, r := 563366, t := 379667, hrt := by decide, hc1 := Block86784.hc11116329, hpExp := Block86784.hpExp1116329, ht := by decide },
  { original := ⟨86868, by norm_num⟩, p := 1116337, hp := Block86784.hp1116337, r := 72994, t := 647761, hrt := by decide, hc1 := Block86784.hc11116337, hpExp := Block86784.hpExp1116337, ht := by decide },
  { original := ⟨86869, by norm_num⟩, p := 1116347, hp := Block86784.hp1116347, r := 480920, t := 638750, hrt := by decide, hc1 := Block86784.hc11116347, hpExp := Block86784.hpExp1116347, ht := by decide },
  { original := ⟨86870, by norm_num⟩, p := 1116419, hp := Block86784.hp1116419, r := 794253, t := 185155, hrt := by decide, hc1 := Block86784.hc11116419, hpExp := Block86784.hpExp1116419, ht := by decide },
  { original := ⟨86871, by norm_num⟩, p := 1116431, hp := Block86784.hp1116431, r := 556492, t := 653403, hrt := by decide, hc1 := Block86784.hc11116431, hpExp := Block86784.hpExp1116431, ht := by decide },
  { original := ⟨86872, by norm_num⟩, p := 1116439, hp := Block86784.hp1116439, r := 371290, t := 134641, hrt := by decide, hc1 := Block86784.hc11116439, hpExp := Block86784.hpExp1116439, ht := by decide },
  { original := ⟨86873, by norm_num⟩, p := 1116439, hp := Block86784.hp1116439, r := 601675, t := 953986, hrt := by decide, hc1 := Block86784.hc11116439, hpExp := Block86784.hpExp1116439, ht := by decide },
  { original := ⟨86874, by norm_num⟩, p := 1116439, hp := Block86784.hp1116439, r := 911152, t := 27812, hrt := by decide, hc1 := Block86784.hc11116439, hpExp := Block86784.hpExp1116439, ht := by decide },
  { original := ⟨86875, by norm_num⟩, p := 1116449, hp := Block86784.hp1116449, r := 279646, t := 594321, hrt := by decide, hc1 := Block86784.hc11116449, hpExp := Block86784.hpExp1116449, ht := by decide },
  { original := ⟨86876, by norm_num⟩, p := 1116449, hp := Block86784.hp1116449, r := 481746, t := 1011503, hrt := by decide, hc1 := Block86784.hc11116449, hpExp := Block86784.hpExp1116449, ht := by decide },
  { original := ⟨86877, by norm_num⟩, p := 1116449, hp := Block86784.hp1116449, r := 1064317, t := 627074, hrt := by decide, hc1 := Block86784.hc11116449, hpExp := Block86784.hpExp1116449, ht := by decide },
  { original := ⟨86878, by norm_num⟩, p := 1116469, hp := Block86784.hp1116469, r := 582936, t := 869396, hrt := by decide, hc1 := Block86784.hc11116469, hpExp := Block86784.hpExp1116469, ht := by decide },
  { original := ⟨86879, by norm_num⟩, p := 1116499, hp := Block86784.hp1116499, r := 1030430, t := 954838, hrt := by decide, hc1 := Block86784.hc11116499, hpExp := Block86784.hpExp1116499, ht := by decide },
  { original := ⟨86880, by norm_num⟩, p := 1116523, hp := Block86784.hp1116523, r := 409550, t := 912997, hrt := by decide, hc1 := Block86784.hc11116523, hpExp := Block86784.hpExp1116523, ht := by decide },
  { original := ⟨86881, by norm_num⟩, p := 1116523, hp := Block86784.hp1116523, r := 621544, t := 846428, hrt := by decide, hc1 := Block86784.hc11116523, hpExp := Block86784.hpExp1116523, ht := by decide },
  { original := ⟨86882, by norm_num⟩, p := 1116523, hp := Block86784.hp1116523, r := 802800, t := 473621, hrt := by decide, hc1 := Block86784.hc11116523, hpExp := Block86784.hpExp1116523, ht := by decide },
  { original := ⟨86883, by norm_num⟩, p := 1116541, hp := Block86784.hp1116541, r := 394243, t := 798217, hrt := by decide, hc1 := Block86784.hc11116541, hpExp := Block86784.hpExp1116541, ht := by decide },
  { original := ⟨86884, by norm_num⟩, p := 1116569, hp := Block86784.hp1116569, r := 487605, t := 724474, hrt := by decide, hc1 := Block86784.hc11116569, hpExp := Block86784.hpExp1116569, ht := by decide },
  { original := ⟨86885, by norm_num⟩, p := 1116569, hp := Block86784.hp1116569, r := 759031, t := 110979, hrt := by decide, hc1 := Block86784.hc11116569, hpExp := Block86784.hpExp1116569, ht := by decide },
  { original := ⟨86886, by norm_num⟩, p := 1116569, hp := Block86784.hp1116569, r := 908981, t := 281116, hrt := by decide, hc1 := Block86784.hc11116569, hpExp := Block86784.hpExp1116569, ht := by decide },
  { original := ⟨86887, by norm_num⟩, p := 1116593, hp := Block86784.hp1116593, r := 376945, t := 454334, hrt := by decide, hc1 := Block86784.hc11116593, hpExp := Block86784.hpExp1116593, ht := by decide },
  { original := ⟨86888, by norm_num⟩, p := 1116631, hp := Block86784.hp1116631, r := 4046, t := 1043278, hrt := by decide, hc1 := Block86784.hc11116631, hpExp := Block86784.hpExp1116631, ht := by decide },
  { original := ⟨86889, by norm_num⟩, p := 1116637, hp := Block86784.hp1116637, r := 188231, t := 887833, hrt := by decide, hc1 := Block86784.hc11116637, hpExp := Block86784.hpExp1116637, ht := by decide },
  { original := ⟨86890, by norm_num⟩, p := 1116641, hp := Block86784.hp1116641, r := 380200, t := 305461, hrt := by decide, hc1 := Block86784.hc11116641, hpExp := Block86784.hpExp1116641, ht := by decide },
  { original := ⟨86891, by norm_num⟩, p := 1116653, hp := Block86784.hp1116653, r := 932507, t := 1016692, hrt := by decide, hc1 := Block86784.hc11116653, hpExp := Block86784.hpExp1116653, ht := by decide },
  { original := ⟨86892, by norm_num⟩, p := 1116677, hp := Block86784.hp1116677, r := 39010, t := 803010, hrt := by decide, hc1 := Block86784.hc11116677, hpExp := Block86784.hpExp1116677, ht := by decide },
  { original := ⟨86893, by norm_num⟩, p := 1116677, hp := Block86784.hp1116677, r := 427612, t := 400519, hrt := by decide, hc1 := Block86784.hc11116677, hpExp := Block86784.hpExp1116677, ht := by decide },
  { original := ⟨86894, by norm_num⟩, p := 1116677, hp := Block86784.hp1116677, r := 931802, t := 1029825, hrt := by decide, hc1 := Block86784.hc11116677, hpExp := Block86784.hpExp1116677, ht := by decide },
  { original := ⟨86895, by norm_num⟩, p := 1116701, hp := Block86784.hp1116701, r := 664245, t := 1107297, hrt := by decide, hc1 := Block86784.hc11116701, hpExp := Block86784.hpExp1116701, ht := by decide },
  { original := ⟨86896, by norm_num⟩, p := 1116743, hp := Block86784.hp1116743, r := 71574, t := 544215, hrt := by decide, hc1 := Block86784.hc11116743, hpExp := Block86784.hpExp1116743, ht := by decide },
  { original := ⟨86897, by norm_num⟩, p := 1116749, hp := Block86784.hp1116749, r := 984801, t := 859174, hrt := by decide, hc1 := Block86784.hc11116749, hpExp := Block86784.hpExp1116749, ht := by decide },
  { original := ⟨86898, by norm_num⟩, p := 1116751, hp := Block86784.hp1116751, r := 1053219, t := 341832, hrt := by decide, hc1 := Block86784.hc11116751, hpExp := Block86784.hpExp1116751, ht := by decide },
  { original := ⟨86899, by norm_num⟩, p := 1116809, hp := Block86784.hp1116809, r := 451810, t := 221372, hrt := by decide, hc1 := Block86784.hc11116809, hpExp := Block86784.hpExp1116809, ht := by decide },
  { original := ⟨86900, by norm_num⟩, p := 1116853, hp := Block86784.hp1116853, r := 947787, t := 576711, hrt := by decide, hc1 := Block86784.hc11116853, hpExp := Block86784.hpExp1116853, ht := by decide },
  { original := ⟨86901, by norm_num⟩, p := 1116859, hp := Block86784.hp1116859, r := 169418, t := 1053482, hrt := by decide, hc1 := Block86784.hc11116859, hpExp := Block86784.hpExp1116859, ht := by decide },
  { original := ⟨86902, by norm_num⟩, p := 1116859, hp := Block86784.hp1116859, r := 552866, t := 860020, hrt := by decide, hc1 := Block86784.hc11116859, hpExp := Block86784.hpExp1116859, ht := by decide },
  { original := ⟨86903, by norm_num⟩, p := 1116859, hp := Block86784.hp1116859, r := 876994, t := 320216, hrt := by decide, hc1 := Block86784.hc11116859, hpExp := Block86784.hpExp1116859, ht := by decide },
  { original := ⟨86904, by norm_num⟩, p := 1116893, hp := Block86784.hp1116893, r := 1027067, t := 136221, hrt := by decide, hc1 := Block86784.hc11116893, hpExp := Block86784.hpExp1116893, ht := by decide },
  { original := ⟨86905, by norm_num⟩, p := 1116911, hp := Block86784.hp1116911, r := 322246, t := 148192, hrt := by decide, hc1 := Block86784.hc11116911, hpExp := Block86784.hpExp1116911, ht := by decide },
  { original := ⟨86906, by norm_num⟩, p := 1116911, hp := Block86784.hp1116911, r := 453576, t := 857747, hrt := by decide, hc1 := Block86784.hc11116911, hpExp := Block86784.hpExp1116911, ht := by decide },
  { original := ⟨86907, by norm_num⟩, p := 1116911, hp := Block86784.hp1116911, r := 1045724, t := 110972, hrt := by decide, hc1 := Block86784.hc11116911, hpExp := Block86784.hpExp1116911, ht := by decide },
  { original := ⟨86908, by norm_num⟩, p := 1116937, hp := Block86784.hp1116937, r := 877119, t := 943112, hrt := by decide, hc1 := Block86784.hc11116937, hpExp := Block86784.hpExp1116937, ht := by decide },
  { original := ⟨86909, by norm_num⟩, p := 1116943, hp := Block86784.hp1116943, r := 585354, t := 73270, hrt := by decide, hc1 := Block86784.hc11116943, hpExp := Block86784.hpExp1116943, ht := by decide },
  { original := ⟨86910, by norm_num⟩, p := 1116977, hp := Block86784.hp1116977, r := 413737, t := 979925, hrt := by decide, hc1 := Block86784.hc11116977, hpExp := Block86784.hpExp1116977, ht := by decide },
  { original := ⟨86911, by norm_num⟩, p := 1116989, hp := Block86784.hp1116989, r := 1004955, t := 1084381, hrt := by decide, hc1 := Block86784.hc11116989, hpExp := Block86784.hpExp1116989, ht := by decide },
  { original := ⟨86912, by norm_num⟩, p := 1117009, hp := Block86784.hp1117009, r := 478293, t := 161055, hrt := by decide, hc1 := Block86784.hc11117009, hpExp := Block86784.hpExp1117009, ht := by decide },
  { original := ⟨86913, by norm_num⟩, p := 1117013, hp := Block86784.hp1117013, r := 603063, t := 781602, hrt := by decide, hc1 := Block86784.hc11117013, hpExp := Block86784.hpExp1117013, ht := by decide },
  { original := ⟨86914, by norm_num⟩, p := 1117013, hp := Block86784.hp1117013, r := 850874, t := 137088, hrt := by decide, hc1 := Block86784.hc11117013, hpExp := Block86784.hpExp1117013, ht := by decide },
  { original := ⟨86915, by norm_num⟩, p := 1117013, hp := Block86784.hp1117013, r := 1019287, t := 198323, hrt := by decide, hc1 := Block86784.hc11117013, hpExp := Block86784.hpExp1117013, ht := by decide },
  { original := ⟨86916, by norm_num⟩, p := 1117027, hp := Block86784.hp1117027, r := 128549, t := 106708, hrt := by decide, hc1 := Block86784.hc11117027, hpExp := Block86784.hpExp1117027, ht := by decide },
  { original := ⟨86917, by norm_num⟩, p := 1117027, hp := Block86784.hp1117027, r := 344539, t := 1083413, hrt := by decide, hc1 := Block86784.hc11117027, hpExp := Block86784.hpExp1117027, ht := by decide },
  { original := ⟨86918, by norm_num⟩, p := 1117027, hp := Block86784.hp1117027, r := 1017149, t := 1043933, hrt := by decide, hc1 := Block86784.hc11117027, hpExp := Block86784.hpExp1117027, ht := by decide },
  { original := ⟨86919, by norm_num⟩, p := 1117031, hp := Block86784.hp1117031, r := 684852, t := 415635, hrt := by decide, hc1 := Block86784.hc11117031, hpExp := Block86784.hpExp1117031, ht := by decide },
  { original := ⟨86920, by norm_num⟩, p := 1117033, hp := Block86784.hp1117033, r := 65816, t := 710762, hrt := by decide, hc1 := Block86784.hc11117033, hpExp := Block86784.hpExp1117033, ht := by decide },
  { original := ⟨86921, by norm_num⟩, p := 1117057, hp := Block86784.hp1117057, r := 484125, t := 53690, hrt := by decide, hc1 := Block86784.hc11117057, hpExp := Block86784.hpExp1117057, ht := by decide },
  { original := ⟨86922, by norm_num⟩, p := 1117111, hp := Block86784.hp1117111, r := 644324, t := 449196, hrt := by decide, hc1 := Block86784.hc11117111, hpExp := Block86784.hpExp1117111, ht := by decide },
  { original := ⟨86923, by norm_num⟩, p := 1117169, hp := Block86784.hp1117169, r := 952858, t := 947885, hrt := by decide, hc1 := Block86784.hc11117169, hpExp := Block86784.hpExp1117169, ht := by decide },
  { original := ⟨86924, by norm_num⟩, p := 1117243, hp := Block86784.hp1117243, r := 9232, t := 608995, hrt := by decide, hc1 := Block86784.hc11117243, hpExp := Block86784.hpExp1117243, ht := by decide },
  { original := ⟨86925, by norm_num⟩, p := 1117247, hp := Block86784.hp1117247, r := 27876, t := 865530, hrt := by decide, hc1 := Block86784.hc11117247, hpExp := Block86784.hpExp1117247, ht := by decide },
  { original := ⟨86926, by norm_num⟩, p := 1117247, hp := Block86784.hp1117247, r := 817692, t := 786788, hrt := by decide, hc1 := Block86784.hc11117247, hpExp := Block86784.hpExp1117247, ht := by decide },
  { original := ⟨86927, by norm_num⟩, p := 1117247, hp := Block86784.hp1117247, r := 888330, t := 582176, hrt := by decide, hc1 := Block86784.hc11117247, hpExp := Block86784.hpExp1117247, ht := by decide },
  { original := ⟨86928, by norm_num⟩, p := 1117253, hp := Block86784.hp1117253, r := 33676, t := 548913, hrt := by decide, hc1 := Block86784.hc11117253, hpExp := Block86784.hpExp1117253, ht := by decide },
  { original := ⟨86929, by norm_num⟩, p := 1117253, hp := Block86784.hp1117253, r := 715987, t := 530536, hrt := by decide, hc1 := Block86784.hc11117253, hpExp := Block86784.hpExp1117253, ht := by decide },
  { original := ⟨86930, by norm_num⟩, p := 1117253, hp := Block86784.hp1117253, r := 889345, t := 37804, hrt := by decide, hc1 := Block86784.hc11117253, hpExp := Block86784.hpExp1117253, ht := by decide },
  { original := ⟨86931, by norm_num⟩, p := 1117279, hp := Block86784.hp1117279, r := 410954, t := 600300, hrt := by decide, hc1 := Block86784.hc11117279, hpExp := Block86784.hpExp1117279, ht := by decide },
  { original := ⟨86932, by norm_num⟩, p := 1117301, hp := Block86784.hp1117301, r := 689266, t := 883538, hrt := by decide, hc1 := Block86784.hc11117301, hpExp := Block86784.hpExp1117301, ht := by decide },
  { original := ⟨86933, by norm_num⟩, p := 1117307, hp := Block86784.hp1117307, r := 757569, t := 995822, hrt := by decide, hc1 := Block86784.hc11117307, hpExp := Block86784.hpExp1117307, ht := by decide },
  { original := ⟨86934, by norm_num⟩, p := 1117321, hp := Block86784.hp1117321, r := 283925, t := 965060, hrt := by decide, hc1 := Block86784.hc11117321, hpExp := Block86784.hpExp1117321, ht := by decide },
  { original := ⟨86935, by norm_num⟩, p := 1117321, hp := Block86784.hp1117321, r := 682496, t := 494116, hrt := by decide, hc1 := Block86784.hc11117321, hpExp := Block86784.hpExp1117321, ht := by decide },
  { original := ⟨86936, by norm_num⟩, p := 1117321, hp := Block86784.hp1117321, r := 1039414, t := 775466, hrt := by decide, hc1 := Block86784.hc11117321, hpExp := Block86784.hpExp1117321, ht := by decide },
  { original := ⟨86937, by norm_num⟩, p := 1117349, hp := Block86784.hp1117349, r := 343717, t := 816115, hrt := by decide, hc1 := Block86784.hc11117349, hpExp := Block86784.hpExp1117349, ht := by decide },
  { original := ⟨86938, by norm_num⟩, p := 1117367, hp := Block86784.hp1117367, r := 1089498, t := 953227, hrt := by decide, hc1 := Block86784.hc11117367, hpExp := Block86784.hpExp1117367, ht := by decide },
  { original := ⟨86939, by norm_num⟩, p := 1117433, hp := Block86784.hp1117433, r := 189176, t := 302860, hrt := by decide, hc1 := Block86784.hc11117433, hpExp := Block86784.hpExp1117433, ht := by decide },
  { original := ⟨86940, by norm_num⟩, p := 1117439, hp := Block86784.hp1117439, r := 255212, t := 483113, hrt := by decide, hc1 := Block86784.hc11117439, hpExp := Block86784.hpExp1117439, ht := by decide },
  { original := ⟨86941, by norm_num⟩, p := 1117451, hp := Block86784.hp1117451, r := 641729, t := 644961, hrt := by decide, hc1 := Block86784.hc11117451, hpExp := Block86784.hpExp1117451, ht := by decide },
  { original := ⟨86942, by norm_num⟩, p := 1117463, hp := Block86784.hp1117463, r := 804714, t := 559286, hrt := by decide, hc1 := Block86784.hc11117463, hpExp := Block86784.hpExp1117463, ht := by decide },
  { original := ⟨86943, by norm_num⟩, p := 1117477, hp := Block86784.hp1117477, r := 556283, t := 559724, hrt := by decide, hc1 := Block86784.hc11117477, hpExp := Block86784.hpExp1117477, ht := by decide },
  { original := ⟨86944, by norm_num⟩, p := 1117481, hp := Block86784.hp1117481, r := 206547, t := 168977, hrt := by decide, hc1 := Block86784.hc11117481, hpExp := Block86784.hpExp1117481, ht := by decide },
  { original := ⟨86945, by norm_num⟩, p := 1117483, hp := Block86784.hp1117483, r := 594231, t := 1114824, hrt := by decide, hc1 := Block86784.hc11117483, hpExp := Block86784.hpExp1117483, ht := by decide },
  { original := ⟨86946, by norm_num⟩, p := 1117483, hp := Block86784.hp1117483, r := 814224, t := 644699, hrt := by decide, hc1 := Block86784.hc11117483, hpExp := Block86784.hpExp1117483, ht := by decide },
  { original := ⟨86947, by norm_num⟩, p := 1117483, hp := Block86784.hp1117483, r := 1089942, t := 475443, hrt := by decide, hc1 := Block86784.hc11117483, hpExp := Block86784.hpExp1117483, ht := by decide },
  { original := ⟨86948, by norm_num⟩, p := 1117513, hp := Block86784.hp1117513, r := 311006, t := 138455, hrt := by decide, hc1 := Block86784.hc11117513, hpExp := Block86784.hpExp1117513, ht := by decide },
  { original := ⟨86949, by norm_num⟩, p := 1117549, hp := Block86784.hp1117549, r := 610370, t := 659415, hrt := by decide, hc1 := Block86784.hc11117549, hpExp := Block86784.hpExp1117549, ht := by decide },
  { original := ⟨86950, by norm_num⟩, p := 1117553, hp := Block86784.hp1117553, r := 168635, t := 241869, hrt := by decide, hc1 := Block86784.hc11117553, hpExp := Block86784.hpExp1117553, ht := by decide },
  { original := ⟨86951, by norm_num⟩, p := 1117553, hp := Block86784.hp1117553, r := 679503, t := 804917, hrt := by decide, hc1 := Block86784.hc11117553, hpExp := Block86784.hpExp1117553, ht := by decide },
  { original := ⟨86952, by norm_num⟩, p := 1117553, hp := Block86784.hp1117553, r := 698695, t := 70767, hrt := by decide, hc1 := Block86784.hc11117553, hpExp := Block86784.hpExp1117553, ht := by decide },
  { original := ⟨86953, by norm_num⟩, p := 1117579, hp := Block86784.hp1117579, r := 110494, t := 101198, hrt := by decide, hc1 := Block86784.hc11117579, hpExp := Block86784.hpExp1117579, ht := by decide },
  { original := ⟨86954, by norm_num⟩, p := 1117591, hp := Block86784.hp1117591, r := 621269, t := 966339, hrt := by decide, hc1 := Block86784.hc11117591, hpExp := Block86784.hpExp1117591, ht := by decide },
  { original := ⟨86955, by norm_num⟩, p := 1117601, hp := Block86784.hp1117601, r := 686757, t := 979519, hrt := by decide, hc1 := Block86784.hc11117601, hpExp := Block86784.hpExp1117601, ht := by decide },
  { original := ⟨86956, by norm_num⟩, p := 1117609, hp := Block86784.hp1117609, r := 497727, t := 1037976, hrt := by decide, hc1 := Block86784.hc11117609, hpExp := Block86784.hpExp1117609, ht := by decide },
  { original := ⟨86957, by norm_num⟩, p := 1117609, hp := Block86784.hp1117609, r := 519684, t := 1013396, hrt := by decide, hc1 := Block86784.hc11117609, hpExp := Block86784.hpExp1117609, ht := by decide },
  { original := ⟨86958, by norm_num⟩, p := 1117609, hp := Block86784.hp1117609, r := 879232, t := 183846, hrt := by decide, hc1 := Block86784.hc11117609, hpExp := Block86784.hpExp1117609, ht := by decide },
  { original := ⟨86959, by norm_num⟩, p := 1117657, hp := Block86784.hp1117657, r := 369535, t := 837162, hrt := by decide, hc1 := Block86784.hc11117657, hpExp := Block86784.hpExp1117657, ht := by decide },
  { original := ⟨86960, by norm_num⟩, p := 1117673, hp := Block86784.hp1117673, r := 652168, t := 198636, hrt := by decide, hc1 := Block86784.hc11117673, hpExp := Block86784.hpExp1117673, ht := by decide },
  { original := ⟨86961, by norm_num⟩, p := 1117679, hp := Block86784.hp1117679, r := 287313, t := 50711, hrt := by decide, hc1 := Block86784.hc11117679, hpExp := Block86784.hpExp1117679, ht := by decide },
  { original := ⟨86962, by norm_num⟩, p := 1117681, hp := Block86784.hp1117681, r := 160377, t := 468655, hrt := by decide, hc1 := Block86784.hc11117681, hpExp := Block86784.hpExp1117681, ht := by decide },
  { original := ⟨86963, by norm_num⟩, p := 1117709, hp := Block86784.hp1117709, r := 385025, t := 558057, hrt := by decide, hc1 := Block86784.hc11117709, hpExp := Block86784.hpExp1117709, ht := by decide },
  { original := ⟨86964, by norm_num⟩, p := 1117729, hp := Block86784.hp1117729, r := 52501, t := 807068, hrt := by decide, hc1 := Block86784.hc11117729, hpExp := Block86784.hpExp1117729, ht := by decide },
  { original := ⟨86965, by norm_num⟩, p := 1117741, hp := Block86784.hp1117741, r := 338132, t := 774904, hrt := by decide, hc1 := Block86784.hc11117741, hpExp := Block86784.hpExp1117741, ht := by decide },
  { original := ⟨86966, by norm_num⟩, p := 1117741, hp := Block86784.hp1117741, r := 704021, t := 816650, hrt := by decide, hc1 := Block86784.hc11117741, hpExp := Block86784.hpExp1117741, ht := by decide },
  { original := ⟨86967, by norm_num⟩, p := 1117741, hp := Block86784.hp1117741, r := 952384, t := 643928, hrt := by decide, hc1 := Block86784.hc11117741, hpExp := Block86784.hpExp1117741, ht := by decide },
  { original := ⟨86968, by norm_num⟩, p := 1117759, hp := Block86784.hp1117759, r := 368759, t := 589718, hrt := by decide, hc1 := Block86784.hc11117759, hpExp := Block86784.hpExp1117759, ht := by decide },
  { original := ⟨86969, by norm_num⟩, p := 1117769, hp := Block86784.hp1117769, r := 543568, t := 120019, hrt := by decide, hc1 := Block86784.hc11117769, hpExp := Block86784.hpExp1117769, ht := by decide },
  { original := ⟨86970, by norm_num⟩, p := 1117769, hp := Block86784.hp1117769, r := 961760, t := 101557, hrt := by decide, hc1 := Block86784.hc11117769, hpExp := Block86784.hpExp1117769, ht := by decide },
  { original := ⟨86971, by norm_num⟩, p := 1117769, hp := Block86784.hp1117769, r := 1018070, t := 896193, hrt := by decide, hc1 := Block86784.hc11117769, hpExp := Block86784.hpExp1117769, ht := by decide },
  { original := ⟨86972, by norm_num⟩, p := 1117799, hp := Block86784.hp1117799, r := 172079, t := 412321, hrt := by decide, hc1 := Block86784.hc11117799, hpExp := Block86784.hpExp1117799, ht := by decide },
  { original := ⟨86973, by norm_num⟩, p := 1117813, hp := Block86784.hp1117813, r := 712022, t := 500712, hrt := by decide, hc1 := Block86784.hc11117813, hpExp := Block86784.hpExp1117813, ht := by decide },
  { original := ⟨86974, by norm_num⟩, p := 1117817, hp := Block86784.hp1117817, r := 273603, t := 262686, hrt := by decide, hc1 := Block86784.hc11117817, hpExp := Block86784.hpExp1117817, ht := by decide },
  { original := ⟨86975, by norm_num⟩, p := 1117819, hp := Block86784.hp1117819, r := 1078587, t := 628515, hrt := by decide, hc1 := Block86784.hc11117819, hpExp := Block86784.hpExp1117819, ht := by decide },
  { original := ⟨86976, by norm_num⟩, p := 1117861, hp := Block86784.hp1117861, r := 548544, t := 217724, hrt := by decide, hc1 := Block86784.hc11117861, hpExp := Block86784.hpExp1117861, ht := by decide },
  { original := ⟨86977, by norm_num⟩, p := 1117867, hp := Block86784.hp1117867, r := 454197, t := 630502, hrt := by decide, hc1 := Block86784.hc11117867, hpExp := Block86784.hpExp1117867, ht := by decide },
  { original := ⟨86978, by norm_num⟩, p := 1117877, hp := Block86784.hp1117877, r := 62299, t := 797731, hrt := by decide, hc1 := Block86784.hc11117877, hpExp := Block86784.hpExp1117877, ht := by decide },
  { original := ⟨86979, by norm_num⟩, p := 1117877, hp := Block86784.hp1117877, r := 161602, t := 486609, hrt := by decide, hc1 := Block86784.hc11117877, hpExp := Block86784.hpExp1117877, ht := by decide },
  { original := ⟨86980, by norm_num⟩, p := 1117877, hp := Block86784.hp1117877, r := 189813, t := 951414, hrt := by decide, hc1 := Block86784.hc11117877, hpExp := Block86784.hpExp1117877, ht := by decide },
  { original := ⟨86981, by norm_num⟩, p := 1117901, hp := Block86784.hp1117901, r := 105704, t := 2896, hrt := by decide, hc1 := Block86784.hc11117901, hpExp := Block86784.hpExp1117901, ht := by decide },
  { original := ⟨86982, by norm_num⟩, p := 1117901, hp := Block86784.hp1117901, r := 238804, t := 527741, hrt := by decide, hc1 := Block86784.hc11117901, hpExp := Block86784.hpExp1117901, ht := by decide },
  { original := ⟨86983, by norm_num⟩, p := 1117901, hp := Block86784.hp1117901, r := 322356, t := 587264, hrt := by decide, hc1 := Block86784.hc11117901, hpExp := Block86784.hpExp1117901, ht := by decide },
  { original := ⟨86984, by norm_num⟩, p := 1117913, hp := Block86784.hp1117913, r := 422382, t := 39644, hrt := by decide, hc1 := Block86784.hc11117913, hpExp := Block86784.hpExp1117913, ht := by decide },
  { original := ⟨86985, by norm_num⟩, p := 1117939, hp := Block86784.hp1117939, r := 664295, t := 146936, hrt := by decide, hc1 := Block86784.hc11117939, hpExp := Block86784.hpExp1117939, ht := by decide },
  { original := ⟨86986, by norm_num⟩, p := 1117943, hp := Block86784.hp1117943, r := 432079, t := 373622, hrt := by decide, hc1 := Block86784.hc11117943, hpExp := Block86784.hpExp1117943, ht := by decide },
  { original := ⟨86987, by norm_num⟩, p := 1117973, hp := Block86784.hp1117973, r := 280280, t := 872367, hrt := by decide, hc1 := Block86784.hc11117973, hpExp := Block86784.hpExp1117973, ht := by decide },
  { original := ⟨86988, by norm_num⟩, p := 1118003, hp := Block86784.hp1118003, r := 459908, t := 939963, hrt := by decide, hc1 := Block86784.hc11118003, hpExp := Block86784.hpExp1118003, ht := by decide },
  { original := ⟨86989, by norm_num⟩, p := 1118003, hp := Block86784.hp1118003, r := 511630, t := 745878, hrt := by decide, hc1 := Block86784.hc11118003, hpExp := Block86784.hpExp1118003, ht := by decide },
  { original := ⟨86990, by norm_num⟩, p := 1118003, hp := Block86784.hp1118003, r := 912162, t := 550165, hrt := by decide, hc1 := Block86784.hc11118003, hpExp := Block86784.hpExp1118003, ht := by decide },
  { original := ⟨86991, by norm_num⟩, p := 1118023, hp := Block86784.hp1118023, r := 1008892, t := 699891, hrt := by decide, hc1 := Block86784.hc11118023, hpExp := Block86784.hpExp1118023, ht := by decide },
  { original := ⟨86992, by norm_num⟩, p := 1118041, hp := Block86784.hp1118041, r := 359424, t := 235318, hrt := by decide, hc1 := Block86784.hc11118041, hpExp := Block86784.hpExp1118041, ht := by decide },
  { original := ⟨86993, by norm_num⟩, p := 1118063, hp := Block86784.hp1118063, r := 405886, t := 983025, hrt := by decide, hc1 := Block86784.hc11118063, hpExp := Block86784.hpExp1118063, ht := by decide },
  { original := ⟨86994, by norm_num⟩, p := 1118063, hp := Block86784.hp1118063, r := 679654, t := 918869, hrt := by decide, hc1 := Block86784.hc11118063, hpExp := Block86784.hpExp1118063, ht := by decide },
  { original := ⟨86995, by norm_num⟩, p := 1118063, hp := Block86784.hp1118063, r := 875497, t := 334232, hrt := by decide, hc1 := Block86784.hc11118063, hpExp := Block86784.hpExp1118063, ht := by decide },
  { original := ⟨86996, by norm_num⟩, p := 1118101, hp := Block86784.hp1118101, r := 31385, t := 473250, hrt := by decide, hc1 := Block86784.hc11118101, hpExp := Block86784.hpExp1118101, ht := by decide },
  { original := ⟨86997, by norm_num⟩, p := 1118113, hp := Block86784.hp1118113, r := 285893, t := 923294, hrt := by decide, hc1 := Block86784.hc11118113, hpExp := Block86784.hpExp1118113, ht := by decide },
  { original := ⟨86998, by norm_num⟩, p := 1118147, hp := Block86784.hp1118147, r := 260102, t := 535173, hrt := by decide, hc1 := Block86784.hc11118147, hpExp := Block86784.hpExp1118147, ht := by decide },
  { original := ⟨86999, by norm_num⟩, p := 1118149, hp := Block86784.hp1118149, r := 1078214, t := 247170, hrt := by decide, hc1 := Block86784.hc11118149, hpExp := Block86784.hpExp1118149, ht := by decide },
  { original := ⟨87000, by norm_num⟩, p := 1118189, hp := Block86784.hp1118189, r := 951138, t := 222591, hrt := by decide, hc1 := Block86784.hc11118189, hpExp := Block86784.hpExp1118189, ht := by decide },
  { original := ⟨87001, by norm_num⟩, p := 1118197, hp := Block86784.hp1118197, r := 115139, t := 473389, hrt := by decide, hc1 := Block86784.hc11118197, hpExp := Block86784.hpExp1118197, ht := by decide },
  { original := ⟨87002, by norm_num⟩, p := 1118197, hp := Block86784.hp1118197, r := 551343, t := 860253, hrt := by decide, hc1 := Block86784.hc11118197, hpExp := Block86784.hpExp1118197, ht := by decide },
  { original := ⟨87003, by norm_num⟩, p := 1118197, hp := Block86784.hp1118197, r := 926723, t := 902752, hrt := by decide, hc1 := Block86784.hc11118197, hpExp := Block86784.hpExp1118197, ht := by decide },
  { original := ⟨87004, by norm_num⟩, p := 1118219, hp := Block86784.hp1118219, r := 546025, t := 25013, hrt := by decide, hc1 := Block86784.hc11118219, hpExp := Block86784.hpExp1118219, ht := by decide },
  { original := ⟨87005, by norm_num⟩, p := 1118261, hp := Block86784.hp1118261, r := 26885, t := 992396, hrt := by decide, hc1 := Block86784.hc11118261, hpExp := Block86784.hpExp1118261, ht := by decide },
  { original := ⟨87006, by norm_num⟩, p := 1118291, hp := Block86784.hp1118291, r := 946927, t := 514517, hrt := by decide, hc1 := Block86784.hc11118291, hpExp := Block86784.hpExp1118291, ht := by decide },
  { original := ⟨87007, by norm_num⟩, p := 1118317, hp := Block86784.hp1118317, r := 203346, t := 639685, hrt := by decide, hc1 := Block86784.hc11118317, hpExp := Block86784.hpExp1118317, ht := by decide },
  { original := ⟨87008, by norm_num⟩, p := 1118339, hp := Block86784.hp1118339, r := 506548, t := 523581, hrt := by decide, hc1 := Block86784.hc11118339, hpExp := Block86784.hpExp1118339, ht := by decide },
  { original := ⟨87009, by norm_num⟩, p := 1118339, hp := Block86784.hp1118339, r := 565102, t := 439484, hrt := by decide, hc1 := Block86784.hc11118339, hpExp := Block86784.hpExp1118339, ht := by decide },
  { original := ⟨87010, by norm_num⟩, p := 1118339, hp := Block86784.hp1118339, r := 813016, t := 155274, hrt := by decide, hc1 := Block86784.hc11118339, hpExp := Block86784.hpExp1118339, ht := by decide },
  { original := ⟨87011, by norm_num⟩, p := 1118371, hp := Block86784.hp1118371, r := 961143, t := 431753, hrt := by decide, hc1 := Block86784.hc11118371, hpExp := Block86784.hpExp1118371, ht := by decide },
  { original := ⟨87012, by norm_num⟩, p := 1118393, hp := Block86784.hp1118393, r := 1070230, t := 722368, hrt := by decide, hc1 := Block86784.hc11118393, hpExp := Block86784.hpExp1118393, ht := by decide },
  { original := ⟨87013, by norm_num⟩, p := 1118419, hp := Block86784.hp1118419, r := 250799, t := 785863, hrt := by decide, hc1 := Block86784.hc11118419, hpExp := Block86784.hpExp1118419, ht := by decide },
  { original := ⟨87014, by norm_num⟩, p := 1118441, hp := Block86784.hp1118441, r := 342464, t := 976265, hrt := by decide, hc1 := Block86784.hc11118441, hpExp := Block86784.hpExp1118441, ht := by decide },
  { original := ⟨87015, by norm_num⟩, p := 1118483, hp := Block86784.hp1118483, r := 1111724, t := 1079274, hrt := by decide, hc1 := Block86784.hc11118483, hpExp := Block86784.hpExp1118483, ht := by decide },
  { original := ⟨87016, by norm_num⟩, p := 1118519, hp := Block86784.hp1118519, r := 794501, t := 982338, hrt := by decide, hc1 := Block86784.hc11118519, hpExp := Block86784.hpExp1118519, ht := by decide },
  { original := ⟨87017, by norm_num⟩, p := 1118563, hp := Block86784.hp1118563, r := 462110, t := 351756, hrt := by decide, hc1 := Block86784.hc11118563, hpExp := Block86784.hpExp1118563, ht := by decide },
  { original := ⟨87018, by norm_num⟩, p := 1118567, hp := Block86784.hp1118567, r := 233954, t := 237651, hrt := by decide, hc1 := Block86784.hc11118567, hpExp := Block86784.hpExp1118567, ht := by decide },
  { original := ⟨87019, by norm_num⟩, p := 1118569, hp := Block86784.hp1118569, r := 922195, t := 839755, hrt := by decide, hc1 := Block86784.hc11118569, hpExp := Block86784.hpExp1118569, ht := by decide },
  { original := ⟨87020, by norm_num⟩, p := 1118599, hp := Block86784.hp1118599, r := 690721, t := 199115, hrt := by decide, hc1 := Block86784.hc11118599, hpExp := Block86784.hpExp1118599, ht := by decide },
  { original := ⟨87021, by norm_num⟩, p := 1118629, hp := Block86784.hp1118629, r := 1115128, t := 217970, hrt := by decide, hc1 := Block86784.hc11118629, hpExp := Block86784.hpExp1118629, ht := by decide },
  { original := ⟨87022, by norm_num⟩, p := 1118659, hp := Block86784.hp1118659, r := 1065122, t := 73401, hrt := by decide, hc1 := Block86784.hc11118659, hpExp := Block86784.hpExp1118659, ht := by decide },
  { original := ⟨87023, by norm_num⟩, p := 1118717, hp := Block86784.hp1118717, r := 210343, t := 54939, hrt := by decide, hc1 := Block86784.hc11118717, hpExp := Block86784.hpExp1118717, ht := by decide },
  { original := ⟨87024, by norm_num⟩, p := 1118723, hp := Block86784.hp1118723, r := 352444, t := 146913, hrt := by decide, hc1 := Block86784.hc11118723, hpExp := Block86784.hpExp1118723, ht := by decide },
  { original := ⟨87025, by norm_num⟩, p := 1118737, hp := Block86784.hp1118737, r := 904141, t := 392234, hrt := by decide, hc1 := Block86784.hc11118737, hpExp := Block86784.hpExp1118737, ht := by decide },
  { original := ⟨87026, by norm_num⟩, p := 1118749, hp := Block86784.hp1118749, r := 277920, t := 11397, hrt := by decide, hc1 := Block86784.hc11118749, hpExp := Block86784.hpExp1118749, ht := by decide },
  { original := ⟨87027, by norm_num⟩, p := 1118773, hp := Block86784.hp1118773, r := 461138, t := 730581, hrt := by decide, hc1 := Block86784.hc11118773, hpExp := Block86784.hpExp1118773, ht := by decide },
  { original := ⟨87028, by norm_num⟩, p := 1118779, hp := Block86784.hp1118779, r := 671731, t := 375673, hrt := by decide, hc1 := Block86784.hc11118779, hpExp := Block86784.hpExp1118779, ht := by decide },
  { original := ⟨87029, by norm_num⟩, p := 1118783, hp := Block86784.hp1118783, r := 643705, t := 894218, hrt := by decide, hc1 := Block86784.hc11118783, hpExp := Block86784.hpExp1118783, ht := by decide },
  { original := ⟨87030, by norm_num⟩, p := 1118807, hp := Block86784.hp1118807, r := 1064793, t := 203804, hrt := by decide, hc1 := Block86784.hc11118807, hpExp := Block86784.hpExp1118807, ht := by decide },
  { original := ⟨87031, by norm_num⟩, p := 1118837, hp := Block86784.hp1118837, r := 237787, t := 207487, hrt := by decide, hc1 := Block86784.hc11118837, hpExp := Block86784.hpExp1118837, ht := by decide },
  { original := ⟨87032, by norm_num⟩, p := 1118837, hp := Block86784.hp1118837, r := 509594, t := 910664, hrt := by decide, hc1 := Block86784.hc11118837, hpExp := Block86784.hpExp1118837, ht := by decide },
  { original := ⟨87033, by norm_num⟩, p := 1118837, hp := Block86784.hp1118837, r := 738684, t := 686, hrt := by decide, hc1 := Block86784.hc11118837, hpExp := Block86784.hpExp1118837, ht := by decide },
  { original := ⟨87034, by norm_num⟩, p := 1118851, hp := Block86784.hp1118851, r := 1059991, t := 467800, hrt := by decide, hc1 := Block86784.hc11118851, hpExp := Block86784.hpExp1118851, ht := by decide },
  { original := ⟨87035, by norm_num⟩, p := 1118869, hp := Block86784.hp1118869, r := 714924, t := 705877, hrt := by decide, hc1 := Block86784.hc11118869, hpExp := Block86784.hpExp1118869, ht := by decide },
  { original := ⟨87036, by norm_num⟩, p := 1118893, hp := Block86784.hp1118893, r := 94524, t := 496441, hrt := by decide, hc1 := Block86784.hc11118893, hpExp := Block86784.hpExp1118893, ht := by decide },
  { original := ⟨87037, by norm_num⟩, p := 1118911, hp := Block86784.hp1118911, r := 22937, t := 1110634, hrt := by decide, hc1 := Block86784.hc11118911, hpExp := Block86784.hpExp1118911, ht := by decide },
  { original := ⟨87038, by norm_num⟩, p := 1118921, hp := Block86784.hp1118921, r := 271667, t := 538164, hrt := by decide, hc1 := Block86784.hc11118921, hpExp := Block86784.hpExp1118921, ht := by decide },
  { original := ⟨87039, by norm_num⟩, p := 1118921, hp := Block86784.hp1118921, r := 898439, t := 322269, hrt := by decide, hc1 := Block86784.hc11118921, hpExp := Block86784.hpExp1118921, ht := by decide },
  { original := ⟨87040, by norm_num⟩, p := 1118921, hp := Block86784.hp1118921, r := 1117281, t := 258488, hrt := by decide, hc1 := Block86784.hc11118921, hpExp := Block86784.hpExp1118921, ht := by decide },
  { original := ⟨87041, by norm_num⟩, p := 1118987, hp := Block86784.hp1118987, r := 812182, t := 56429, hrt := by decide, hc1 := Block86784.hc11118987, hpExp := Block86784.hpExp1118987, ht := by decide },
  { original := ⟨87042, by norm_num⟩, p := 1119037, hp := Block86784.hp1119037, r := 1110776, t := 54795, hrt := by decide, hc1 := Block86784.hc11119037, hpExp := Block86784.hpExp1119037, ht := by decide },
  { original := ⟨87043, by norm_num⟩, p := 1119091, hp := Block86784.hp1119091, r := 1051544, t := 905184, hrt := by decide, hc1 := Block86784.hc11119091, hpExp := Block86784.hpExp1119091, ht := by decide },
  { original := ⟨87044, by norm_num⟩, p := 1119121, hp := Block86784.hp1119121, r := 483100, t := 1012428, hrt := by decide, hc1 := Block86784.hc11119121, hpExp := Block86784.hpExp1119121, ht := by decide },
  { original := ⟨87045, by norm_num⟩, p := 1119169, hp := Block86784.hp1119169, r := 52352, t := 544612, hrt := by decide, hc1 := Block86784.hc11119169, hpExp := Block86784.hpExp1119169, ht := by decide },
  { original := ⟨87046, by norm_num⟩, p := 1119169, hp := Block86784.hp1119169, r := 772364, t := 93714, hrt := by decide, hc1 := Block86784.hc11119169, hpExp := Block86784.hpExp1119169, ht := by decide },
  { original := ⟨87047, by norm_num⟩, p := 1119169, hp := Block86784.hp1119169, r := 867990, t := 480843, hrt := by decide, hc1 := Block86784.hc11119169, hpExp := Block86784.hpExp1119169, ht := by decide },
  { original := ⟨87048, by norm_num⟩, p := 1119179, hp := Block86784.hp1119179, r := 14424, t := 1079742, hrt := by decide, hc1 := Block86784.hc11119179, hpExp := Block86784.hpExp1119179, ht := by decide },
  { original := ⟨87049, by norm_num⟩, p := 1119221, hp := Block86784.hp1119221, r := 537893, t := 293702, hrt := by decide, hc1 := Block86784.hc11119221, hpExp := Block86784.hpExp1119221, ht := by decide },
  { original := ⟨87050, by norm_num⟩, p := 1119227, hp := Block86784.hp1119227, r := 6600, t := 533251, hrt := by decide, hc1 := Block86784.hc11119227, hpExp := Block86784.hpExp1119227, ht := by decide },
  { original := ⟨87051, by norm_num⟩, p := 1119227, hp := Block86784.hp1119227, r := 519543, t := 272836, hrt := by decide, hc1 := Block86784.hc11119227, hpExp := Block86784.hpExp1119227, ht := by decide },
  { original := ⟨87052, by norm_num⟩, p := 1119227, hp := Block86784.hp1119227, r := 585621, t := 313140, hrt := by decide, hc1 := Block86784.hc11119227, hpExp := Block86784.hpExp1119227, ht := by decide },
  { original := ⟨87053, by norm_num⟩, p := 1119269, hp := Block86784.hp1119269, r := 457675, t := 234457, hrt := by decide, hc1 := Block86784.hc11119269, hpExp := Block86784.hpExp1119269, ht := by decide },
  { original := ⟨87054, by norm_num⟩, p := 1119281, hp := Block86784.hp1119281, r := 73888, t := 981401, hrt := by decide, hc1 := Block86784.hc11119281, hpExp := Block86784.hpExp1119281, ht := by decide },
  { original := ⟨87055, by norm_num⟩, p := 1119319, hp := Block86784.hp1119319, r := 337237, t := 641660, hrt := by decide, hc1 := Block86784.hc11119319, hpExp := Block86784.hpExp1119319, ht := by decide },
  { original := ⟨87056, by norm_num⟩, p := 1119323, hp := Block86784.hp1119323, r := 655405, t := 965402, hrt := by decide, hc1 := Block86784.hc11119323, hpExp := Block86784.hpExp1119323, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime86784 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert86784 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert86784_original : CertSeq 86784 cert86784 := by intro i; fin_cases i <;> rfl

theorem cert86784_rawRoot (i : Fin 256) : rawEval (cert86784 i).p (cert86784 i).r = 0 := by
  exact cert_rawRoot (cert86784 i)

@[simp] theorem prime86784_absNorm (i : Fin 256) :
    (prime86784 i).asIdeal.absNorm = (cert86784 i).p := by
  simp [prime86784]

@[simp] theorem prime86784_inertiaDeg (i : Fin 256) :
    (prime86784 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime86784]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert86784_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert86784_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86784_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86784_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
