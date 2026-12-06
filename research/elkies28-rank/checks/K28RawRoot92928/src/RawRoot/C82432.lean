import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block82432
theorem hp1055321 : Nat.Prime 1055321 := by norm_num
theorem hc11055321 : (K28Cubic.c1 : ZMod 1055321) ≠ 0 := by decide
theorem hpExp1055321 : ¬ 1055321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055359 : Nat.Prime 1055359 := by norm_num
theorem hc11055359 : (K28Cubic.c1 : ZMod 1055359) ≠ 0 := by decide
theorem hpExp1055359 : ¬ 1055359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055371 : Nat.Prime 1055371 := by norm_num
theorem hc11055371 : (K28Cubic.c1 : ZMod 1055371) ≠ 0 := by decide
theorem hpExp1055371 : ¬ 1055371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055399 : Nat.Prime 1055399 := by norm_num
theorem hc11055399 : (K28Cubic.c1 : ZMod 1055399) ≠ 0 := by decide
theorem hpExp1055399 : ¬ 1055399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055407 : Nat.Prime 1055407 := by norm_num
theorem hc11055407 : (K28Cubic.c1 : ZMod 1055407) ≠ 0 := by decide
theorem hpExp1055407 : ¬ 1055407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055429 : Nat.Prime 1055429 := by norm_num
theorem hc11055429 : (K28Cubic.c1 : ZMod 1055429) ≠ 0 := by decide
theorem hpExp1055429 : ¬ 1055429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055437 : Nat.Prime 1055437 := by norm_num
theorem hc11055437 : (K28Cubic.c1 : ZMod 1055437) ≠ 0 := by decide
theorem hpExp1055437 : ¬ 1055437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055531 : Nat.Prime 1055531 := by norm_num
theorem hc11055531 : (K28Cubic.c1 : ZMod 1055531) ≠ 0 := by decide
theorem hpExp1055531 : ¬ 1055531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055543 : Nat.Prime 1055543 := by norm_num
theorem hc11055543 : (K28Cubic.c1 : ZMod 1055543) ≠ 0 := by decide
theorem hpExp1055543 : ¬ 1055543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055591 : Nat.Prime 1055591 := by norm_num
theorem hc11055591 : (K28Cubic.c1 : ZMod 1055591) ≠ 0 := by decide
theorem hpExp1055591 : ¬ 1055591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055597 : Nat.Prime 1055597 := by norm_num
theorem hc11055597 : (K28Cubic.c1 : ZMod 1055597) ≠ 0 := by decide
theorem hpExp1055597 : ¬ 1055597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055603 : Nat.Prime 1055603 := by norm_num
theorem hc11055603 : (K28Cubic.c1 : ZMod 1055603) ≠ 0 := by decide
theorem hpExp1055603 : ¬ 1055603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055671 : Nat.Prime 1055671 := by norm_num
theorem hc11055671 : (K28Cubic.c1 : ZMod 1055671) ≠ 0 := by decide
theorem hpExp1055671 : ¬ 1055671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055689 : Nat.Prime 1055689 := by norm_num
theorem hc11055689 : (K28Cubic.c1 : ZMod 1055689) ≠ 0 := by decide
theorem hpExp1055689 : ¬ 1055689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055713 : Nat.Prime 1055713 := by norm_num
theorem hc11055713 : (K28Cubic.c1 : ZMod 1055713) ≠ 0 := by decide
theorem hpExp1055713 : ¬ 1055713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055731 : Nat.Prime 1055731 := by norm_num
theorem hc11055731 : (K28Cubic.c1 : ZMod 1055731) ≠ 0 := by decide
theorem hpExp1055731 : ¬ 1055731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055741 : Nat.Prime 1055741 := by norm_num
theorem hc11055741 : (K28Cubic.c1 : ZMod 1055741) ≠ 0 := by decide
theorem hpExp1055741 : ¬ 1055741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055783 : Nat.Prime 1055783 := by norm_num
theorem hc11055783 : (K28Cubic.c1 : ZMod 1055783) ≠ 0 := by decide
theorem hpExp1055783 : ¬ 1055783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055801 : Nat.Prime 1055801 := by norm_num
theorem hc11055801 : (K28Cubic.c1 : ZMod 1055801) ≠ 0 := by decide
theorem hpExp1055801 : ¬ 1055801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055809 : Nat.Prime 1055809 := by norm_num
theorem hc11055809 : (K28Cubic.c1 : ZMod 1055809) ≠ 0 := by decide
theorem hpExp1055809 : ¬ 1055809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055827 : Nat.Prime 1055827 := by norm_num
theorem hc11055827 : (K28Cubic.c1 : ZMod 1055827) ≠ 0 := by decide
theorem hpExp1055827 : ¬ 1055827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055839 : Nat.Prime 1055839 := by norm_num
theorem hc11055839 : (K28Cubic.c1 : ZMod 1055839) ≠ 0 := by decide
theorem hpExp1055839 : ¬ 1055839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055851 : Nat.Prime 1055851 := by norm_num
theorem hc11055851 : (K28Cubic.c1 : ZMod 1055851) ≠ 0 := by decide
theorem hpExp1055851 : ¬ 1055851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055863 : Nat.Prime 1055863 := by norm_num
theorem hc11055863 : (K28Cubic.c1 : ZMod 1055863) ≠ 0 := by decide
theorem hpExp1055863 : ¬ 1055863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055867 : Nat.Prime 1055867 := by norm_num
theorem hc11055867 : (K28Cubic.c1 : ZMod 1055867) ≠ 0 := by decide
theorem hpExp1055867 : ¬ 1055867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055881 : Nat.Prime 1055881 := by norm_num
theorem hc11055881 : (K28Cubic.c1 : ZMod 1055881) ≠ 0 := by decide
theorem hpExp1055881 : ¬ 1055881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055893 : Nat.Prime 1055893 := by norm_num
theorem hc11055893 : (K28Cubic.c1 : ZMod 1055893) ≠ 0 := by decide
theorem hpExp1055893 : ¬ 1055893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055897 : Nat.Prime 1055897 := by norm_num
theorem hc11055897 : (K28Cubic.c1 : ZMod 1055897) ≠ 0 := by decide
theorem hpExp1055897 : ¬ 1055897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055917 : Nat.Prime 1055917 := by norm_num
theorem hc11055917 : (K28Cubic.c1 : ZMod 1055917) ≠ 0 := by decide
theorem hpExp1055917 : ¬ 1055917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055933 : Nat.Prime 1055933 := by norm_num
theorem hc11055933 : (K28Cubic.c1 : ZMod 1055933) ≠ 0 := by decide
theorem hpExp1055933 : ¬ 1055933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055939 : Nat.Prime 1055939 := by norm_num
theorem hc11055939 : (K28Cubic.c1 : ZMod 1055939) ≠ 0 := by decide
theorem hpExp1055939 : ¬ 1055939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055947 : Nat.Prime 1055947 := by norm_num
theorem hc11055947 : (K28Cubic.c1 : ZMod 1055947) ≠ 0 := by decide
theorem hpExp1055947 : ¬ 1055947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055959 : Nat.Prime 1055959 := by norm_num
theorem hc11055959 : (K28Cubic.c1 : ZMod 1055959) ≠ 0 := by decide
theorem hpExp1055959 : ¬ 1055959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055981 : Nat.Prime 1055981 := by norm_num
theorem hc11055981 : (K28Cubic.c1 : ZMod 1055981) ≠ 0 := by decide
theorem hpExp1055981 : ¬ 1055981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056007 : Nat.Prime 1056007 := by norm_num
theorem hc11056007 : (K28Cubic.c1 : ZMod 1056007) ≠ 0 := by decide
theorem hpExp1056007 : ¬ 1056007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056019 : Nat.Prime 1056019 := by norm_num
theorem hc11056019 : (K28Cubic.c1 : ZMod 1056019) ≠ 0 := by decide
theorem hpExp1056019 : ¬ 1056019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056047 : Nat.Prime 1056047 := by norm_num
theorem hc11056047 : (K28Cubic.c1 : ZMod 1056047) ≠ 0 := by decide
theorem hpExp1056047 : ¬ 1056047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056049 : Nat.Prime 1056049 := by norm_num
theorem hc11056049 : (K28Cubic.c1 : ZMod 1056049) ≠ 0 := by decide
theorem hpExp1056049 : ¬ 1056049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056053 : Nat.Prime 1056053 := by norm_num
theorem hc11056053 : (K28Cubic.c1 : ZMod 1056053) ≠ 0 := by decide
theorem hpExp1056053 : ¬ 1056053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056071 : Nat.Prime 1056071 := by norm_num
theorem hc11056071 : (K28Cubic.c1 : ZMod 1056071) ≠ 0 := by decide
theorem hpExp1056071 : ¬ 1056071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056073 : Nat.Prime 1056073 := by norm_num
theorem hc11056073 : (K28Cubic.c1 : ZMod 1056073) ≠ 0 := by decide
theorem hpExp1056073 : ¬ 1056073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056109 : Nat.Prime 1056109 := by norm_num
theorem hc11056109 : (K28Cubic.c1 : ZMod 1056109) ≠ 0 := by decide
theorem hpExp1056109 : ¬ 1056109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056113 : Nat.Prime 1056113 := by norm_num
theorem hc11056113 : (K28Cubic.c1 : ZMod 1056113) ≠ 0 := by decide
theorem hpExp1056113 : ¬ 1056113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056161 : Nat.Prime 1056161 := by norm_num
theorem hc11056161 : (K28Cubic.c1 : ZMod 1056161) ≠ 0 := by decide
theorem hpExp1056161 : ¬ 1056161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056173 : Nat.Prime 1056173 := by norm_num
theorem hc11056173 : (K28Cubic.c1 : ZMod 1056173) ≠ 0 := by decide
theorem hpExp1056173 : ¬ 1056173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056179 : Nat.Prime 1056179 := by norm_num
theorem hc11056179 : (K28Cubic.c1 : ZMod 1056179) ≠ 0 := by decide
theorem hpExp1056179 : ¬ 1056179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056217 : Nat.Prime 1056217 := by norm_num
theorem hc11056217 : (K28Cubic.c1 : ZMod 1056217) ≠ 0 := by decide
theorem hpExp1056217 : ¬ 1056217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056241 : Nat.Prime 1056241 := by norm_num
theorem hc11056241 : (K28Cubic.c1 : ZMod 1056241) ≠ 0 := by decide
theorem hpExp1056241 : ¬ 1056241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056247 : Nat.Prime 1056247 := by norm_num
theorem hc11056247 : (K28Cubic.c1 : ZMod 1056247) ≠ 0 := by decide
theorem hpExp1056247 : ¬ 1056247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056269 : Nat.Prime 1056269 := by norm_num
theorem hc11056269 : (K28Cubic.c1 : ZMod 1056269) ≠ 0 := by decide
theorem hpExp1056269 : ¬ 1056269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056281 : Nat.Prime 1056281 := by norm_num
theorem hc11056281 : (K28Cubic.c1 : ZMod 1056281) ≠ 0 := by decide
theorem hpExp1056281 : ¬ 1056281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056287 : Nat.Prime 1056287 := by norm_num
theorem hc11056287 : (K28Cubic.c1 : ZMod 1056287) ≠ 0 := by decide
theorem hpExp1056287 : ¬ 1056287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056311 : Nat.Prime 1056311 := by norm_num
theorem hc11056311 : (K28Cubic.c1 : ZMod 1056311) ≠ 0 := by decide
theorem hpExp1056311 : ¬ 1056311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056323 : Nat.Prime 1056323 := by norm_num
theorem hc11056323 : (K28Cubic.c1 : ZMod 1056323) ≠ 0 := by decide
theorem hpExp1056323 : ¬ 1056323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056347 : Nat.Prime 1056347 := by norm_num
theorem hc11056347 : (K28Cubic.c1 : ZMod 1056347) ≠ 0 := by decide
theorem hpExp1056347 : ¬ 1056347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056361 : Nat.Prime 1056361 := by norm_num
theorem hc11056361 : (K28Cubic.c1 : ZMod 1056361) ≠ 0 := by decide
theorem hpExp1056361 : ¬ 1056361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056373 : Nat.Prime 1056373 := by norm_num
theorem hc11056373 : (K28Cubic.c1 : ZMod 1056373) ≠ 0 := by decide
theorem hpExp1056373 : ¬ 1056373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056379 : Nat.Prime 1056379 := by norm_num
theorem hc11056379 : (K28Cubic.c1 : ZMod 1056379) ≠ 0 := by decide
theorem hpExp1056379 : ¬ 1056379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056443 : Nat.Prime 1056443 := by norm_num
theorem hc11056443 : (K28Cubic.c1 : ZMod 1056443) ≠ 0 := by decide
theorem hpExp1056443 : ¬ 1056443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056469 : Nat.Prime 1056469 := by norm_num
theorem hc11056469 : (K28Cubic.c1 : ZMod 1056469) ≠ 0 := by decide
theorem hpExp1056469 : ¬ 1056469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056479 : Nat.Prime 1056479 := by norm_num
theorem hc11056479 : (K28Cubic.c1 : ZMod 1056479) ≠ 0 := by decide
theorem hpExp1056479 : ¬ 1056479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056481 : Nat.Prime 1056481 := by norm_num
theorem hc11056481 : (K28Cubic.c1 : ZMod 1056481) ≠ 0 := by decide
theorem hpExp1056481 : ¬ 1056481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056493 : Nat.Prime 1056493 := by norm_num
theorem hc11056493 : (K28Cubic.c1 : ZMod 1056493) ≠ 0 := by decide
theorem hpExp1056493 : ¬ 1056493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056521 : Nat.Prime 1056521 := by norm_num
theorem hc11056521 : (K28Cubic.c1 : ZMod 1056521) ≠ 0 := by decide
theorem hpExp1056521 : ¬ 1056521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056541 : Nat.Prime 1056541 := by norm_num
theorem hc11056541 : (K28Cubic.c1 : ZMod 1056541) ≠ 0 := by decide
theorem hpExp1056541 : ¬ 1056541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056563 : Nat.Prime 1056563 := by norm_num
theorem hc11056563 : (K28Cubic.c1 : ZMod 1056563) ≠ 0 := by decide
theorem hpExp1056563 : ¬ 1056563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056569 : Nat.Prime 1056569 := by norm_num
theorem hc11056569 : (K28Cubic.c1 : ZMod 1056569) ≠ 0 := by decide
theorem hpExp1056569 : ¬ 1056569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056577 : Nat.Prime 1056577 := by norm_num
theorem hc11056577 : (K28Cubic.c1 : ZMod 1056577) ≠ 0 := by decide
theorem hpExp1056577 : ¬ 1056577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056613 : Nat.Prime 1056613 := by norm_num
theorem hc11056613 : (K28Cubic.c1 : ZMod 1056613) ≠ 0 := by decide
theorem hpExp1056613 : ¬ 1056613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056617 : Nat.Prime 1056617 := by norm_num
theorem hc11056617 : (K28Cubic.c1 : ZMod 1056617) ≠ 0 := by decide
theorem hpExp1056617 : ¬ 1056617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056623 : Nat.Prime 1056623 := by norm_num
theorem hc11056623 : (K28Cubic.c1 : ZMod 1056623) ≠ 0 := by decide
theorem hpExp1056623 : ¬ 1056623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056659 : Nat.Prime 1056659 := by norm_num
theorem hc11056659 : (K28Cubic.c1 : ZMod 1056659) ≠ 0 := by decide
theorem hpExp1056659 : ¬ 1056659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056667 : Nat.Prime 1056667 := by norm_num
theorem hc11056667 : (K28Cubic.c1 : ZMod 1056667) ≠ 0 := by decide
theorem hpExp1056667 : ¬ 1056667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056707 : Nat.Prime 1056707 := by norm_num
theorem hc11056707 : (K28Cubic.c1 : ZMod 1056707) ≠ 0 := by decide
theorem hpExp1056707 : ¬ 1056707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056719 : Nat.Prime 1056719 := by norm_num
theorem hc11056719 : (K28Cubic.c1 : ZMod 1056719) ≠ 0 := by decide
theorem hpExp1056719 : ¬ 1056719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056721 : Nat.Prime 1056721 := by norm_num
theorem hc11056721 : (K28Cubic.c1 : ZMod 1056721) ≠ 0 := by decide
theorem hpExp1056721 : ¬ 1056721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056779 : Nat.Prime 1056779 := by norm_num
theorem hc11056779 : (K28Cubic.c1 : ZMod 1056779) ≠ 0 := by decide
theorem hpExp1056779 : ¬ 1056779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056823 : Nat.Prime 1056823 := by norm_num
theorem hc11056823 : (K28Cubic.c1 : ZMod 1056823) ≠ 0 := by decide
theorem hpExp1056823 : ¬ 1056823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056829 : Nat.Prime 1056829 := by norm_num
theorem hc11056829 : (K28Cubic.c1 : ZMod 1056829) ≠ 0 := by decide
theorem hpExp1056829 : ¬ 1056829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056871 : Nat.Prime 1056871 := by norm_num
theorem hc11056871 : (K28Cubic.c1 : ZMod 1056871) ≠ 0 := by decide
theorem hpExp1056871 : ¬ 1056871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056949 : Nat.Prime 1056949 := by norm_num
theorem hc11056949 : (K28Cubic.c1 : ZMod 1056949) ≠ 0 := by decide
theorem hpExp1056949 : ¬ 1056949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056959 : Nat.Prime 1056959 := by norm_num
theorem hc11056959 : (K28Cubic.c1 : ZMod 1056959) ≠ 0 := by decide
theorem hpExp1056959 : ¬ 1056959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1056971 : Nat.Prime 1056971 := by norm_num
theorem hc11056971 : (K28Cubic.c1 : ZMod 1056971) ≠ 0 := by decide
theorem hpExp1056971 : ¬ 1056971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1056971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057013 : Nat.Prime 1057013 := by norm_num
theorem hc11057013 : (K28Cubic.c1 : ZMod 1057013) ≠ 0 := by decide
theorem hpExp1057013 : ¬ 1057013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057019 : Nat.Prime 1057019 := by norm_num
theorem hc11057019 : (K28Cubic.c1 : ZMod 1057019) ≠ 0 := by decide
theorem hpExp1057019 : ¬ 1057019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057033 : Nat.Prime 1057033 := by norm_num
theorem hc11057033 : (K28Cubic.c1 : ZMod 1057033) ≠ 0 := by decide
theorem hpExp1057033 : ¬ 1057033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057037 : Nat.Prime 1057037 := by norm_num
theorem hc11057037 : (K28Cubic.c1 : ZMod 1057037) ≠ 0 := by decide
theorem hpExp1057037 : ¬ 1057037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057051 : Nat.Prime 1057051 := by norm_num
theorem hc11057051 : (K28Cubic.c1 : ZMod 1057051) ≠ 0 := by decide
theorem hpExp1057051 : ¬ 1057051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057093 : Nat.Prime 1057093 := by norm_num
theorem hc11057093 : (K28Cubic.c1 : ZMod 1057093) ≠ 0 := by decide
theorem hpExp1057093 : ¬ 1057093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057117 : Nat.Prime 1057117 := by norm_num
theorem hc11057117 : (K28Cubic.c1 : ZMod 1057117) ≠ 0 := by decide
theorem hpExp1057117 : ¬ 1057117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057129 : Nat.Prime 1057129 := by norm_num
theorem hc11057129 : (K28Cubic.c1 : ZMod 1057129) ≠ 0 := by decide
theorem hpExp1057129 : ¬ 1057129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057163 : Nat.Prime 1057163 := by norm_num
theorem hc11057163 : (K28Cubic.c1 : ZMod 1057163) ≠ 0 := by decide
theorem hpExp1057163 : ¬ 1057163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057237 : Nat.Prime 1057237 := by norm_num
theorem hc11057237 : (K28Cubic.c1 : ZMod 1057237) ≠ 0 := by decide
theorem hpExp1057237 : ¬ 1057237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057271 : Nat.Prime 1057271 := by norm_num
theorem hc11057271 : (K28Cubic.c1 : ZMod 1057271) ≠ 0 := by decide
theorem hpExp1057271 : ¬ 1057271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057291 : Nat.Prime 1057291 := by norm_num
theorem hc11057291 : (K28Cubic.c1 : ZMod 1057291) ≠ 0 := by decide
theorem hpExp1057291 : ¬ 1057291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057307 : Nat.Prime 1057307 := by norm_num
theorem hc11057307 : (K28Cubic.c1 : ZMod 1057307) ≠ 0 := by decide
theorem hpExp1057307 : ¬ 1057307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057367 : Nat.Prime 1057367 := by norm_num
theorem hc11057367 : (K28Cubic.c1 : ZMod 1057367) ≠ 0 := by decide
theorem hpExp1057367 : ¬ 1057367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057387 : Nat.Prime 1057387 := by norm_num
theorem hc11057387 : (K28Cubic.c1 : ZMod 1057387) ≠ 0 := by decide
theorem hpExp1057387 : ¬ 1057387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057391 : Nat.Prime 1057391 := by norm_num
theorem hc11057391 : (K28Cubic.c1 : ZMod 1057391) ≠ 0 := by decide
theorem hpExp1057391 : ¬ 1057391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057393 : Nat.Prime 1057393 := by norm_num
theorem hc11057393 : (K28Cubic.c1 : ZMod 1057393) ≠ 0 := by decide
theorem hpExp1057393 : ¬ 1057393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057477 : Nat.Prime 1057477 := by norm_num
theorem hc11057477 : (K28Cubic.c1 : ZMod 1057477) ≠ 0 := by decide
theorem hpExp1057477 : ¬ 1057477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057487 : Nat.Prime 1057487 := by norm_num
theorem hc11057487 : (K28Cubic.c1 : ZMod 1057487) ≠ 0 := by decide
theorem hpExp1057487 : ¬ 1057487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057489 : Nat.Prime 1057489 := by norm_num
theorem hc11057489 : (K28Cubic.c1 : ZMod 1057489) ≠ 0 := by decide
theorem hpExp1057489 : ¬ 1057489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057541 : Nat.Prime 1057541 := by norm_num
theorem hc11057541 : (K28Cubic.c1 : ZMod 1057541) ≠ 0 := by decide
theorem hpExp1057541 : ¬ 1057541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057577 : Nat.Prime 1057577 := by norm_num
theorem hc11057577 : (K28Cubic.c1 : ZMod 1057577) ≠ 0 := by decide
theorem hpExp1057577 : ¬ 1057577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057579 : Nat.Prime 1057579 := by norm_num
theorem hc11057579 : (K28Cubic.c1 : ZMod 1057579) ≠ 0 := by decide
theorem hpExp1057579 : ¬ 1057579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057603 : Nat.Prime 1057603 := by norm_num
theorem hc11057603 : (K28Cubic.c1 : ZMod 1057603) ≠ 0 := by decide
theorem hpExp1057603 : ¬ 1057603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057607 : Nat.Prime 1057607 := by norm_num
theorem hc11057607 : (K28Cubic.c1 : ZMod 1057607) ≠ 0 := by decide
theorem hpExp1057607 : ¬ 1057607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057613 : Nat.Prime 1057613 := by norm_num
theorem hc11057613 : (K28Cubic.c1 : ZMod 1057613) ≠ 0 := by decide
theorem hpExp1057613 : ¬ 1057613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057643 : Nat.Prime 1057643 := by norm_num
theorem hc11057643 : (K28Cubic.c1 : ZMod 1057643) ≠ 0 := by decide
theorem hpExp1057643 : ¬ 1057643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057657 : Nat.Prime 1057657 := by norm_num
theorem hc11057657 : (K28Cubic.c1 : ZMod 1057657) ≠ 0 := by decide
theorem hpExp1057657 : ¬ 1057657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057663 : Nat.Prime 1057663 := by norm_num
theorem hc11057663 : (K28Cubic.c1 : ZMod 1057663) ≠ 0 := by decide
theorem hpExp1057663 : ¬ 1057663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057681 : Nat.Prime 1057681 := by norm_num
theorem hc11057681 : (K28Cubic.c1 : ZMod 1057681) ≠ 0 := by decide
theorem hpExp1057681 : ¬ 1057681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057699 : Nat.Prime 1057699 := by norm_num
theorem hc11057699 : (K28Cubic.c1 : ZMod 1057699) ≠ 0 := by decide
theorem hpExp1057699 : ¬ 1057699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057703 : Nat.Prime 1057703 := by norm_num
theorem hc11057703 : (K28Cubic.c1 : ZMod 1057703) ≠ 0 := by decide
theorem hpExp1057703 : ¬ 1057703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057739 : Nat.Prime 1057739 := by norm_num
theorem hc11057739 : (K28Cubic.c1 : ZMod 1057739) ≠ 0 := by decide
theorem hpExp1057739 : ¬ 1057739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057741 : Nat.Prime 1057741 := by norm_num
theorem hc11057741 : (K28Cubic.c1 : ZMod 1057741) ≠ 0 := by decide
theorem hpExp1057741 : ¬ 1057741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057807 : Nat.Prime 1057807 := by norm_num
theorem hc11057807 : (K28Cubic.c1 : ZMod 1057807) ≠ 0 := by decide
theorem hpExp1057807 : ¬ 1057807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057831 : Nat.Prime 1057831 := by norm_num
theorem hc11057831 : (K28Cubic.c1 : ZMod 1057831) ≠ 0 := by decide
theorem hpExp1057831 : ¬ 1057831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057879 : Nat.Prime 1057879 := by norm_num
theorem hc11057879 : (K28Cubic.c1 : ZMod 1057879) ≠ 0 := by decide
theorem hpExp1057879 : ¬ 1057879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057883 : Nat.Prime 1057883 := by norm_num
theorem hc11057883 : (K28Cubic.c1 : ZMod 1057883) ≠ 0 := by decide
theorem hpExp1057883 : ¬ 1057883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057897 : Nat.Prime 1057897 := by norm_num
theorem hc11057897 : (K28Cubic.c1 : ZMod 1057897) ≠ 0 := by decide
theorem hpExp1057897 : ¬ 1057897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057907 : Nat.Prime 1057907 := by norm_num
theorem hc11057907 : (K28Cubic.c1 : ZMod 1057907) ≠ 0 := by decide
theorem hpExp1057907 : ¬ 1057907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057919 : Nat.Prime 1057919 := by norm_num
theorem hc11057919 : (K28Cubic.c1 : ZMod 1057919) ≠ 0 := by decide
theorem hpExp1057919 : ¬ 1057919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057957 : Nat.Prime 1057957 := by norm_num
theorem hc11057957 : (K28Cubic.c1 : ZMod 1057957) ≠ 0 := by decide
theorem hpExp1057957 : ¬ 1057957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057981 : Nat.Prime 1057981 := by norm_num
theorem hc11057981 : (K28Cubic.c1 : ZMod 1057981) ≠ 0 := by decide
theorem hpExp1057981 : ¬ 1057981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1057993 : Nat.Prime 1057993 := by norm_num
theorem hc11057993 : (K28Cubic.c1 : ZMod 1057993) ≠ 0 := by decide
theorem hpExp1057993 : ¬ 1057993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1057993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058021 : Nat.Prime 1058021 := by norm_num
theorem hc11058021 : (K28Cubic.c1 : ZMod 1058021) ≠ 0 := by decide
theorem hpExp1058021 : ¬ 1058021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058041 : Nat.Prime 1058041 := by norm_num
theorem hc11058041 : (K28Cubic.c1 : ZMod 1058041) ≠ 0 := by decide
theorem hpExp1058041 : ¬ 1058041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058059 : Nat.Prime 1058059 := by norm_num
theorem hc11058059 : (K28Cubic.c1 : ZMod 1058059) ≠ 0 := by decide
theorem hpExp1058059 : ¬ 1058059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058077 : Nat.Prime 1058077 := by norm_num
theorem hc11058077 : (K28Cubic.c1 : ZMod 1058077) ≠ 0 := by decide
theorem hpExp1058077 : ¬ 1058077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058093 : Nat.Prime 1058093 := by norm_num
theorem hc11058093 : (K28Cubic.c1 : ZMod 1058093) ≠ 0 := by decide
theorem hpExp1058093 : ¬ 1058093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058117 : Nat.Prime 1058117 := by norm_num
theorem hc11058117 : (K28Cubic.c1 : ZMod 1058117) ≠ 0 := by decide
theorem hpExp1058117 : ¬ 1058117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058147 : Nat.Prime 1058147 := by norm_num
theorem hc11058147 : (K28Cubic.c1 : ZMod 1058147) ≠ 0 := by decide
theorem hpExp1058147 : ¬ 1058147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058149 : Nat.Prime 1058149 := by norm_num
theorem hc11058149 : (K28Cubic.c1 : ZMod 1058149) ≠ 0 := by decide
theorem hpExp1058149 : ¬ 1058149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058153 : Nat.Prime 1058153 := by norm_num
theorem hc11058153 : (K28Cubic.c1 : ZMod 1058153) ≠ 0 := by decide
theorem hpExp1058153 : ¬ 1058153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058171 : Nat.Prime 1058171 := by norm_num
theorem hc11058171 : (K28Cubic.c1 : ZMod 1058171) ≠ 0 := by decide
theorem hpExp1058171 : ¬ 1058171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058179 : Nat.Prime 1058179 := by norm_num
theorem hc11058179 : (K28Cubic.c1 : ZMod 1058179) ≠ 0 := by decide
theorem hpExp1058179 : ¬ 1058179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058203 : Nat.Prime 1058203 := by norm_num
theorem hc11058203 : (K28Cubic.c1 : ZMod 1058203) ≠ 0 := by decide
theorem hpExp1058203 : ¬ 1058203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058221 : Nat.Prime 1058221 := by norm_num
theorem hc11058221 : (K28Cubic.c1 : ZMod 1058221) ≠ 0 := by decide
theorem hpExp1058221 : ¬ 1058221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058249 : Nat.Prime 1058249 := by norm_num
theorem hc11058249 : (K28Cubic.c1 : ZMod 1058249) ≠ 0 := by decide
theorem hpExp1058249 : ¬ 1058249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058257 : Nat.Prime 1058257 := by norm_num
theorem hc11058257 : (K28Cubic.c1 : ZMod 1058257) ≠ 0 := by decide
theorem hpExp1058257 : ¬ 1058257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058263 : Nat.Prime 1058263 := by norm_num
theorem hc11058263 : (K28Cubic.c1 : ZMod 1058263) ≠ 0 := by decide
theorem hpExp1058263 : ¬ 1058263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058303 : Nat.Prime 1058303 := by norm_num
theorem hc11058303 : (K28Cubic.c1 : ZMod 1058303) ≠ 0 := by decide
theorem hpExp1058303 : ¬ 1058303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058329 : Nat.Prime 1058329 := by norm_num
theorem hc11058329 : (K28Cubic.c1 : ZMod 1058329) ≠ 0 := by decide
theorem hpExp1058329 : ¬ 1058329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058339 : Nat.Prime 1058339 := by norm_num
theorem hc11058339 : (K28Cubic.c1 : ZMod 1058339) ≠ 0 := by decide
theorem hpExp1058339 : ¬ 1058339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058341 : Nat.Prime 1058341 := by norm_num
theorem hc11058341 : (K28Cubic.c1 : ZMod 1058341) ≠ 0 := by decide
theorem hpExp1058341 : ¬ 1058341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058353 : Nat.Prime 1058353 := by norm_num
theorem hc11058353 : (K28Cubic.c1 : ZMod 1058353) ≠ 0 := by decide
theorem hpExp1058353 : ¬ 1058353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058377 : Nat.Prime 1058377 := by norm_num
theorem hc11058377 : (K28Cubic.c1 : ZMod 1058377) ≠ 0 := by decide
theorem hpExp1058377 : ¬ 1058377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058381 : Nat.Prime 1058381 := by norm_num
theorem hc11058381 : (K28Cubic.c1 : ZMod 1058381) ≠ 0 := by decide
theorem hpExp1058381 : ¬ 1058381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058383 : Nat.Prime 1058383 := by norm_num
theorem hc11058383 : (K28Cubic.c1 : ZMod 1058383) ≠ 0 := by decide
theorem hpExp1058383 : ¬ 1058383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058389 : Nat.Prime 1058389 := by norm_num
theorem hc11058389 : (K28Cubic.c1 : ZMod 1058389) ≠ 0 := by decide
theorem hpExp1058389 : ¬ 1058389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058419 : Nat.Prime 1058419 := by norm_num
theorem hc11058419 : (K28Cubic.c1 : ZMod 1058419) ≠ 0 := by decide
theorem hpExp1058419 : ¬ 1058419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058423 : Nat.Prime 1058423 := by norm_num
theorem hc11058423 : (K28Cubic.c1 : ZMod 1058423) ≠ 0 := by decide
theorem hpExp1058423 : ¬ 1058423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058443 : Nat.Prime 1058443 := by norm_num
theorem hc11058443 : (K28Cubic.c1 : ZMod 1058443) ≠ 0 := by decide
theorem hpExp1058443 : ¬ 1058443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058479 : Nat.Prime 1058479 := by norm_num
theorem hc11058479 : (K28Cubic.c1 : ZMod 1058479) ≠ 0 := by decide
theorem hpExp1058479 : ¬ 1058479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block82432

/-- Raw-root certificates 82432 through 82687; original columns are stored explicitly. -/
def cert82432 : Fin 256 → RootCert := ![
  { original := ⟨82449, by norm_num⟩, p := 1055321, hp := Block82432.hp1055321, r := 81749, t := 484405, hrt := by decide, hc1 := Block82432.hc11055321, hpExp := Block82432.hpExp1055321, ht := by decide },
  { original := ⟨82450, by norm_num⟩, p := 1055321, hp := Block82432.hp1055321, r := 346532, t := 185620, hrt := by decide, hc1 := Block82432.hc11055321, hpExp := Block82432.hpExp1055321, ht := by decide },
  { original := ⟨82451, by norm_num⟩, p := 1055321, hp := Block82432.hp1055321, r := 762602, t := 385296, hrt := by decide, hc1 := Block82432.hc11055321, hpExp := Block82432.hpExp1055321, ht := by decide },
  { original := ⟨82452, by norm_num⟩, p := 1055359, hp := Block82432.hp1055359, r := 486722, t := 628482, hrt := by decide, hc1 := Block82432.hc11055359, hpExp := Block82432.hpExp1055359, ht := by decide },
  { original := ⟨82453, by norm_num⟩, p := 1055371, hp := Block82432.hp1055371, r := 705991, t := 180703, hrt := by decide, hc1 := Block82432.hc11055371, hpExp := Block82432.hpExp1055371, ht := by decide },
  { original := ⟨82454, by norm_num⟩, p := 1055399, hp := Block82432.hp1055399, r := 99974, t := 25718, hrt := by decide, hc1 := Block82432.hc11055399, hpExp := Block82432.hpExp1055399, ht := by decide },
  { original := ⟨82455, by norm_num⟩, p := 1055399, hp := Block82432.hp1055399, r := 593057, t := 618616, hrt := by decide, hc1 := Block82432.hc11055399, hpExp := Block82432.hpExp1055399, ht := by decide },
  { original := ⟨82456, by norm_num⟩, p := 1055399, hp := Block82432.hp1055399, r := 1009335, t := 411065, hrt := by decide, hc1 := Block82432.hc11055399, hpExp := Block82432.hpExp1055399, ht := by decide },
  { original := ⟨82457, by norm_num⟩, p := 1055407, hp := Block82432.hp1055407, r := 422861, t := 732556, hrt := by decide, hc1 := Block82432.hc11055407, hpExp := Block82432.hpExp1055407, ht := by decide },
  { original := ⟨82458, by norm_num⟩, p := 1055429, hp := Block82432.hp1055429, r := 930484, t := 714536, hrt := by decide, hc1 := Block82432.hc11055429, hpExp := Block82432.hpExp1055429, ht := by decide },
  { original := ⟨82459, by norm_num⟩, p := 1055437, hp := Block82432.hp1055437, r := 170699, t := 782538, hrt := by decide, hc1 := Block82432.hc11055437, hpExp := Block82432.hpExp1055437, ht := by decide },
  { original := ⟨82460, by norm_num⟩, p := 1055531, hp := Block82432.hp1055531, r := 114161, t := 555238, hrt := by decide, hc1 := Block82432.hc11055531, hpExp := Block82432.hpExp1055531, ht := by decide },
  { original := ⟨82461, by norm_num⟩, p := 1055531, hp := Block82432.hp1055531, r := 133066, t := 221645, hrt := by decide, hc1 := Block82432.hc11055531, hpExp := Block82432.hpExp1055531, ht := by decide },
  { original := ⟨82462, by norm_num⟩, p := 1055531, hp := Block82432.hp1055531, r := 1048787, t := 278648, hrt := by decide, hc1 := Block82432.hc11055531, hpExp := Block82432.hpExp1055531, ht := by decide },
  { original := ⟨82463, by norm_num⟩, p := 1055543, hp := Block82432.hp1055543, r := 144211, t := 406427, hrt := by decide, hc1 := Block82432.hc11055543, hpExp := Block82432.hpExp1055543, ht := by decide },
  { original := ⟨82464, by norm_num⟩, p := 1055591, hp := Block82432.hp1055591, r := 617308, t := 202827, hrt := by decide, hc1 := Block82432.hc11055591, hpExp := Block82432.hpExp1055591, ht := by decide },
  { original := ⟨82465, by norm_num⟩, p := 1055597, hp := Block82432.hp1055597, r := 710994, t := 1018491, hrt := by decide, hc1 := Block82432.hc11055597, hpExp := Block82432.hpExp1055597, ht := by decide },
  { original := ⟨82466, by norm_num⟩, p := 1055603, hp := Block82432.hp1055603, r := 601261, t := 651885, hrt := by decide, hc1 := Block82432.hc11055603, hpExp := Block82432.hpExp1055603, ht := by decide },
  { original := ⟨82467, by norm_num⟩, p := 1055603, hp := Block82432.hp1055603, r := 880131, t := 576788, hrt := by decide, hc1 := Block82432.hc11055603, hpExp := Block82432.hpExp1055603, ht := by decide },
  { original := ⟨82468, by norm_num⟩, p := 1055603, hp := Block82432.hp1055603, r := 895608, t := 882533, hrt := by decide, hc1 := Block82432.hc11055603, hpExp := Block82432.hpExp1055603, ht := by decide },
  { original := ⟨82469, by norm_num⟩, p := 1055671, hp := Block82432.hp1055671, r := 634610, t := 132734, hrt := by decide, hc1 := Block82432.hc11055671, hpExp := Block82432.hpExp1055671, ht := by decide },
  { original := ⟨82470, by norm_num⟩, p := 1055689, hp := Block82432.hp1055689, r := 16702, t := 866934, hrt := by decide, hc1 := Block82432.hc11055689, hpExp := Block82432.hpExp1055689, ht := by decide },
  { original := ⟨82471, by norm_num⟩, p := 1055713, hp := Block82432.hp1055713, r := 641885, t := 760833, hrt := by decide, hc1 := Block82432.hc11055713, hpExp := Block82432.hpExp1055713, ht := by decide },
  { original := ⟨82472, by norm_num⟩, p := 1055731, hp := Block82432.hp1055731, r := 825130, t := 385015, hrt := by decide, hc1 := Block82432.hc11055731, hpExp := Block82432.hpExp1055731, ht := by decide },
  { original := ⟨82473, by norm_num⟩, p := 1055741, hp := Block82432.hp1055741, r := 48899, t := 1021422, hrt := by decide, hc1 := Block82432.hc11055741, hpExp := Block82432.hpExp1055741, ht := by decide },
  { original := ⟨82474, by norm_num⟩, p := 1055741, hp := Block82432.hp1055741, r := 700831, t := 458869, hrt := by decide, hc1 := Block82432.hc11055741, hpExp := Block82432.hpExp1055741, ht := by decide },
  { original := ⟨82475, by norm_num⟩, p := 1055741, hp := Block82432.hp1055741, r := 1027628, t := 631191, hrt := by decide, hc1 := Block82432.hc11055741, hpExp := Block82432.hpExp1055741, ht := by decide },
  { original := ⟨82476, by norm_num⟩, p := 1055783, hp := Block82432.hp1055783, r := 325860, t := 1020102, hrt := by decide, hc1 := Block82432.hc11055783, hpExp := Block82432.hpExp1055783, ht := by decide },
  { original := ⟨82477, by norm_num⟩, p := 1055801, hp := Block82432.hp1055801, r := 224999, t := 474281, hrt := by decide, hc1 := Block82432.hc11055801, hpExp := Block82432.hpExp1055801, ht := by decide },
  { original := ⟨82478, by norm_num⟩, p := 1055801, hp := Block82432.hp1055801, r := 686636, t := 1005578, hrt := by decide, hc1 := Block82432.hc11055801, hpExp := Block82432.hpExp1055801, ht := by decide },
  { original := ⟨82479, by norm_num⟩, p := 1055801, hp := Block82432.hp1055801, r := 699036, t := 631743, hrt := by decide, hc1 := Block82432.hc11055801, hpExp := Block82432.hpExp1055801, ht := by decide },
  { original := ⟨82480, by norm_num⟩, p := 1055809, hp := Block82432.hp1055809, r := 189916, t := 297947, hrt := by decide, hc1 := Block82432.hc11055809, hpExp := Block82432.hpExp1055809, ht := by decide },
  { original := ⟨82481, by norm_num⟩, p := 1055809, hp := Block82432.hp1055809, r := 579345, t := 266281, hrt := by decide, hc1 := Block82432.hc11055809, hpExp := Block82432.hpExp1055809, ht := by decide },
  { original := ⟨82482, by norm_num⟩, p := 1055809, hp := Block82432.hp1055809, r := 698423, t := 491581, hrt := by decide, hc1 := Block82432.hc11055809, hpExp := Block82432.hpExp1055809, ht := by decide },
  { original := ⟨82483, by norm_num⟩, p := 1055827, hp := Block82432.hp1055827, r := 304324, t := 353535, hrt := by decide, hc1 := Block82432.hc11055827, hpExp := Block82432.hpExp1055827, ht := by decide },
  { original := ⟨82484, by norm_num⟩, p := 1055839, hp := Block82432.hp1055839, r := 43757, t := 785879, hrt := by decide, hc1 := Block82432.hc11055839, hpExp := Block82432.hpExp1055839, ht := by decide },
  { original := ⟨82485, by norm_num⟩, p := 1055839, hp := Block82432.hp1055839, r := 167346, t := 605300, hrt := by decide, hc1 := Block82432.hc11055839, hpExp := Block82432.hpExp1055839, ht := by decide },
  { original := ⟨82486, by norm_num⟩, p := 1055839, hp := Block82432.hp1055839, r := 352944, t := 720499, hrt := by decide, hc1 := Block82432.hc11055839, hpExp := Block82432.hpExp1055839, ht := by decide },
  { original := ⟨82487, by norm_num⟩, p := 1055851, hp := Block82432.hp1055851, r := 249746, t := 546304, hrt := by decide, hc1 := Block82432.hc11055851, hpExp := Block82432.hpExp1055851, ht := by decide },
  { original := ⟨82488, by norm_num⟩, p := 1055851, hp := Block82432.hp1055851, r := 299614, t := 887254, hrt := by decide, hc1 := Block82432.hc11055851, hpExp := Block82432.hpExp1055851, ht := by decide },
  { original := ⟨82489, by norm_num⟩, p := 1055851, hp := Block82432.hp1055851, r := 395626, t := 678144, hrt := by decide, hc1 := Block82432.hc11055851, hpExp := Block82432.hpExp1055851, ht := by decide },
  { original := ⟨82490, by norm_num⟩, p := 1055863, hp := Block82432.hp1055863, r := 998988, t := 203566, hrt := by decide, hc1 := Block82432.hc11055863, hpExp := Block82432.hpExp1055863, ht := by decide },
  { original := ⟨82491, by norm_num⟩, p := 1055867, hp := Block82432.hp1055867, r := 227445, t := 170749, hrt := by decide, hc1 := Block82432.hc11055867, hpExp := Block82432.hpExp1055867, ht := by decide },
  { original := ⟨82492, by norm_num⟩, p := 1055881, hp := Block82432.hp1055881, r := 243984, t := 610065, hrt := by decide, hc1 := Block82432.hc11055881, hpExp := Block82432.hpExp1055881, ht := by decide },
  { original := ⟨82493, by norm_num⟩, p := 1055893, hp := Block82432.hp1055893, r := 407762, t := 1038738, hrt := by decide, hc1 := Block82432.hc11055893, hpExp := Block82432.hpExp1055893, ht := by decide },
  { original := ⟨82494, by norm_num⟩, p := 1055897, hp := Block82432.hp1055897, r := 471338, t := 1040700, hrt := by decide, hc1 := Block82432.hc11055897, hpExp := Block82432.hpExp1055897, ht := by decide },
  { original := ⟨82495, by norm_num⟩, p := 1055897, hp := Block82432.hp1055897, r := 553734, t := 671087, hrt := by decide, hc1 := Block82432.hc11055897, hpExp := Block82432.hpExp1055897, ht := by decide },
  { original := ⟨82496, by norm_num⟩, p := 1055897, hp := Block82432.hp1055897, r := 745130, t := 400007, hrt := by decide, hc1 := Block82432.hc11055897, hpExp := Block82432.hpExp1055897, ht := by decide },
  { original := ⟨82497, by norm_num⟩, p := 1055917, hp := Block82432.hp1055917, r := 28256, t := 351927, hrt := by decide, hc1 := Block82432.hc11055917, hpExp := Block82432.hpExp1055917, ht := by decide },
  { original := ⟨82498, by norm_num⟩, p := 1055917, hp := Block82432.hp1055917, r := 83839, t := 306972, hrt := by decide, hc1 := Block82432.hc11055917, hpExp := Block82432.hpExp1055917, ht := by decide },
  { original := ⟨82499, by norm_num⟩, p := 1055917, hp := Block82432.hp1055917, r := 677483, t := 397018, hrt := by decide, hc1 := Block82432.hc11055917, hpExp := Block82432.hpExp1055917, ht := by decide },
  { original := ⟨82500, by norm_num⟩, p := 1055933, hp := Block82432.hp1055933, r := 273916, t := 38719, hrt := by decide, hc1 := Block82432.hc11055933, hpExp := Block82432.hpExp1055933, ht := by decide },
  { original := ⟨82501, by norm_num⟩, p := 1055939, hp := Block82432.hp1055939, r := 270869, t := 171395, hrt := by decide, hc1 := Block82432.hc11055939, hpExp := Block82432.hpExp1055939, ht := by decide },
  { original := ⟨82502, by norm_num⟩, p := 1055947, hp := Block82432.hp1055947, r := 74538, t := 541725, hrt := by decide, hc1 := Block82432.hc11055947, hpExp := Block82432.hpExp1055947, ht := by decide },
  { original := ⟨82503, by norm_num⟩, p := 1055959, hp := Block82432.hp1055959, r := 422073, t := 452060, hrt := by decide, hc1 := Block82432.hc11055959, hpExp := Block82432.hpExp1055959, ht := by decide },
  { original := ⟨82504, by norm_num⟩, p := 1055959, hp := Block82432.hp1055959, r := 582435, t := 895341, hrt := by decide, hc1 := Block82432.hc11055959, hpExp := Block82432.hpExp1055959, ht := by decide },
  { original := ⟨82505, by norm_num⟩, p := 1055959, hp := Block82432.hp1055959, r := 935420, t := 764517, hrt := by decide, hc1 := Block82432.hc11055959, hpExp := Block82432.hpExp1055959, ht := by decide },
  { original := ⟨82506, by norm_num⟩, p := 1055981, hp := Block82432.hp1055981, r := 1052595, t := 432709, hrt := by decide, hc1 := Block82432.hc11055981, hpExp := Block82432.hpExp1055981, ht := by decide },
  { original := ⟨82507, by norm_num⟩, p := 1056007, hp := Block82432.hp1056007, r := 912694, t := 511040, hrt := by decide, hc1 := Block82432.hc11056007, hpExp := Block82432.hpExp1056007, ht := by decide },
  { original := ⟨82508, by norm_num⟩, p := 1056019, hp := Block82432.hp1056019, r := 963520, t := 441909, hrt := by decide, hc1 := Block82432.hc11056019, hpExp := Block82432.hpExp1056019, ht := by decide },
  { original := ⟨82509, by norm_num⟩, p := 1056047, hp := Block82432.hp1056047, r := 944441, t := 158906, hrt := by decide, hc1 := Block82432.hc11056047, hpExp := Block82432.hpExp1056047, ht := by decide },
  { original := ⟨82510, by norm_num⟩, p := 1056049, hp := Block82432.hp1056049, r := 40104, t := 784521, hrt := by decide, hc1 := Block82432.hc11056049, hpExp := Block82432.hpExp1056049, ht := by decide },
  { original := ⟨82511, by norm_num⟩, p := 1056053, hp := Block82432.hp1056053, r := 810846, t := 151350, hrt := by decide, hc1 := Block82432.hc11056053, hpExp := Block82432.hpExp1056053, ht := by decide },
  { original := ⟨82512, by norm_num⟩, p := 1056071, hp := Block82432.hp1056071, r := 44321, t := 109525, hrt := by decide, hc1 := Block82432.hc11056071, hpExp := Block82432.hpExp1056071, ht := by decide },
  { original := ⟨82513, by norm_num⟩, p := 1056071, hp := Block82432.hp1056071, r := 158138, t := 878444, hrt := by decide, hc1 := Block82432.hc11056071, hpExp := Block82432.hpExp1056071, ht := by decide },
  { original := ⟨82514, by norm_num⟩, p := 1056071, hp := Block82432.hp1056071, r := 754211, t := 68102, hrt := by decide, hc1 := Block82432.hc11056071, hpExp := Block82432.hpExp1056071, ht := by decide },
  { original := ⟨82515, by norm_num⟩, p := 1056073, hp := Block82432.hp1056073, r := 989858, t := 992062, hrt := by decide, hc1 := Block82432.hc11056073, hpExp := Block82432.hpExp1056073, ht := by decide },
  { original := ⟨82516, by norm_num⟩, p := 1056109, hp := Block82432.hp1056109, r := 1054141, t := 965317, hrt := by decide, hc1 := Block82432.hc11056109, hpExp := Block82432.hpExp1056109, ht := by decide },
  { original := ⟨82517, by norm_num⟩, p := 1056113, hp := Block82432.hp1056113, r := 1004831, t := 74196, hrt := by decide, hc1 := Block82432.hc11056113, hpExp := Block82432.hpExp1056113, ht := by decide },
  { original := ⟨82518, by norm_num⟩, p := 1056161, hp := Block82432.hp1056161, r := 190056, t := 413586, hrt := by decide, hc1 := Block82432.hc11056161, hpExp := Block82432.hpExp1056161, ht := by decide },
  { original := ⟨82519, by norm_num⟩, p := 1056161, hp := Block82432.hp1056161, r := 278169, t := 290807, hrt := by decide, hc1 := Block82432.hc11056161, hpExp := Block82432.hpExp1056161, ht := by decide },
  { original := ⟨82520, by norm_num⟩, p := 1056161, hp := Block82432.hp1056161, r := 520200, t := 351768, hrt := by decide, hc1 := Block82432.hc11056161, hpExp := Block82432.hpExp1056161, ht := by decide },
  { original := ⟨82521, by norm_num⟩, p := 1056173, hp := Block82432.hp1056173, r := 9060, t := 267454, hrt := by decide, hc1 := Block82432.hc11056173, hpExp := Block82432.hpExp1056173, ht := by decide },
  { original := ⟨82522, by norm_num⟩, p := 1056179, hp := Block82432.hp1056179, r := 367288, t := 372557, hrt := by decide, hc1 := Block82432.hc11056179, hpExp := Block82432.hpExp1056179, ht := by decide },
  { original := ⟨82523, by norm_num⟩, p := 1056179, hp := Block82432.hp1056179, r := 583091, t := 1001552, hrt := by decide, hc1 := Block82432.hc11056179, hpExp := Block82432.hpExp1056179, ht := by decide },
  { original := ⟨82524, by norm_num⟩, p := 1056179, hp := Block82432.hp1056179, r := 746568, t := 738249, hrt := by decide, hc1 := Block82432.hc11056179, hpExp := Block82432.hpExp1056179, ht := by decide },
  { original := ⟨82525, by norm_num⟩, p := 1056217, hp := Block82432.hp1056217, r := 38495, t := 889274, hrt := by decide, hc1 := Block82432.hc11056217, hpExp := Block82432.hpExp1056217, ht := by decide },
  { original := ⟨82526, by norm_num⟩, p := 1056241, hp := Block82432.hp1056241, r := 34176, t := 721080, hrt := by decide, hc1 := Block82432.hc11056241, hpExp := Block82432.hpExp1056241, ht := by decide },
  { original := ⟨82527, by norm_num⟩, p := 1056241, hp := Block82432.hp1056241, r := 74531, t := 957535, hrt := by decide, hc1 := Block82432.hc11056241, hpExp := Block82432.hpExp1056241, ht := by decide },
  { original := ⟨82528, by norm_num⟩, p := 1056241, hp := Block82432.hp1056241, r := 228676, t := 433867, hrt := by decide, hc1 := Block82432.hc11056241, hpExp := Block82432.hpExp1056241, ht := by decide },
  { original := ⟨82529, by norm_num⟩, p := 1056247, hp := Block82432.hp1056247, r := 71746, t := 626861, hrt := by decide, hc1 := Block82432.hc11056247, hpExp := Block82432.hpExp1056247, ht := by decide },
  { original := ⟨82530, by norm_num⟩, p := 1056269, hp := Block82432.hp1056269, r := 468321, t := 189879, hrt := by decide, hc1 := Block82432.hc11056269, hpExp := Block82432.hpExp1056269, ht := by decide },
  { original := ⟨82531, by norm_num⟩, p := 1056269, hp := Block82432.hp1056269, r := 481493, t := 727555, hrt := by decide, hc1 := Block82432.hc11056269, hpExp := Block82432.hpExp1056269, ht := by decide },
  { original := ⟨82532, by norm_num⟩, p := 1056269, hp := Block82432.hp1056269, r := 640183, t := 138835, hrt := by decide, hc1 := Block82432.hc11056269, hpExp := Block82432.hpExp1056269, ht := by decide },
  { original := ⟨82533, by norm_num⟩, p := 1056281, hp := Block82432.hp1056281, r := 63018, t := 977138, hrt := by decide, hc1 := Block82432.hc11056281, hpExp := Block82432.hpExp1056281, ht := by decide },
  { original := ⟨82534, by norm_num⟩, p := 1056281, hp := Block82432.hp1056281, r := 176818, t := 69136, hrt := by decide, hc1 := Block82432.hc11056281, hpExp := Block82432.hpExp1056281, ht := by decide },
  { original := ⟨82535, by norm_num⟩, p := 1056281, hp := Block82432.hp1056281, r := 1028877, t := 10007, hrt := by decide, hc1 := Block82432.hc11056281, hpExp := Block82432.hpExp1056281, ht := by decide },
  { original := ⟨82536, by norm_num⟩, p := 1056287, hp := Block82432.hp1056287, r := 316553, t := 88838, hrt := by decide, hc1 := Block82432.hc11056287, hpExp := Block82432.hpExp1056287, ht := by decide },
  { original := ⟨82537, by norm_num⟩, p := 1056311, hp := Block82432.hp1056311, r := 49787, t := 254885, hrt := by decide, hc1 := Block82432.hc11056311, hpExp := Block82432.hpExp1056311, ht := by decide },
  { original := ⟨82538, by norm_num⟩, p := 1056323, hp := Block82432.hp1056323, r := 588862, t := 776725, hrt := by decide, hc1 := Block82432.hc11056323, hpExp := Block82432.hpExp1056323, ht := by decide },
  { original := ⟨82539, by norm_num⟩, p := 1056347, hp := Block82432.hp1056347, r := 548642, t := 27075, hrt := by decide, hc1 := Block82432.hc11056347, hpExp := Block82432.hpExp1056347, ht := by decide },
  { original := ⟨82540, by norm_num⟩, p := 1056361, hp := Block82432.hp1056361, r := 237484, t := 855333, hrt := by decide, hc1 := Block82432.hc11056361, hpExp := Block82432.hpExp1056361, ht := by decide },
  { original := ⟨82541, by norm_num⟩, p := 1056373, hp := Block82432.hp1056373, r := 177082, t := 817052, hrt := by decide, hc1 := Block82432.hc11056373, hpExp := Block82432.hpExp1056373, ht := by decide },
  { original := ⟨82542, by norm_num⟩, p := 1056379, hp := Block82432.hp1056379, r := 103183, t := 181628, hrt := by decide, hc1 := Block82432.hc11056379, hpExp := Block82432.hpExp1056379, ht := by decide },
  { original := ⟨82543, by norm_num⟩, p := 1056443, hp := Block82432.hp1056443, r := 61097, t := 659144, hrt := by decide, hc1 := Block82432.hc11056443, hpExp := Block82432.hpExp1056443, ht := by decide },
  { original := ⟨82544, by norm_num⟩, p := 1056443, hp := Block82432.hp1056443, r := 302460, t := 729104, hrt := by decide, hc1 := Block82432.hc11056443, hpExp := Block82432.hpExp1056443, ht := by decide },
  { original := ⟨82545, by norm_num⟩, p := 1056443, hp := Block82432.hp1056443, r := 560465, t := 724638, hrt := by decide, hc1 := Block82432.hc11056443, hpExp := Block82432.hpExp1056443, ht := by decide },
  { original := ⟨82546, by norm_num⟩, p := 1056469, hp := Block82432.hp1056469, r := 723535, t := 211054, hrt := by decide, hc1 := Block82432.hc11056469, hpExp := Block82432.hpExp1056469, ht := by decide },
  { original := ⟨82547, by norm_num⟩, p := 1056479, hp := Block82432.hp1056479, r := 812865, t := 1032649, hrt := by decide, hc1 := Block82432.hc11056479, hpExp := Block82432.hpExp1056479, ht := by decide },
  { original := ⟨82548, by norm_num⟩, p := 1056481, hp := Block82432.hp1056481, r := 813291, t := 584257, hrt := by decide, hc1 := Block82432.hc11056481, hpExp := Block82432.hpExp1056481, ht := by decide },
  { original := ⟨82549, by norm_num⟩, p := 1056493, hp := Block82432.hp1056493, r := 448640, t := 584321, hrt := by decide, hc1 := Block82432.hc11056493, hpExp := Block82432.hpExp1056493, ht := by decide },
  { original := ⟨82550, by norm_num⟩, p := 1056521, hp := Block82432.hp1056521, r := 373901, t := 412035, hrt := by decide, hc1 := Block82432.hc11056521, hpExp := Block82432.hpExp1056521, ht := by decide },
  { original := ⟨82551, by norm_num⟩, p := 1056541, hp := Block82432.hp1056541, r := 283649, t := 453900, hrt := by decide, hc1 := Block82432.hc11056541, hpExp := Block82432.hpExp1056541, ht := by decide },
  { original := ⟨82552, by norm_num⟩, p := 1056563, hp := Block82432.hp1056563, r := 914062, t := 258679, hrt := by decide, hc1 := Block82432.hc11056563, hpExp := Block82432.hpExp1056563, ht := by decide },
  { original := ⟨82553, by norm_num⟩, p := 1056569, hp := Block82432.hp1056569, r := 748944, t := 565811, hrt := by decide, hc1 := Block82432.hc11056569, hpExp := Block82432.hpExp1056569, ht := by decide },
  { original := ⟨82554, by norm_num⟩, p := 1056569, hp := Block82432.hp1056569, r := 783679, t := 720647, hrt := by decide, hc1 := Block82432.hc11056569, hpExp := Block82432.hpExp1056569, ht := by decide },
  { original := ⟨82555, by norm_num⟩, p := 1056569, hp := Block82432.hp1056569, r := 853001, t := 826680, hrt := by decide, hc1 := Block82432.hc11056569, hpExp := Block82432.hpExp1056569, ht := by decide },
  { original := ⟨82556, by norm_num⟩, p := 1056577, hp := Block82432.hp1056577, r := 427141, t := 567098, hrt := by decide, hc1 := Block82432.hc11056577, hpExp := Block82432.hpExp1056577, ht := by decide },
  { original := ⟨82557, by norm_num⟩, p := 1056577, hp := Block82432.hp1056577, r := 537524, t := 456634, hrt := by decide, hc1 := Block82432.hc11056577, hpExp := Block82432.hpExp1056577, ht := by decide },
  { original := ⟨82558, by norm_num⟩, p := 1056577, hp := Block82432.hp1056577, r := 839155, t := 32845, hrt := by decide, hc1 := Block82432.hc11056577, hpExp := Block82432.hpExp1056577, ht := by decide },
  { original := ⟨82559, by norm_num⟩, p := 1056613, hp := Block82432.hp1056613, r := 142397, t := 20501, hrt := by decide, hc1 := Block82432.hc11056613, hpExp := Block82432.hpExp1056613, ht := by decide },
  { original := ⟨82560, by norm_num⟩, p := 1056613, hp := Block82432.hp1056613, r := 198198, t := 358980, hrt := by decide, hc1 := Block82432.hc11056613, hpExp := Block82432.hpExp1056613, ht := by decide },
  { original := ⟨82561, by norm_num⟩, p := 1056613, hp := Block82432.hp1056613, r := 699972, t := 677132, hrt := by decide, hc1 := Block82432.hc11056613, hpExp := Block82432.hpExp1056613, ht := by decide },
  { original := ⟨82562, by norm_num⟩, p := 1056617, hp := Block82432.hp1056617, r := 141551, t := 729623, hrt := by decide, hc1 := Block82432.hc11056617, hpExp := Block82432.hpExp1056617, ht := by decide },
  { original := ⟨82563, by norm_num⟩, p := 1056617, hp := Block82432.hp1056617, r := 505447, t := 256680, hrt := by decide, hc1 := Block82432.hc11056617, hpExp := Block82432.hpExp1056617, ht := by decide },
  { original := ⟨82564, by norm_num⟩, p := 1056617, hp := Block82432.hp1056617, r := 589763, t := 70314, hrt := by decide, hc1 := Block82432.hc11056617, hpExp := Block82432.hpExp1056617, ht := by decide },
  { original := ⟨82565, by norm_num⟩, p := 1056623, hp := Block82432.hp1056623, r := 424782, t := 474866, hrt := by decide, hc1 := Block82432.hc11056623, hpExp := Block82432.hpExp1056623, ht := by decide },
  { original := ⟨82566, by norm_num⟩, p := 1056623, hp := Block82432.hp1056623, r := 737311, t := 166503, hrt := by decide, hc1 := Block82432.hc11056623, hpExp := Block82432.hpExp1056623, ht := by decide },
  { original := ⟨82567, by norm_num⟩, p := 1056623, hp := Block82432.hp1056623, r := 827012, t := 415254, hrt := by decide, hc1 := Block82432.hc11056623, hpExp := Block82432.hpExp1056623, ht := by decide },
  { original := ⟨82568, by norm_num⟩, p := 1056659, hp := Block82432.hp1056659, r := 59962, t := 158852, hrt := by decide, hc1 := Block82432.hc11056659, hpExp := Block82432.hpExp1056659, ht := by decide },
  { original := ⟨82569, by norm_num⟩, p := 1056659, hp := Block82432.hp1056659, r := 216141, t := 443940, hrt := by decide, hc1 := Block82432.hc11056659, hpExp := Block82432.hpExp1056659, ht := by decide },
  { original := ⟨82570, by norm_num⟩, p := 1056659, hp := Block82432.hp1056659, r := 370285, t := 453867, hrt := by decide, hc1 := Block82432.hc11056659, hpExp := Block82432.hpExp1056659, ht := by decide },
  { original := ⟨82571, by norm_num⟩, p := 1056667, hp := Block82432.hp1056667, r := 687521, t := 142614, hrt := by decide, hc1 := Block82432.hc11056667, hpExp := Block82432.hpExp1056667, ht := by decide },
  { original := ⟨82572, by norm_num⟩, p := 1056667, hp := Block82432.hp1056667, r := 706791, t := 255371, hrt := by decide, hc1 := Block82432.hc11056667, hpExp := Block82432.hpExp1056667, ht := by decide },
  { original := ⟨82573, by norm_num⟩, p := 1056667, hp := Block82432.hp1056667, r := 721607, t := 658682, hrt := by decide, hc1 := Block82432.hc11056667, hpExp := Block82432.hpExp1056667, ht := by decide },
  { original := ⟨82574, by norm_num⟩, p := 1056707, hp := Block82432.hp1056707, r := 341857, t := 1006021, hrt := by decide, hc1 := Block82432.hc11056707, hpExp := Block82432.hpExp1056707, ht := by decide },
  { original := ⟨82575, by norm_num⟩, p := 1056707, hp := Block82432.hp1056707, r := 823169, t := 813185, hrt := by decide, hc1 := Block82432.hc11056707, hpExp := Block82432.hpExp1056707, ht := by decide },
  { original := ⟨82576, by norm_num⟩, p := 1056707, hp := Block82432.hp1056707, r := 1040812, t := 294208, hrt := by decide, hc1 := Block82432.hc11056707, hpExp := Block82432.hpExp1056707, ht := by decide },
  { original := ⟨82577, by norm_num⟩, p := 1056719, hp := Block82432.hp1056719, r := 115619, t := 139299, hrt := by decide, hc1 := Block82432.hc11056719, hpExp := Block82432.hpExp1056719, ht := by decide },
  { original := ⟨82578, by norm_num⟩, p := 1056719, hp := Block82432.hp1056719, r := 327009, t := 227476, hrt := by decide, hc1 := Block82432.hc11056719, hpExp := Block82432.hpExp1056719, ht := by decide },
  { original := ⟨82579, by norm_num⟩, p := 1056719, hp := Block82432.hp1056719, r := 463014, t := 689944, hrt := by decide, hc1 := Block82432.hc11056719, hpExp := Block82432.hpExp1056719, ht := by decide },
  { original := ⟨82580, by norm_num⟩, p := 1056721, hp := Block82432.hp1056721, r := 780473, t := 613370, hrt := by decide, hc1 := Block82432.hc11056721, hpExp := Block82432.hpExp1056721, ht := by decide },
  { original := ⟨82581, by norm_num⟩, p := 1056779, hp := Block82432.hp1056779, r := 614093, t := 663834, hrt := by decide, hc1 := Block82432.hc11056779, hpExp := Block82432.hpExp1056779, ht := by decide },
  { original := ⟨82582, by norm_num⟩, p := 1056823, hp := Block82432.hp1056823, r := 770847, t := 983244, hrt := by decide, hc1 := Block82432.hc11056823, hpExp := Block82432.hpExp1056823, ht := by decide },
  { original := ⟨82583, by norm_num⟩, p := 1056829, hp := Block82432.hp1056829, r := 1029560, t := 770499, hrt := by decide, hc1 := Block82432.hc11056829, hpExp := Block82432.hpExp1056829, ht := by decide },
  { original := ⟨82584, by norm_num⟩, p := 1056871, hp := Block82432.hp1056871, r := 261984, t := 617051, hrt := by decide, hc1 := Block82432.hc11056871, hpExp := Block82432.hpExp1056871, ht := by decide },
  { original := ⟨82585, by norm_num⟩, p := 1056949, hp := Block82432.hp1056949, r := 141195, t := 255252, hrt := by decide, hc1 := Block82432.hc11056949, hpExp := Block82432.hpExp1056949, ht := by decide },
  { original := ⟨82586, by norm_num⟩, p := 1056949, hp := Block82432.hp1056949, r := 374180, t := 43104, hrt := by decide, hc1 := Block82432.hc11056949, hpExp := Block82432.hpExp1056949, ht := by decide },
  { original := ⟨82587, by norm_num⟩, p := 1056949, hp := Block82432.hp1056949, r := 401764, t := 758593, hrt := by decide, hc1 := Block82432.hc11056949, hpExp := Block82432.hpExp1056949, ht := by decide },
  { original := ⟨82588, by norm_num⟩, p := 1056959, hp := Block82432.hp1056959, r := 114562, t := 612309, hrt := by decide, hc1 := Block82432.hc11056959, hpExp := Block82432.hpExp1056959, ht := by decide },
  { original := ⟨82589, by norm_num⟩, p := 1056971, hp := Block82432.hp1056971, r := 57553, t := 757821, hrt := by decide, hc1 := Block82432.hc11056971, hpExp := Block82432.hpExp1056971, ht := by decide },
  { original := ⟨82590, by norm_num⟩, p := 1057013, hp := Block82432.hp1057013, r := 23524, t := 521225, hrt := by decide, hc1 := Block82432.hc11057013, hpExp := Block82432.hpExp1057013, ht := by decide },
  { original := ⟨82591, by norm_num⟩, p := 1057019, hp := Block82432.hp1057019, r := 530592, t := 440741, hrt := by decide, hc1 := Block82432.hc11057019, hpExp := Block82432.hpExp1057019, ht := by decide },
  { original := ⟨82592, by norm_num⟩, p := 1057033, hp := Block82432.hp1057033, r := 872722, t := 900570, hrt := by decide, hc1 := Block82432.hc11057033, hpExp := Block82432.hpExp1057033, ht := by decide },
  { original := ⟨82593, by norm_num⟩, p := 1057037, hp := Block82432.hp1057037, r := 1034158, t := 74007, hrt := by decide, hc1 := Block82432.hc11057037, hpExp := Block82432.hpExp1057037, ht := by decide },
  { original := ⟨82594, by norm_num⟩, p := 1057051, hp := Block82432.hp1057051, r := 684115, t := 536658, hrt := by decide, hc1 := Block82432.hc11057051, hpExp := Block82432.hpExp1057051, ht := by decide },
  { original := ⟨82595, by norm_num⟩, p := 1057093, hp := Block82432.hp1057093, r := 598991, t := 814570, hrt := by decide, hc1 := Block82432.hc11057093, hpExp := Block82432.hpExp1057093, ht := by decide },
  { original := ⟨82596, by norm_num⟩, p := 1057117, hp := Block82432.hp1057117, r := 104981, t := 551074, hrt := by decide, hc1 := Block82432.hc11057117, hpExp := Block82432.hpExp1057117, ht := by decide },
  { original := ⟨82597, by norm_num⟩, p := 1057129, hp := Block82432.hp1057129, r := 348736, t := 847813, hrt := by decide, hc1 := Block82432.hc11057129, hpExp := Block82432.hpExp1057129, ht := by decide },
  { original := ⟨82598, by norm_num⟩, p := 1057163, hp := Block82432.hp1057163, r := 338097, t := 262045, hrt := by decide, hc1 := Block82432.hc11057163, hpExp := Block82432.hpExp1057163, ht := by decide },
  { original := ⟨82599, by norm_num⟩, p := 1057237, hp := Block82432.hp1057237, r := 250169, t := 192852, hrt := by decide, hc1 := Block82432.hc11057237, hpExp := Block82432.hpExp1057237, ht := by decide },
  { original := ⟨82600, by norm_num⟩, p := 1057271, hp := Block82432.hp1057271, r := 100991, t := 289244, hrt := by decide, hc1 := Block82432.hc11057271, hpExp := Block82432.hpExp1057271, ht := by decide },
  { original := ⟨82601, by norm_num⟩, p := 1057291, hp := Block82432.hp1057291, r := 770840, t := 362434, hrt := by decide, hc1 := Block82432.hc11057291, hpExp := Block82432.hpExp1057291, ht := by decide },
  { original := ⟨82602, by norm_num⟩, p := 1057307, hp := Block82432.hp1057307, r := 538537, t := 546984, hrt := by decide, hc1 := Block82432.hc11057307, hpExp := Block82432.hpExp1057307, ht := by decide },
  { original := ⟨82603, by norm_num⟩, p := 1057367, hp := Block82432.hp1057367, r := 497541, t := 826273, hrt := by decide, hc1 := Block82432.hc11057367, hpExp := Block82432.hpExp1057367, ht := by decide },
  { original := ⟨82604, by norm_num⟩, p := 1057387, hp := Block82432.hp1057387, r := 1007888, t := 232763, hrt := by decide, hc1 := Block82432.hc11057387, hpExp := Block82432.hpExp1057387, ht := by decide },
  { original := ⟨82605, by norm_num⟩, p := 1057391, hp := Block82432.hp1057391, r := 130114, t := 406842, hrt := by decide, hc1 := Block82432.hc11057391, hpExp := Block82432.hpExp1057391, ht := by decide },
  { original := ⟨82606, by norm_num⟩, p := 1057391, hp := Block82432.hp1057391, r := 434589, t := 910606, hrt := by decide, hc1 := Block82432.hc11057391, hpExp := Block82432.hpExp1057391, ht := by decide },
  { original := ⟨82607, by norm_num⟩, p := 1057391, hp := Block82432.hp1057391, r := 709655, t := 797334, hrt := by decide, hc1 := Block82432.hc11057391, hpExp := Block82432.hpExp1057391, ht := by decide },
  { original := ⟨82608, by norm_num⟩, p := 1057393, hp := Block82432.hp1057393, r := 138156, t := 658464, hrt := by decide, hc1 := Block82432.hc11057393, hpExp := Block82432.hpExp1057393, ht := by decide },
  { original := ⟨82609, by norm_num⟩, p := 1057393, hp := Block82432.hp1057393, r := 756988, t := 841626, hrt := by decide, hc1 := Block82432.hc11057393, hpExp := Block82432.hpExp1057393, ht := by decide },
  { original := ⟨82610, by norm_num⟩, p := 1057393, hp := Block82432.hp1057393, r := 807968, t := 614696, hrt := by decide, hc1 := Block82432.hc11057393, hpExp := Block82432.hpExp1057393, ht := by decide },
  { original := ⟨82611, by norm_num⟩, p := 1057477, hp := Block82432.hp1057477, r := 253847, t := 48430, hrt := by decide, hc1 := Block82432.hc11057477, hpExp := Block82432.hpExp1057477, ht := by decide },
  { original := ⟨82612, by norm_num⟩, p := 1057487, hp := Block82432.hp1057487, r := 752549, t := 960171, hrt := by decide, hc1 := Block82432.hc11057487, hpExp := Block82432.hpExp1057487, ht := by decide },
  { original := ⟨82613, by norm_num⟩, p := 1057489, hp := Block82432.hp1057489, r := 235724, t := 762892, hrt := by decide, hc1 := Block82432.hc11057489, hpExp := Block82432.hpExp1057489, ht := by decide },
  { original := ⟨82614, by norm_num⟩, p := 1057541, hp := Block82432.hp1057541, r := 235836, t := 646544, hrt := by decide, hc1 := Block82432.hc11057541, hpExp := Block82432.hpExp1057541, ht := by decide },
  { original := ⟨82615, by norm_num⟩, p := 1057541, hp := Block82432.hp1057541, r := 307164, t := 439525, hrt := by decide, hc1 := Block82432.hc11057541, hpExp := Block82432.hpExp1057541, ht := by decide },
  { original := ⟨82616, by norm_num⟩, p := 1057541, hp := Block82432.hp1057541, r := 755136, t := 1029013, hrt := by decide, hc1 := Block82432.hc11057541, hpExp := Block82432.hpExp1057541, ht := by decide },
  { original := ⟨82617, by norm_num⟩, p := 1057577, hp := Block82432.hp1057577, r := 183513, t := 271898, hrt := by decide, hc1 := Block82432.hc11057577, hpExp := Block82432.hpExp1057577, ht := by decide },
  { original := ⟨82618, by norm_num⟩, p := 1057579, hp := Block82432.hp1057579, r := 102384, t := 285984, hrt := by decide, hc1 := Block82432.hc11057579, hpExp := Block82432.hpExp1057579, ht := by decide },
  { original := ⟨82619, by norm_num⟩, p := 1057603, hp := Block82432.hp1057603, r := 309750, t := 608294, hrt := by decide, hc1 := Block82432.hc11057603, hpExp := Block82432.hpExp1057603, ht := by decide },
  { original := ⟨82620, by norm_num⟩, p := 1057607, hp := Block82432.hp1057607, r := 108152, t := 437346, hrt := by decide, hc1 := Block82432.hc11057607, hpExp := Block82432.hpExp1057607, ht := by decide },
  { original := ⟨82621, by norm_num⟩, p := 1057607, hp := Block82432.hp1057607, r := 665371, t := 301340, hrt := by decide, hc1 := Block82432.hc11057607, hpExp := Block82432.hpExp1057607, ht := by decide },
  { original := ⟨82622, by norm_num⟩, p := 1057607, hp := Block82432.hp1057607, r := 1013776, t := 318921, hrt := by decide, hc1 := Block82432.hc11057607, hpExp := Block82432.hpExp1057607, ht := by decide },
  { original := ⟨82623, by norm_num⟩, p := 1057613, hp := Block82432.hp1057613, r := 540085, t := 1029981, hrt := by decide, hc1 := Block82432.hc11057613, hpExp := Block82432.hpExp1057613, ht := by decide },
  { original := ⟨82624, by norm_num⟩, p := 1057643, hp := Block82432.hp1057643, r := 536001, t := 685395, hrt := by decide, hc1 := Block82432.hc11057643, hpExp := Block82432.hpExp1057643, ht := by decide },
  { original := ⟨82625, by norm_num⟩, p := 1057643, hp := Block82432.hp1057643, r := 672337, t := 394910, hrt := by decide, hc1 := Block82432.hc11057643, hpExp := Block82432.hpExp1057643, ht := by decide },
  { original := ⟨82626, by norm_num⟩, p := 1057643, hp := Block82432.hp1057643, r := 851739, t := 1034981, hrt := by decide, hc1 := Block82432.hc11057643, hpExp := Block82432.hpExp1057643, ht := by decide },
  { original := ⟨82627, by norm_num⟩, p := 1057657, hp := Block82432.hp1057657, r := 622827, t := 525881, hrt := by decide, hc1 := Block82432.hc11057657, hpExp := Block82432.hpExp1057657, ht := by decide },
  { original := ⟨82628, by norm_num⟩, p := 1057657, hp := Block82432.hp1057657, r := 745902, t := 122351, hrt := by decide, hc1 := Block82432.hc11057657, hpExp := Block82432.hpExp1057657, ht := by decide },
  { original := ⟨82629, by norm_num⟩, p := 1057657, hp := Block82432.hp1057657, r := 911614, t := 409425, hrt := by decide, hc1 := Block82432.hc11057657, hpExp := Block82432.hpExp1057657, ht := by decide },
  { original := ⟨82630, by norm_num⟩, p := 1057663, hp := Block82432.hp1057663, r := 63821, t := 31794, hrt := by decide, hc1 := Block82432.hc11057663, hpExp := Block82432.hpExp1057663, ht := by decide },
  { original := ⟨82631, by norm_num⟩, p := 1057663, hp := Block82432.hp1057663, r := 311496, t := 362618, hrt := by decide, hc1 := Block82432.hc11057663, hpExp := Block82432.hpExp1057663, ht := by decide },
  { original := ⟨82632, by norm_num⟩, p := 1057663, hp := Block82432.hp1057663, r := 1016392, t := 663251, hrt := by decide, hc1 := Block82432.hc11057663, hpExp := Block82432.hpExp1057663, ht := by decide },
  { original := ⟨82633, by norm_num⟩, p := 1057681, hp := Block82432.hp1057681, r := 229049, t := 688709, hrt := by decide, hc1 := Block82432.hc11057681, hpExp := Block82432.hpExp1057681, ht := by decide },
  { original := ⟨82634, by norm_num⟩, p := 1057681, hp := Block82432.hp1057681, r := 977704, t := 164932, hrt := by decide, hc1 := Block82432.hc11057681, hpExp := Block82432.hpExp1057681, ht := by decide },
  { original := ⟨82635, by norm_num⟩, p := 1057681, hp := Block82432.hp1057681, r := 1007510, t := 204040, hrt := by decide, hc1 := Block82432.hc11057681, hpExp := Block82432.hpExp1057681, ht := by decide },
  { original := ⟨82636, by norm_num⟩, p := 1057699, hp := Block82432.hp1057699, r := 70261, t := 831382, hrt := by decide, hc1 := Block82432.hc11057699, hpExp := Block82432.hpExp1057699, ht := by decide },
  { original := ⟨82637, by norm_num⟩, p := 1057703, hp := Block82432.hp1057703, r := 243878, t := 481280, hrt := by decide, hc1 := Block82432.hc11057703, hpExp := Block82432.hpExp1057703, ht := by decide },
  { original := ⟨82638, by norm_num⟩, p := 1057739, hp := Block82432.hp1057739, r := 95409, t := 666620, hrt := by decide, hc1 := Block82432.hc11057739, hpExp := Block82432.hpExp1057739, ht := by decide },
  { original := ⟨82639, by norm_num⟩, p := 1057739, hp := Block82432.hp1057739, r := 316068, t := 1014999, hrt := by decide, hc1 := Block82432.hc11057739, hpExp := Block82432.hpExp1057739, ht := by decide },
  { original := ⟨82640, by norm_num⟩, p := 1057739, hp := Block82432.hp1057739, r := 782033, t := 433859, hrt := by decide, hc1 := Block82432.hc11057739, hpExp := Block82432.hpExp1057739, ht := by decide },
  { original := ⟨82641, by norm_num⟩, p := 1057741, hp := Block82432.hp1057741, r := 159296, t := 1006798, hrt := by decide, hc1 := Block82432.hc11057741, hpExp := Block82432.hpExp1057741, ht := by decide },
  { original := ⟨82642, by norm_num⟩, p := 1057807, hp := Block82432.hp1057807, r := 897220, t := 401547, hrt := by decide, hc1 := Block82432.hc11057807, hpExp := Block82432.hpExp1057807, ht := by decide },
  { original := ⟨82643, by norm_num⟩, p := 1057831, hp := Block82432.hp1057831, r := 571867, t := 469053, hrt := by decide, hc1 := Block82432.hc11057831, hpExp := Block82432.hpExp1057831, ht := by decide },
  { original := ⟨82644, by norm_num⟩, p := 1057879, hp := Block82432.hp1057879, r := 362744, t := 838367, hrt := by decide, hc1 := Block82432.hc11057879, hpExp := Block82432.hpExp1057879, ht := by decide },
  { original := ⟨82645, by norm_num⟩, p := 1057883, hp := Block82432.hp1057883, r := 667601, t := 448351, hrt := by decide, hc1 := Block82432.hc11057883, hpExp := Block82432.hpExp1057883, ht := by decide },
  { original := ⟨82646, by norm_num⟩, p := 1057897, hp := Block82432.hp1057897, r := 127854, t := 794056, hrt := by decide, hc1 := Block82432.hc11057897, hpExp := Block82432.hpExp1057897, ht := by decide },
  { original := ⟨82647, by norm_num⟩, p := 1057897, hp := Block82432.hp1057897, r := 520921, t := 293663, hrt := by decide, hc1 := Block82432.hc11057897, hpExp := Block82432.hpExp1057897, ht := by decide },
  { original := ⟨82648, by norm_num⟩, p := 1057897, hp := Block82432.hp1057897, r := 904210, t := 1028075, hrt := by decide, hc1 := Block82432.hc11057897, hpExp := Block82432.hpExp1057897, ht := by decide },
  { original := ⟨82649, by norm_num⟩, p := 1057907, hp := Block82432.hp1057907, r := 469773, t := 990027, hrt := by decide, hc1 := Block82432.hc11057907, hpExp := Block82432.hpExp1057907, ht := by decide },
  { original := ⟨82650, by norm_num⟩, p := 1057907, hp := Block82432.hp1057907, r := 596341, t := 710654, hrt := by decide, hc1 := Block82432.hc11057907, hpExp := Block82432.hpExp1057907, ht := by decide },
  { original := ⟨82651, by norm_num⟩, p := 1057907, hp := Block82432.hp1057907, r := 604926, t := 415133, hrt := by decide, hc1 := Block82432.hc11057907, hpExp := Block82432.hpExp1057907, ht := by decide },
  { original := ⟨82652, by norm_num⟩, p := 1057919, hp := Block82432.hp1057919, r := 21518, t := 834932, hrt := by decide, hc1 := Block82432.hc11057919, hpExp := Block82432.hpExp1057919, ht := by decide },
  { original := ⟨82653, by norm_num⟩, p := 1057957, hp := Block82432.hp1057957, r := 512334, t := 494155, hrt := by decide, hc1 := Block82432.hc11057957, hpExp := Block82432.hpExp1057957, ht := by decide },
  { original := ⟨82654, by norm_num⟩, p := 1057981, hp := Block82432.hp1057981, r := 612846, t := 119329, hrt := by decide, hc1 := Block82432.hc11057981, hpExp := Block82432.hpExp1057981, ht := by decide },
  { original := ⟨82655, by norm_num⟩, p := 1057981, hp := Block82432.hp1057981, r := 715909, t := 839779, hrt := by decide, hc1 := Block82432.hc11057981, hpExp := Block82432.hpExp1057981, ht := by decide },
  { original := ⟨82656, by norm_num⟩, p := 1057981, hp := Block82432.hp1057981, r := 926731, t := 98873, hrt := by decide, hc1 := Block82432.hc11057981, hpExp := Block82432.hpExp1057981, ht := by decide },
  { original := ⟨82657, by norm_num⟩, p := 1057993, hp := Block82432.hp1057993, r := 873304, t := 819211, hrt := by decide, hc1 := Block82432.hc11057993, hpExp := Block82432.hpExp1057993, ht := by decide },
  { original := ⟨82658, by norm_num⟩, p := 1058021, hp := Block82432.hp1058021, r := 412842, t := 332818, hrt := by decide, hc1 := Block82432.hc11058021, hpExp := Block82432.hpExp1058021, ht := by decide },
  { original := ⟨82659, by norm_num⟩, p := 1058041, hp := Block82432.hp1058041, r := 380566, t := 317729, hrt := by decide, hc1 := Block82432.hc11058041, hpExp := Block82432.hpExp1058041, ht := by decide },
  { original := ⟨82660, by norm_num⟩, p := 1058059, hp := Block82432.hp1058059, r := 299063, t := 60091, hrt := by decide, hc1 := Block82432.hc11058059, hpExp := Block82432.hpExp1058059, ht := by decide },
  { original := ⟨82661, by norm_num⟩, p := 1058077, hp := Block82432.hp1058077, r := 9311, t := 228568, hrt := by decide, hc1 := Block82432.hc11058077, hpExp := Block82432.hpExp1058077, ht := by decide },
  { original := ⟨82662, by norm_num⟩, p := 1058077, hp := Block82432.hp1058077, r := 445478, t := 587759, hrt := by decide, hc1 := Block82432.hc11058077, hpExp := Block82432.hpExp1058077, ht := by decide },
  { original := ⟨82663, by norm_num⟩, p := 1058077, hp := Block82432.hp1058077, r := 905002, t := 241750, hrt := by decide, hc1 := Block82432.hc11058077, hpExp := Block82432.hpExp1058077, ht := by decide },
  { original := ⟨82664, by norm_num⟩, p := 1058093, hp := Block82432.hp1058093, r := 906068, t := 680323, hrt := by decide, hc1 := Block82432.hc11058093, hpExp := Block82432.hpExp1058093, ht := by decide },
  { original := ⟨82665, by norm_num⟩, p := 1058117, hp := Block82432.hp1058117, r := 29130, t := 325908, hrt := by decide, hc1 := Block82432.hc11058117, hpExp := Block82432.hpExp1058117, ht := by decide },
  { original := ⟨82666, by norm_num⟩, p := 1058117, hp := Block82432.hp1058117, r := 835575, t := 968486, hrt := by decide, hc1 := Block82432.hc11058117, hpExp := Block82432.hpExp1058117, ht := by decide },
  { original := ⟨82667, by norm_num⟩, p := 1058117, hp := Block82432.hp1058117, r := 970684, t := 821840, hrt := by decide, hc1 := Block82432.hc11058117, hpExp := Block82432.hpExp1058117, ht := by decide },
  { original := ⟨82668, by norm_num⟩, p := 1058147, hp := Block82432.hp1058147, r := 253833, t := 555781, hrt := by decide, hc1 := Block82432.hc11058147, hpExp := Block82432.hpExp1058147, ht := by decide },
  { original := ⟨82669, by norm_num⟩, p := 1058147, hp := Block82432.hp1058147, r := 293244, t := 981662, hrt := by decide, hc1 := Block82432.hc11058147, hpExp := Block82432.hpExp1058147, ht := by decide },
  { original := ⟨82670, by norm_num⟩, p := 1058147, hp := Block82432.hp1058147, r := 957939, t := 578851, hrt := by decide, hc1 := Block82432.hc11058147, hpExp := Block82432.hpExp1058147, ht := by decide },
  { original := ⟨82671, by norm_num⟩, p := 1058149, hp := Block82432.hp1058149, r := 246027, t := 798071, hrt := by decide, hc1 := Block82432.hc11058149, hpExp := Block82432.hpExp1058149, ht := by decide },
  { original := ⟨82672, by norm_num⟩, p := 1058149, hp := Block82432.hp1058149, r := 254890, t := 294035, hrt := by decide, hc1 := Block82432.hc11058149, hpExp := Block82432.hpExp1058149, ht := by decide },
  { original := ⟨82673, by norm_num⟩, p := 1058149, hp := Block82432.hp1058149, r := 848476, t := 1024192, hrt := by decide, hc1 := Block82432.hc11058149, hpExp := Block82432.hpExp1058149, ht := by decide },
  { original := ⟨82674, by norm_num⟩, p := 1058153, hp := Block82432.hp1058153, r := 660795, t := 508536, hrt := by decide, hc1 := Block82432.hc11058153, hpExp := Block82432.hpExp1058153, ht := by decide },
  { original := ⟨82675, by norm_num⟩, p := 1058171, hp := Block82432.hp1058171, r := 228267, t := 797408, hrt := by decide, hc1 := Block82432.hc11058171, hpExp := Block82432.hpExp1058171, ht := by decide },
  { original := ⟨82676, by norm_num⟩, p := 1058171, hp := Block82432.hp1058171, r := 726168, t := 762525, hrt := by decide, hc1 := Block82432.hc11058171, hpExp := Block82432.hpExp1058171, ht := by decide },
  { original := ⟨82677, by norm_num⟩, p := 1058171, hp := Block82432.hp1058171, r := 972600, t := 556409, hrt := by decide, hc1 := Block82432.hc11058171, hpExp := Block82432.hpExp1058171, ht := by decide },
  { original := ⟨82678, by norm_num⟩, p := 1058179, hp := Block82432.hp1058179, r := 835395, t := 921578, hrt := by decide, hc1 := Block82432.hc11058179, hpExp := Block82432.hpExp1058179, ht := by decide },
  { original := ⟨82679, by norm_num⟩, p := 1058203, hp := Block82432.hp1058203, r := 655902, t := 763056, hrt := by decide, hc1 := Block82432.hc11058203, hpExp := Block82432.hpExp1058203, ht := by decide },
  { original := ⟨82680, by norm_num⟩, p := 1058221, hp := Block82432.hp1058221, r := 314608, t := 535061, hrt := by decide, hc1 := Block82432.hc11058221, hpExp := Block82432.hpExp1058221, ht := by decide },
  { original := ⟨82681, by norm_num⟩, p := 1058249, hp := Block82432.hp1058249, r := 883435, t := 261543, hrt := by decide, hc1 := Block82432.hc11058249, hpExp := Block82432.hpExp1058249, ht := by decide },
  { original := ⟨82682, by norm_num⟩, p := 1058257, hp := Block82432.hp1058257, r := 469089, t := 383882, hrt := by decide, hc1 := Block82432.hc11058257, hpExp := Block82432.hpExp1058257, ht := by decide },
  { original := ⟨82683, by norm_num⟩, p := 1058263, hp := Block82432.hp1058263, r := 189926, t := 950909, hrt := by decide, hc1 := Block82432.hc11058263, hpExp := Block82432.hpExp1058263, ht := by decide },
  { original := ⟨82684, by norm_num⟩, p := 1058263, hp := Block82432.hp1058263, r := 676039, t := 243286, hrt := by decide, hc1 := Block82432.hc11058263, hpExp := Block82432.hpExp1058263, ht := by decide },
  { original := ⟨82685, by norm_num⟩, p := 1058263, hp := Block82432.hp1058263, r := 676414, t := 922331, hrt := by decide, hc1 := Block82432.hc11058263, hpExp := Block82432.hpExp1058263, ht := by decide },
  { original := ⟨82686, by norm_num⟩, p := 1058303, hp := Block82432.hp1058303, r := 387234, t := 906877, hrt := by decide, hc1 := Block82432.hc11058303, hpExp := Block82432.hpExp1058303, ht := by decide },
  { original := ⟨82687, by norm_num⟩, p := 1058329, hp := Block82432.hp1058329, r := 412711, t := 434371, hrt := by decide, hc1 := Block82432.hc11058329, hpExp := Block82432.hpExp1058329, ht := by decide },
  { original := ⟨82688, by norm_num⟩, p := 1058339, hp := Block82432.hp1058339, r := 742219, t := 434097, hrt := by decide, hc1 := Block82432.hc11058339, hpExp := Block82432.hpExp1058339, ht := by decide },
  { original := ⟨82689, by norm_num⟩, p := 1058341, hp := Block82432.hp1058341, r := 101297, t := 523942, hrt := by decide, hc1 := Block82432.hc11058341, hpExp := Block82432.hpExp1058341, ht := by decide },
  { original := ⟨82690, by norm_num⟩, p := 1058341, hp := Block82432.hp1058341, r := 144512, t := 269229, hrt := by decide, hc1 := Block82432.hc11058341, hpExp := Block82432.hpExp1058341, ht := by decide },
  { original := ⟨82691, by norm_num⟩, p := 1058341, hp := Block82432.hp1058341, r := 267288, t := 265170, hrt := by decide, hc1 := Block82432.hc11058341, hpExp := Block82432.hpExp1058341, ht := by decide },
  { original := ⟨82692, by norm_num⟩, p := 1058353, hp := Block82432.hp1058353, r := 688251, t := 201147, hrt := by decide, hc1 := Block82432.hc11058353, hpExp := Block82432.hpExp1058353, ht := by decide },
  { original := ⟨82693, by norm_num⟩, p := 1058377, hp := Block82432.hp1058377, r := 940734, t := 569824, hrt := by decide, hc1 := Block82432.hc11058377, hpExp := Block82432.hpExp1058377, ht := by decide },
  { original := ⟨82694, by norm_num⟩, p := 1058381, hp := Block82432.hp1058381, r := 584957, t := 119748, hrt := by decide, hc1 := Block82432.hc11058381, hpExp := Block82432.hpExp1058381, ht := by decide },
  { original := ⟨82695, by norm_num⟩, p := 1058383, hp := Block82432.hp1058383, r := 103968, t := 19655, hrt := by decide, hc1 := Block82432.hc11058383, hpExp := Block82432.hpExp1058383, ht := by decide },
  { original := ⟨82696, by norm_num⟩, p := 1058383, hp := Block82432.hp1058383, r := 113654, t := 587932, hrt := by decide, hc1 := Block82432.hc11058383, hpExp := Block82432.hpExp1058383, ht := by decide },
  { original := ⟨82697, by norm_num⟩, p := 1058383, hp := Block82432.hp1058383, r := 351607, t := 450796, hrt := by decide, hc1 := Block82432.hc11058383, hpExp := Block82432.hpExp1058383, ht := by decide },
  { original := ⟨82698, by norm_num⟩, p := 1058389, hp := Block82432.hp1058389, r := 361073, t := 922554, hrt := by decide, hc1 := Block82432.hc11058389, hpExp := Block82432.hpExp1058389, ht := by decide },
  { original := ⟨82699, by norm_num⟩, p := 1058419, hp := Block82432.hp1058419, r := 952034, t := 780163, hrt := by decide, hc1 := Block82432.hc11058419, hpExp := Block82432.hpExp1058419, ht := by decide },
  { original := ⟨82700, by norm_num⟩, p := 1058423, hp := Block82432.hp1058423, r := 483426, t := 1058410, hrt := by decide, hc1 := Block82432.hc11058423, hpExp := Block82432.hpExp1058423, ht := by decide },
  { original := ⟨82701, by norm_num⟩, p := 1058443, hp := Block82432.hp1058443, r := 92179, t := 473339, hrt := by decide, hc1 := Block82432.hc11058443, hpExp := Block82432.hpExp1058443, ht := by decide },
  { original := ⟨82702, by norm_num⟩, p := 1058443, hp := Block82432.hp1058443, r := 875080, t := 311213, hrt := by decide, hc1 := Block82432.hc11058443, hpExp := Block82432.hpExp1058443, ht := by decide },
  { original := ⟨82703, by norm_num⟩, p := 1058443, hp := Block82432.hp1058443, r := 1014177, t := 273891, hrt := by decide, hc1 := Block82432.hc11058443, hpExp := Block82432.hpExp1058443, ht := by decide },
  { original := ⟨82704, by norm_num⟩, p := 1058479, hp := Block82432.hp1058479, r := 390784, t := 434271, hrt := by decide, hc1 := Block82432.hc11058479, hpExp := Block82432.hpExp1058479, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime82432 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert82432 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert82432_original : CertSeq 82432 cert82432 := by intro i; fin_cases i <;> rfl

theorem cert82432_rawRoot (i : Fin 256) : rawEval (cert82432 i).p (cert82432 i).r = 0 := by
  exact cert_rawRoot (cert82432 i)

@[simp] theorem prime82432_absNorm (i : Fin 256) :
    (prime82432 i).asIdeal.absNorm = (cert82432 i).p := by
  simp [prime82432]

@[simp] theorem prime82432_inertiaDeg (i : Fin 256) :
    (prime82432 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime82432]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert82432_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert82432_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82432_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82432_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
