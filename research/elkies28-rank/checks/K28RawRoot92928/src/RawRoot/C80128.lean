import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block80128
theorem hp1023367 : Nat.Prime 1023367 := by norm_num
theorem hc11023367 : (K28Cubic.c1 : ZMod 1023367) ≠ 0 := by decide
theorem hpExp1023367 : ¬ 1023367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023389 : Nat.Prime 1023389 := by norm_num
theorem hc11023389 : (K28Cubic.c1 : ZMod 1023389) ≠ 0 := by decide
theorem hpExp1023389 : ¬ 1023389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023391 : Nat.Prime 1023391 := by norm_num
theorem hc11023391 : (K28Cubic.c1 : ZMod 1023391) ≠ 0 := by decide
theorem hpExp1023391 : ¬ 1023391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023409 : Nat.Prime 1023409 := by norm_num
theorem hc11023409 : (K28Cubic.c1 : ZMod 1023409) ≠ 0 := by decide
theorem hpExp1023409 : ¬ 1023409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023413 : Nat.Prime 1023413 := by norm_num
theorem hc11023413 : (K28Cubic.c1 : ZMod 1023413) ≠ 0 := by decide
theorem hpExp1023413 : ¬ 1023413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023419 : Nat.Prime 1023419 := by norm_num
theorem hc11023419 : (K28Cubic.c1 : ZMod 1023419) ≠ 0 := by decide
theorem hpExp1023419 : ¬ 1023419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023467 : Nat.Prime 1023467 := by norm_num
theorem hc11023467 : (K28Cubic.c1 : ZMod 1023467) ≠ 0 := by decide
theorem hpExp1023467 : ¬ 1023467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023487 : Nat.Prime 1023487 := by norm_num
theorem hc11023487 : (K28Cubic.c1 : ZMod 1023487) ≠ 0 := by decide
theorem hpExp1023487 : ¬ 1023487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023499 : Nat.Prime 1023499 := by norm_num
theorem hc11023499 : (K28Cubic.c1 : ZMod 1023499) ≠ 0 := by decide
theorem hpExp1023499 : ¬ 1023499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023557 : Nat.Prime 1023557 := by norm_num
theorem hc11023557 : (K28Cubic.c1 : ZMod 1023557) ≠ 0 := by decide
theorem hpExp1023557 : ¬ 1023557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023571 : Nat.Prime 1023571 := by norm_num
theorem hc11023571 : (K28Cubic.c1 : ZMod 1023571) ≠ 0 := by decide
theorem hpExp1023571 : ¬ 1023571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023653 : Nat.Prime 1023653 := by norm_num
theorem hc11023653 : (K28Cubic.c1 : ZMod 1023653) ≠ 0 := by decide
theorem hpExp1023653 : ¬ 1023653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023697 : Nat.Prime 1023697 := by norm_num
theorem hc11023697 : (K28Cubic.c1 : ZMod 1023697) ≠ 0 := by decide
theorem hpExp1023697 : ¬ 1023697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023731 : Nat.Prime 1023731 := by norm_num
theorem hc11023731 : (K28Cubic.c1 : ZMod 1023731) ≠ 0 := by decide
theorem hpExp1023731 : ¬ 1023731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023733 : Nat.Prime 1023733 := by norm_num
theorem hc11023733 : (K28Cubic.c1 : ZMod 1023733) ≠ 0 := by decide
theorem hpExp1023733 : ¬ 1023733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023751 : Nat.Prime 1023751 := by norm_num
theorem hc11023751 : (K28Cubic.c1 : ZMod 1023751) ≠ 0 := by decide
theorem hpExp1023751 : ¬ 1023751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023769 : Nat.Prime 1023769 := by norm_num
theorem hc11023769 : (K28Cubic.c1 : ZMod 1023769) ≠ 0 := by decide
theorem hpExp1023769 : ¬ 1023769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023833 : Nat.Prime 1023833 := by norm_num
theorem hc11023833 : (K28Cubic.c1 : ZMod 1023833) ≠ 0 := by decide
theorem hpExp1023833 : ¬ 1023833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023851 : Nat.Prime 1023851 := by norm_num
theorem hc11023851 : (K28Cubic.c1 : ZMod 1023851) ≠ 0 := by decide
theorem hpExp1023851 : ¬ 1023851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023871 : Nat.Prime 1023871 := by norm_num
theorem hc11023871 : (K28Cubic.c1 : ZMod 1023871) ≠ 0 := by decide
theorem hpExp1023871 : ¬ 1023871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023941 : Nat.Prime 1023941 := by norm_num
theorem hc11023941 : (K28Cubic.c1 : ZMod 1023941) ≠ 0 := by decide
theorem hpExp1023941 : ¬ 1023941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023943 : Nat.Prime 1023943 := by norm_num
theorem hc11023943 : (K28Cubic.c1 : ZMod 1023943) ≠ 0 := by decide
theorem hpExp1023943 : ¬ 1023943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023949 : Nat.Prime 1023949 := by norm_num
theorem hc11023949 : (K28Cubic.c1 : ZMod 1023949) ≠ 0 := by decide
theorem hpExp1023949 : ¬ 1023949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023973 : Nat.Prime 1023973 := by norm_num
theorem hc11023973 : (K28Cubic.c1 : ZMod 1023973) ≠ 0 := by decide
theorem hpExp1023973 : ¬ 1023973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1023977 : Nat.Prime 1023977 := by norm_num
theorem hc11023977 : (K28Cubic.c1 : ZMod 1023977) ≠ 0 := by decide
theorem hpExp1023977 : ¬ 1023977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1023977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024021 : Nat.Prime 1024021 := by norm_num
theorem hc11024021 : (K28Cubic.c1 : ZMod 1024021) ≠ 0 := by decide
theorem hpExp1024021 : ¬ 1024021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024031 : Nat.Prime 1024031 := by norm_num
theorem hc11024031 : (K28Cubic.c1 : ZMod 1024031) ≠ 0 := by decide
theorem hpExp1024031 : ¬ 1024031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024061 : Nat.Prime 1024061 := by norm_num
theorem hc11024061 : (K28Cubic.c1 : ZMod 1024061) ≠ 0 := by decide
theorem hpExp1024061 : ¬ 1024061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024073 : Nat.Prime 1024073 := by norm_num
theorem hc11024073 : (K28Cubic.c1 : ZMod 1024073) ≠ 0 := by decide
theorem hpExp1024073 : ¬ 1024073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024087 : Nat.Prime 1024087 := by norm_num
theorem hc11024087 : (K28Cubic.c1 : ZMod 1024087) ≠ 0 := by decide
theorem hpExp1024087 : ¬ 1024087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024099 : Nat.Prime 1024099 := by norm_num
theorem hc11024099 : (K28Cubic.c1 : ZMod 1024099) ≠ 0 := by decide
theorem hpExp1024099 : ¬ 1024099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024103 : Nat.Prime 1024103 := by norm_num
theorem hc11024103 : (K28Cubic.c1 : ZMod 1024103) ≠ 0 := by decide
theorem hpExp1024103 : ¬ 1024103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024151 : Nat.Prime 1024151 := by norm_num
theorem hc11024151 : (K28Cubic.c1 : ZMod 1024151) ≠ 0 := by decide
theorem hpExp1024151 : ¬ 1024151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024159 : Nat.Prime 1024159 := by norm_num
theorem hc11024159 : (K28Cubic.c1 : ZMod 1024159) ≠ 0 := by decide
theorem hpExp1024159 : ¬ 1024159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024171 : Nat.Prime 1024171 := by norm_num
theorem hc11024171 : (K28Cubic.c1 : ZMod 1024171) ≠ 0 := by decide
theorem hpExp1024171 : ¬ 1024171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024183 : Nat.Prime 1024183 := by norm_num
theorem hc11024183 : (K28Cubic.c1 : ZMod 1024183) ≠ 0 := by decide
theorem hpExp1024183 : ¬ 1024183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024189 : Nat.Prime 1024189 := by norm_num
theorem hc11024189 : (K28Cubic.c1 : ZMod 1024189) ≠ 0 := by decide
theorem hpExp1024189 : ¬ 1024189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024249 : Nat.Prime 1024249 := by norm_num
theorem hc11024249 : (K28Cubic.c1 : ZMod 1024249) ≠ 0 := by decide
theorem hpExp1024249 : ¬ 1024249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024277 : Nat.Prime 1024277 := by norm_num
theorem hc11024277 : (K28Cubic.c1 : ZMod 1024277) ≠ 0 := by decide
theorem hpExp1024277 : ¬ 1024277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024313 : Nat.Prime 1024313 := by norm_num
theorem hc11024313 : (K28Cubic.c1 : ZMod 1024313) ≠ 0 := by decide
theorem hpExp1024313 : ¬ 1024313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024319 : Nat.Prime 1024319 := by norm_num
theorem hc11024319 : (K28Cubic.c1 : ZMod 1024319) ≠ 0 := by decide
theorem hpExp1024319 : ¬ 1024319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024327 : Nat.Prime 1024327 := by norm_num
theorem hc11024327 : (K28Cubic.c1 : ZMod 1024327) ≠ 0 := by decide
theorem hpExp1024327 : ¬ 1024327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024379 : Nat.Prime 1024379 := by norm_num
theorem hc11024379 : (K28Cubic.c1 : ZMod 1024379) ≠ 0 := by decide
theorem hpExp1024379 : ¬ 1024379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024391 : Nat.Prime 1024391 := by norm_num
theorem hc11024391 : (K28Cubic.c1 : ZMod 1024391) ≠ 0 := by decide
theorem hpExp1024391 : ¬ 1024391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024399 : Nat.Prime 1024399 := by norm_num
theorem hc11024399 : (K28Cubic.c1 : ZMod 1024399) ≠ 0 := by decide
theorem hpExp1024399 : ¬ 1024399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024411 : Nat.Prime 1024411 := by norm_num
theorem hc11024411 : (K28Cubic.c1 : ZMod 1024411) ≠ 0 := by decide
theorem hpExp1024411 : ¬ 1024411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024433 : Nat.Prime 1024433 := by norm_num
theorem hc11024433 : (K28Cubic.c1 : ZMod 1024433) ≠ 0 := by decide
theorem hpExp1024433 : ¬ 1024433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024477 : Nat.Prime 1024477 := by norm_num
theorem hc11024477 : (K28Cubic.c1 : ZMod 1024477) ≠ 0 := by decide
theorem hpExp1024477 : ¬ 1024477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024523 : Nat.Prime 1024523 := by norm_num
theorem hc11024523 : (K28Cubic.c1 : ZMod 1024523) ≠ 0 := by decide
theorem hpExp1024523 : ¬ 1024523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024547 : Nat.Prime 1024547 := by norm_num
theorem hc11024547 : (K28Cubic.c1 : ZMod 1024547) ≠ 0 := by decide
theorem hpExp1024547 : ¬ 1024547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024559 : Nat.Prime 1024559 := by norm_num
theorem hc11024559 : (K28Cubic.c1 : ZMod 1024559) ≠ 0 := by decide
theorem hpExp1024559 : ¬ 1024559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024577 : Nat.Prime 1024577 := by norm_num
theorem hc11024577 : (K28Cubic.c1 : ZMod 1024577) ≠ 0 := by decide
theorem hpExp1024577 : ¬ 1024577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024579 : Nat.Prime 1024579 := by norm_num
theorem hc11024579 : (K28Cubic.c1 : ZMod 1024579) ≠ 0 := by decide
theorem hpExp1024579 : ¬ 1024579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024589 : Nat.Prime 1024589 := by norm_num
theorem hc11024589 : (K28Cubic.c1 : ZMod 1024589) ≠ 0 := by decide
theorem hpExp1024589 : ¬ 1024589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024609 : Nat.Prime 1024609 := by norm_num
theorem hc11024609 : (K28Cubic.c1 : ZMod 1024609) ≠ 0 := by decide
theorem hpExp1024609 : ¬ 1024609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024663 : Nat.Prime 1024663 := by norm_num
theorem hc11024663 : (K28Cubic.c1 : ZMod 1024663) ≠ 0 := by decide
theorem hpExp1024663 : ¬ 1024663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024669 : Nat.Prime 1024669 := by norm_num
theorem hc11024669 : (K28Cubic.c1 : ZMod 1024669) ≠ 0 := by decide
theorem hpExp1024669 : ¬ 1024669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024697 : Nat.Prime 1024697 := by norm_num
theorem hc11024697 : (K28Cubic.c1 : ZMod 1024697) ≠ 0 := by decide
theorem hpExp1024697 : ¬ 1024697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024703 : Nat.Prime 1024703 := by norm_num
theorem hc11024703 : (K28Cubic.c1 : ZMod 1024703) ≠ 0 := by decide
theorem hpExp1024703 : ¬ 1024703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024711 : Nat.Prime 1024711 := by norm_num
theorem hc11024711 : (K28Cubic.c1 : ZMod 1024711) ≠ 0 := by decide
theorem hpExp1024711 : ¬ 1024711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024729 : Nat.Prime 1024729 := by norm_num
theorem hc11024729 : (K28Cubic.c1 : ZMod 1024729) ≠ 0 := by decide
theorem hpExp1024729 : ¬ 1024729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024757 : Nat.Prime 1024757 := by norm_num
theorem hc11024757 : (K28Cubic.c1 : ZMod 1024757) ≠ 0 := by decide
theorem hpExp1024757 : ¬ 1024757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024783 : Nat.Prime 1024783 := by norm_num
theorem hc11024783 : (K28Cubic.c1 : ZMod 1024783) ≠ 0 := by decide
theorem hpExp1024783 : ¬ 1024783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024799 : Nat.Prime 1024799 := by norm_num
theorem hc11024799 : (K28Cubic.c1 : ZMod 1024799) ≠ 0 := by decide
theorem hpExp1024799 : ¬ 1024799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024823 : Nat.Prime 1024823 := by norm_num
theorem hc11024823 : (K28Cubic.c1 : ZMod 1024823) ≠ 0 := by decide
theorem hpExp1024823 : ¬ 1024823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024843 : Nat.Prime 1024843 := by norm_num
theorem hc11024843 : (K28Cubic.c1 : ZMod 1024843) ≠ 0 := by decide
theorem hpExp1024843 : ¬ 1024843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024853 : Nat.Prime 1024853 := by norm_num
theorem hc11024853 : (K28Cubic.c1 : ZMod 1024853) ≠ 0 := by decide
theorem hpExp1024853 : ¬ 1024853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024871 : Nat.Prime 1024871 := by norm_num
theorem hc11024871 : (K28Cubic.c1 : ZMod 1024871) ≠ 0 := by decide
theorem hpExp1024871 : ¬ 1024871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024883 : Nat.Prime 1024883 := by norm_num
theorem hc11024883 : (K28Cubic.c1 : ZMod 1024883) ≠ 0 := by decide
theorem hpExp1024883 : ¬ 1024883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024901 : Nat.Prime 1024901 := by norm_num
theorem hc11024901 : (K28Cubic.c1 : ZMod 1024901) ≠ 0 := by decide
theorem hpExp1024901 : ¬ 1024901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024921 : Nat.Prime 1024921 := by norm_num
theorem hc11024921 : (K28Cubic.c1 : ZMod 1024921) ≠ 0 := by decide
theorem hpExp1024921 : ¬ 1024921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024931 : Nat.Prime 1024931 := by norm_num
theorem hc11024931 : (K28Cubic.c1 : ZMod 1024931) ≠ 0 := by decide
theorem hpExp1024931 : ¬ 1024931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024943 : Nat.Prime 1024943 := by norm_num
theorem hc11024943 : (K28Cubic.c1 : ZMod 1024943) ≠ 0 := by decide
theorem hpExp1024943 : ¬ 1024943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024951 : Nat.Prime 1024951 := by norm_num
theorem hc11024951 : (K28Cubic.c1 : ZMod 1024951) ≠ 0 := by decide
theorem hpExp1024951 : ¬ 1024951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024963 : Nat.Prime 1024963 := by norm_num
theorem hc11024963 : (K28Cubic.c1 : ZMod 1024963) ≠ 0 := by decide
theorem hpExp1024963 : ¬ 1024963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1024987 : Nat.Prime 1024987 := by norm_num
theorem hc11024987 : (K28Cubic.c1 : ZMod 1024987) ≠ 0 := by decide
theorem hpExp1024987 : ¬ 1024987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1024987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025009 : Nat.Prime 1025009 := by norm_num
theorem hc11025009 : (K28Cubic.c1 : ZMod 1025009) ≠ 0 := by decide
theorem hpExp1025009 : ¬ 1025009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025021 : Nat.Prime 1025021 := by norm_num
theorem hc11025021 : (K28Cubic.c1 : ZMod 1025021) ≠ 0 := by decide
theorem hpExp1025021 : ¬ 1025021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025047 : Nat.Prime 1025047 := by norm_num
theorem hc11025047 : (K28Cubic.c1 : ZMod 1025047) ≠ 0 := by decide
theorem hpExp1025047 : ¬ 1025047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025093 : Nat.Prime 1025093 := by norm_num
theorem hc11025093 : (K28Cubic.c1 : ZMod 1025093) ≠ 0 := by decide
theorem hpExp1025093 : ¬ 1025093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025099 : Nat.Prime 1025099 := by norm_num
theorem hc11025099 : (K28Cubic.c1 : ZMod 1025099) ≠ 0 := by decide
theorem hpExp1025099 : ¬ 1025099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025113 : Nat.Prime 1025113 := by norm_num
theorem hc11025113 : (K28Cubic.c1 : ZMod 1025113) ≠ 0 := by decide
theorem hpExp1025113 : ¬ 1025113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025119 : Nat.Prime 1025119 := by norm_num
theorem hc11025119 : (K28Cubic.c1 : ZMod 1025119) ≠ 0 := by decide
theorem hpExp1025119 : ¬ 1025119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025137 : Nat.Prime 1025137 := by norm_num
theorem hc11025137 : (K28Cubic.c1 : ZMod 1025137) ≠ 0 := by decide
theorem hpExp1025137 : ¬ 1025137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025147 : Nat.Prime 1025147 := by norm_num
theorem hc11025147 : (K28Cubic.c1 : ZMod 1025147) ≠ 0 := by decide
theorem hpExp1025147 : ¬ 1025147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025149 : Nat.Prime 1025149 := by norm_num
theorem hc11025149 : (K28Cubic.c1 : ZMod 1025149) ≠ 0 := by decide
theorem hpExp1025149 : ¬ 1025149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025197 : Nat.Prime 1025197 := by norm_num
theorem hc11025197 : (K28Cubic.c1 : ZMod 1025197) ≠ 0 := by decide
theorem hpExp1025197 : ¬ 1025197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025203 : Nat.Prime 1025203 := by norm_num
theorem hc11025203 : (K28Cubic.c1 : ZMod 1025203) ≠ 0 := by decide
theorem hpExp1025203 : ¬ 1025203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025209 : Nat.Prime 1025209 := by norm_num
theorem hc11025209 : (K28Cubic.c1 : ZMod 1025209) ≠ 0 := by decide
theorem hpExp1025209 : ¬ 1025209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025239 : Nat.Prime 1025239 := by norm_num
theorem hc11025239 : (K28Cubic.c1 : ZMod 1025239) ≠ 0 := by decide
theorem hpExp1025239 : ¬ 1025239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025261 : Nat.Prime 1025261 := by norm_num
theorem hc11025261 : (K28Cubic.c1 : ZMod 1025261) ≠ 0 := by decide
theorem hpExp1025261 : ¬ 1025261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025267 : Nat.Prime 1025267 := by norm_num
theorem hc11025267 : (K28Cubic.c1 : ZMod 1025267) ≠ 0 := by decide
theorem hpExp1025267 : ¬ 1025267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025273 : Nat.Prime 1025273 := by norm_num
theorem hc11025273 : (K28Cubic.c1 : ZMod 1025273) ≠ 0 := by decide
theorem hpExp1025273 : ¬ 1025273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025281 : Nat.Prime 1025281 := by norm_num
theorem hc11025281 : (K28Cubic.c1 : ZMod 1025281) ≠ 0 := by decide
theorem hpExp1025281 : ¬ 1025281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025303 : Nat.Prime 1025303 := by norm_num
theorem hc11025303 : (K28Cubic.c1 : ZMod 1025303) ≠ 0 := by decide
theorem hpExp1025303 : ¬ 1025303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025333 : Nat.Prime 1025333 := by norm_num
theorem hc11025333 : (K28Cubic.c1 : ZMod 1025333) ≠ 0 := by decide
theorem hpExp1025333 : ¬ 1025333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025347 : Nat.Prime 1025347 := by norm_num
theorem hc11025347 : (K28Cubic.c1 : ZMod 1025347) ≠ 0 := by decide
theorem hpExp1025347 : ¬ 1025347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025351 : Nat.Prime 1025351 := by norm_num
theorem hc11025351 : (K28Cubic.c1 : ZMod 1025351) ≠ 0 := by decide
theorem hpExp1025351 : ¬ 1025351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025383 : Nat.Prime 1025383 := by norm_num
theorem hc11025383 : (K28Cubic.c1 : ZMod 1025383) ≠ 0 := by decide
theorem hpExp1025383 : ¬ 1025383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025407 : Nat.Prime 1025407 := by norm_num
theorem hc11025407 : (K28Cubic.c1 : ZMod 1025407) ≠ 0 := by decide
theorem hpExp1025407 : ¬ 1025407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025419 : Nat.Prime 1025419 := by norm_num
theorem hc11025419 : (K28Cubic.c1 : ZMod 1025419) ≠ 0 := by decide
theorem hpExp1025419 : ¬ 1025419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025443 : Nat.Prime 1025443 := by norm_num
theorem hc11025443 : (K28Cubic.c1 : ZMod 1025443) ≠ 0 := by decide
theorem hpExp1025443 : ¬ 1025443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025459 : Nat.Prime 1025459 := by norm_num
theorem hc11025459 : (K28Cubic.c1 : ZMod 1025459) ≠ 0 := by decide
theorem hpExp1025459 : ¬ 1025459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025477 : Nat.Prime 1025477 := by norm_num
theorem hc11025477 : (K28Cubic.c1 : ZMod 1025477) ≠ 0 := by decide
theorem hpExp1025477 : ¬ 1025477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025483 : Nat.Prime 1025483 := by norm_num
theorem hc11025483 : (K28Cubic.c1 : ZMod 1025483) ≠ 0 := by decide
theorem hpExp1025483 : ¬ 1025483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025503 : Nat.Prime 1025503 := by norm_num
theorem hc11025503 : (K28Cubic.c1 : ZMod 1025503) ≠ 0 := by decide
theorem hpExp1025503 : ¬ 1025503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025509 : Nat.Prime 1025509 := by norm_num
theorem hc11025509 : (K28Cubic.c1 : ZMod 1025509) ≠ 0 := by decide
theorem hpExp1025509 : ¬ 1025509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025543 : Nat.Prime 1025543 := by norm_num
theorem hc11025543 : (K28Cubic.c1 : ZMod 1025543) ≠ 0 := by decide
theorem hpExp1025543 : ¬ 1025543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025561 : Nat.Prime 1025561 := by norm_num
theorem hc11025561 : (K28Cubic.c1 : ZMod 1025561) ≠ 0 := by decide
theorem hpExp1025561 : ¬ 1025561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025579 : Nat.Prime 1025579 := by norm_num
theorem hc11025579 : (K28Cubic.c1 : ZMod 1025579) ≠ 0 := by decide
theorem hpExp1025579 : ¬ 1025579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025611 : Nat.Prime 1025611 := by norm_num
theorem hc11025611 : (K28Cubic.c1 : ZMod 1025611) ≠ 0 := by decide
theorem hpExp1025611 : ¬ 1025611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025623 : Nat.Prime 1025623 := by norm_num
theorem hc11025623 : (K28Cubic.c1 : ZMod 1025623) ≠ 0 := by decide
theorem hpExp1025623 : ¬ 1025623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025653 : Nat.Prime 1025653 := by norm_num
theorem hc11025653 : (K28Cubic.c1 : ZMod 1025653) ≠ 0 := by decide
theorem hpExp1025653 : ¬ 1025653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025659 : Nat.Prime 1025659 := by norm_num
theorem hc11025659 : (K28Cubic.c1 : ZMod 1025659) ≠ 0 := by decide
theorem hpExp1025659 : ¬ 1025659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025693 : Nat.Prime 1025693 := by norm_num
theorem hc11025693 : (K28Cubic.c1 : ZMod 1025693) ≠ 0 := by decide
theorem hpExp1025693 : ¬ 1025693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025741 : Nat.Prime 1025741 := by norm_num
theorem hc11025741 : (K28Cubic.c1 : ZMod 1025741) ≠ 0 := by decide
theorem hpExp1025741 : ¬ 1025741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025789 : Nat.Prime 1025789 := by norm_num
theorem hc11025789 : (K28Cubic.c1 : ZMod 1025789) ≠ 0 := by decide
theorem hpExp1025789 : ¬ 1025789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025807 : Nat.Prime 1025807 := by norm_num
theorem hc11025807 : (K28Cubic.c1 : ZMod 1025807) ≠ 0 := by decide
theorem hpExp1025807 : ¬ 1025807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025839 : Nat.Prime 1025839 := by norm_num
theorem hc11025839 : (K28Cubic.c1 : ZMod 1025839) ≠ 0 := by decide
theorem hpExp1025839 : ¬ 1025839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025873 : Nat.Prime 1025873 := by norm_num
theorem hc11025873 : (K28Cubic.c1 : ZMod 1025873) ≠ 0 := by decide
theorem hpExp1025873 : ¬ 1025873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025891 : Nat.Prime 1025891 := by norm_num
theorem hc11025891 : (K28Cubic.c1 : ZMod 1025891) ≠ 0 := by decide
theorem hpExp1025891 : ¬ 1025891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025897 : Nat.Prime 1025897 := by norm_num
theorem hc11025897 : (K28Cubic.c1 : ZMod 1025897) ≠ 0 := by decide
theorem hpExp1025897 : ¬ 1025897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025909 : Nat.Prime 1025909 := by norm_num
theorem hc11025909 : (K28Cubic.c1 : ZMod 1025909) ≠ 0 := by decide
theorem hpExp1025909 : ¬ 1025909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025911 : Nat.Prime 1025911 := by norm_num
theorem hc11025911 : (K28Cubic.c1 : ZMod 1025911) ≠ 0 := by decide
theorem hpExp1025911 : ¬ 1025911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025929 : Nat.Prime 1025929 := by norm_num
theorem hc11025929 : (K28Cubic.c1 : ZMod 1025929) ≠ 0 := by decide
theorem hpExp1025929 : ¬ 1025929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025939 : Nat.Prime 1025939 := by norm_num
theorem hc11025939 : (K28Cubic.c1 : ZMod 1025939) ≠ 0 := by decide
theorem hpExp1025939 : ¬ 1025939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1025957 : Nat.Prime 1025957 := by norm_num
theorem hc11025957 : (K28Cubic.c1 : ZMod 1025957) ≠ 0 := by decide
theorem hpExp1025957 : ¬ 1025957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1025957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026029 : Nat.Prime 1026029 := by norm_num
theorem hc11026029 : (K28Cubic.c1 : ZMod 1026029) ≠ 0 := by decide
theorem hpExp1026029 : ¬ 1026029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026031 : Nat.Prime 1026031 := by norm_num
theorem hc11026031 : (K28Cubic.c1 : ZMod 1026031) ≠ 0 := by decide
theorem hpExp1026031 : ¬ 1026031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026041 : Nat.Prime 1026041 := by norm_num
theorem hc11026041 : (K28Cubic.c1 : ZMod 1026041) ≠ 0 := by decide
theorem hpExp1026041 : ¬ 1026041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026043 : Nat.Prime 1026043 := by norm_num
theorem hc11026043 : (K28Cubic.c1 : ZMod 1026043) ≠ 0 := by decide
theorem hpExp1026043 : ¬ 1026043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026061 : Nat.Prime 1026061 := by norm_num
theorem hc11026061 : (K28Cubic.c1 : ZMod 1026061) ≠ 0 := by decide
theorem hpExp1026061 : ¬ 1026061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026073 : Nat.Prime 1026073 := by norm_num
theorem hc11026073 : (K28Cubic.c1 : ZMod 1026073) ≠ 0 := by decide
theorem hpExp1026073 : ¬ 1026073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026101 : Nat.Prime 1026101 := by norm_num
theorem hc11026101 : (K28Cubic.c1 : ZMod 1026101) ≠ 0 := by decide
theorem hpExp1026101 : ¬ 1026101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026143 : Nat.Prime 1026143 := by norm_num
theorem hc11026143 : (K28Cubic.c1 : ZMod 1026143) ≠ 0 := by decide
theorem hpExp1026143 : ¬ 1026143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026197 : Nat.Prime 1026197 := by norm_num
theorem hc11026197 : (K28Cubic.c1 : ZMod 1026197) ≠ 0 := by decide
theorem hpExp1026197 : ¬ 1026197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026199 : Nat.Prime 1026199 := by norm_num
theorem hc11026199 : (K28Cubic.c1 : ZMod 1026199) ≠ 0 := by decide
theorem hpExp1026199 : ¬ 1026199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026217 : Nat.Prime 1026217 := by norm_num
theorem hc11026217 : (K28Cubic.c1 : ZMod 1026217) ≠ 0 := by decide
theorem hpExp1026217 : ¬ 1026217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026229 : Nat.Prime 1026229 := by norm_num
theorem hc11026229 : (K28Cubic.c1 : ZMod 1026229) ≠ 0 := by decide
theorem hpExp1026229 : ¬ 1026229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026251 : Nat.Prime 1026251 := by norm_num
theorem hc11026251 : (K28Cubic.c1 : ZMod 1026251) ≠ 0 := by decide
theorem hpExp1026251 : ¬ 1026251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026253 : Nat.Prime 1026253 := by norm_num
theorem hc11026253 : (K28Cubic.c1 : ZMod 1026253) ≠ 0 := by decide
theorem hpExp1026253 : ¬ 1026253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026257 : Nat.Prime 1026257 := by norm_num
theorem hc11026257 : (K28Cubic.c1 : ZMod 1026257) ≠ 0 := by decide
theorem hpExp1026257 : ¬ 1026257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026293 : Nat.Prime 1026293 := by norm_num
theorem hc11026293 : (K28Cubic.c1 : ZMod 1026293) ≠ 0 := by decide
theorem hpExp1026293 : ¬ 1026293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026299 : Nat.Prime 1026299 := by norm_num
theorem hc11026299 : (K28Cubic.c1 : ZMod 1026299) ≠ 0 := by decide
theorem hpExp1026299 : ¬ 1026299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026313 : Nat.Prime 1026313 := by norm_num
theorem hc11026313 : (K28Cubic.c1 : ZMod 1026313) ≠ 0 := by decide
theorem hpExp1026313 : ¬ 1026313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026371 : Nat.Prime 1026371 := by norm_num
theorem hc11026371 : (K28Cubic.c1 : ZMod 1026371) ≠ 0 := by decide
theorem hpExp1026371 : ¬ 1026371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026401 : Nat.Prime 1026401 := by norm_num
theorem hc11026401 : (K28Cubic.c1 : ZMod 1026401) ≠ 0 := by decide
theorem hpExp1026401 : ¬ 1026401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026407 : Nat.Prime 1026407 := by norm_num
theorem hc11026407 : (K28Cubic.c1 : ZMod 1026407) ≠ 0 := by decide
theorem hpExp1026407 : ¬ 1026407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026427 : Nat.Prime 1026427 := by norm_num
theorem hc11026427 : (K28Cubic.c1 : ZMod 1026427) ≠ 0 := by decide
theorem hpExp1026427 : ¬ 1026427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026439 : Nat.Prime 1026439 := by norm_num
theorem hc11026439 : (K28Cubic.c1 : ZMod 1026439) ≠ 0 := by decide
theorem hpExp1026439 : ¬ 1026439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026457 : Nat.Prime 1026457 := by norm_num
theorem hc11026457 : (K28Cubic.c1 : ZMod 1026457) ≠ 0 := by decide
theorem hpExp1026457 : ¬ 1026457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026479 : Nat.Prime 1026479 := by norm_num
theorem hc11026479 : (K28Cubic.c1 : ZMod 1026479) ≠ 0 := by decide
theorem hpExp1026479 : ¬ 1026479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026481 : Nat.Prime 1026481 := by norm_num
theorem hc11026481 : (K28Cubic.c1 : ZMod 1026481) ≠ 0 := by decide
theorem hpExp1026481 : ¬ 1026481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026521 : Nat.Prime 1026521 := by norm_num
theorem hc11026521 : (K28Cubic.c1 : ZMod 1026521) ≠ 0 := by decide
theorem hpExp1026521 : ¬ 1026521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026563 : Nat.Prime 1026563 := by norm_num
theorem hc11026563 : (K28Cubic.c1 : ZMod 1026563) ≠ 0 := by decide
theorem hpExp1026563 : ¬ 1026563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026581 : Nat.Prime 1026581 := by norm_num
theorem hc11026581 : (K28Cubic.c1 : ZMod 1026581) ≠ 0 := by decide
theorem hpExp1026581 : ¬ 1026581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026583 : Nat.Prime 1026583 := by norm_num
theorem hc11026583 : (K28Cubic.c1 : ZMod 1026583) ≠ 0 := by decide
theorem hpExp1026583 : ¬ 1026583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026587 : Nat.Prime 1026587 := by norm_num
theorem hc11026587 : (K28Cubic.c1 : ZMod 1026587) ≠ 0 := by decide
theorem hpExp1026587 : ¬ 1026587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026673 : Nat.Prime 1026673 := by norm_num
theorem hc11026673 : (K28Cubic.c1 : ZMod 1026673) ≠ 0 := by decide
theorem hpExp1026673 : ¬ 1026673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026677 : Nat.Prime 1026677 := by norm_num
theorem hc11026677 : (K28Cubic.c1 : ZMod 1026677) ≠ 0 := by decide
theorem hpExp1026677 : ¬ 1026677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026679 : Nat.Prime 1026679 := by norm_num
theorem hc11026679 : (K28Cubic.c1 : ZMod 1026679) ≠ 0 := by decide
theorem hpExp1026679 : ¬ 1026679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026709 : Nat.Prime 1026709 := by norm_num
theorem hc11026709 : (K28Cubic.c1 : ZMod 1026709) ≠ 0 := by decide
theorem hpExp1026709 : ¬ 1026709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026733 : Nat.Prime 1026733 := by norm_num
theorem hc11026733 : (K28Cubic.c1 : ZMod 1026733) ≠ 0 := by decide
theorem hpExp1026733 : ¬ 1026733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026757 : Nat.Prime 1026757 := by norm_num
theorem hc11026757 : (K28Cubic.c1 : ZMod 1026757) ≠ 0 := by decide
theorem hpExp1026757 : ¬ 1026757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026761 : Nat.Prime 1026761 := by norm_num
theorem hc11026761 : (K28Cubic.c1 : ZMod 1026761) ≠ 0 := by decide
theorem hpExp1026761 : ¬ 1026761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026791 : Nat.Prime 1026791 := by norm_num
theorem hc11026791 : (K28Cubic.c1 : ZMod 1026791) ≠ 0 := by decide
theorem hpExp1026791 : ¬ 1026791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026799 : Nat.Prime 1026799 := by norm_num
theorem hc11026799 : (K28Cubic.c1 : ZMod 1026799) ≠ 0 := by decide
theorem hpExp1026799 : ¬ 1026799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026833 : Nat.Prime 1026833 := by norm_num
theorem hc11026833 : (K28Cubic.c1 : ZMod 1026833) ≠ 0 := by decide
theorem hpExp1026833 : ¬ 1026833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026847 : Nat.Prime 1026847 := by norm_num
theorem hc11026847 : (K28Cubic.c1 : ZMod 1026847) ≠ 0 := by decide
theorem hpExp1026847 : ¬ 1026847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1026853 : Nat.Prime 1026853 := by norm_num
theorem hc11026853 : (K28Cubic.c1 : ZMod 1026853) ≠ 0 := by decide
theorem hpExp1026853 : ¬ 1026853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1026853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block80128

/-- Raw-root certificates 80128 through 80383; original columns are stored explicitly. -/
def cert80128 : Fin 256 → RootCert := ![
  { original := ⟨80145, by norm_num⟩, p := 1023367, hp := Block80128.hp1023367, r := 585360, t := 793908, hrt := by decide, hc1 := Block80128.hc11023367, hpExp := Block80128.hpExp1023367, ht := by decide },
  { original := ⟨80146, by norm_num⟩, p := 1023367, hp := Block80128.hp1023367, r := 854887, t := 142314, hrt := by decide, hc1 := Block80128.hc11023367, hpExp := Block80128.hpExp1023367, ht := by decide },
  { original := ⟨80147, by norm_num⟩, p := 1023367, hp := Block80128.hp1023367, r := 1007459, t := 87145, hrt := by decide, hc1 := Block80128.hc11023367, hpExp := Block80128.hpExp1023367, ht := by decide },
  { original := ⟨80148, by norm_num⟩, p := 1023389, hp := Block80128.hp1023389, r := 756641, t := 798873, hrt := by decide, hc1 := Block80128.hc11023389, hpExp := Block80128.hpExp1023389, ht := by decide },
  { original := ⟨80149, by norm_num⟩, p := 1023391, hp := Block80128.hp1023391, r := 657433, t := 142727, hrt := by decide, hc1 := Block80128.hc11023391, hpExp := Block80128.hpExp1023391, ht := by decide },
  { original := ⟨80150, by norm_num⟩, p := 1023409, hp := Block80128.hp1023409, r := 52342, t := 525683, hrt := by decide, hc1 := Block80128.hc11023409, hpExp := Block80128.hpExp1023409, ht := by decide },
  { original := ⟨80151, by norm_num⟩, p := 1023413, hp := Block80128.hp1023413, r := 375060, t := 224358, hrt := by decide, hc1 := Block80128.hc11023413, hpExp := Block80128.hpExp1023413, ht := by decide },
  { original := ⟨80152, by norm_num⟩, p := 1023419, hp := Block80128.hp1023419, r := 593440, t := 518595, hrt := by decide, hc1 := Block80128.hc11023419, hpExp := Block80128.hpExp1023419, ht := by decide },
  { original := ⟨80153, by norm_num⟩, p := 1023467, hp := Block80128.hp1023467, r := 781114, t := 295382, hrt := by decide, hc1 := Block80128.hc11023467, hpExp := Block80128.hpExp1023467, ht := by decide },
  { original := ⟨80154, by norm_num⟩, p := 1023487, hp := Block80128.hp1023487, r := 216859, t := 18178, hrt := by decide, hc1 := Block80128.hc11023487, hpExp := Block80128.hpExp1023487, ht := by decide },
  { original := ⟨80155, by norm_num⟩, p := 1023499, hp := Block80128.hp1023499, r := 24107, t := 601322, hrt := by decide, hc1 := Block80128.hc11023499, hpExp := Block80128.hpExp1023499, ht := by decide },
  { original := ⟨80156, by norm_num⟩, p := 1023557, hp := Block80128.hp1023557, r := 154648, t := 858462, hrt := by decide, hc1 := Block80128.hc11023557, hpExp := Block80128.hpExp1023557, ht := by decide },
  { original := ⟨80157, by norm_num⟩, p := 1023571, hp := Block80128.hp1023571, r := 802733, t := 515954, hrt := by decide, hc1 := Block80128.hc11023571, hpExp := Block80128.hpExp1023571, ht := by decide },
  { original := ⟨80158, by norm_num⟩, p := 1023653, hp := Block80128.hp1023653, r := 453615, t := 688972, hrt := by decide, hc1 := Block80128.hc11023653, hpExp := Block80128.hpExp1023653, ht := by decide },
  { original := ⟨80159, by norm_num⟩, p := 1023697, hp := Block80128.hp1023697, r := 287326, t := 989270, hrt := by decide, hc1 := Block80128.hc11023697, hpExp := Block80128.hpExp1023697, ht := by decide },
  { original := ⟨80160, by norm_num⟩, p := 1023731, hp := Block80128.hp1023731, r := 355682, t := 332765, hrt := by decide, hc1 := Block80128.hc11023731, hpExp := Block80128.hpExp1023731, ht := by decide },
  { original := ⟨80161, by norm_num⟩, p := 1023731, hp := Block80128.hp1023731, r := 775463, t := 966665, hrt := by decide, hc1 := Block80128.hc11023731, hpExp := Block80128.hpExp1023731, ht := by decide },
  { original := ⟨80162, by norm_num⟩, p := 1023731, hp := Block80128.hp1023731, r := 864016, t := 748032, hrt := by decide, hc1 := Block80128.hc11023731, hpExp := Block80128.hpExp1023731, ht := by decide },
  { original := ⟨80163, by norm_num⟩, p := 1023733, hp := Block80128.hp1023733, r := 685122, t := 600541, hrt := by decide, hc1 := Block80128.hc11023733, hpExp := Block80128.hpExp1023733, ht := by decide },
  { original := ⟨80164, by norm_num⟩, p := 1023751, hp := Block80128.hp1023751, r := 660109, t := 174505, hrt := by decide, hc1 := Block80128.hc11023751, hpExp := Block80128.hpExp1023751, ht := by decide },
  { original := ⟨80165, by norm_num⟩, p := 1023751, hp := Block80128.hp1023751, r := 767239, t := 290062, hrt := by decide, hc1 := Block80128.hc11023751, hpExp := Block80128.hpExp1023751, ht := by decide },
  { original := ⟨80166, by norm_num⟩, p := 1023751, hp := Block80128.hp1023751, r := 1018011, t := 559184, hrt := by decide, hc1 := Block80128.hc11023751, hpExp := Block80128.hpExp1023751, ht := by decide },
  { original := ⟨80167, by norm_num⟩, p := 1023769, hp := Block80128.hp1023769, r := 700852, t := 622017, hrt := by decide, hc1 := Block80128.hc11023769, hpExp := Block80128.hpExp1023769, ht := by decide },
  { original := ⟨80168, by norm_num⟩, p := 1023833, hp := Block80128.hp1023833, r := 638021, t := 241505, hrt := by decide, hc1 := Block80128.hc11023833, hpExp := Block80128.hpExp1023833, ht := by decide },
  { original := ⟨80169, by norm_num⟩, p := 1023851, hp := Block80128.hp1023851, r := 253351, t := 806929, hrt := by decide, hc1 := Block80128.hc11023851, hpExp := Block80128.hpExp1023851, ht := by decide },
  { original := ⟨80170, by norm_num⟩, p := 1023871, hp := Block80128.hp1023871, r := 259635, t := 59687, hrt := by decide, hc1 := Block80128.hc11023871, hpExp := Block80128.hpExp1023871, ht := by decide },
  { original := ⟨80171, by norm_num⟩, p := 1023941, hp := Block80128.hp1023941, r := 7858, t := 541406, hrt := by decide, hc1 := Block80128.hc11023941, hpExp := Block80128.hpExp1023941, ht := by decide },
  { original := ⟨80172, by norm_num⟩, p := 1023943, hp := Block80128.hp1023943, r := 860731, t := 267910, hrt := by decide, hc1 := Block80128.hc11023943, hpExp := Block80128.hpExp1023943, ht := by decide },
  { original := ⟨80173, by norm_num⟩, p := 1023949, hp := Block80128.hp1023949, r := 149327, t := 975880, hrt := by decide, hc1 := Block80128.hc11023949, hpExp := Block80128.hpExp1023949, ht := by decide },
  { original := ⟨80174, by norm_num⟩, p := 1023949, hp := Block80128.hp1023949, r := 173319, t := 730924, hrt := by decide, hc1 := Block80128.hc11023949, hpExp := Block80128.hpExp1023949, ht := by decide },
  { original := ⟨80175, by norm_num⟩, p := 1023949, hp := Block80128.hp1023949, r := 176772, t := 341094, hrt := by decide, hc1 := Block80128.hc11023949, hpExp := Block80128.hpExp1023949, ht := by decide },
  { original := ⟨80176, by norm_num⟩, p := 1023973, hp := Block80128.hp1023973, r := 254838, t := 27503, hrt := by decide, hc1 := Block80128.hc11023973, hpExp := Block80128.hpExp1023973, ht := by decide },
  { original := ⟨80177, by norm_num⟩, p := 1023977, hp := Block80128.hp1023977, r := 225595, t := 109400, hrt := by decide, hc1 := Block80128.hc11023977, hpExp := Block80128.hpExp1023977, ht := by decide },
  { original := ⟨80178, by norm_num⟩, p := 1024021, hp := Block80128.hp1024021, r := 94149, t := 765774, hrt := by decide, hc1 := Block80128.hc11024021, hpExp := Block80128.hpExp1024021, ht := by decide },
  { original := ⟨80179, by norm_num⟩, p := 1024021, hp := Block80128.hp1024021, r := 630787, t := 530111, hrt := by decide, hc1 := Block80128.hc11024021, hpExp := Block80128.hpExp1024021, ht := by decide },
  { original := ⟨80180, by norm_num⟩, p := 1024021, hp := Block80128.hp1024021, r := 813314, t := 752157, hrt := by decide, hc1 := Block80128.hc11024021, hpExp := Block80128.hpExp1024021, ht := by decide },
  { original := ⟨80181, by norm_num⟩, p := 1024031, hp := Block80128.hp1024031, r := 987786, t := 423548, hrt := by decide, hc1 := Block80128.hc11024031, hpExp := Block80128.hpExp1024031, ht := by decide },
  { original := ⟨80182, by norm_num⟩, p := 1024061, hp := Block80128.hp1024061, r := 492349, t := 823984, hrt := by decide, hc1 := Block80128.hc11024061, hpExp := Block80128.hpExp1024061, ht := by decide },
  { original := ⟨80183, by norm_num⟩, p := 1024073, hp := Block80128.hp1024073, r := 397548, t := 768046, hrt := by decide, hc1 := Block80128.hc11024073, hpExp := Block80128.hpExp1024073, ht := by decide },
  { original := ⟨80184, by norm_num⟩, p := 1024087, hp := Block80128.hp1024087, r := 364164, t := 954208, hrt := by decide, hc1 := Block80128.hc11024087, hpExp := Block80128.hpExp1024087, ht := by decide },
  { original := ⟨80185, by norm_num⟩, p := 1024099, hp := Block80128.hp1024099, r := 335229, t := 342909, hrt := by decide, hc1 := Block80128.hc11024099, hpExp := Block80128.hpExp1024099, ht := by decide },
  { original := ⟨80186, by norm_num⟩, p := 1024103, hp := Block80128.hp1024103, r := 62477, t := 739152, hrt := by decide, hc1 := Block80128.hc11024103, hpExp := Block80128.hpExp1024103, ht := by decide },
  { original := ⟨80187, by norm_num⟩, p := 1024103, hp := Block80128.hp1024103, r := 323277, t := 580670, hrt := by decide, hc1 := Block80128.hc11024103, hpExp := Block80128.hpExp1024103, ht := by decide },
  { original := ⟨80188, by norm_num⟩, p := 1024103, hp := Block80128.hp1024103, r := 825764, t := 728384, hrt := by decide, hc1 := Block80128.hc11024103, hpExp := Block80128.hpExp1024103, ht := by decide },
  { original := ⟨80189, by norm_num⟩, p := 1024151, hp := Block80128.hp1024151, r := 557437, t := 98397, hrt := by decide, hc1 := Block80128.hc11024151, hpExp := Block80128.hpExp1024151, ht := by decide },
  { original := ⟨80190, by norm_num⟩, p := 1024159, hp := Block80128.hp1024159, r := 142763, t := 498753, hrt := by decide, hc1 := Block80128.hc11024159, hpExp := Block80128.hpExp1024159, ht := by decide },
  { original := ⟨80191, by norm_num⟩, p := 1024159, hp := Block80128.hp1024159, r := 143338, t := 610875, hrt := by decide, hc1 := Block80128.hc11024159, hpExp := Block80128.hpExp1024159, ht := by decide },
  { original := ⟨80192, by norm_num⟩, p := 1024159, hp := Block80128.hp1024159, r := 972306, t := 938690, hrt := by decide, hc1 := Block80128.hc11024159, hpExp := Block80128.hpExp1024159, ht := by decide },
  { original := ⟨80193, by norm_num⟩, p := 1024171, hp := Block80128.hp1024171, r := 170248, t := 543520, hrt := by decide, hc1 := Block80128.hc11024171, hpExp := Block80128.hpExp1024171, ht := by decide },
  { original := ⟨80194, by norm_num⟩, p := 1024183, hp := Block80128.hp1024183, r := 62363, t := 849188, hrt := by decide, hc1 := Block80128.hc11024183, hpExp := Block80128.hpExp1024183, ht := by decide },
  { original := ⟨80195, by norm_num⟩, p := 1024189, hp := Block80128.hp1024189, r := 471386, t := 623056, hrt := by decide, hc1 := Block80128.hc11024189, hpExp := Block80128.hpExp1024189, ht := by decide },
  { original := ⟨80196, by norm_num⟩, p := 1024249, hp := Block80128.hp1024249, r := 99233, t := 692070, hrt := by decide, hc1 := Block80128.hc11024249, hpExp := Block80128.hpExp1024249, ht := by decide },
  { original := ⟨80197, by norm_num⟩, p := 1024277, hp := Block80128.hp1024277, r := 236222, t := 222021, hrt := by decide, hc1 := Block80128.hc11024277, hpExp := Block80128.hpExp1024277, ht := by decide },
  { original := ⟨80198, by norm_num⟩, p := 1024277, hp := Block80128.hp1024277, r := 327446, t := 748749, hrt := by decide, hc1 := Block80128.hc11024277, hpExp := Block80128.hpExp1024277, ht := by decide },
  { original := ⟨80199, by norm_num⟩, p := 1024277, hp := Block80128.hp1024277, r := 622451, t := 53507, hrt := by decide, hc1 := Block80128.hc11024277, hpExp := Block80128.hpExp1024277, ht := by decide },
  { original := ⟨80200, by norm_num⟩, p := 1024313, hp := Block80128.hp1024313, r := 776062, t := 208008, hrt := by decide, hc1 := Block80128.hc11024313, hpExp := Block80128.hpExp1024313, ht := by decide },
  { original := ⟨80201, by norm_num⟩, p := 1024319, hp := Block80128.hp1024319, r := 462998, t := 933559, hrt := by decide, hc1 := Block80128.hc11024319, hpExp := Block80128.hpExp1024319, ht := by decide },
  { original := ⟨80202, by norm_num⟩, p := 1024327, hp := Block80128.hp1024327, r := 1000477, t := 350568, hrt := by decide, hc1 := Block80128.hc11024327, hpExp := Block80128.hpExp1024327, ht := by decide },
  { original := ⟨80203, by norm_num⟩, p := 1024379, hp := Block80128.hp1024379, r := 975666, t := 540041, hrt := by decide, hc1 := Block80128.hc11024379, hpExp := Block80128.hpExp1024379, ht := by decide },
  { original := ⟨80204, by norm_num⟩, p := 1024391, hp := Block80128.hp1024391, r := 975386, t := 387434, hrt := by decide, hc1 := Block80128.hc11024391, hpExp := Block80128.hpExp1024391, ht := by decide },
  { original := ⟨80205, by norm_num⟩, p := 1024399, hp := Block80128.hp1024399, r := 865833, t := 855214, hrt := by decide, hc1 := Block80128.hc11024399, hpExp := Block80128.hpExp1024399, ht := by decide },
  { original := ⟨80206, by norm_num⟩, p := 1024411, hp := Block80128.hp1024411, r := 815626, t := 1014848, hrt := by decide, hc1 := Block80128.hc11024411, hpExp := Block80128.hpExp1024411, ht := by decide },
  { original := ⟨80207, by norm_num⟩, p := 1024433, hp := Block80128.hp1024433, r := 84022, t := 827453, hrt := by decide, hc1 := Block80128.hc11024433, hpExp := Block80128.hpExp1024433, ht := by decide },
  { original := ⟨80208, by norm_num⟩, p := 1024477, hp := Block80128.hp1024477, r := 264767, t := 643882, hrt := by decide, hc1 := Block80128.hc11024477, hpExp := Block80128.hpExp1024477, ht := by decide },
  { original := ⟨80209, by norm_num⟩, p := 1024523, hp := Block80128.hp1024523, r := 216655, t := 635605, hrt := by decide, hc1 := Block80128.hc11024523, hpExp := Block80128.hpExp1024523, ht := by decide },
  { original := ⟨80210, by norm_num⟩, p := 1024523, hp := Block80128.hp1024523, r := 477223, t := 50465, hrt := by decide, hc1 := Block80128.hc11024523, hpExp := Block80128.hpExp1024523, ht := by decide },
  { original := ⟨80211, by norm_num⟩, p := 1024523, hp := Block80128.hp1024523, r := 744032, t := 338453, hrt := by decide, hc1 := Block80128.hc11024523, hpExp := Block80128.hpExp1024523, ht := by decide },
  { original := ⟨80212, by norm_num⟩, p := 1024547, hp := Block80128.hp1024547, r := 466049, t := 217531, hrt := by decide, hc1 := Block80128.hc11024547, hpExp := Block80128.hpExp1024547, ht := by decide },
  { original := ⟨80213, by norm_num⟩, p := 1024559, hp := Block80128.hp1024559, r := 153782, t := 37545, hrt := by decide, hc1 := Block80128.hc11024559, hpExp := Block80128.hpExp1024559, ht := by decide },
  { original := ⟨80214, by norm_num⟩, p := 1024559, hp := Block80128.hp1024559, r := 408547, t := 214439, hrt := by decide, hc1 := Block80128.hc11024559, hpExp := Block80128.hpExp1024559, ht := by decide },
  { original := ⟨80215, by norm_num⟩, p := 1024559, hp := Block80128.hp1024559, r := 953621, t := 772575, hrt := by decide, hc1 := Block80128.hc11024559, hpExp := Block80128.hpExp1024559, ht := by decide },
  { original := ⟨80216, by norm_num⟩, p := 1024577, hp := Block80128.hp1024577, r := 49417, t := 568464, hrt := by decide, hc1 := Block80128.hc11024577, hpExp := Block80128.hpExp1024577, ht := by decide },
  { original := ⟨80217, by norm_num⟩, p := 1024577, hp := Block80128.hp1024577, r := 139420, t := 171115, hrt := by decide, hc1 := Block80128.hc11024577, hpExp := Block80128.hpExp1024577, ht := by decide },
  { original := ⟨80218, by norm_num⟩, p := 1024577, hp := Block80128.hp1024577, r := 896820, t := 284998, hrt := by decide, hc1 := Block80128.hc11024577, hpExp := Block80128.hpExp1024577, ht := by decide },
  { original := ⟨80219, by norm_num⟩, p := 1024579, hp := Block80128.hp1024579, r := 50087, t := 991028, hrt := by decide, hc1 := Block80128.hc11024579, hpExp := Block80128.hpExp1024579, ht := by decide },
  { original := ⟨80220, by norm_num⟩, p := 1024589, hp := Block80128.hp1024589, r := 385082, t := 351240, hrt := by decide, hc1 := Block80128.hc11024589, hpExp := Block80128.hpExp1024589, ht := by decide },
  { original := ⟨80221, by norm_num⟩, p := 1024589, hp := Block80128.hp1024589, r := 860212, t := 842549, hrt := by decide, hc1 := Block80128.hc11024589, hpExp := Block80128.hpExp1024589, ht := by decide },
  { original := ⟨80222, by norm_num⟩, p := 1024589, hp := Block80128.hp1024589, r := 939611, t := 855389, hrt := by decide, hc1 := Block80128.hc11024589, hpExp := Block80128.hpExp1024589, ht := by decide },
  { original := ⟨80223, by norm_num⟩, p := 1024609, hp := Block80128.hp1024609, r := 60557, t := 779425, hrt := by decide, hc1 := Block80128.hc11024609, hpExp := Block80128.hpExp1024609, ht := by decide },
  { original := ⟨80224, by norm_num⟩, p := 1024663, hp := Block80128.hp1024663, r := 424425, t := 665343, hrt := by decide, hc1 := Block80128.hc11024663, hpExp := Block80128.hpExp1024663, ht := by decide },
  { original := ⟨80225, by norm_num⟩, p := 1024669, hp := Block80128.hp1024669, r := 66444, t := 993741, hrt := by decide, hc1 := Block80128.hc11024669, hpExp := Block80128.hpExp1024669, ht := by decide },
  { original := ⟨80226, by norm_num⟩, p := 1024697, hp := Block80128.hp1024697, r := 61063, t := 713999, hrt := by decide, hc1 := Block80128.hc11024697, hpExp := Block80128.hpExp1024697, ht := by decide },
  { original := ⟨80227, by norm_num⟩, p := 1024697, hp := Block80128.hp1024697, r := 456700, t := 791897, hrt := by decide, hc1 := Block80128.hc11024697, hpExp := Block80128.hpExp1024697, ht := by decide },
  { original := ⟨80228, by norm_num⟩, p := 1024697, hp := Block80128.hp1024697, r := 462222, t := 543498, hrt := by decide, hc1 := Block80128.hc11024697, hpExp := Block80128.hpExp1024697, ht := by decide },
  { original := ⟨80229, by norm_num⟩, p := 1024703, hp := Block80128.hp1024703, r := 462386, t := 903500, hrt := by decide, hc1 := Block80128.hc11024703, hpExp := Block80128.hpExp1024703, ht := by decide },
  { original := ⟨80230, by norm_num⟩, p := 1024711, hp := Block80128.hp1024711, r := 393826, t := 834891, hrt := by decide, hc1 := Block80128.hc11024711, hpExp := Block80128.hpExp1024711, ht := by decide },
  { original := ⟨80231, by norm_num⟩, p := 1024729, hp := Block80128.hp1024729, r := 937494, t := 360594, hrt := by decide, hc1 := Block80128.hc11024729, hpExp := Block80128.hpExp1024729, ht := by decide },
  { original := ⟨80232, by norm_num⟩, p := 1024757, hp := Block80128.hp1024757, r := 128509, t := 442916, hrt := by decide, hc1 := Block80128.hc11024757, hpExp := Block80128.hpExp1024757, ht := by decide },
  { original := ⟨80233, by norm_num⟩, p := 1024783, hp := Block80128.hp1024783, r := 595604, t := 645039, hrt := by decide, hc1 := Block80128.hc11024783, hpExp := Block80128.hpExp1024783, ht := by decide },
  { original := ⟨80234, by norm_num⟩, p := 1024799, hp := Block80128.hp1024799, r := 804819, t := 986560, hrt := by decide, hc1 := Block80128.hc11024799, hpExp := Block80128.hpExp1024799, ht := by decide },
  { original := ⟨80235, by norm_num⟩, p := 1024823, hp := Block80128.hp1024823, r := 604678, t := 1000152, hrt := by decide, hc1 := Block80128.hc11024823, hpExp := Block80128.hpExp1024823, ht := by decide },
  { original := ⟨80236, by norm_num⟩, p := 1024843, hp := Block80128.hp1024843, r := 769691, t := 814304, hrt := by decide, hc1 := Block80128.hc11024843, hpExp := Block80128.hpExp1024843, ht := by decide },
  { original := ⟨80237, by norm_num⟩, p := 1024853, hp := Block80128.hp1024853, r := 375523, t := 728300, hrt := by decide, hc1 := Block80128.hc11024853, hpExp := Block80128.hpExp1024853, ht := by decide },
  { original := ⟨80238, by norm_num⟩, p := 1024871, hp := Block80128.hp1024871, r := 375923, t := 325932, hrt := by decide, hc1 := Block80128.hc11024871, hpExp := Block80128.hpExp1024871, ht := by decide },
  { original := ⟨80239, by norm_num⟩, p := 1024883, hp := Block80128.hp1024883, r := 332039, t := 638113, hrt := by decide, hc1 := Block80128.hc11024883, hpExp := Block80128.hpExp1024883, ht := by decide },
  { original := ⟨80240, by norm_num⟩, p := 1024901, hp := Block80128.hp1024901, r := 182398, t := 3640, hrt := by decide, hc1 := Block80128.hc11024901, hpExp := Block80128.hpExp1024901, ht := by decide },
  { original := ⟨80241, by norm_num⟩, p := 1024921, hp := Block80128.hp1024921, r := 413099, t := 255763, hrt := by decide, hc1 := Block80128.hc11024921, hpExp := Block80128.hpExp1024921, ht := by decide },
  { original := ⟨80242, by norm_num⟩, p := 1024931, hp := Block80128.hp1024931, r := 268609, t := 413874, hrt := by decide, hc1 := Block80128.hc11024931, hpExp := Block80128.hpExp1024931, ht := by decide },
  { original := ⟨80243, by norm_num⟩, p := 1024943, hp := Block80128.hp1024943, r := 252247, t := 762169, hrt := by decide, hc1 := Block80128.hc11024943, hpExp := Block80128.hpExp1024943, ht := by decide },
  { original := ⟨80244, by norm_num⟩, p := 1024951, hp := Block80128.hp1024951, r := 543537, t := 751160, hrt := by decide, hc1 := Block80128.hc11024951, hpExp := Block80128.hpExp1024951, ht := by decide },
  { original := ⟨80245, by norm_num⟩, p := 1024951, hp := Block80128.hp1024951, r := 549641, t := 351017, hrt := by decide, hc1 := Block80128.hc11024951, hpExp := Block80128.hpExp1024951, ht := by decide },
  { original := ⟨80246, by norm_num⟩, p := 1024951, hp := Block80128.hp1024951, r := 802033, t := 947725, hrt := by decide, hc1 := Block80128.hc11024951, hpExp := Block80128.hpExp1024951, ht := by decide },
  { original := ⟨80247, by norm_num⟩, p := 1024963, hp := Block80128.hp1024963, r := 485482, t := 292246, hrt := by decide, hc1 := Block80128.hc11024963, hpExp := Block80128.hpExp1024963, ht := by decide },
  { original := ⟨80248, by norm_num⟩, p := 1024987, hp := Block80128.hp1024987, r := 661251, t := 728852, hrt := by decide, hc1 := Block80128.hc11024987, hpExp := Block80128.hpExp1024987, ht := by decide },
  { original := ⟨80249, by norm_num⟩, p := 1025009, hp := Block80128.hp1025009, r := 222221, t := 38397, hrt := by decide, hc1 := Block80128.hc11025009, hpExp := Block80128.hpExp1025009, ht := by decide },
  { original := ⟨80250, by norm_num⟩, p := 1025009, hp := Block80128.hp1025009, r := 302477, t := 425015, hrt := by decide, hc1 := Block80128.hc11025009, hpExp := Block80128.hpExp1025009, ht := by decide },
  { original := ⟨80251, by norm_num⟩, p := 1025009, hp := Block80128.hp1025009, r := 754404, t := 561597, hrt := by decide, hc1 := Block80128.hc11025009, hpExp := Block80128.hpExp1025009, ht := by decide },
  { original := ⟨80252, by norm_num⟩, p := 1025021, hp := Block80128.hp1025021, r := 251863, t := 734833, hrt := by decide, hc1 := Block80128.hc11025021, hpExp := Block80128.hpExp1025021, ht := by decide },
  { original := ⟨80253, by norm_num⟩, p := 1025047, hp := Block80128.hp1025047, r := 420943, t := 255757, hrt := by decide, hc1 := Block80128.hc11025047, hpExp := Block80128.hpExp1025047, ht := by decide },
  { original := ⟨80254, by norm_num⟩, p := 1025093, hp := Block80128.hp1025093, r := 898820, t := 766979, hrt := by decide, hc1 := Block80128.hc11025093, hpExp := Block80128.hpExp1025093, ht := by decide },
  { original := ⟨80255, by norm_num⟩, p := 1025099, hp := Block80128.hp1025099, r := 458281, t := 417174, hrt := by decide, hc1 := Block80128.hc11025099, hpExp := Block80128.hpExp1025099, ht := by decide },
  { original := ⟨80256, by norm_num⟩, p := 1025113, hp := Block80128.hp1025113, r := 707073, t := 838642, hrt := by decide, hc1 := Block80128.hc11025113, hpExp := Block80128.hpExp1025113, ht := by decide },
  { original := ⟨80257, by norm_num⟩, p := 1025113, hp := Block80128.hp1025113, r := 735236, t := 673506, hrt := by decide, hc1 := Block80128.hc11025113, hpExp := Block80128.hpExp1025113, ht := by decide },
  { original := ⟨80258, by norm_num⟩, p := 1025113, hp := Block80128.hp1025113, r := 876949, t := 538078, hrt := by decide, hc1 := Block80128.hc11025113, hpExp := Block80128.hpExp1025113, ht := by decide },
  { original := ⟨80259, by norm_num⟩, p := 1025119, hp := Block80128.hp1025119, r := 646262, t := 528633, hrt := by decide, hc1 := Block80128.hc11025119, hpExp := Block80128.hpExp1025119, ht := by decide },
  { original := ⟨80260, by norm_num⟩, p := 1025137, hp := Block80128.hp1025137, r := 769794, t := 451431, hrt := by decide, hc1 := Block80128.hc11025137, hpExp := Block80128.hpExp1025137, ht := by decide },
  { original := ⟨80261, by norm_num⟩, p := 1025147, hp := Block80128.hp1025147, r := 160239, t := 562290, hrt := by decide, hc1 := Block80128.hc11025147, hpExp := Block80128.hpExp1025147, ht := by decide },
  { original := ⟨80262, by norm_num⟩, p := 1025149, hp := Block80128.hp1025149, r := 1021112, t := 461410, hrt := by decide, hc1 := Block80128.hc11025149, hpExp := Block80128.hpExp1025149, ht := by decide },
  { original := ⟨80263, by norm_num⟩, p := 1025197, hp := Block80128.hp1025197, r := 656629, t := 77612, hrt := by decide, hc1 := Block80128.hc11025197, hpExp := Block80128.hpExp1025197, ht := by decide },
  { original := ⟨80264, by norm_num⟩, p := 1025203, hp := Block80128.hp1025203, r := 80207, t := 571498, hrt := by decide, hc1 := Block80128.hc11025203, hpExp := Block80128.hpExp1025203, ht := by decide },
  { original := ⟨80265, by norm_num⟩, p := 1025203, hp := Block80128.hp1025203, r := 622897, t := 370501, hrt := by decide, hc1 := Block80128.hc11025203, hpExp := Block80128.hpExp1025203, ht := by decide },
  { original := ⟨80266, by norm_num⟩, p := 1025203, hp := Block80128.hp1025203, r := 834568, t := 83204, hrt := by decide, hc1 := Block80128.hc11025203, hpExp := Block80128.hpExp1025203, ht := by decide },
  { original := ⟨80267, by norm_num⟩, p := 1025209, hp := Block80128.hp1025209, r := 901830, t := 402086, hrt := by decide, hc1 := Block80128.hc11025209, hpExp := Block80128.hpExp1025209, ht := by decide },
  { original := ⟨80268, by norm_num⟩, p := 1025239, hp := Block80128.hp1025239, r := 181041, t := 33662, hrt := by decide, hc1 := Block80128.hc11025239, hpExp := Block80128.hpExp1025239, ht := by decide },
  { original := ⟨80269, by norm_num⟩, p := 1025239, hp := Block80128.hp1025239, r := 651651, t := 521822, hrt := by decide, hc1 := Block80128.hc11025239, hpExp := Block80128.hpExp1025239, ht := by decide },
  { original := ⟨80270, by norm_num⟩, p := 1025239, hp := Block80128.hp1025239, r := 761933, t := 469755, hrt := by decide, hc1 := Block80128.hc11025239, hpExp := Block80128.hpExp1025239, ht := by decide },
  { original := ⟨80271, by norm_num⟩, p := 1025261, hp := Block80128.hp1025261, r := 105615, t := 893281, hrt := by decide, hc1 := Block80128.hc11025261, hpExp := Block80128.hpExp1025261, ht := by decide },
  { original := ⟨80272, by norm_num⟩, p := 1025267, hp := Block80128.hp1025267, r := 246373, t := 547402, hrt := by decide, hc1 := Block80128.hc11025267, hpExp := Block80128.hpExp1025267, ht := by decide },
  { original := ⟨80273, by norm_num⟩, p := 1025273, hp := Block80128.hp1025273, r := 66255, t := 183940, hrt := by decide, hc1 := Block80128.hc11025273, hpExp := Block80128.hpExp1025273, ht := by decide },
  { original := ⟨80274, by norm_num⟩, p := 1025273, hp := Block80128.hp1025273, r := 366525, t := 691418, hrt := by decide, hc1 := Block80128.hc11025273, hpExp := Block80128.hpExp1025273, ht := by decide },
  { original := ⟨80275, by norm_num⟩, p := 1025273, hp := Block80128.hp1025273, r := 485496, t := 149915, hrt := by decide, hc1 := Block80128.hc11025273, hpExp := Block80128.hpExp1025273, ht := by decide },
  { original := ⟨80276, by norm_num⟩, p := 1025281, hp := Block80128.hp1025281, r := 895476, t := 328599, hrt := by decide, hc1 := Block80128.hc11025281, hpExp := Block80128.hpExp1025281, ht := by decide },
  { original := ⟨80277, by norm_num⟩, p := 1025303, hp := Block80128.hp1025303, r := 26441, t := 492833, hrt := by decide, hc1 := Block80128.hc11025303, hpExp := Block80128.hpExp1025303, ht := by decide },
  { original := ⟨80278, by norm_num⟩, p := 1025303, hp := Block80128.hp1025303, r := 67123, t := 298770, hrt := by decide, hc1 := Block80128.hc11025303, hpExp := Block80128.hpExp1025303, ht := by decide },
  { original := ⟨80279, by norm_num⟩, p := 1025303, hp := Block80128.hp1025303, r := 223129, t := 233700, hrt := by decide, hc1 := Block80128.hc11025303, hpExp := Block80128.hpExp1025303, ht := by decide },
  { original := ⟨80280, by norm_num⟩, p := 1025333, hp := Block80128.hp1025333, r := 799441, t := 269483, hrt := by decide, hc1 := Block80128.hc11025333, hpExp := Block80128.hpExp1025333, ht := by decide },
  { original := ⟨80281, by norm_num⟩, p := 1025347, hp := Block80128.hp1025347, r := 192800, t := 156413, hrt := by decide, hc1 := Block80128.hc11025347, hpExp := Block80128.hpExp1025347, ht := by decide },
  { original := ⟨80282, by norm_num⟩, p := 1025347, hp := Block80128.hp1025347, r := 359515, t := 606768, hrt := by decide, hc1 := Block80128.hc11025347, hpExp := Block80128.hpExp1025347, ht := by decide },
  { original := ⟨80283, by norm_num⟩, p := 1025347, hp := Block80128.hp1025347, r := 482152, t := 262166, hrt := by decide, hc1 := Block80128.hc11025347, hpExp := Block80128.hpExp1025347, ht := by decide },
  { original := ⟨80284, by norm_num⟩, p := 1025351, hp := Block80128.hp1025351, r := 533626, t := 475786, hrt := by decide, hc1 := Block80128.hc11025351, hpExp := Block80128.hpExp1025351, ht := by decide },
  { original := ⟨80285, by norm_num⟩, p := 1025383, hp := Block80128.hp1025383, r := 769350, t := 337950, hrt := by decide, hc1 := Block80128.hc11025383, hpExp := Block80128.hpExp1025383, ht := by decide },
  { original := ⟨80286, by norm_num⟩, p := 1025407, hp := Block80128.hp1025407, r := 817363, t := 544380, hrt := by decide, hc1 := Block80128.hc11025407, hpExp := Block80128.hpExp1025407, ht := by decide },
  { original := ⟨80287, by norm_num⟩, p := 1025407, hp := Block80128.hp1025407, r := 821671, t := 669218, hrt := by decide, hc1 := Block80128.hc11025407, hpExp := Block80128.hpExp1025407, ht := by decide },
  { original := ⟨80288, by norm_num⟩, p := 1025407, hp := Block80128.hp1025407, r := 1003788, t := 837216, hrt := by decide, hc1 := Block80128.hc11025407, hpExp := Block80128.hpExp1025407, ht := by decide },
  { original := ⟨80289, by norm_num⟩, p := 1025419, hp := Block80128.hp1025419, r := 141427, t := 341179, hrt := by decide, hc1 := Block80128.hc11025419, hpExp := Block80128.hpExp1025419, ht := by decide },
  { original := ⟨80290, by norm_num⟩, p := 1025419, hp := Block80128.hp1025419, r := 194730, t := 482229, hrt := by decide, hc1 := Block80128.hc11025419, hpExp := Block80128.hpExp1025419, ht := by decide },
  { original := ⟨80291, by norm_num⟩, p := 1025419, hp := Block80128.hp1025419, r := 267791, t := 202011, hrt := by decide, hc1 := Block80128.hc11025419, hpExp := Block80128.hpExp1025419, ht := by decide },
  { original := ⟨80292, by norm_num⟩, p := 1025443, hp := Block80128.hp1025443, r := 575545, t := 800360, hrt := by decide, hc1 := Block80128.hc11025443, hpExp := Block80128.hpExp1025443, ht := by decide },
  { original := ⟨80293, by norm_num⟩, p := 1025459, hp := Block80128.hp1025459, r := 281316, t := 122724, hrt := by decide, hc1 := Block80128.hc11025459, hpExp := Block80128.hpExp1025459, ht := by decide },
  { original := ⟨80294, by norm_num⟩, p := 1025477, hp := Block80128.hp1025477, r := 986285, t := 731589, hrt := by decide, hc1 := Block80128.hc11025477, hpExp := Block80128.hpExp1025477, ht := by decide },
  { original := ⟨80295, by norm_num⟩, p := 1025483, hp := Block80128.hp1025483, r := 226704, t := 85280, hrt := by decide, hc1 := Block80128.hc11025483, hpExp := Block80128.hpExp1025483, ht := by decide },
  { original := ⟨80296, by norm_num⟩, p := 1025503, hp := Block80128.hp1025503, r := 835465, t := 1018602, hrt := by decide, hc1 := Block80128.hc11025503, hpExp := Block80128.hpExp1025503, ht := by decide },
  { original := ⟨80297, by norm_num⟩, p := 1025509, hp := Block80128.hp1025509, r := 357525, t := 199823, hrt := by decide, hc1 := Block80128.hc11025509, hpExp := Block80128.hpExp1025509, ht := by decide },
  { original := ⟨80298, by norm_num⟩, p := 1025543, hp := Block80128.hp1025543, r := 223733, t := 68573, hrt := by decide, hc1 := Block80128.hc11025543, hpExp := Block80128.hpExp1025543, ht := by decide },
  { original := ⟨80299, by norm_num⟩, p := 1025561, hp := Block80128.hp1025561, r := 231358, t := 343957, hrt := by decide, hc1 := Block80128.hc11025561, hpExp := Block80128.hpExp1025561, ht := by decide },
  { original := ⟨80300, by norm_num⟩, p := 1025579, hp := Block80128.hp1025579, r := 232861, t := 302720, hrt := by decide, hc1 := Block80128.hc11025579, hpExp := Block80128.hpExp1025579, ht := by decide },
  { original := ⟨80301, by norm_num⟩, p := 1025611, hp := Block80128.hp1025611, r := 886238, t := 312172, hrt := by decide, hc1 := Block80128.hc11025611, hpExp := Block80128.hpExp1025611, ht := by decide },
  { original := ⟨80302, by norm_num⟩, p := 1025623, hp := Block80128.hp1025623, r := 973939, t := 907039, hrt := by decide, hc1 := Block80128.hc11025623, hpExp := Block80128.hpExp1025623, ht := by decide },
  { original := ⟨80303, by norm_num⟩, p := 1025653, hp := Block80128.hp1025653, r := 8068, t := 658664, hrt := by decide, hc1 := Block80128.hc11025653, hpExp := Block80128.hpExp1025653, ht := by decide },
  { original := ⟨80304, by norm_num⟩, p := 1025653, hp := Block80128.hp1025653, r := 29176, t := 508598, hrt := by decide, hc1 := Block80128.hc11025653, hpExp := Block80128.hpExp1025653, ht := by decide },
  { original := ⟨80305, by norm_num⟩, p := 1025653, hp := Block80128.hp1025653, r := 644183, t := 884044, hrt := by decide, hc1 := Block80128.hc11025653, hpExp := Block80128.hpExp1025653, ht := by decide },
  { original := ⟨80306, by norm_num⟩, p := 1025659, hp := Block80128.hp1025659, r := 246878, t := 190366, hrt := by decide, hc1 := Block80128.hc11025659, hpExp := Block80128.hpExp1025659, ht := by decide },
  { original := ⟨80307, by norm_num⟩, p := 1025693, hp := Block80128.hp1025693, r := 745439, t := 515726, hrt := by decide, hc1 := Block80128.hc11025693, hpExp := Block80128.hpExp1025693, ht := by decide },
  { original := ⟨80308, by norm_num⟩, p := 1025741, hp := Block80128.hp1025741, r := 181767, t := 365762, hrt := by decide, hc1 := Block80128.hc11025741, hpExp := Block80128.hpExp1025741, ht := by decide },
  { original := ⟨80309, by norm_num⟩, p := 1025741, hp := Block80128.hp1025741, r := 198515, t := 267842, hrt := by decide, hc1 := Block80128.hc11025741, hpExp := Block80128.hpExp1025741, ht := by decide },
  { original := ⟨80310, by norm_num⟩, p := 1025741, hp := Block80128.hp1025741, r := 411274, t := 392137, hrt := by decide, hc1 := Block80128.hc11025741, hpExp := Block80128.hpExp1025741, ht := by decide },
  { original := ⟨80311, by norm_num⟩, p := 1025789, hp := Block80128.hp1025789, r := 247435, t := 334004, hrt := by decide, hc1 := Block80128.hc11025789, hpExp := Block80128.hpExp1025789, ht := by decide },
  { original := ⟨80312, by norm_num⟩, p := 1025807, hp := Block80128.hp1025807, r := 202145, t := 742061, hrt := by decide, hc1 := Block80128.hc11025807, hpExp := Block80128.hpExp1025807, ht := by decide },
  { original := ⟨80313, by norm_num⟩, p := 1025839, hp := Block80128.hp1025839, r := 661526, t := 69906, hrt := by decide, hc1 := Block80128.hc11025839, hpExp := Block80128.hpExp1025839, ht := by decide },
  { original := ⟨80314, by norm_num⟩, p := 1025839, hp := Block80128.hp1025839, r := 726799, t := 218740, hrt := by decide, hc1 := Block80128.hc11025839, hpExp := Block80128.hpExp1025839, ht := by decide },
  { original := ⟨80315, by norm_num⟩, p := 1025839, hp := Block80128.hp1025839, r := 981488, t := 737193, hrt := by decide, hc1 := Block80128.hc11025839, hpExp := Block80128.hpExp1025839, ht := by decide },
  { original := ⟨80316, by norm_num⟩, p := 1025873, hp := Block80128.hp1025873, r := 276988, t := 287815, hrt := by decide, hc1 := Block80128.hc11025873, hpExp := Block80128.hpExp1025873, ht := by decide },
  { original := ⟨80317, by norm_num⟩, p := 1025891, hp := Block80128.hp1025891, r := 918337, t := 314987, hrt := by decide, hc1 := Block80128.hc11025891, hpExp := Block80128.hpExp1025891, ht := by decide },
  { original := ⟨80318, by norm_num⟩, p := 1025897, hp := Block80128.hp1025897, r := 567368, t := 152984, hrt := by decide, hc1 := Block80128.hc11025897, hpExp := Block80128.hpExp1025897, ht := by decide },
  { original := ⟨80319, by norm_num⟩, p := 1025909, hp := Block80128.hp1025909, r := 310886, t := 82933, hrt := by decide, hc1 := Block80128.hc11025909, hpExp := Block80128.hpExp1025909, ht := by decide },
  { original := ⟨80320, by norm_num⟩, p := 1025911, hp := Block80128.hp1025911, r := 245215, t := 366896, hrt := by decide, hc1 := Block80128.hc11025911, hpExp := Block80128.hpExp1025911, ht := by decide },
  { original := ⟨80321, by norm_num⟩, p := 1025929, hp := Block80128.hp1025929, r := 342330, t := 398296, hrt := by decide, hc1 := Block80128.hc11025929, hpExp := Block80128.hpExp1025929, ht := by decide },
  { original := ⟨80322, by norm_num⟩, p := 1025939, hp := Block80128.hp1025939, r := 191405, t := 489098, hrt := by decide, hc1 := Block80128.hc11025939, hpExp := Block80128.hpExp1025939, ht := by decide },
  { original := ⟨80323, by norm_num⟩, p := 1025957, hp := Block80128.hp1025957, r := 110768, t := 128858, hrt := by decide, hc1 := Block80128.hc11025957, hpExp := Block80128.hpExp1025957, ht := by decide },
  { original := ⟨80324, by norm_num⟩, p := 1026029, hp := Block80128.hp1026029, r := 929443, t := 477, hrt := by decide, hc1 := Block80128.hc11026029, hpExp := Block80128.hpExp1026029, ht := by decide },
  { original := ⟨80325, by norm_num⟩, p := 1026031, hp := Block80128.hp1026031, r := 623562, t := 251789, hrt := by decide, hc1 := Block80128.hc11026031, hpExp := Block80128.hpExp1026031, ht := by decide },
  { original := ⟨80326, by norm_num⟩, p := 1026031, hp := Block80128.hp1026031, r := 846552, t := 372292, hrt := by decide, hc1 := Block80128.hc11026031, hpExp := Block80128.hpExp1026031, ht := by decide },
  { original := ⟨80327, by norm_num⟩, p := 1026031, hp := Block80128.hp1026031, r := 885401, t := 401950, hrt := by decide, hc1 := Block80128.hc11026031, hpExp := Block80128.hpExp1026031, ht := by decide },
  { original := ⟨80328, by norm_num⟩, p := 1026041, hp := Block80128.hp1026041, r := 54569, t := 775220, hrt := by decide, hc1 := Block80128.hc11026041, hpExp := Block80128.hpExp1026041, ht := by decide },
  { original := ⟨80329, by norm_num⟩, p := 1026043, hp := Block80128.hp1026043, r := 32209, t := 983467, hrt := by decide, hc1 := Block80128.hc11026043, hpExp := Block80128.hpExp1026043, ht := by decide },
  { original := ⟨80330, by norm_num⟩, p := 1026061, hp := Block80128.hp1026061, r := 220185, t := 334495, hrt := by decide, hc1 := Block80128.hc11026061, hpExp := Block80128.hpExp1026061, ht := by decide },
  { original := ⟨80331, by norm_num⟩, p := 1026073, hp := Block80128.hp1026073, r := 104151, t := 873087, hrt := by decide, hc1 := Block80128.hc11026073, hpExp := Block80128.hpExp1026073, ht := by decide },
  { original := ⟨80332, by norm_num⟩, p := 1026101, hp := Block80128.hp1026101, r := 921003, t := 723229, hrt := by decide, hc1 := Block80128.hc11026101, hpExp := Block80128.hpExp1026101, ht := by decide },
  { original := ⟨80333, by norm_num⟩, p := 1026143, hp := Block80128.hp1026143, r := 171855, t := 188494, hrt := by decide, hc1 := Block80128.hc11026143, hpExp := Block80128.hpExp1026143, ht := by decide },
  { original := ⟨80334, by norm_num⟩, p := 1026197, hp := Block80128.hp1026197, r := 551870, t := 1019345, hrt := by decide, hc1 := Block80128.hc11026197, hpExp := Block80128.hpExp1026197, ht := by decide },
  { original := ⟨80335, by norm_num⟩, p := 1026199, hp := Block80128.hp1026199, r := 848276, t := 333164, hrt := by decide, hc1 := Block80128.hc11026199, hpExp := Block80128.hpExp1026199, ht := by decide },
  { original := ⟨80336, by norm_num⟩, p := 1026217, hp := Block80128.hp1026217, r := 41143, t := 328392, hrt := by decide, hc1 := Block80128.hc11026217, hpExp := Block80128.hpExp1026217, ht := by decide },
  { original := ⟨80337, by norm_num⟩, p := 1026217, hp := Block80128.hp1026217, r := 138120, t := 20092, hrt := by decide, hc1 := Block80128.hc11026217, hpExp := Block80128.hpExp1026217, ht := by decide },
  { original := ⟨80338, by norm_num⟩, p := 1026217, hp := Block80128.hp1026217, r := 265188, t := 677733, hrt := by decide, hc1 := Block80128.hc11026217, hpExp := Block80128.hpExp1026217, ht := by decide },
  { original := ⟨80339, by norm_num⟩, p := 1026229, hp := Block80128.hp1026229, r := 213127, t := 626699, hrt := by decide, hc1 := Block80128.hc11026229, hpExp := Block80128.hpExp1026229, ht := by decide },
  { original := ⟨80340, by norm_num⟩, p := 1026251, hp := Block80128.hp1026251, r := 10177, t := 334831, hrt := by decide, hc1 := Block80128.hc11026251, hpExp := Block80128.hpExp1026251, ht := by decide },
  { original := ⟨80341, by norm_num⟩, p := 1026251, hp := Block80128.hp1026251, r := 211941, t := 261783, hrt := by decide, hc1 := Block80128.hc11026251, hpExp := Block80128.hpExp1026251, ht := by decide },
  { original := ⟨80342, by norm_num⟩, p := 1026251, hp := Block80128.hp1026251, r := 810757, t := 429637, hrt := by decide, hc1 := Block80128.hc11026251, hpExp := Block80128.hpExp1026251, ht := by decide },
  { original := ⟨80343, by norm_num⟩, p := 1026253, hp := Block80128.hp1026253, r := 699552, t := 609539, hrt := by decide, hc1 := Block80128.hc11026253, hpExp := Block80128.hpExp1026253, ht := by decide },
  { original := ⟨80344, by norm_num⟩, p := 1026253, hp := Block80128.hp1026253, r := 760489, t := 618223, hrt := by decide, hc1 := Block80128.hc11026253, hpExp := Block80128.hpExp1026253, ht := by decide },
  { original := ⟨80345, by norm_num⟩, p := 1026253, hp := Block80128.hp1026253, r := 778196, t := 824744, hrt := by decide, hc1 := Block80128.hc11026253, hpExp := Block80128.hpExp1026253, ht := by decide },
  { original := ⟨80346, by norm_num⟩, p := 1026257, hp := Block80128.hp1026257, r := 313125, t := 726109, hrt := by decide, hc1 := Block80128.hc11026257, hpExp := Block80128.hpExp1026257, ht := by decide },
  { original := ⟨80347, by norm_num⟩, p := 1026293, hp := Block80128.hp1026293, r := 519697, t := 295735, hrt := by decide, hc1 := Block80128.hc11026293, hpExp := Block80128.hpExp1026293, ht := by decide },
  { original := ⟨80348, by norm_num⟩, p := 1026293, hp := Block80128.hp1026293, r := 713669, t := 761, hrt := by decide, hc1 := Block80128.hc11026293, hpExp := Block80128.hpExp1026293, ht := by decide },
  { original := ⟨80349, by norm_num⟩, p := 1026293, hp := Block80128.hp1026293, r := 960705, t := 729797, hrt := by decide, hc1 := Block80128.hc11026293, hpExp := Block80128.hpExp1026293, ht := by decide },
  { original := ⟨80350, by norm_num⟩, p := 1026299, hp := Block80128.hp1026299, r := 512353, t := 460254, hrt := by decide, hc1 := Block80128.hc11026299, hpExp := Block80128.hpExp1026299, ht := by decide },
  { original := ⟨80351, by norm_num⟩, p := 1026313, hp := Block80128.hp1026313, r := 26112, t := 351943, hrt := by decide, hc1 := Block80128.hc11026313, hpExp := Block80128.hpExp1026313, ht := by decide },
  { original := ⟨80352, by norm_num⟩, p := 1026371, hp := Block80128.hp1026371, r := 124393, t := 68551, hrt := by decide, hc1 := Block80128.hc11026371, hpExp := Block80128.hpExp1026371, ht := by decide },
  { original := ⟨80353, by norm_num⟩, p := 1026401, hp := Block80128.hp1026401, r := 94443, t := 1024464, hrt := by decide, hc1 := Block80128.hc11026401, hpExp := Block80128.hpExp1026401, ht := by decide },
  { original := ⟨80354, by norm_num⟩, p := 1026401, hp := Block80128.hp1026401, r := 295701, t := 726393, hrt := by decide, hc1 := Block80128.hc11026401, hpExp := Block80128.hpExp1026401, ht := by decide },
  { original := ⟨80355, by norm_num⟩, p := 1026401, hp := Block80128.hp1026401, r := 339751, t := 301945, hrt := by decide, hc1 := Block80128.hc11026401, hpExp := Block80128.hpExp1026401, ht := by decide },
  { original := ⟨80356, by norm_num⟩, p := 1026407, hp := Block80128.hp1026407, r := 232095, t := 509716, hrt := by decide, hc1 := Block80128.hc11026407, hpExp := Block80128.hpExp1026407, ht := by decide },
  { original := ⟨80357, by norm_num⟩, p := 1026407, hp := Block80128.hp1026407, r := 442063, t := 427424, hrt := by decide, hc1 := Block80128.hc11026407, hpExp := Block80128.hpExp1026407, ht := by decide },
  { original := ⟨80358, by norm_num⟩, p := 1026407, hp := Block80128.hp1026407, r := 972846, t := 89267, hrt := by decide, hc1 := Block80128.hc11026407, hpExp := Block80128.hpExp1026407, ht := by decide },
  { original := ⟨80359, by norm_num⟩, p := 1026427, hp := Block80128.hp1026427, r := 963926, t := 219152, hrt := by decide, hc1 := Block80128.hc11026427, hpExp := Block80128.hpExp1026427, ht := by decide },
  { original := ⟨80360, by norm_num⟩, p := 1026439, hp := Block80128.hp1026439, r := 142616, t := 874824, hrt := by decide, hc1 := Block80128.hc11026439, hpExp := Block80128.hpExp1026439, ht := by decide },
  { original := ⟨80361, by norm_num⟩, p := 1026439, hp := Block80128.hp1026439, r := 640419, t := 970681, hrt := by decide, hc1 := Block80128.hc11026439, hpExp := Block80128.hpExp1026439, ht := by decide },
  { original := ⟨80362, by norm_num⟩, p := 1026439, hp := Block80128.hp1026439, r := 916016, t := 207373, hrt := by decide, hc1 := Block80128.hc11026439, hpExp := Block80128.hpExp1026439, ht := by decide },
  { original := ⟨80363, by norm_num⟩, p := 1026457, hp := Block80128.hp1026457, r := 224875, t := 808425, hrt := by decide, hc1 := Block80128.hc11026457, hpExp := Block80128.hpExp1026457, ht := by decide },
  { original := ⟨80364, by norm_num⟩, p := 1026457, hp := Block80128.hp1026457, r := 320395, t := 181827, hrt := by decide, hc1 := Block80128.hc11026457, hpExp := Block80128.hpExp1026457, ht := by decide },
  { original := ⟨80365, by norm_num⟩, p := 1026457, hp := Block80128.hp1026457, r := 777570, t := 36205, hrt := by decide, hc1 := Block80128.hc11026457, hpExp := Block80128.hpExp1026457, ht := by decide },
  { original := ⟨80366, by norm_num⟩, p := 1026479, hp := Block80128.hp1026479, r := 45864, t := 432434, hrt := by decide, hc1 := Block80128.hc11026479, hpExp := Block80128.hpExp1026479, ht := by decide },
  { original := ⟨80367, by norm_num⟩, p := 1026481, hp := Block80128.hp1026481, r := 42004, t := 692641, hrt := by decide, hc1 := Block80128.hc11026481, hpExp := Block80128.hpExp1026481, ht := by decide },
  { original := ⟨80368, by norm_num⟩, p := 1026481, hp := Block80128.hp1026481, r := 252620, t := 702986, hrt := by decide, hc1 := Block80128.hc11026481, hpExp := Block80128.hpExp1026481, ht := by decide },
  { original := ⟨80369, by norm_num⟩, p := 1026481, hp := Block80128.hp1026481, r := 381534, t := 657335, hrt := by decide, hc1 := Block80128.hc11026481, hpExp := Block80128.hpExp1026481, ht := by decide },
  { original := ⟨80370, by norm_num⟩, p := 1026521, hp := Block80128.hp1026521, r := 324822, t := 440525, hrt := by decide, hc1 := Block80128.hc11026521, hpExp := Block80128.hpExp1026521, ht := by decide },
  { original := ⟨80371, by norm_num⟩, p := 1026563, hp := Block80128.hp1026563, r := 952582, t := 816520, hrt := by decide, hc1 := Block80128.hc11026563, hpExp := Block80128.hpExp1026563, ht := by decide },
  { original := ⟨80372, by norm_num⟩, p := 1026581, hp := Block80128.hp1026581, r := 542595, t := 772801, hrt := by decide, hc1 := Block80128.hc11026581, hpExp := Block80128.hpExp1026581, ht := by decide },
  { original := ⟨80373, by norm_num⟩, p := 1026583, hp := Block80128.hp1026583, r := 99863, t := 294615, hrt := by decide, hc1 := Block80128.hc11026583, hpExp := Block80128.hpExp1026583, ht := by decide },
  { original := ⟨80374, by norm_num⟩, p := 1026583, hp := Block80128.hp1026583, r := 798654, t := 912147, hrt := by decide, hc1 := Block80128.hc11026583, hpExp := Block80128.hpExp1026583, ht := by decide },
  { original := ⟨80375, by norm_num⟩, p := 1026583, hp := Block80128.hp1026583, r := 963976, t := 846404, hrt := by decide, hc1 := Block80128.hc11026583, hpExp := Block80128.hpExp1026583, ht := by decide },
  { original := ⟨80376, by norm_num⟩, p := 1026587, hp := Block80128.hp1026587, r := 670082, t := 283570, hrt := by decide, hc1 := Block80128.hc11026587, hpExp := Block80128.hpExp1026587, ht := by decide },
  { original := ⟨80377, by norm_num⟩, p := 1026673, hp := Block80128.hp1026673, r := 20863, t := 506505, hrt := by decide, hc1 := Block80128.hc11026673, hpExp := Block80128.hpExp1026673, ht := by decide },
  { original := ⟨80378, by norm_num⟩, p := 1026673, hp := Block80128.hp1026673, r := 165414, t := 165884, hrt := by decide, hc1 := Block80128.hc11026673, hpExp := Block80128.hpExp1026673, ht := by decide },
  { original := ⟨80379, by norm_num⟩, p := 1026673, hp := Block80128.hp1026673, r := 762560, t := 354284, hrt := by decide, hc1 := Block80128.hc11026673, hpExp := Block80128.hpExp1026673, ht := by decide },
  { original := ⟨80380, by norm_num⟩, p := 1026677, hp := Block80128.hp1026677, r := 732760, t := 384778, hrt := by decide, hc1 := Block80128.hc11026677, hpExp := Block80128.hpExp1026677, ht := by decide },
  { original := ⟨80381, by norm_num⟩, p := 1026677, hp := Block80128.hp1026677, r := 740319, t := 234745, hrt := by decide, hc1 := Block80128.hc11026677, hpExp := Block80128.hpExp1026677, ht := by decide },
  { original := ⟨80382, by norm_num⟩, p := 1026677, hp := Block80128.hp1026677, r := 786582, t := 407154, hrt := by decide, hc1 := Block80128.hc11026677, hpExp := Block80128.hpExp1026677, ht := by decide },
  { original := ⟨80383, by norm_num⟩, p := 1026679, hp := Block80128.hp1026679, r := 9833, t := 210297, hrt := by decide, hc1 := Block80128.hc11026679, hpExp := Block80128.hpExp1026679, ht := by decide },
  { original := ⟨80384, by norm_num⟩, p := 1026709, hp := Block80128.hp1026709, r := 383338, t := 229907, hrt := by decide, hc1 := Block80128.hc11026709, hpExp := Block80128.hpExp1026709, ht := by decide },
  { original := ⟨80385, by norm_num⟩, p := 1026709, hp := Block80128.hp1026709, r := 488088, t := 34137, hrt := by decide, hc1 := Block80128.hc11026709, hpExp := Block80128.hpExp1026709, ht := by decide },
  { original := ⟨80386, by norm_num⟩, p := 1026709, hp := Block80128.hp1026709, r := 497643, t := 762665, hrt := by decide, hc1 := Block80128.hc11026709, hpExp := Block80128.hpExp1026709, ht := by decide },
  { original := ⟨80387, by norm_num⟩, p := 1026733, hp := Block80128.hp1026733, r := 991054, t := 400619, hrt := by decide, hc1 := Block80128.hc11026733, hpExp := Block80128.hpExp1026733, ht := by decide },
  { original := ⟨80388, by norm_num⟩, p := 1026757, hp := Block80128.hp1026757, r := 129908, t := 109775, hrt := by decide, hc1 := Block80128.hc11026757, hpExp := Block80128.hpExp1026757, ht := by decide },
  { original := ⟨80389, by norm_num⟩, p := 1026757, hp := Block80128.hp1026757, r := 163454, t := 215807, hrt := by decide, hc1 := Block80128.hc11026757, hpExp := Block80128.hpExp1026757, ht := by decide },
  { original := ⟨80390, by norm_num⟩, p := 1026757, hp := Block80128.hp1026757, r := 772523, t := 701175, hrt := by decide, hc1 := Block80128.hc11026757, hpExp := Block80128.hpExp1026757, ht := by decide },
  { original := ⟨80391, by norm_num⟩, p := 1026761, hp := Block80128.hp1026761, r := 90857, t := 953078, hrt := by decide, hc1 := Block80128.hc11026761, hpExp := Block80128.hpExp1026761, ht := by decide },
  { original := ⟨80392, by norm_num⟩, p := 1026761, hp := Block80128.hp1026761, r := 728902, t := 838502, hrt := by decide, hc1 := Block80128.hc11026761, hpExp := Block80128.hpExp1026761, ht := by decide },
  { original := ⟨80393, by norm_num⟩, p := 1026761, hp := Block80128.hp1026761, r := 747212, t := 261942, hrt := by decide, hc1 := Block80128.hc11026761, hpExp := Block80128.hpExp1026761, ht := by decide },
  { original := ⟨80394, by norm_num⟩, p := 1026791, hp := Block80128.hp1026791, r := 433440, t := 611087, hrt := by decide, hc1 := Block80128.hc11026791, hpExp := Block80128.hpExp1026791, ht := by decide },
  { original := ⟨80395, by norm_num⟩, p := 1026799, hp := Block80128.hp1026799, r := 501734, t := 261564, hrt := by decide, hc1 := Block80128.hc11026799, hpExp := Block80128.hpExp1026799, ht := by decide },
  { original := ⟨80396, by norm_num⟩, p := 1026833, hp := Block80128.hp1026833, r := 492786, t := 376967, hrt := by decide, hc1 := Block80128.hc11026833, hpExp := Block80128.hpExp1026833, ht := by decide },
  { original := ⟨80397, by norm_num⟩, p := 1026847, hp := Block80128.hp1026847, r := 501853, t := 394651, hrt := by decide, hc1 := Block80128.hc11026847, hpExp := Block80128.hpExp1026847, ht := by decide },
  { original := ⟨80398, by norm_num⟩, p := 1026847, hp := Block80128.hp1026847, r := 854848, t := 971713, hrt := by decide, hc1 := Block80128.hc11026847, hpExp := Block80128.hpExp1026847, ht := by decide },
  { original := ⟨80399, by norm_num⟩, p := 1026847, hp := Block80128.hp1026847, r := 946923, t := 687330, hrt := by decide, hc1 := Block80128.hc11026847, hpExp := Block80128.hpExp1026847, ht := by decide },
  { original := ⟨80400, by norm_num⟩, p := 1026853, hp := Block80128.hp1026853, r := 708623, t := 273754, hrt := by decide, hc1 := Block80128.hc11026853, hpExp := Block80128.hpExp1026853, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime80128 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert80128 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert80128_original : CertSeq 80128 cert80128 := by intro i; fin_cases i <;> rfl

theorem cert80128_rawRoot (i : Fin 256) : rawEval (cert80128 i).p (cert80128 i).r = 0 := by
  exact cert_rawRoot (cert80128 i)

@[simp] theorem prime80128_absNorm (i : Fin 256) :
    (prime80128 i).asIdeal.absNorm = (cert80128 i).p := by
  simp [prime80128]

@[simp] theorem prime80128_inertiaDeg (i : Fin 256) :
    (prime80128 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime80128]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert80128_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert80128_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80128_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80128_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
