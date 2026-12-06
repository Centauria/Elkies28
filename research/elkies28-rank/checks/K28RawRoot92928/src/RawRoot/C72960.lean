import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block72960
theorem hp924299 : Nat.Prime 924299 := by norm_num
theorem hc1924299 : (K28Cubic.c1 : ZMod 924299) ≠ 0 := by decide
theorem hpExp924299 : ¬ 924299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924337 : Nat.Prime 924337 := by norm_num
theorem hc1924337 : (K28Cubic.c1 : ZMod 924337) ≠ 0 := by decide
theorem hpExp924337 : ¬ 924337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924359 : Nat.Prime 924359 := by norm_num
theorem hc1924359 : (K28Cubic.c1 : ZMod 924359) ≠ 0 := by decide
theorem hpExp924359 : ¬ 924359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924397 : Nat.Prime 924397 := by norm_num
theorem hc1924397 : (K28Cubic.c1 : ZMod 924397) ≠ 0 := by decide
theorem hpExp924397 : ¬ 924397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924401 : Nat.Prime 924401 := by norm_num
theorem hc1924401 : (K28Cubic.c1 : ZMod 924401) ≠ 0 := by decide
theorem hpExp924401 : ¬ 924401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924403 : Nat.Prime 924403 := by norm_num
theorem hc1924403 : (K28Cubic.c1 : ZMod 924403) ≠ 0 := by decide
theorem hpExp924403 : ¬ 924403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924421 : Nat.Prime 924421 := by norm_num
theorem hc1924421 : (K28Cubic.c1 : ZMod 924421) ≠ 0 := by decide
theorem hpExp924421 : ¬ 924421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924431 : Nat.Prime 924431 := by norm_num
theorem hc1924431 : (K28Cubic.c1 : ZMod 924431) ≠ 0 := by decide
theorem hpExp924431 : ¬ 924431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924437 : Nat.Prime 924437 := by norm_num
theorem hc1924437 : (K28Cubic.c1 : ZMod 924437) ≠ 0 := by decide
theorem hpExp924437 : ¬ 924437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924493 : Nat.Prime 924493 := by norm_num
theorem hc1924493 : (K28Cubic.c1 : ZMod 924493) ≠ 0 := by decide
theorem hpExp924493 : ¬ 924493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924499 : Nat.Prime 924499 := by norm_num
theorem hc1924499 : (K28Cubic.c1 : ZMod 924499) ≠ 0 := by decide
theorem hpExp924499 : ¬ 924499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924503 : Nat.Prime 924503 := by norm_num
theorem hc1924503 : (K28Cubic.c1 : ZMod 924503) ≠ 0 := by decide
theorem hpExp924503 : ¬ 924503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924527 : Nat.Prime 924527 := by norm_num
theorem hc1924527 : (K28Cubic.c1 : ZMod 924527) ≠ 0 := by decide
theorem hpExp924527 : ¬ 924527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924529 : Nat.Prime 924529 := by norm_num
theorem hc1924529 : (K28Cubic.c1 : ZMod 924529) ≠ 0 := by decide
theorem hpExp924529 : ¬ 924529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924551 : Nat.Prime 924551 := by norm_num
theorem hc1924551 : (K28Cubic.c1 : ZMod 924551) ≠ 0 := by decide
theorem hpExp924551 : ¬ 924551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924601 : Nat.Prime 924601 := by norm_num
theorem hc1924601 : (K28Cubic.c1 : ZMod 924601) ≠ 0 := by decide
theorem hpExp924601 : ¬ 924601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924617 : Nat.Prime 924617 := by norm_num
theorem hc1924617 : (K28Cubic.c1 : ZMod 924617) ≠ 0 := by decide
theorem hpExp924617 : ¬ 924617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924659 : Nat.Prime 924659 := by norm_num
theorem hc1924659 : (K28Cubic.c1 : ZMod 924659) ≠ 0 := by decide
theorem hpExp924659 : ¬ 924659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924661 : Nat.Prime 924661 := by norm_num
theorem hc1924661 : (K28Cubic.c1 : ZMod 924661) ≠ 0 := by decide
theorem hpExp924661 : ¬ 924661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924683 : Nat.Prime 924683 := by norm_num
theorem hc1924683 : (K28Cubic.c1 : ZMod 924683) ≠ 0 := by decide
theorem hpExp924683 : ¬ 924683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924697 : Nat.Prime 924697 := by norm_num
theorem hc1924697 : (K28Cubic.c1 : ZMod 924697) ≠ 0 := by decide
theorem hpExp924697 : ¬ 924697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924731 : Nat.Prime 924731 := by norm_num
theorem hc1924731 : (K28Cubic.c1 : ZMod 924731) ≠ 0 := by decide
theorem hpExp924731 : ¬ 924731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924743 : Nat.Prime 924743 := by norm_num
theorem hc1924743 : (K28Cubic.c1 : ZMod 924743) ≠ 0 := by decide
theorem hpExp924743 : ¬ 924743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924751 : Nat.Prime 924751 := by norm_num
theorem hc1924751 : (K28Cubic.c1 : ZMod 924751) ≠ 0 := by decide
theorem hpExp924751 : ¬ 924751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924757 : Nat.Prime 924757 := by norm_num
theorem hc1924757 : (K28Cubic.c1 : ZMod 924757) ≠ 0 := by decide
theorem hpExp924757 : ¬ 924757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924769 : Nat.Prime 924769 := by norm_num
theorem hc1924769 : (K28Cubic.c1 : ZMod 924769) ≠ 0 := by decide
theorem hpExp924769 : ¬ 924769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924773 : Nat.Prime 924773 := by norm_num
theorem hc1924773 : (K28Cubic.c1 : ZMod 924773) ≠ 0 := by decide
theorem hpExp924773 : ¬ 924773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924779 : Nat.Prime 924779 := by norm_num
theorem hc1924779 : (K28Cubic.c1 : ZMod 924779) ≠ 0 := by decide
theorem hpExp924779 : ¬ 924779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924793 : Nat.Prime 924793 := by norm_num
theorem hc1924793 : (K28Cubic.c1 : ZMod 924793) ≠ 0 := by decide
theorem hpExp924793 : ¬ 924793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924809 : Nat.Prime 924809 := by norm_num
theorem hc1924809 : (K28Cubic.c1 : ZMod 924809) ≠ 0 := by decide
theorem hpExp924809 : ¬ 924809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924811 : Nat.Prime 924811 := by norm_num
theorem hc1924811 : (K28Cubic.c1 : ZMod 924811) ≠ 0 := by decide
theorem hpExp924811 : ¬ 924811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924829 : Nat.Prime 924829 := by norm_num
theorem hc1924829 : (K28Cubic.c1 : ZMod 924829) ≠ 0 := by decide
theorem hpExp924829 : ¬ 924829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924841 : Nat.Prime 924841 := by norm_num
theorem hc1924841 : (K28Cubic.c1 : ZMod 924841) ≠ 0 := by decide
theorem hpExp924841 : ¬ 924841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924907 : Nat.Prime 924907 := by norm_num
theorem hc1924907 : (K28Cubic.c1 : ZMod 924907) ≠ 0 := by decide
theorem hpExp924907 : ¬ 924907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924967 : Nat.Prime 924967 := by norm_num
theorem hc1924967 : (K28Cubic.c1 : ZMod 924967) ≠ 0 := by decide
theorem hpExp924967 : ¬ 924967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924997 : Nat.Prime 924997 := by norm_num
theorem hc1924997 : (K28Cubic.c1 : ZMod 924997) ≠ 0 := by decide
theorem hpExp924997 : ¬ 924997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925033 : Nat.Prime 925033 := by norm_num
theorem hc1925033 : (K28Cubic.c1 : ZMod 925033) ≠ 0 := by decide
theorem hpExp925033 : ¬ 925033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925051 : Nat.Prime 925051 := by norm_num
theorem hc1925051 : (K28Cubic.c1 : ZMod 925051) ≠ 0 := by decide
theorem hpExp925051 : ¬ 925051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925073 : Nat.Prime 925073 := by norm_num
theorem hc1925073 : (K28Cubic.c1 : ZMod 925073) ≠ 0 := by decide
theorem hpExp925073 : ¬ 925073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925079 : Nat.Prime 925079 := by norm_num
theorem hc1925079 : (K28Cubic.c1 : ZMod 925079) ≠ 0 := by decide
theorem hpExp925079 : ¬ 925079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925087 : Nat.Prime 925087 := by norm_num
theorem hc1925087 : (K28Cubic.c1 : ZMod 925087) ≠ 0 := by decide
theorem hpExp925087 : ¬ 925087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925109 : Nat.Prime 925109 := by norm_num
theorem hc1925109 : (K28Cubic.c1 : ZMod 925109) ≠ 0 := by decide
theorem hpExp925109 : ¬ 925109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925117 : Nat.Prime 925117 := by norm_num
theorem hc1925117 : (K28Cubic.c1 : ZMod 925117) ≠ 0 := by decide
theorem hpExp925117 : ¬ 925117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925163 : Nat.Prime 925163 := by norm_num
theorem hc1925163 : (K28Cubic.c1 : ZMod 925163) ≠ 0 := by decide
theorem hpExp925163 : ¬ 925163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925181 : Nat.Prime 925181 := by norm_num
theorem hc1925181 : (K28Cubic.c1 : ZMod 925181) ≠ 0 := by decide
theorem hpExp925181 : ¬ 925181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925193 : Nat.Prime 925193 := by norm_num
theorem hc1925193 : (K28Cubic.c1 : ZMod 925193) ≠ 0 := by decide
theorem hpExp925193 : ¬ 925193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925237 : Nat.Prime 925237 := by norm_num
theorem hc1925237 : (K28Cubic.c1 : ZMod 925237) ≠ 0 := by decide
theorem hpExp925237 : ¬ 925237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925241 : Nat.Prime 925241 := by norm_num
theorem hc1925241 : (K28Cubic.c1 : ZMod 925241) ≠ 0 := by decide
theorem hpExp925241 : ¬ 925241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925291 : Nat.Prime 925291 := by norm_num
theorem hc1925291 : (K28Cubic.c1 : ZMod 925291) ≠ 0 := by decide
theorem hpExp925291 : ¬ 925291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925307 : Nat.Prime 925307 := by norm_num
theorem hc1925307 : (K28Cubic.c1 : ZMod 925307) ≠ 0 := by decide
theorem hpExp925307 : ¬ 925307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925349 : Nat.Prime 925349 := by norm_num
theorem hc1925349 : (K28Cubic.c1 : ZMod 925349) ≠ 0 := by decide
theorem hpExp925349 : ¬ 925349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925369 : Nat.Prime 925369 := by norm_num
theorem hc1925369 : (K28Cubic.c1 : ZMod 925369) ≠ 0 := by decide
theorem hpExp925369 : ¬ 925369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925387 : Nat.Prime 925387 := by norm_num
theorem hc1925387 : (K28Cubic.c1 : ZMod 925387) ≠ 0 := by decide
theorem hpExp925387 : ¬ 925387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925391 : Nat.Prime 925391 := by norm_num
theorem hc1925391 : (K28Cubic.c1 : ZMod 925391) ≠ 0 := by decide
theorem hpExp925391 : ¬ 925391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925409 : Nat.Prime 925409 := by norm_num
theorem hc1925409 : (K28Cubic.c1 : ZMod 925409) ≠ 0 := by decide
theorem hpExp925409 : ¬ 925409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925423 : Nat.Prime 925423 := by norm_num
theorem hc1925423 : (K28Cubic.c1 : ZMod 925423) ≠ 0 := by decide
theorem hpExp925423 : ¬ 925423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925447 : Nat.Prime 925447 := by norm_num
theorem hc1925447 : (K28Cubic.c1 : ZMod 925447) ≠ 0 := by decide
theorem hpExp925447 : ¬ 925447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925469 : Nat.Prime 925469 := by norm_num
theorem hc1925469 : (K28Cubic.c1 : ZMod 925469) ≠ 0 := by decide
theorem hpExp925469 : ¬ 925469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925487 : Nat.Prime 925487 := by norm_num
theorem hc1925487 : (K28Cubic.c1 : ZMod 925487) ≠ 0 := by decide
theorem hpExp925487 : ¬ 925487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925513 : Nat.Prime 925513 := by norm_num
theorem hc1925513 : (K28Cubic.c1 : ZMod 925513) ≠ 0 := by decide
theorem hpExp925513 : ¬ 925513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925517 : Nat.Prime 925517 := by norm_num
theorem hc1925517 : (K28Cubic.c1 : ZMod 925517) ≠ 0 := by decide
theorem hpExp925517 : ¬ 925517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925523 : Nat.Prime 925523 := by norm_num
theorem hc1925523 : (K28Cubic.c1 : ZMod 925523) ≠ 0 := by decide
theorem hpExp925523 : ¬ 925523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925579 : Nat.Prime 925579 := by norm_num
theorem hc1925579 : (K28Cubic.c1 : ZMod 925579) ≠ 0 := by decide
theorem hpExp925579 : ¬ 925579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925597 : Nat.Prime 925597 := by norm_num
theorem hc1925597 : (K28Cubic.c1 : ZMod 925597) ≠ 0 := by decide
theorem hpExp925597 : ¬ 925597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925607 : Nat.Prime 925607 := by norm_num
theorem hc1925607 : (K28Cubic.c1 : ZMod 925607) ≠ 0 := by decide
theorem hpExp925607 : ¬ 925607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925619 : Nat.Prime 925619 := by norm_num
theorem hc1925619 : (K28Cubic.c1 : ZMod 925619) ≠ 0 := by decide
theorem hpExp925619 : ¬ 925619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925621 : Nat.Prime 925621 := by norm_num
theorem hc1925621 : (K28Cubic.c1 : ZMod 925621) ≠ 0 := by decide
theorem hpExp925621 : ¬ 925621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925649 : Nat.Prime 925649 := by norm_num
theorem hc1925649 : (K28Cubic.c1 : ZMod 925649) ≠ 0 := by decide
theorem hpExp925649 : ¬ 925649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925663 : Nat.Prime 925663 := by norm_num
theorem hc1925663 : (K28Cubic.c1 : ZMod 925663) ≠ 0 := by decide
theorem hpExp925663 : ¬ 925663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925669 : Nat.Prime 925669 := by norm_num
theorem hc1925669 : (K28Cubic.c1 : ZMod 925669) ≠ 0 := by decide
theorem hpExp925669 : ¬ 925669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925679 : Nat.Prime 925679 := by norm_num
theorem hc1925679 : (K28Cubic.c1 : ZMod 925679) ≠ 0 := by decide
theorem hpExp925679 : ¬ 925679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925721 : Nat.Prime 925721 := by norm_num
theorem hc1925721 : (K28Cubic.c1 : ZMod 925721) ≠ 0 := by decide
theorem hpExp925721 : ¬ 925721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925733 : Nat.Prime 925733 := by norm_num
theorem hc1925733 : (K28Cubic.c1 : ZMod 925733) ≠ 0 := by decide
theorem hpExp925733 : ¬ 925733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925783 : Nat.Prime 925783 := by norm_num
theorem hc1925783 : (K28Cubic.c1 : ZMod 925783) ≠ 0 := by decide
theorem hpExp925783 : ¬ 925783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925789 : Nat.Prime 925789 := by norm_num
theorem hc1925789 : (K28Cubic.c1 : ZMod 925789) ≠ 0 := by decide
theorem hpExp925789 : ¬ 925789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925823 : Nat.Prime 925823 := by norm_num
theorem hc1925823 : (K28Cubic.c1 : ZMod 925823) ≠ 0 := by decide
theorem hpExp925823 : ¬ 925823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925831 : Nat.Prime 925831 := by norm_num
theorem hc1925831 : (K28Cubic.c1 : ZMod 925831) ≠ 0 := by decide
theorem hpExp925831 : ¬ 925831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925891 : Nat.Prime 925891 := by norm_num
theorem hc1925891 : (K28Cubic.c1 : ZMod 925891) ≠ 0 := by decide
theorem hpExp925891 : ¬ 925891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925901 : Nat.Prime 925901 := by norm_num
theorem hc1925901 : (K28Cubic.c1 : ZMod 925901) ≠ 0 := by decide
theorem hpExp925901 : ¬ 925901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925913 : Nat.Prime 925913 := by norm_num
theorem hc1925913 : (K28Cubic.c1 : ZMod 925913) ≠ 0 := by decide
theorem hpExp925913 : ¬ 925913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925921 : Nat.Prime 925921 := by norm_num
theorem hc1925921 : (K28Cubic.c1 : ZMod 925921) ≠ 0 := by decide
theorem hpExp925921 : ¬ 925921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925937 : Nat.Prime 925937 := by norm_num
theorem hc1925937 : (K28Cubic.c1 : ZMod 925937) ≠ 0 := by decide
theorem hpExp925937 : ¬ 925937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925943 : Nat.Prime 925943 := by norm_num
theorem hc1925943 : (K28Cubic.c1 : ZMod 925943) ≠ 0 := by decide
theorem hpExp925943 : ¬ 925943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925961 : Nat.Prime 925961 := by norm_num
theorem hc1925961 : (K28Cubic.c1 : ZMod 925961) ≠ 0 := by decide
theorem hpExp925961 : ¬ 925961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925987 : Nat.Prime 925987 := by norm_num
theorem hc1925987 : (K28Cubic.c1 : ZMod 925987) ≠ 0 := by decide
theorem hpExp925987 : ¬ 925987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp925997 : Nat.Prime 925997 := by norm_num
theorem hc1925997 : (K28Cubic.c1 : ZMod 925997) ≠ 0 := by decide
theorem hpExp925997 : ¬ 925997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 925997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926017 : Nat.Prime 926017 := by norm_num
theorem hc1926017 : (K28Cubic.c1 : ZMod 926017) ≠ 0 := by decide
theorem hpExp926017 : ¬ 926017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926033 : Nat.Prime 926033 := by norm_num
theorem hc1926033 : (K28Cubic.c1 : ZMod 926033) ≠ 0 := by decide
theorem hpExp926033 : ¬ 926033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926087 : Nat.Prime 926087 := by norm_num
theorem hc1926087 : (K28Cubic.c1 : ZMod 926087) ≠ 0 := by decide
theorem hpExp926087 : ¬ 926087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926089 : Nat.Prime 926089 := by norm_num
theorem hc1926089 : (K28Cubic.c1 : ZMod 926089) ≠ 0 := by decide
theorem hpExp926089 : ¬ 926089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926099 : Nat.Prime 926099 := by norm_num
theorem hc1926099 : (K28Cubic.c1 : ZMod 926099) ≠ 0 := by decide
theorem hpExp926099 : ¬ 926099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926129 : Nat.Prime 926129 := by norm_num
theorem hc1926129 : (K28Cubic.c1 : ZMod 926129) ≠ 0 := by decide
theorem hpExp926129 : ¬ 926129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926131 : Nat.Prime 926131 := by norm_num
theorem hc1926131 : (K28Cubic.c1 : ZMod 926131) ≠ 0 := by decide
theorem hpExp926131 : ¬ 926131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926153 : Nat.Prime 926153 := by norm_num
theorem hc1926153 : (K28Cubic.c1 : ZMod 926153) ≠ 0 := by decide
theorem hpExp926153 : ¬ 926153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926179 : Nat.Prime 926179 := by norm_num
theorem hc1926179 : (K28Cubic.c1 : ZMod 926179) ≠ 0 := by decide
theorem hpExp926179 : ¬ 926179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926183 : Nat.Prime 926183 := by norm_num
theorem hc1926183 : (K28Cubic.c1 : ZMod 926183) ≠ 0 := by decide
theorem hpExp926183 : ¬ 926183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926203 : Nat.Prime 926203 := by norm_num
theorem hc1926203 : (K28Cubic.c1 : ZMod 926203) ≠ 0 := by decide
theorem hpExp926203 : ¬ 926203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926239 : Nat.Prime 926239 := by norm_num
theorem hc1926239 : (K28Cubic.c1 : ZMod 926239) ≠ 0 := by decide
theorem hpExp926239 : ¬ 926239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926251 : Nat.Prime 926251 := by norm_num
theorem hc1926251 : (K28Cubic.c1 : ZMod 926251) ≠ 0 := by decide
theorem hpExp926251 : ¬ 926251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926293 : Nat.Prime 926293 := by norm_num
theorem hc1926293 : (K28Cubic.c1 : ZMod 926293) ≠ 0 := by decide
theorem hpExp926293 : ¬ 926293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926327 : Nat.Prime 926327 := by norm_num
theorem hc1926327 : (K28Cubic.c1 : ZMod 926327) ≠ 0 := by decide
theorem hpExp926327 : ¬ 926327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926353 : Nat.Prime 926353 := by norm_num
theorem hc1926353 : (K28Cubic.c1 : ZMod 926353) ≠ 0 := by decide
theorem hpExp926353 : ¬ 926353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926357 : Nat.Prime 926357 := by norm_num
theorem hc1926357 : (K28Cubic.c1 : ZMod 926357) ≠ 0 := by decide
theorem hpExp926357 : ¬ 926357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926399 : Nat.Prime 926399 := by norm_num
theorem hc1926399 : (K28Cubic.c1 : ZMod 926399) ≠ 0 := by decide
theorem hpExp926399 : ¬ 926399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926411 : Nat.Prime 926411 := by norm_num
theorem hc1926411 : (K28Cubic.c1 : ZMod 926411) ≠ 0 := by decide
theorem hpExp926411 : ¬ 926411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926423 : Nat.Prime 926423 := by norm_num
theorem hc1926423 : (K28Cubic.c1 : ZMod 926423) ≠ 0 := by decide
theorem hpExp926423 : ¬ 926423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926437 : Nat.Prime 926437 := by norm_num
theorem hc1926437 : (K28Cubic.c1 : ZMod 926437) ≠ 0 := by decide
theorem hpExp926437 : ¬ 926437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926461 : Nat.Prime 926461 := by norm_num
theorem hc1926461 : (K28Cubic.c1 : ZMod 926461) ≠ 0 := by decide
theorem hpExp926461 : ¬ 926461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926467 : Nat.Prime 926467 := by norm_num
theorem hc1926467 : (K28Cubic.c1 : ZMod 926467) ≠ 0 := by decide
theorem hpExp926467 : ¬ 926467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926489 : Nat.Prime 926489 := by norm_num
theorem hc1926489 : (K28Cubic.c1 : ZMod 926489) ≠ 0 := by decide
theorem hpExp926489 : ¬ 926489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926537 : Nat.Prime 926537 := by norm_num
theorem hc1926537 : (K28Cubic.c1 : ZMod 926537) ≠ 0 := by decide
theorem hpExp926537 : ¬ 926537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926557 : Nat.Prime 926557 := by norm_num
theorem hc1926557 : (K28Cubic.c1 : ZMod 926557) ≠ 0 := by decide
theorem hpExp926557 : ¬ 926557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926581 : Nat.Prime 926581 := by norm_num
theorem hc1926581 : (K28Cubic.c1 : ZMod 926581) ≠ 0 := by decide
theorem hpExp926581 : ¬ 926581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926617 : Nat.Prime 926617 := by norm_num
theorem hc1926617 : (K28Cubic.c1 : ZMod 926617) ≠ 0 := by decide
theorem hpExp926617 : ¬ 926617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926633 : Nat.Prime 926633 := by norm_num
theorem hc1926633 : (K28Cubic.c1 : ZMod 926633) ≠ 0 := by decide
theorem hpExp926633 : ¬ 926633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926657 : Nat.Prime 926657 := by norm_num
theorem hc1926657 : (K28Cubic.c1 : ZMod 926657) ≠ 0 := by decide
theorem hpExp926657 : ¬ 926657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926659 : Nat.Prime 926659 := by norm_num
theorem hc1926659 : (K28Cubic.c1 : ZMod 926659) ≠ 0 := by decide
theorem hpExp926659 : ¬ 926659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926669 : Nat.Prime 926669 := by norm_num
theorem hc1926669 : (K28Cubic.c1 : ZMod 926669) ≠ 0 := by decide
theorem hpExp926669 : ¬ 926669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926671 : Nat.Prime 926671 := by norm_num
theorem hc1926671 : (K28Cubic.c1 : ZMod 926671) ≠ 0 := by decide
theorem hpExp926671 : ¬ 926671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926689 : Nat.Prime 926689 := by norm_num
theorem hc1926689 : (K28Cubic.c1 : ZMod 926689) ≠ 0 := by decide
theorem hpExp926689 : ¬ 926689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926707 : Nat.Prime 926707 := by norm_num
theorem hc1926707 : (K28Cubic.c1 : ZMod 926707) ≠ 0 := by decide
theorem hpExp926707 : ¬ 926707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926741 : Nat.Prime 926741 := by norm_num
theorem hc1926741 : (K28Cubic.c1 : ZMod 926741) ≠ 0 := by decide
theorem hpExp926741 : ¬ 926741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926747 : Nat.Prime 926747 := by norm_num
theorem hc1926747 : (K28Cubic.c1 : ZMod 926747) ≠ 0 := by decide
theorem hpExp926747 : ¬ 926747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926767 : Nat.Prime 926767 := by norm_num
theorem hc1926767 : (K28Cubic.c1 : ZMod 926767) ≠ 0 := by decide
theorem hpExp926767 : ¬ 926767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926797 : Nat.Prime 926797 := by norm_num
theorem hc1926797 : (K28Cubic.c1 : ZMod 926797) ≠ 0 := by decide
theorem hpExp926797 : ¬ 926797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926819 : Nat.Prime 926819 := by norm_num
theorem hc1926819 : (K28Cubic.c1 : ZMod 926819) ≠ 0 := by decide
theorem hpExp926819 : ¬ 926819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926843 : Nat.Prime 926843 := by norm_num
theorem hc1926843 : (K28Cubic.c1 : ZMod 926843) ≠ 0 := by decide
theorem hpExp926843 : ¬ 926843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926851 : Nat.Prime 926851 := by norm_num
theorem hc1926851 : (K28Cubic.c1 : ZMod 926851) ≠ 0 := by decide
theorem hpExp926851 : ¬ 926851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926867 : Nat.Prime 926867 := by norm_num
theorem hc1926867 : (K28Cubic.c1 : ZMod 926867) ≠ 0 := by decide
theorem hpExp926867 : ¬ 926867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926879 : Nat.Prime 926879 := by norm_num
theorem hc1926879 : (K28Cubic.c1 : ZMod 926879) ≠ 0 := by decide
theorem hpExp926879 : ¬ 926879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926899 : Nat.Prime 926899 := by norm_num
theorem hc1926899 : (K28Cubic.c1 : ZMod 926899) ≠ 0 := by decide
theorem hpExp926899 : ¬ 926899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926903 : Nat.Prime 926903 := by norm_num
theorem hc1926903 : (K28Cubic.c1 : ZMod 926903) ≠ 0 := by decide
theorem hpExp926903 : ¬ 926903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926921 : Nat.Prime 926921 := by norm_num
theorem hc1926921 : (K28Cubic.c1 : ZMod 926921) ≠ 0 := by decide
theorem hpExp926921 : ¬ 926921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926957 : Nat.Prime 926957 := by norm_num
theorem hc1926957 : (K28Cubic.c1 : ZMod 926957) ≠ 0 := by decide
theorem hpExp926957 : ¬ 926957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp926963 : Nat.Prime 926963 := by norm_num
theorem hc1926963 : (K28Cubic.c1 : ZMod 926963) ≠ 0 := by decide
theorem hpExp926963 : ¬ 926963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 926963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927007 : Nat.Prime 927007 := by norm_num
theorem hc1927007 : (K28Cubic.c1 : ZMod 927007) ≠ 0 := by decide
theorem hpExp927007 : ¬ 927007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927049 : Nat.Prime 927049 := by norm_num
theorem hc1927049 : (K28Cubic.c1 : ZMod 927049) ≠ 0 := by decide
theorem hpExp927049 : ¬ 927049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927077 : Nat.Prime 927077 := by norm_num
theorem hc1927077 : (K28Cubic.c1 : ZMod 927077) ≠ 0 := by decide
theorem hpExp927077 : ¬ 927077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927083 : Nat.Prime 927083 := by norm_num
theorem hc1927083 : (K28Cubic.c1 : ZMod 927083) ≠ 0 := by decide
theorem hpExp927083 : ¬ 927083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927089 : Nat.Prime 927089 := by norm_num
theorem hc1927089 : (K28Cubic.c1 : ZMod 927089) ≠ 0 := by decide
theorem hpExp927089 : ¬ 927089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927097 : Nat.Prime 927097 := by norm_num
theorem hc1927097 : (K28Cubic.c1 : ZMod 927097) ≠ 0 := by decide
theorem hpExp927097 : ¬ 927097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927137 : Nat.Prime 927137 := by norm_num
theorem hc1927137 : (K28Cubic.c1 : ZMod 927137) ≠ 0 := by decide
theorem hpExp927137 : ¬ 927137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927149 : Nat.Prime 927149 := by norm_num
theorem hc1927149 : (K28Cubic.c1 : ZMod 927149) ≠ 0 := by decide
theorem hpExp927149 : ¬ 927149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927167 : Nat.Prime 927167 := by norm_num
theorem hc1927167 : (K28Cubic.c1 : ZMod 927167) ≠ 0 := by decide
theorem hpExp927167 : ¬ 927167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927191 : Nat.Prime 927191 := by norm_num
theorem hc1927191 : (K28Cubic.c1 : ZMod 927191) ≠ 0 := by decide
theorem hpExp927191 : ¬ 927191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927259 : Nat.Prime 927259 := by norm_num
theorem hc1927259 : (K28Cubic.c1 : ZMod 927259) ≠ 0 := by decide
theorem hpExp927259 : ¬ 927259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927287 : Nat.Prime 927287 := by norm_num
theorem hc1927287 : (K28Cubic.c1 : ZMod 927287) ≠ 0 := by decide
theorem hpExp927287 : ¬ 927287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927301 : Nat.Prime 927301 := by norm_num
theorem hc1927301 : (K28Cubic.c1 : ZMod 927301) ≠ 0 := by decide
theorem hpExp927301 : ¬ 927301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927313 : Nat.Prime 927313 := by norm_num
theorem hc1927313 : (K28Cubic.c1 : ZMod 927313) ≠ 0 := by decide
theorem hpExp927313 : ¬ 927313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927317 : Nat.Prime 927317 := by norm_num
theorem hc1927317 : (K28Cubic.c1 : ZMod 927317) ≠ 0 := by decide
theorem hpExp927317 : ¬ 927317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927323 : Nat.Prime 927323 := by norm_num
theorem hc1927323 : (K28Cubic.c1 : ZMod 927323) ≠ 0 := by decide
theorem hpExp927323 : ¬ 927323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927397 : Nat.Prime 927397 := by norm_num
theorem hc1927397 : (K28Cubic.c1 : ZMod 927397) ≠ 0 := by decide
theorem hpExp927397 : ¬ 927397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927431 : Nat.Prime 927431 := by norm_num
theorem hc1927431 : (K28Cubic.c1 : ZMod 927431) ≠ 0 := by decide
theorem hpExp927431 : ¬ 927431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927439 : Nat.Prime 927439 := by norm_num
theorem hc1927439 : (K28Cubic.c1 : ZMod 927439) ≠ 0 := by decide
theorem hpExp927439 : ¬ 927439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927491 : Nat.Prime 927491 := by norm_num
theorem hc1927491 : (K28Cubic.c1 : ZMod 927491) ≠ 0 := by decide
theorem hpExp927491 : ¬ 927491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927497 : Nat.Prime 927497 := by norm_num
theorem hc1927497 : (K28Cubic.c1 : ZMod 927497) ≠ 0 := by decide
theorem hpExp927497 : ¬ 927497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927517 : Nat.Prime 927517 := by norm_num
theorem hc1927517 : (K28Cubic.c1 : ZMod 927517) ≠ 0 := by decide
theorem hpExp927517 : ¬ 927517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927533 : Nat.Prime 927533 := by norm_num
theorem hc1927533 : (K28Cubic.c1 : ZMod 927533) ≠ 0 := by decide
theorem hpExp927533 : ¬ 927533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927541 : Nat.Prime 927541 := by norm_num
theorem hc1927541 : (K28Cubic.c1 : ZMod 927541) ≠ 0 := by decide
theorem hpExp927541 : ¬ 927541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927557 : Nat.Prime 927557 := by norm_num
theorem hc1927557 : (K28Cubic.c1 : ZMod 927557) ≠ 0 := by decide
theorem hpExp927557 : ¬ 927557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927569 : Nat.Prime 927569 := by norm_num
theorem hc1927569 : (K28Cubic.c1 : ZMod 927569) ≠ 0 := by decide
theorem hpExp927569 : ¬ 927569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927629 : Nat.Prime 927629 := by norm_num
theorem hc1927629 : (K28Cubic.c1 : ZMod 927629) ≠ 0 := by decide
theorem hpExp927629 : ¬ 927629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927643 : Nat.Prime 927643 := by norm_num
theorem hc1927643 : (K28Cubic.c1 : ZMod 927643) ≠ 0 := by decide
theorem hpExp927643 : ¬ 927643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927649 : Nat.Prime 927649 := by norm_num
theorem hc1927649 : (K28Cubic.c1 : ZMod 927649) ≠ 0 := by decide
theorem hpExp927649 : ¬ 927649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927653 : Nat.Prime 927653 := by norm_num
theorem hc1927653 : (K28Cubic.c1 : ZMod 927653) ≠ 0 := by decide
theorem hpExp927653 : ¬ 927653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927671 : Nat.Prime 927671 := by norm_num
theorem hc1927671 : (K28Cubic.c1 : ZMod 927671) ≠ 0 := by decide
theorem hpExp927671 : ¬ 927671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927677 : Nat.Prime 927677 := by norm_num
theorem hc1927677 : (K28Cubic.c1 : ZMod 927677) ≠ 0 := by decide
theorem hpExp927677 : ¬ 927677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927727 : Nat.Prime 927727 := by norm_num
theorem hc1927727 : (K28Cubic.c1 : ZMod 927727) ≠ 0 := by decide
theorem hpExp927727 : ¬ 927727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927743 : Nat.Prime 927743 := by norm_num
theorem hc1927743 : (K28Cubic.c1 : ZMod 927743) ≠ 0 := by decide
theorem hpExp927743 : ¬ 927743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927769 : Nat.Prime 927769 := by norm_num
theorem hc1927769 : (K28Cubic.c1 : ZMod 927769) ≠ 0 := by decide
theorem hpExp927769 : ¬ 927769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927779 : Nat.Prime 927779 := by norm_num
theorem hc1927779 : (K28Cubic.c1 : ZMod 927779) ≠ 0 := by decide
theorem hpExp927779 : ¬ 927779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927821 : Nat.Prime 927821 := by norm_num
theorem hc1927821 : (K28Cubic.c1 : ZMod 927821) ≠ 0 := by decide
theorem hpExp927821 : ¬ 927821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927847 : Nat.Prime 927847 := by norm_num
theorem hc1927847 : (K28Cubic.c1 : ZMod 927847) ≠ 0 := by decide
theorem hpExp927847 : ¬ 927847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927853 : Nat.Prime 927853 := by norm_num
theorem hc1927853 : (K28Cubic.c1 : ZMod 927853) ≠ 0 := by decide
theorem hpExp927853 : ¬ 927853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927863 : Nat.Prime 927863 := by norm_num
theorem hc1927863 : (K28Cubic.c1 : ZMod 927863) ≠ 0 := by decide
theorem hpExp927863 : ¬ 927863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927967 : Nat.Prime 927967 := by norm_num
theorem hc1927967 : (K28Cubic.c1 : ZMod 927967) ≠ 0 := by decide
theorem hpExp927967 : ¬ 927967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp927973 : Nat.Prime 927973 := by norm_num
theorem hc1927973 : (K28Cubic.c1 : ZMod 927973) ≠ 0 := by decide
theorem hpExp927973 : ¬ 927973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 927973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928043 : Nat.Prime 928043 := by norm_num
theorem hc1928043 : (K28Cubic.c1 : ZMod 928043) ≠ 0 := by decide
theorem hpExp928043 : ¬ 928043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928063 : Nat.Prime 928063 := by norm_num
theorem hc1928063 : (K28Cubic.c1 : ZMod 928063) ≠ 0 := by decide
theorem hpExp928063 : ¬ 928063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928079 : Nat.Prime 928079 := by norm_num
theorem hc1928079 : (K28Cubic.c1 : ZMod 928079) ≠ 0 := by decide
theorem hpExp928079 : ¬ 928079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928099 : Nat.Prime 928099 := by norm_num
theorem hc1928099 : (K28Cubic.c1 : ZMod 928099) ≠ 0 := by decide
theorem hpExp928099 : ¬ 928099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block72960

/-- Raw-root certificates 72960 through 73215; original columns are stored explicitly. -/
def cert72960 : Fin 256 → RootCert := ![
  { original := ⟨72977, by norm_num⟩, p := 924299, hp := Block72960.hp924299, r := 465135, t := 99514, hrt := by decide, hc1 := Block72960.hc1924299, hpExp := Block72960.hpExp924299, ht := by decide },
  { original := ⟨72978, by norm_num⟩, p := 924337, hp := Block72960.hp924337, r := 190956, t := 487842, hrt := by decide, hc1 := Block72960.hc1924337, hpExp := Block72960.hpExp924337, ht := by decide },
  { original := ⟨72979, by norm_num⟩, p := 924359, hp := Block72960.hp924359, r := 643372, t := 355429, hrt := by decide, hc1 := Block72960.hc1924359, hpExp := Block72960.hpExp924359, ht := by decide },
  { original := ⟨72980, by norm_num⟩, p := 924397, hp := Block72960.hp924397, r := 286386, t := 259759, hrt := by decide, hc1 := Block72960.hc1924397, hpExp := Block72960.hpExp924397, ht := by decide },
  { original := ⟨72981, by norm_num⟩, p := 924401, hp := Block72960.hp924401, r := 742707, t := 442827, hrt := by decide, hc1 := Block72960.hc1924401, hpExp := Block72960.hpExp924401, ht := by decide },
  { original := ⟨72982, by norm_num⟩, p := 924403, hp := Block72960.hp924403, r := 851638, t := 265987, hrt := by decide, hc1 := Block72960.hc1924403, hpExp := Block72960.hpExp924403, ht := by decide },
  { original := ⟨72983, by norm_num⟩, p := 924421, hp := Block72960.hp924421, r := 261520, t := 758223, hrt := by decide, hc1 := Block72960.hc1924421, hpExp := Block72960.hpExp924421, ht := by decide },
  { original := ⟨72984, by norm_num⟩, p := 924431, hp := Block72960.hp924431, r := 663181, t := 361045, hrt := by decide, hc1 := Block72960.hc1924431, hpExp := Block72960.hpExp924431, ht := by decide },
  { original := ⟨72985, by norm_num⟩, p := 924437, hp := Block72960.hp924437, r := 744422, t := 764289, hrt := by decide, hc1 := Block72960.hc1924437, hpExp := Block72960.hpExp924437, ht := by decide },
  { original := ⟨72986, by norm_num⟩, p := 924493, hp := Block72960.hp924493, r := 795986, t := 798662, hrt := by decide, hc1 := Block72960.hc1924493, hpExp := Block72960.hpExp924493, ht := by decide },
  { original := ⟨72987, by norm_num⟩, p := 924499, hp := Block72960.hp924499, r := 869818, t := 183685, hrt := by decide, hc1 := Block72960.hc1924499, hpExp := Block72960.hpExp924499, ht := by decide },
  { original := ⟨72988, by norm_num⟩, p := 924503, hp := Block72960.hp924503, r := 836581, t := 752322, hrt := by decide, hc1 := Block72960.hc1924503, hpExp := Block72960.hpExp924503, ht := by decide },
  { original := ⟨72989, by norm_num⟩, p := 924527, hp := Block72960.hp924527, r := 399986, t := 572849, hrt := by decide, hc1 := Block72960.hc1924527, hpExp := Block72960.hpExp924527, ht := by decide },
  { original := ⟨72990, by norm_num⟩, p := 924529, hp := Block72960.hp924529, r := 690663, t := 453360, hrt := by decide, hc1 := Block72960.hc1924529, hpExp := Block72960.hpExp924529, ht := by decide },
  { original := ⟨72991, by norm_num⟩, p := 924551, hp := Block72960.hp924551, r := 333599, t := 362990, hrt := by decide, hc1 := Block72960.hc1924551, hpExp := Block72960.hpExp924551, ht := by decide },
  { original := ⟨72992, by norm_num⟩, p := 924551, hp := Block72960.hp924551, r := 586741, t := 867529, hrt := by decide, hc1 := Block72960.hc1924551, hpExp := Block72960.hpExp924551, ht := by decide },
  { original := ⟨72993, by norm_num⟩, p := 924551, hp := Block72960.hp924551, r := 868592, t := 618583, hrt := by decide, hc1 := Block72960.hc1924551, hpExp := Block72960.hpExp924551, ht := by decide },
  { original := ⟨72994, by norm_num⟩, p := 924601, hp := Block72960.hp924601, r := 236841, t := 371372, hrt := by decide, hc1 := Block72960.hc1924601, hpExp := Block72960.hpExp924601, ht := by decide },
  { original := ⟨72995, by norm_num⟩, p := 924601, hp := Block72960.hp924601, r := 634373, t := 563104, hrt := by decide, hc1 := Block72960.hc1924601, hpExp := Block72960.hpExp924601, ht := by decide },
  { original := ⟨72996, by norm_num⟩, p := 924601, hp := Block72960.hp924601, r := 722737, t := 914726, hrt := by decide, hc1 := Block72960.hc1924601, hpExp := Block72960.hpExp924601, ht := by decide },
  { original := ⟨72997, by norm_num⟩, p := 924617, hp := Block72960.hp924617, r := 577658, t := 342851, hrt := by decide, hc1 := Block72960.hc1924617, hpExp := Block72960.hpExp924617, ht := by decide },
  { original := ⟨72998, by norm_num⟩, p := 924659, hp := Block72960.hp924659, r := 45607, t := 373104, hrt := by decide, hc1 := Block72960.hc1924659, hpExp := Block72960.hpExp924659, ht := by decide },
  { original := ⟨72999, by norm_num⟩, p := 924661, hp := Block72960.hp924661, r := 355043, t := 594542, hrt := by decide, hc1 := Block72960.hc1924661, hpExp := Block72960.hpExp924661, ht := by decide },
  { original := ⟨73000, by norm_num⟩, p := 924683, hp := Block72960.hp924683, r := 585309, t := 565761, hrt := by decide, hc1 := Block72960.hc1924683, hpExp := Block72960.hpExp924683, ht := by decide },
  { original := ⟨73001, by norm_num⟩, p := 924697, hp := Block72960.hp924697, r := 719092, t := 330529, hrt := by decide, hc1 := Block72960.hc1924697, hpExp := Block72960.hpExp924697, ht := by decide },
  { original := ⟨73002, by norm_num⟩, p := 924731, hp := Block72960.hp924731, r := 231341, t := 27129, hrt := by decide, hc1 := Block72960.hc1924731, hpExp := Block72960.hpExp924731, ht := by decide },
  { original := ⟨73003, by norm_num⟩, p := 924743, hp := Block72960.hp924743, r := 18355, t := 777802, hrt := by decide, hc1 := Block72960.hc1924743, hpExp := Block72960.hpExp924743, ht := by decide },
  { original := ⟨73004, by norm_num⟩, p := 924743, hp := Block72960.hp924743, r := 18914, t := 714174, hrt := by decide, hc1 := Block72960.hc1924743, hpExp := Block72960.hpExp924743, ht := by decide },
  { original := ⟨73005, by norm_num⟩, p := 924743, hp := Block72960.hp924743, r := 763551, t := 357510, hrt := by decide, hc1 := Block72960.hc1924743, hpExp := Block72960.hpExp924743, ht := by decide },
  { original := ⟨73006, by norm_num⟩, p := 924751, hp := Block72960.hp924751, r := 407968, t := 290102, hrt := by decide, hc1 := Block72960.hc1924751, hpExp := Block72960.hpExp924751, ht := by decide },
  { original := ⟨73007, by norm_num⟩, p := 924757, hp := Block72960.hp924757, r := 124038, t := 249032, hrt := by decide, hc1 := Block72960.hc1924757, hpExp := Block72960.hpExp924757, ht := by decide },
  { original := ⟨73008, by norm_num⟩, p := 924757, hp := Block72960.hp924757, r := 320968, t := 430149, hrt := by decide, hc1 := Block72960.hc1924757, hpExp := Block72960.hpExp924757, ht := by decide },
  { original := ⟨73009, by norm_num⟩, p := 924757, hp := Block72960.hp924757, r := 541743, t := 245576, hrt := by decide, hc1 := Block72960.hc1924757, hpExp := Block72960.hpExp924757, ht := by decide },
  { original := ⟨73010, by norm_num⟩, p := 924769, hp := Block72960.hp924769, r := 153345, t := 160590, hrt := by decide, hc1 := Block72960.hc1924769, hpExp := Block72960.hpExp924769, ht := by decide },
  { original := ⟨73011, by norm_num⟩, p := 924773, hp := Block72960.hp924773, r := 759353, t := 85080, hrt := by decide, hc1 := Block72960.hc1924773, hpExp := Block72960.hpExp924773, ht := by decide },
  { original := ⟨73012, by norm_num⟩, p := 924779, hp := Block72960.hp924779, r := 220166, t := 283701, hrt := by decide, hc1 := Block72960.hc1924779, hpExp := Block72960.hpExp924779, ht := by decide },
  { original := ⟨73013, by norm_num⟩, p := 924779, hp := Block72960.hp924779, r := 362204, t := 784364, hrt := by decide, hc1 := Block72960.hc1924779, hpExp := Block72960.hpExp924779, ht := by decide },
  { original := ⟨73014, by norm_num⟩, p := 924779, hp := Block72960.hp924779, r := 794470, t := 781493, hrt := by decide, hc1 := Block72960.hc1924779, hpExp := Block72960.hpExp924779, ht := by decide },
  { original := ⟨73015, by norm_num⟩, p := 924793, hp := Block72960.hp924793, r := 61349, t := 361379, hrt := by decide, hc1 := Block72960.hc1924793, hpExp := Block72960.hpExp924793, ht := by decide },
  { original := ⟨73016, by norm_num⟩, p := 924809, hp := Block72960.hp924809, r := 6861, t := 564806, hrt := by decide, hc1 := Block72960.hc1924809, hpExp := Block72960.hpExp924809, ht := by decide },
  { original := ⟨73017, by norm_num⟩, p := 924809, hp := Block72960.hp924809, r := 67885, t := 779893, hrt := by decide, hc1 := Block72960.hc1924809, hpExp := Block72960.hpExp924809, ht := by decide },
  { original := ⟨73018, by norm_num⟩, p := 924809, hp := Block72960.hp924809, r := 138962, t := 504919, hrt := by decide, hc1 := Block72960.hc1924809, hpExp := Block72960.hpExp924809, ht := by decide },
  { original := ⟨73019, by norm_num⟩, p := 924811, hp := Block72960.hp924811, r := 29188, t := 11792, hrt := by decide, hc1 := Block72960.hc1924811, hpExp := Block72960.hpExp924811, ht := by decide },
  { original := ⟨73020, by norm_num⟩, p := 924829, hp := Block72960.hp924829, r := 777659, t := 664820, hrt := by decide, hc1 := Block72960.hc1924829, hpExp := Block72960.hpExp924829, ht := by decide },
  { original := ⟨73021, by norm_num⟩, p := 924841, hp := Block72960.hp924841, r := 740127, t := 483504, hrt := by decide, hc1 := Block72960.hc1924841, hpExp := Block72960.hpExp924841, ht := by decide },
  { original := ⟨73022, by norm_num⟩, p := 924907, hp := Block72960.hp924907, r := 332167, t := 166999, hrt := by decide, hc1 := Block72960.hc1924907, hpExp := Block72960.hpExp924907, ht := by decide },
  { original := ⟨73023, by norm_num⟩, p := 924907, hp := Block72960.hp924907, r := 893747, t := 553558, hrt := by decide, hc1 := Block72960.hc1924907, hpExp := Block72960.hpExp924907, ht := by decide },
  { original := ⟨73024, by norm_num⟩, p := 924907, hp := Block72960.hp924907, r := 920140, t := 204350, hrt := by decide, hc1 := Block72960.hc1924907, hpExp := Block72960.hpExp924907, ht := by decide },
  { original := ⟨73025, by norm_num⟩, p := 924967, hp := Block72960.hp924967, r := 94398, t := 255890, hrt := by decide, hc1 := Block72960.hc1924967, hpExp := Block72960.hpExp924967, ht := by decide },
  { original := ⟨73026, by norm_num⟩, p := 924997, hp := Block72960.hp924997, r := 146648, t := 377715, hrt := by decide, hc1 := Block72960.hc1924997, hpExp := Block72960.hpExp924997, ht := by decide },
  { original := ⟨73027, by norm_num⟩, p := 925033, hp := Block72960.hp925033, r := 295290, t := 556063, hrt := by decide, hc1 := Block72960.hc1925033, hpExp := Block72960.hpExp925033, ht := by decide },
  { original := ⟨73028, by norm_num⟩, p := 925033, hp := Block72960.hp925033, r := 480364, t := 620734, hrt := by decide, hc1 := Block72960.hc1925033, hpExp := Block72960.hpExp925033, ht := by decide },
  { original := ⟨73029, by norm_num⟩, p := 925033, hp := Block72960.hp925033, r := 843303, t := 673269, hrt := by decide, hc1 := Block72960.hc1925033, hpExp := Block72960.hpExp925033, ht := by decide },
  { original := ⟨73030, by norm_num⟩, p := 925051, hp := Block72960.hp925051, r := 767688, t := 506232, hrt := by decide, hc1 := Block72960.hc1925051, hpExp := Block72960.hpExp925051, ht := by decide },
  { original := ⟨73031, by norm_num⟩, p := 925073, hp := Block72960.hp925073, r := 16037, t := 39232, hrt := by decide, hc1 := Block72960.hc1925073, hpExp := Block72960.hpExp925073, ht := by decide },
  { original := ⟨73032, by norm_num⟩, p := 925079, hp := Block72960.hp925079, r := 59711, t := 632852, hrt := by decide, hc1 := Block72960.hc1925079, hpExp := Block72960.hpExp925079, ht := by decide },
  { original := ⟨73033, by norm_num⟩, p := 925087, hp := Block72960.hp925087, r := 888632, t := 776457, hrt := by decide, hc1 := Block72960.hc1925087, hpExp := Block72960.hpExp925087, ht := by decide },
  { original := ⟨73034, by norm_num⟩, p := 925109, hp := Block72960.hp925109, r := 675979, t := 59126, hrt := by decide, hc1 := Block72960.hc1925109, hpExp := Block72960.hpExp925109, ht := by decide },
  { original := ⟨73035, by norm_num⟩, p := 925117, hp := Block72960.hp925117, r := 152778, t := 861064, hrt := by decide, hc1 := Block72960.hc1925117, hpExp := Block72960.hpExp925117, ht := by decide },
  { original := ⟨73036, by norm_num⟩, p := 925163, hp := Block72960.hp925163, r := 803037, t := 710467, hrt := by decide, hc1 := Block72960.hc1925163, hpExp := Block72960.hpExp925163, ht := by decide },
  { original := ⟨73037, by norm_num⟩, p := 925181, hp := Block72960.hp925181, r := 219450, t := 514890, hrt := by decide, hc1 := Block72960.hc1925181, hpExp := Block72960.hpExp925181, ht := by decide },
  { original := ⟨73038, by norm_num⟩, p := 925193, hp := Block72960.hp925193, r := 278122, t := 508567, hrt := by decide, hc1 := Block72960.hc1925193, hpExp := Block72960.hpExp925193, ht := by decide },
  { original := ⟨73039, by norm_num⟩, p := 925237, hp := Block72960.hp925237, r := 374744, t := 343564, hrt := by decide, hc1 := Block72960.hc1925237, hpExp := Block72960.hpExp925237, ht := by decide },
  { original := ⟨73040, by norm_num⟩, p := 925237, hp := Block72960.hp925237, r := 434008, t := 415890, hrt := by decide, hc1 := Block72960.hc1925237, hpExp := Block72960.hpExp925237, ht := by decide },
  { original := ⟨73041, by norm_num⟩, p := 925237, hp := Block72960.hp925237, r := 820446, t := 165783, hrt := by decide, hc1 := Block72960.hc1925237, hpExp := Block72960.hpExp925237, ht := by decide },
  { original := ⟨73042, by norm_num⟩, p := 925241, hp := Block72960.hp925241, r := 71405, t := 615590, hrt := by decide, hc1 := Block72960.hc1925241, hpExp := Block72960.hpExp925241, ht := by decide },
  { original := ⟨73043, by norm_num⟩, p := 925291, hp := Block72960.hp925291, r := 705018, t := 399603, hrt := by decide, hc1 := Block72960.hc1925291, hpExp := Block72960.hpExp925291, ht := by decide },
  { original := ⟨73044, by norm_num⟩, p := 925307, hp := Block72960.hp925307, r := 371145, t := 354585, hrt := by decide, hc1 := Block72960.hc1925307, hpExp := Block72960.hpExp925307, ht := by decide },
  { original := ⟨73045, by norm_num⟩, p := 925349, hp := Block72960.hp925349, r := 643382, t := 704414, hrt := by decide, hc1 := Block72960.hc1925349, hpExp := Block72960.hpExp925349, ht := by decide },
  { original := ⟨73046, by norm_num⟩, p := 925369, hp := Block72960.hp925369, r := 411757, t := 767861, hrt := by decide, hc1 := Block72960.hc1925369, hpExp := Block72960.hpExp925369, ht := by decide },
  { original := ⟨73047, by norm_num⟩, p := 925387, hp := Block72960.hp925387, r := 335159, t := 345203, hrt := by decide, hc1 := Block72960.hc1925387, hpExp := Block72960.hpExp925387, ht := by decide },
  { original := ⟨73048, by norm_num⟩, p := 925391, hp := Block72960.hp925391, r := 46254, t := 864633, hrt := by decide, hc1 := Block72960.hc1925391, hpExp := Block72960.hpExp925391, ht := by decide },
  { original := ⟨73049, by norm_num⟩, p := 925391, hp := Block72960.hp925391, r := 122804, t := 171080, hrt := by decide, hc1 := Block72960.hc1925391, hpExp := Block72960.hpExp925391, ht := by decide },
  { original := ⟨73050, by norm_num⟩, p := 925391, hp := Block72960.hp925391, r := 699789, t := 815069, hrt := by decide, hc1 := Block72960.hc1925391, hpExp := Block72960.hpExp925391, ht := by decide },
  { original := ⟨73051, by norm_num⟩, p := 925409, hp := Block72960.hp925409, r := 881003, t := 160765, hrt := by decide, hc1 := Block72960.hc1925409, hpExp := Block72960.hpExp925409, ht := by decide },
  { original := ⟨73052, by norm_num⟩, p := 925423, hp := Block72960.hp925423, r := 552182, t := 878511, hrt := by decide, hc1 := Block72960.hc1925423, hpExp := Block72960.hpExp925423, ht := by decide },
  { original := ⟨73053, by norm_num⟩, p := 925447, hp := Block72960.hp925447, r := 740034, t := 694477, hrt := by decide, hc1 := Block72960.hc1925447, hpExp := Block72960.hpExp925447, ht := by decide },
  { original := ⟨73054, by norm_num⟩, p := 925469, hp := Block72960.hp925469, r := 618335, t := 61277, hrt := by decide, hc1 := Block72960.hc1925469, hpExp := Block72960.hpExp925469, ht := by decide },
  { original := ⟨73055, by norm_num⟩, p := 925487, hp := Block72960.hp925487, r := 366986, t := 336781, hrt := by decide, hc1 := Block72960.hc1925487, hpExp := Block72960.hpExp925487, ht := by decide },
  { original := ⟨73056, by norm_num⟩, p := 925513, hp := Block72960.hp925513, r := 562618, t := 362092, hrt := by decide, hc1 := Block72960.hc1925513, hpExp := Block72960.hpExp925513, ht := by decide },
  { original := ⟨73057, by norm_num⟩, p := 925517, hp := Block72960.hp925517, r := 876182, t := 172166, hrt := by decide, hc1 := Block72960.hc1925517, hpExp := Block72960.hpExp925517, ht := by decide },
  { original := ⟨73058, by norm_num⟩, p := 925523, hp := Block72960.hp925523, r := 237534, t := 259510, hrt := by decide, hc1 := Block72960.hc1925523, hpExp := Block72960.hpExp925523, ht := by decide },
  { original := ⟨73059, by norm_num⟩, p := 925579, hp := Block72960.hp925579, r := 595346, t := 860330, hrt := by decide, hc1 := Block72960.hc1925579, hpExp := Block72960.hpExp925579, ht := by decide },
  { original := ⟨73060, by norm_num⟩, p := 925597, hp := Block72960.hp925597, r := 615523, t := 534843, hrt := by decide, hc1 := Block72960.hc1925597, hpExp := Block72960.hpExp925597, ht := by decide },
  { original := ⟨73061, by norm_num⟩, p := 925607, hp := Block72960.hp925607, r := 334687, t := 837431, hrt := by decide, hc1 := Block72960.hc1925607, hpExp := Block72960.hpExp925607, ht := by decide },
  { original := ⟨73062, by norm_num⟩, p := 925607, hp := Block72960.hp925607, r := 799064, t := 77331, hrt := by decide, hc1 := Block72960.hc1925607, hpExp := Block72960.hpExp925607, ht := by decide },
  { original := ⟨73063, by norm_num⟩, p := 925607, hp := Block72960.hp925607, r := 834269, t := 10845, hrt := by decide, hc1 := Block72960.hc1925607, hpExp := Block72960.hpExp925607, ht := by decide },
  { original := ⟨73064, by norm_num⟩, p := 925619, hp := Block72960.hp925619, r := 232330, t := 390452, hrt := by decide, hc1 := Block72960.hc1925619, hpExp := Block72960.hpExp925619, ht := by decide },
  { original := ⟨73065, by norm_num⟩, p := 925621, hp := Block72960.hp925621, r := 174326, t := 398027, hrt := by decide, hc1 := Block72960.hc1925621, hpExp := Block72960.hpExp925621, ht := by decide },
  { original := ⟨73066, by norm_num⟩, p := 925649, hp := Block72960.hp925649, r := 581931, t := 835010, hrt := by decide, hc1 := Block72960.hc1925649, hpExp := Block72960.hpExp925649, ht := by decide },
  { original := ⟨73067, by norm_num⟩, p := 925663, hp := Block72960.hp925663, r := 323814, t := 853161, hrt := by decide, hc1 := Block72960.hc1925663, hpExp := Block72960.hpExp925663, ht := by decide },
  { original := ⟨73068, by norm_num⟩, p := 925669, hp := Block72960.hp925669, r := 167480, t := 604436, hrt := by decide, hc1 := Block72960.hc1925669, hpExp := Block72960.hpExp925669, ht := by decide },
  { original := ⟨73069, by norm_num⟩, p := 925679, hp := Block72960.hp925679, r := 139001, t := 481723, hrt := by decide, hc1 := Block72960.hc1925679, hpExp := Block72960.hpExp925679, ht := by decide },
  { original := ⟨73070, by norm_num⟩, p := 925679, hp := Block72960.hp925679, r := 422954, t := 420161, hrt := by decide, hc1 := Block72960.hc1925679, hpExp := Block72960.hpExp925679, ht := by decide },
  { original := ⟨73071, by norm_num⟩, p := 925679, hp := Block72960.hp925679, r := 875188, t := 23795, hrt := by decide, hc1 := Block72960.hc1925679, hpExp := Block72960.hpExp925679, ht := by decide },
  { original := ⟨73072, by norm_num⟩, p := 925721, hp := Block72960.hp925721, r := 310416, t := 735789, hrt := by decide, hc1 := Block72960.hc1925721, hpExp := Block72960.hpExp925721, ht := by decide },
  { original := ⟨73073, by norm_num⟩, p := 925721, hp := Block72960.hp925721, r := 422680, t := 513550, hrt := by decide, hc1 := Block72960.hc1925721, hpExp := Block72960.hpExp925721, ht := by decide },
  { original := ⟨73074, by norm_num⟩, p := 925721, hp := Block72960.hp925721, r := 846021, t := 602103, hrt := by decide, hc1 := Block72960.hc1925721, hpExp := Block72960.hpExp925721, ht := by decide },
  { original := ⟨73075, by norm_num⟩, p := 925733, hp := Block72960.hp925733, r := 131216, t := 467327, hrt := by decide, hc1 := Block72960.hc1925733, hpExp := Block72960.hpExp925733, ht := by decide },
  { original := ⟨73076, by norm_num⟩, p := 925783, hp := Block72960.hp925783, r := 400223, t := 908341, hrt := by decide, hc1 := Block72960.hc1925783, hpExp := Block72960.hpExp925783, ht := by decide },
  { original := ⟨73077, by norm_num⟩, p := 925789, hp := Block72960.hp925789, r := 371918, t := 269821, hrt := by decide, hc1 := Block72960.hc1925789, hpExp := Block72960.hpExp925789, ht := by decide },
  { original := ⟨73078, by norm_num⟩, p := 925823, hp := Block72960.hp925823, r := 482957, t := 350364, hrt := by decide, hc1 := Block72960.hc1925823, hpExp := Block72960.hpExp925823, ht := by decide },
  { original := ⟨73079, by norm_num⟩, p := 925831, hp := Block72960.hp925831, r := 182371, t := 544397, hrt := by decide, hc1 := Block72960.hc1925831, hpExp := Block72960.hpExp925831, ht := by decide },
  { original := ⟨73080, by norm_num⟩, p := 925831, hp := Block72960.hp925831, r := 301941, t := 851758, hrt := by decide, hc1 := Block72960.hc1925831, hpExp := Block72960.hpExp925831, ht := by decide },
  { original := ⟨73081, by norm_num⟩, p := 925831, hp := Block72960.hp925831, r := 368160, t := 455507, hrt := by decide, hc1 := Block72960.hc1925831, hpExp := Block72960.hpExp925831, ht := by decide },
  { original := ⟨73082, by norm_num⟩, p := 925891, hp := Block72960.hp925891, r := 650621, t := 550740, hrt := by decide, hc1 := Block72960.hc1925891, hpExp := Block72960.hpExp925891, ht := by decide },
  { original := ⟨73083, by norm_num⟩, p := 925901, hp := Block72960.hp925901, r := 156940, t := 436858, hrt := by decide, hc1 := Block72960.hc1925901, hpExp := Block72960.hpExp925901, ht := by decide },
  { original := ⟨73084, by norm_num⟩, p := 925913, hp := Block72960.hp925913, r := 738073, t := 875626, hrt := by decide, hc1 := Block72960.hc1925913, hpExp := Block72960.hpExp925913, ht := by decide },
  { original := ⟨73085, by norm_num⟩, p := 925921, hp := Block72960.hp925921, r := 410746, t := 720180, hrt := by decide, hc1 := Block72960.hc1925921, hpExp := Block72960.hpExp925921, ht := by decide },
  { original := ⟨73086, by norm_num⟩, p := 925937, hp := Block72960.hp925937, r := 316116, t := 286389, hrt := by decide, hc1 := Block72960.hc1925937, hpExp := Block72960.hpExp925937, ht := by decide },
  { original := ⟨73087, by norm_num⟩, p := 925943, hp := Block72960.hp925943, r := 377996, t := 673004, hrt := by decide, hc1 := Block72960.hc1925943, hpExp := Block72960.hpExp925943, ht := by decide },
  { original := ⟨73088, by norm_num⟩, p := 925961, hp := Block72960.hp925961, r := 387611, t := 190803, hrt := by decide, hc1 := Block72960.hc1925961, hpExp := Block72960.hpExp925961, ht := by decide },
  { original := ⟨73089, by norm_num⟩, p := 925987, hp := Block72960.hp925987, r := 659144, t := 794032, hrt := by decide, hc1 := Block72960.hc1925987, hpExp := Block72960.hpExp925987, ht := by decide },
  { original := ⟨73090, by norm_num⟩, p := 925997, hp := Block72960.hp925997, r := 862757, t := 842018, hrt := by decide, hc1 := Block72960.hc1925997, hpExp := Block72960.hpExp925997, ht := by decide },
  { original := ⟨73091, by norm_num⟩, p := 926017, hp := Block72960.hp926017, r := 746512, t := 585006, hrt := by decide, hc1 := Block72960.hc1926017, hpExp := Block72960.hpExp926017, ht := by decide },
  { original := ⟨73092, by norm_num⟩, p := 926033, hp := Block72960.hp926033, r := 102883, t := 145854, hrt := by decide, hc1 := Block72960.hc1926033, hpExp := Block72960.hpExp926033, ht := by decide },
  { original := ⟨73093, by norm_num⟩, p := 926087, hp := Block72960.hp926087, r := 114319, t := 211515, hrt := by decide, hc1 := Block72960.hc1926087, hpExp := Block72960.hpExp926087, ht := by decide },
  { original := ⟨73094, by norm_num⟩, p := 926089, hp := Block72960.hp926089, r := 760329, t := 322458, hrt := by decide, hc1 := Block72960.hc1926089, hpExp := Block72960.hpExp926089, ht := by decide },
  { original := ⟨73095, by norm_num⟩, p := 926099, hp := Block72960.hp926099, r := 63483, t := 385910, hrt := by decide, hc1 := Block72960.hc1926099, hpExp := Block72960.hpExp926099, ht := by decide },
  { original := ⟨73096, by norm_num⟩, p := 926099, hp := Block72960.hp926099, r := 320485, t := 658734, hrt := by decide, hc1 := Block72960.hc1926099, hpExp := Block72960.hpExp926099, ht := by decide },
  { original := ⟨73097, by norm_num⟩, p := 926099, hp := Block72960.hp926099, r := 497172, t := 807554, hrt := by decide, hc1 := Block72960.hc1926099, hpExp := Block72960.hpExp926099, ht := by decide },
  { original := ⟨73098, by norm_num⟩, p := 926129, hp := Block72960.hp926129, r := 234584, t := 85369, hrt := by decide, hc1 := Block72960.hc1926129, hpExp := Block72960.hpExp926129, ht := by decide },
  { original := ⟨73099, by norm_num⟩, p := 926131, hp := Block72960.hp926131, r := 872956, t := 274337, hrt := by decide, hc1 := Block72960.hc1926131, hpExp := Block72960.hpExp926131, ht := by decide },
  { original := ⟨73100, by norm_num⟩, p := 926153, hp := Block72960.hp926153, r := 913625, t := 516862, hrt := by decide, hc1 := Block72960.hc1926153, hpExp := Block72960.hpExp926153, ht := by decide },
  { original := ⟨73101, by norm_num⟩, p := 926179, hp := Block72960.hp926179, r := 338882, t := 239792, hrt := by decide, hc1 := Block72960.hc1926179, hpExp := Block72960.hpExp926179, ht := by decide },
  { original := ⟨73102, by norm_num⟩, p := 926183, hp := Block72960.hp926183, r := 100768, t := 475112, hrt := by decide, hc1 := Block72960.hc1926183, hpExp := Block72960.hpExp926183, ht := by decide },
  { original := ⟨73103, by norm_num⟩, p := 926183, hp := Block72960.hp926183, r := 720938, t := 604957, hrt := by decide, hc1 := Block72960.hc1926183, hpExp := Block72960.hpExp926183, ht := by decide },
  { original := ⟨73104, by norm_num⟩, p := 926183, hp := Block72960.hp926183, r := 860748, t := 772297, hrt := by decide, hc1 := Block72960.hc1926183, hpExp := Block72960.hpExp926183, ht := by decide },
  { original := ⟨73105, by norm_num⟩, p := 926203, hp := Block72960.hp926203, r := 762894, t := 430068, hrt := by decide, hc1 := Block72960.hc1926203, hpExp := Block72960.hpExp926203, ht := by decide },
  { original := ⟨73106, by norm_num⟩, p := 926239, hp := Block72960.hp926239, r := 6554, t := 23360, hrt := by decide, hc1 := Block72960.hc1926239, hpExp := Block72960.hpExp926239, ht := by decide },
  { original := ⟨73107, by norm_num⟩, p := 926239, hp := Block72960.hp926239, r := 414034, t := 313763, hrt := by decide, hc1 := Block72960.hc1926239, hpExp := Block72960.hpExp926239, ht := by decide },
  { original := ⟨73108, by norm_num⟩, p := 926239, hp := Block72960.hp926239, r := 524990, t := 589116, hrt := by decide, hc1 := Block72960.hc1926239, hpExp := Block72960.hpExp926239, ht := by decide },
  { original := ⟨73109, by norm_num⟩, p := 926251, hp := Block72960.hp926251, r := 151928, t := 224626, hrt := by decide, hc1 := Block72960.hc1926251, hpExp := Block72960.hpExp926251, ht := by decide },
  { original := ⟨73110, by norm_num⟩, p := 926293, hp := Block72960.hp926293, r := 699425, t := 768611, hrt := by decide, hc1 := Block72960.hc1926293, hpExp := Block72960.hpExp926293, ht := by decide },
  { original := ⟨73111, by norm_num⟩, p := 926327, hp := Block72960.hp926327, r := 15341, t := 718339, hrt := by decide, hc1 := Block72960.hc1926327, hpExp := Block72960.hpExp926327, ht := by decide },
  { original := ⟨73112, by norm_num⟩, p := 926353, hp := Block72960.hp926353, r := 73851, t := 108974, hrt := by decide, hc1 := Block72960.hc1926353, hpExp := Block72960.hpExp926353, ht := by decide },
  { original := ⟨73113, by norm_num⟩, p := 926353, hp := Block72960.hp926353, r := 140121, t := 298357, hrt := by decide, hc1 := Block72960.hc1926353, hpExp := Block72960.hpExp926353, ht := by decide },
  { original := ⟨73114, by norm_num⟩, p := 926353, hp := Block72960.hp926353, r := 881867, t := 519022, hrt := by decide, hc1 := Block72960.hc1926353, hpExp := Block72960.hpExp926353, ht := by decide },
  { original := ⟨73115, by norm_num⟩, p := 926357, hp := Block72960.hp926357, r := 424137, t := 674627, hrt := by decide, hc1 := Block72960.hc1926357, hpExp := Block72960.hpExp926357, ht := by decide },
  { original := ⟨73116, by norm_num⟩, p := 926399, hp := Block72960.hp926399, r := 33104, t := 676166, hrt := by decide, hc1 := Block72960.hc1926399, hpExp := Block72960.hpExp926399, ht := by decide },
  { original := ⟨73117, by norm_num⟩, p := 926399, hp := Block72960.hp926399, r := 101198, t := 886153, hrt := by decide, hc1 := Block72960.hc1926399, hpExp := Block72960.hpExp926399, ht := by decide },
  { original := ⟨73118, by norm_num⟩, p := 926399, hp := Block72960.hp926399, r := 376517, t := 290479, hrt := by decide, hc1 := Block72960.hc1926399, hpExp := Block72960.hpExp926399, ht := by decide },
  { original := ⟨73119, by norm_num⟩, p := 926411, hp := Block72960.hp926411, r := 476721, t := 412523, hrt := by decide, hc1 := Block72960.hc1926411, hpExp := Block72960.hpExp926411, ht := by decide },
  { original := ⟨73120, by norm_num⟩, p := 926423, hp := Block72960.hp926423, r := 207225, t := 675427, hrt := by decide, hc1 := Block72960.hc1926423, hpExp := Block72960.hpExp926423, ht := by decide },
  { original := ⟨73121, by norm_num⟩, p := 926437, hp := Block72960.hp926437, r := 443624, t := 83553, hrt := by decide, hc1 := Block72960.hc1926437, hpExp := Block72960.hpExp926437, ht := by decide },
  { original := ⟨73122, by norm_num⟩, p := 926461, hp := Block72960.hp926461, r := 102344, t := 17514, hrt := by decide, hc1 := Block72960.hc1926461, hpExp := Block72960.hpExp926461, ht := by decide },
  { original := ⟨73123, by norm_num⟩, p := 926461, hp := Block72960.hp926461, r := 179984, t := 364764, hrt := by decide, hc1 := Block72960.hc1926461, hpExp := Block72960.hpExp926461, ht := by decide },
  { original := ⟨73124, by norm_num⟩, p := 926461, hp := Block72960.hp926461, r := 856256, t := 544183, hrt := by decide, hc1 := Block72960.hc1926461, hpExp := Block72960.hpExp926461, ht := by decide },
  { original := ⟨73125, by norm_num⟩, p := 926467, hp := Block72960.hp926467, r := 646696, t := 177898, hrt := by decide, hc1 := Block72960.hc1926467, hpExp := Block72960.hpExp926467, ht := by decide },
  { original := ⟨73126, by norm_num⟩, p := 926489, hp := Block72960.hp926489, r := 784541, t := 819696, hrt := by decide, hc1 := Block72960.hc1926489, hpExp := Block72960.hpExp926489, ht := by decide },
  { original := ⟨73127, by norm_num⟩, p := 926537, hp := Block72960.hp926537, r := 4834, t := 248970, hrt := by decide, hc1 := Block72960.hc1926537, hpExp := Block72960.hpExp926537, ht := by decide },
  { original := ⟨73128, by norm_num⟩, p := 926537, hp := Block72960.hp926537, r := 241978, t := 402794, hrt := by decide, hc1 := Block72960.hc1926537, hpExp := Block72960.hpExp926537, ht := by decide },
  { original := ⟨73129, by norm_num⟩, p := 926537, hp := Block72960.hp926537, r := 401148, t := 274773, hrt := by decide, hc1 := Block72960.hc1926537, hpExp := Block72960.hpExp926537, ht := by decide },
  { original := ⟨73130, by norm_num⟩, p := 926557, hp := Block72960.hp926557, r := 590445, t := 215194, hrt := by decide, hc1 := Block72960.hc1926557, hpExp := Block72960.hpExp926557, ht := by decide },
  { original := ⟨73131, by norm_num⟩, p := 926581, hp := Block72960.hp926581, r := 629173, t := 535937, hrt := by decide, hc1 := Block72960.hc1926581, hpExp := Block72960.hpExp926581, ht := by decide },
  { original := ⟨73132, by norm_num⟩, p := 926617, hp := Block72960.hp926617, r := 2777, t := 117530, hrt := by decide, hc1 := Block72960.hc1926617, hpExp := Block72960.hpExp926617, ht := by decide },
  { original := ⟨73133, by norm_num⟩, p := 926633, hp := Block72960.hp926633, r := 370239, t := 706544, hrt := by decide, hc1 := Block72960.hc1926633, hpExp := Block72960.hpExp926633, ht := by decide },
  { original := ⟨73134, by norm_num⟩, p := 926657, hp := Block72960.hp926657, r := 235642, t := 34779, hrt := by decide, hc1 := Block72960.hc1926657, hpExp := Block72960.hpExp926657, ht := by decide },
  { original := ⟨73135, by norm_num⟩, p := 926657, hp := Block72960.hp926657, r := 340609, t := 132422, hrt := by decide, hc1 := Block72960.hc1926657, hpExp := Block72960.hpExp926657, ht := by decide },
  { original := ⟨73136, by norm_num⟩, p := 926657, hp := Block72960.hp926657, r := 459097, t := 759456, hrt := by decide, hc1 := Block72960.hc1926657, hpExp := Block72960.hpExp926657, ht := by decide },
  { original := ⟨73137, by norm_num⟩, p := 926659, hp := Block72960.hp926659, r := 141128, t := 523081, hrt := by decide, hc1 := Block72960.hc1926659, hpExp := Block72960.hpExp926659, ht := by decide },
  { original := ⟨73138, by norm_num⟩, p := 926669, hp := Block72960.hp926669, r := 34010, t := 158472, hrt := by decide, hc1 := Block72960.hc1926669, hpExp := Block72960.hpExp926669, ht := by decide },
  { original := ⟨73139, by norm_num⟩, p := 926669, hp := Block72960.hp926669, r := 282577, t := 78087, hrt := by decide, hc1 := Block72960.hc1926669, hpExp := Block72960.hpExp926669, ht := by decide },
  { original := ⟨73140, by norm_num⟩, p := 926669, hp := Block72960.hp926669, r := 563128, t := 690110, hrt := by decide, hc1 := Block72960.hc1926669, hpExp := Block72960.hpExp926669, ht := by decide },
  { original := ⟨73141, by norm_num⟩, p := 926671, hp := Block72960.hp926671, r := 66694, t := 102843, hrt := by decide, hc1 := Block72960.hc1926671, hpExp := Block72960.hpExp926671, ht := by decide },
  { original := ⟨73142, by norm_num⟩, p := 926689, hp := Block72960.hp926689, r := 747714, t := 504060, hrt := by decide, hc1 := Block72960.hc1926689, hpExp := Block72960.hpExp926689, ht := by decide },
  { original := ⟨73143, by norm_num⟩, p := 926707, hp := Block72960.hp926707, r := 249414, t := 846675, hrt := by decide, hc1 := Block72960.hc1926707, hpExp := Block72960.hpExp926707, ht := by decide },
  { original := ⟨73144, by norm_num⟩, p := 926741, hp := Block72960.hp926741, r := 678743, t := 848052, hrt := by decide, hc1 := Block72960.hc1926741, hpExp := Block72960.hpExp926741, ht := by decide },
  { original := ⟨73145, by norm_num⟩, p := 926741, hp := Block72960.hp926741, r := 830991, t := 255976, hrt := by decide, hc1 := Block72960.hc1926741, hpExp := Block72960.hpExp926741, ht := by decide },
  { original := ⟨73146, by norm_num⟩, p := 926741, hp := Block72960.hp926741, r := 911466, t := 749454, hrt := by decide, hc1 := Block72960.hc1926741, hpExp := Block72960.hpExp926741, ht := by decide },
  { original := ⟨73147, by norm_num⟩, p := 926747, hp := Block72960.hp926747, r := 252, t := 713862, hrt := by decide, hc1 := Block72960.hc1926747, hpExp := Block72960.hpExp926747, ht := by decide },
  { original := ⟨73148, by norm_num⟩, p := 926767, hp := Block72960.hp926767, r := 362349, t := 696109, hrt := by decide, hc1 := Block72960.hc1926767, hpExp := Block72960.hpExp926767, ht := by decide },
  { original := ⟨73149, by norm_num⟩, p := 926797, hp := Block72960.hp926797, r := 591738, t := 464850, hrt := by decide, hc1 := Block72960.hc1926797, hpExp := Block72960.hpExp926797, ht := by decide },
  { original := ⟨73150, by norm_num⟩, p := 926819, hp := Block72960.hp926819, r := 635394, t := 920967, hrt := by decide, hc1 := Block72960.hc1926819, hpExp := Block72960.hpExp926819, ht := by decide },
  { original := ⟨73151, by norm_num⟩, p := 926843, hp := Block72960.hp926843, r := 706288, t := 297861, hrt := by decide, hc1 := Block72960.hc1926843, hpExp := Block72960.hpExp926843, ht := by decide },
  { original := ⟨73152, by norm_num⟩, p := 926851, hp := Block72960.hp926851, r := 74391, t := 269862, hrt := by decide, hc1 := Block72960.hc1926851, hpExp := Block72960.hpExp926851, ht := by decide },
  { original := ⟨73153, by norm_num⟩, p := 926867, hp := Block72960.hp926867, r := 111794, t := 897966, hrt := by decide, hc1 := Block72960.hc1926867, hpExp := Block72960.hpExp926867, ht := by decide },
  { original := ⟨73154, by norm_num⟩, p := 926879, hp := Block72960.hp926879, r := 195882, t := 526698, hrt := by decide, hc1 := Block72960.hc1926879, hpExp := Block72960.hpExp926879, ht := by decide },
  { original := ⟨73155, by norm_num⟩, p := 926899, hp := Block72960.hp926899, r := 386456, t := 898685, hrt := by decide, hc1 := Block72960.hc1926899, hpExp := Block72960.hpExp926899, ht := by decide },
  { original := ⟨73156, by norm_num⟩, p := 926903, hp := Block72960.hp926903, r := 760936, t := 104993, hrt := by decide, hc1 := Block72960.hc1926903, hpExp := Block72960.hpExp926903, ht := by decide },
  { original := ⟨73157, by norm_num⟩, p := 926921, hp := Block72960.hp926921, r := 453651, t := 88310, hrt := by decide, hc1 := Block72960.hc1926921, hpExp := Block72960.hpExp926921, ht := by decide },
  { original := ⟨73158, by norm_num⟩, p := 926957, hp := Block72960.hp926957, r := 544360, t := 495037, hrt := by decide, hc1 := Block72960.hc1926957, hpExp := Block72960.hpExp926957, ht := by decide },
  { original := ⟨73159, by norm_num⟩, p := 926963, hp := Block72960.hp926963, r := 841479, t := 774307, hrt := by decide, hc1 := Block72960.hc1926963, hpExp := Block72960.hpExp926963, ht := by decide },
  { original := ⟨73160, by norm_num⟩, p := 927007, hp := Block72960.hp927007, r := 133899, t := 18701, hrt := by decide, hc1 := Block72960.hc1927007, hpExp := Block72960.hpExp927007, ht := by decide },
  { original := ⟨73161, by norm_num⟩, p := 927007, hp := Block72960.hp927007, r := 208572, t := 212590, hrt := by decide, hc1 := Block72960.hc1927007, hpExp := Block72960.hpExp927007, ht := by decide },
  { original := ⟨73162, by norm_num⟩, p := 927007, hp := Block72960.hp927007, r := 579736, t := 695716, hrt := by decide, hc1 := Block72960.hc1927007, hpExp := Block72960.hpExp927007, ht := by decide },
  { original := ⟨73163, by norm_num⟩, p := 927049, hp := Block72960.hp927049, r := 91360, t := 596029, hrt := by decide, hc1 := Block72960.hc1927049, hpExp := Block72960.hpExp927049, ht := by decide },
  { original := ⟨73164, by norm_num⟩, p := 927049, hp := Block72960.hp927049, r := 341557, t := 629679, hrt := by decide, hc1 := Block72960.hc1927049, hpExp := Block72960.hpExp927049, ht := by decide },
  { original := ⟨73165, by norm_num⟩, p := 927049, hp := Block72960.hp927049, r := 744310, t := 628390, hrt := by decide, hc1 := Block72960.hc1927049, hpExp := Block72960.hpExp927049, ht := by decide },
  { original := ⟨73166, by norm_num⟩, p := 927077, hp := Block72960.hp927077, r := 519391, t := 114562, hrt := by decide, hc1 := Block72960.hc1927077, hpExp := Block72960.hpExp927077, ht := by decide },
  { original := ⟨73167, by norm_num⟩, p := 927077, hp := Block72960.hp927077, r := 703044, t := 554123, hrt := by decide, hc1 := Block72960.hc1927077, hpExp := Block72960.hpExp927077, ht := by decide },
  { original := ⟨73168, by norm_num⟩, p := 927077, hp := Block72960.hp927077, r := 760171, t := 258392, hrt := by decide, hc1 := Block72960.hc1927077, hpExp := Block72960.hpExp927077, ht := by decide },
  { original := ⟨73169, by norm_num⟩, p := 927083, hp := Block72960.hp927083, r := 624485, t := 400739, hrt := by decide, hc1 := Block72960.hc1927083, hpExp := Block72960.hpExp927083, ht := by decide },
  { original := ⟨73170, by norm_num⟩, p := 927089, hp := Block72960.hp927089, r := 92110, t := 288356, hrt := by decide, hc1 := Block72960.hc1927089, hpExp := Block72960.hpExp927089, ht := by decide },
  { original := ⟨73171, by norm_num⟩, p := 927089, hp := Block72960.hp927089, r := 114362, t := 19620, hrt := by decide, hc1 := Block72960.hc1927089, hpExp := Block72960.hpExp927089, ht := by decide },
  { original := ⟨73172, by norm_num⟩, p := 927089, hp := Block72960.hp927089, r := 894099, t := 619113, hrt := by decide, hc1 := Block72960.hc1927089, hpExp := Block72960.hpExp927089, ht := by decide },
  { original := ⟨73173, by norm_num⟩, p := 927097, hp := Block72960.hp927097, r := 114175, t := 408334, hrt := by decide, hc1 := Block72960.hc1927097, hpExp := Block72960.hpExp927097, ht := by decide },
  { original := ⟨73174, by norm_num⟩, p := 927097, hp := Block72960.hp927097, r := 867718, t := 98548, hrt := by decide, hc1 := Block72960.hc1927097, hpExp := Block72960.hpExp927097, ht := by decide },
  { original := ⟨73175, by norm_num⟩, p := 927097, hp := Block72960.hp927097, r := 878661, t := 420215, hrt := by decide, hc1 := Block72960.hc1927097, hpExp := Block72960.hpExp927097, ht := by decide },
  { original := ⟨73176, by norm_num⟩, p := 927137, hp := Block72960.hp927137, r := 236050, t := 418260, hrt := by decide, hc1 := Block72960.hc1927137, hpExp := Block72960.hpExp927137, ht := by decide },
  { original := ⟨73177, by norm_num⟩, p := 927149, hp := Block72960.hp927149, r := 759393, t := 656522, hrt := by decide, hc1 := Block72960.hc1927149, hpExp := Block72960.hpExp927149, ht := by decide },
  { original := ⟨73178, by norm_num⟩, p := 927167, hp := Block72960.hp927167, r := 791427, t := 443944, hrt := by decide, hc1 := Block72960.hc1927167, hpExp := Block72960.hpExp927167, ht := by decide },
  { original := ⟨73179, by norm_num⟩, p := 927191, hp := Block72960.hp927191, r := 150896, t := 732807, hrt := by decide, hc1 := Block72960.hc1927191, hpExp := Block72960.hpExp927191, ht := by decide },
  { original := ⟨73180, by norm_num⟩, p := 927191, hp := Block72960.hp927191, r := 632750, t := 333164, hrt := by decide, hc1 := Block72960.hc1927191, hpExp := Block72960.hpExp927191, ht := by decide },
  { original := ⟨73181, by norm_num⟩, p := 927191, hp := Block72960.hp927191, r := 708399, t := 788411, hrt := by decide, hc1 := Block72960.hc1927191, hpExp := Block72960.hpExp927191, ht := by decide },
  { original := ⟨73182, by norm_num⟩, p := 927259, hp := Block72960.hp927259, r := 550278, t := 145208, hrt := by decide, hc1 := Block72960.hc1927259, hpExp := Block72960.hpExp927259, ht := by decide },
  { original := ⟨73183, by norm_num⟩, p := 927287, hp := Block72960.hp927287, r := 398945, t := 30115, hrt := by decide, hc1 := Block72960.hc1927287, hpExp := Block72960.hpExp927287, ht := by decide },
  { original := ⟨73184, by norm_num⟩, p := 927301, hp := Block72960.hp927301, r := 853392, t := 69484, hrt := by decide, hc1 := Block72960.hc1927301, hpExp := Block72960.hpExp927301, ht := by decide },
  { original := ⟨73185, by norm_num⟩, p := 927313, hp := Block72960.hp927313, r := 366776, t := 474553, hrt := by decide, hc1 := Block72960.hc1927313, hpExp := Block72960.hpExp927313, ht := by decide },
  { original := ⟨73186, by norm_num⟩, p := 927313, hp := Block72960.hp927313, r := 870815, t := 521740, hrt := by decide, hc1 := Block72960.hc1927313, hpExp := Block72960.hpExp927313, ht := by decide },
  { original := ⟨73187, by norm_num⟩, p := 927313, hp := Block72960.hp927313, r := 895152, t := 858333, hrt := by decide, hc1 := Block72960.hc1927313, hpExp := Block72960.hpExp927313, ht := by decide },
  { original := ⟨73188, by norm_num⟩, p := 927317, hp := Block72960.hp927317, r := 634589, t := 691526, hrt := by decide, hc1 := Block72960.hc1927317, hpExp := Block72960.hpExp927317, ht := by decide },
  { original := ⟨73189, by norm_num⟩, p := 927323, hp := Block72960.hp927323, r := 84512, t := 10427, hrt := by decide, hc1 := Block72960.hc1927323, hpExp := Block72960.hpExp927323, ht := by decide },
  { original := ⟨73190, by norm_num⟩, p := 927397, hp := Block72960.hp927397, r := 183328, t := 3852, hrt := by decide, hc1 := Block72960.hc1927397, hpExp := Block72960.hpExp927397, ht := by decide },
  { original := ⟨73191, by norm_num⟩, p := 927397, hp := Block72960.hp927397, r := 562160, t := 112005, hrt := by decide, hc1 := Block72960.hc1927397, hpExp := Block72960.hpExp927397, ht := by decide },
  { original := ⟨73192, by norm_num⟩, p := 927397, hp := Block72960.hp927397, r := 804089, t := 811540, hrt := by decide, hc1 := Block72960.hc1927397, hpExp := Block72960.hpExp927397, ht := by decide },
  { original := ⟨73193, by norm_num⟩, p := 927431, hp := Block72960.hp927431, r := 577241, t := 165018, hrt := by decide, hc1 := Block72960.hc1927431, hpExp := Block72960.hpExp927431, ht := by decide },
  { original := ⟨73194, by norm_num⟩, p := 927439, hp := Block72960.hp927439, r := 168428, t := 664483, hrt := by decide, hc1 := Block72960.hc1927439, hpExp := Block72960.hpExp927439, ht := by decide },
  { original := ⟨73195, by norm_num⟩, p := 927491, hp := Block72960.hp927491, r := 826532, t := 789703, hrt := by decide, hc1 := Block72960.hc1927491, hpExp := Block72960.hpExp927491, ht := by decide },
  { original := ⟨73196, by norm_num⟩, p := 927497, hp := Block72960.hp927497, r := 171006, t := 658757, hrt := by decide, hc1 := Block72960.hc1927497, hpExp := Block72960.hpExp927497, ht := by decide },
  { original := ⟨73197, by norm_num⟩, p := 927497, hp := Block72960.hp927497, r := 678853, t := 236962, hrt := by decide, hc1 := Block72960.hc1927497, hpExp := Block72960.hpExp927497, ht := by decide },
  { original := ⟨73198, by norm_num⟩, p := 927497, hp := Block72960.hp927497, r := 818306, t := 31778, hrt := by decide, hc1 := Block72960.hc1927497, hpExp := Block72960.hpExp927497, ht := by decide },
  { original := ⟨73199, by norm_num⟩, p := 927517, hp := Block72960.hp927517, r := 27847, t := 831951, hrt := by decide, hc1 := Block72960.hc1927517, hpExp := Block72960.hpExp927517, ht := by decide },
  { original := ⟨73200, by norm_num⟩, p := 927533, hp := Block72960.hp927533, r := 305834, t := 766999, hrt := by decide, hc1 := Block72960.hc1927533, hpExp := Block72960.hpExp927533, ht := by decide },
  { original := ⟨73201, by norm_num⟩, p := 927533, hp := Block72960.hp927533, r := 494655, t := 139892, hrt := by decide, hc1 := Block72960.hc1927533, hpExp := Block72960.hpExp927533, ht := by decide },
  { original := ⟨73202, by norm_num⟩, p := 927533, hp := Block72960.hp927533, r := 696496, t := 20642, hrt := by decide, hc1 := Block72960.hc1927533, hpExp := Block72960.hpExp927533, ht := by decide },
  { original := ⟨73203, by norm_num⟩, p := 927541, hp := Block72960.hp927541, r := 121812, t := 641136, hrt := by decide, hc1 := Block72960.hc1927541, hpExp := Block72960.hpExp927541, ht := by decide },
  { original := ⟨73204, by norm_num⟩, p := 927557, hp := Block72960.hp927557, r := 303092, t := 153285, hrt := by decide, hc1 := Block72960.hc1927557, hpExp := Block72960.hpExp927557, ht := by decide },
  { original := ⟨73205, by norm_num⟩, p := 927569, hp := Block72960.hp927569, r := 158633, t := 773301, hrt := by decide, hc1 := Block72960.hc1927569, hpExp := Block72960.hpExp927569, ht := by decide },
  { original := ⟨73206, by norm_num⟩, p := 927629, hp := Block72960.hp927629, r := 88327, t := 881376, hrt := by decide, hc1 := Block72960.hc1927629, hpExp := Block72960.hpExp927629, ht := by decide },
  { original := ⟨73207, by norm_num⟩, p := 927643, hp := Block72960.hp927643, r := 30233, t := 43880, hrt := by decide, hc1 := Block72960.hc1927643, hpExp := Block72960.hpExp927643, ht := by decide },
  { original := ⟨73208, by norm_num⟩, p := 927643, hp := Block72960.hp927643, r := 142799, t := 456851, hrt := by decide, hc1 := Block72960.hc1927643, hpExp := Block72960.hpExp927643, ht := by decide },
  { original := ⟨73209, by norm_num⟩, p := 927643, hp := Block72960.hp927643, r := 231266, t := 426912, hrt := by decide, hc1 := Block72960.hc1927643, hpExp := Block72960.hpExp927643, ht := by decide },
  { original := ⟨73210, by norm_num⟩, p := 927649, hp := Block72960.hp927649, r := 605215, t := 50793, hrt := by decide, hc1 := Block72960.hc1927649, hpExp := Block72960.hpExp927649, ht := by decide },
  { original := ⟨73211, by norm_num⟩, p := 927653, hp := Block72960.hp927653, r := 709297, t := 187818, hrt := by decide, hc1 := Block72960.hc1927653, hpExp := Block72960.hpExp927653, ht := by decide },
  { original := ⟨73212, by norm_num⟩, p := 927671, hp := Block72960.hp927671, r := 838262, t := 439946, hrt := by decide, hc1 := Block72960.hc1927671, hpExp := Block72960.hpExp927671, ht := by decide },
  { original := ⟨73213, by norm_num⟩, p := 927677, hp := Block72960.hp927677, r := 789562, t := 292127, hrt := by decide, hc1 := Block72960.hc1927677, hpExp := Block72960.hpExp927677, ht := by decide },
  { original := ⟨73214, by norm_num⟩, p := 927727, hp := Block72960.hp927727, r := 385330, t := 592935, hrt := by decide, hc1 := Block72960.hc1927727, hpExp := Block72960.hpExp927727, ht := by decide },
  { original := ⟨73215, by norm_num⟩, p := 927727, hp := Block72960.hp927727, r := 466770, t := 736855, hrt := by decide, hc1 := Block72960.hc1927727, hpExp := Block72960.hpExp927727, ht := by decide },
  { original := ⟨73216, by norm_num⟩, p := 927727, hp := Block72960.hp927727, r := 651005, t := 525664, hrt := by decide, hc1 := Block72960.hc1927727, hpExp := Block72960.hpExp927727, ht := by decide },
  { original := ⟨73217, by norm_num⟩, p := 927743, hp := Block72960.hp927743, r := 213883, t := 837014, hrt := by decide, hc1 := Block72960.hc1927743, hpExp := Block72960.hpExp927743, ht := by decide },
  { original := ⟨73218, by norm_num⟩, p := 927743, hp := Block72960.hp927743, r := 270057, t := 752123, hrt := by decide, hc1 := Block72960.hc1927743, hpExp := Block72960.hpExp927743, ht := by decide },
  { original := ⟨73219, by norm_num⟩, p := 927743, hp := Block72960.hp927743, r := 857047, t := 266349, hrt := by decide, hc1 := Block72960.hc1927743, hpExp := Block72960.hpExp927743, ht := by decide },
  { original := ⟨73220, by norm_num⟩, p := 927769, hp := Block72960.hp927769, r := 711423, t := 321731, hrt := by decide, hc1 := Block72960.hc1927769, hpExp := Block72960.hpExp927769, ht := by decide },
  { original := ⟨73221, by norm_num⟩, p := 927779, hp := Block72960.hp927779, r := 786379, t := 490100, hrt := by decide, hc1 := Block72960.hc1927779, hpExp := Block72960.hpExp927779, ht := by decide },
  { original := ⟨73222, by norm_num⟩, p := 927821, hp := Block72960.hp927821, r := 839898, t := 599157, hrt := by decide, hc1 := Block72960.hc1927821, hpExp := Block72960.hpExp927821, ht := by decide },
  { original := ⟨73223, by norm_num⟩, p := 927847, hp := Block72960.hp927847, r := 559556, t := 141190, hrt := by decide, hc1 := Block72960.hc1927847, hpExp := Block72960.hpExp927847, ht := by decide },
  { original := ⟨73224, by norm_num⟩, p := 927853, hp := Block72960.hp927853, r := 463679, t := 791909, hrt := by decide, hc1 := Block72960.hc1927853, hpExp := Block72960.hpExp927853, ht := by decide },
  { original := ⟨73225, by norm_num⟩, p := 927863, hp := Block72960.hp927863, r := 307855, t := 324187, hrt := by decide, hc1 := Block72960.hc1927863, hpExp := Block72960.hpExp927863, ht := by decide },
  { original := ⟨73226, by norm_num⟩, p := 927967, hp := Block72960.hp927967, r := 388201, t := 355148, hrt := by decide, hc1 := Block72960.hc1927967, hpExp := Block72960.hpExp927967, ht := by decide },
  { original := ⟨73227, by norm_num⟩, p := 927973, hp := Block72960.hp927973, r := 755319, t := 762575, hrt := by decide, hc1 := Block72960.hc1927973, hpExp := Block72960.hpExp927973, ht := by decide },
  { original := ⟨73228, by norm_num⟩, p := 928043, hp := Block72960.hp928043, r := 485928, t := 856956, hrt := by decide, hc1 := Block72960.hc1928043, hpExp := Block72960.hpExp928043, ht := by decide },
  { original := ⟨73229, by norm_num⟩, p := 928063, hp := Block72960.hp928063, r := 192826, t := 506174, hrt := by decide, hc1 := Block72960.hc1928063, hpExp := Block72960.hpExp928063, ht := by decide },
  { original := ⟨73230, by norm_num⟩, p := 928079, hp := Block72960.hp928079, r := 523553, t := 719364, hrt := by decide, hc1 := Block72960.hc1928079, hpExp := Block72960.hpExp928079, ht := by decide },
  { original := ⟨73231, by norm_num⟩, p := 928099, hp := Block72960.hp928099, r := 257084, t := 362063, hrt := by decide, hc1 := Block72960.hc1928099, hpExp := Block72960.hpExp928099, ht := by decide },
  { original := ⟨73232, by norm_num⟩, p := 928099, hp := Block72960.hp928099, r := 693267, t := 674765, hrt := by decide, hc1 := Block72960.hc1928099, hpExp := Block72960.hpExp928099, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime72960 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert72960 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert72960_original : CertSeq 72960 cert72960 := by intro i; fin_cases i <;> rfl

theorem cert72960_rawRoot (i : Fin 256) : rawEval (cert72960 i).p (cert72960 i).r = 0 := by
  exact cert_rawRoot (cert72960 i)

@[simp] theorem prime72960_absNorm (i : Fin 256) :
    (prime72960 i).asIdeal.absNorm = (cert72960 i).p := by
  simp [prime72960]

@[simp] theorem prime72960_inertiaDeg (i : Fin 256) :
    (prime72960 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime72960]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert72960_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert72960_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72960_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72960_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
