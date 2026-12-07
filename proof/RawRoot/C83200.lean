import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block83200
theorem hp1065569 : Nat.Prime 1065569 := by norm_num
theorem hc11065569 : (K28Cubic.c1 : ZMod 1065569) ≠ 0 := by decide
theorem hpExp1065569 : ¬ 1065569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065593 : Nat.Prime 1065593 := by norm_num
theorem hc11065593 : (K28Cubic.c1 : ZMod 1065593) ≠ 0 := by decide
theorem hpExp1065593 : ¬ 1065593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065629 : Nat.Prime 1065629 := by norm_num
theorem hc11065629 : (K28Cubic.c1 : ZMod 1065629) ≠ 0 := by decide
theorem hpExp1065629 : ¬ 1065629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065667 : Nat.Prime 1065667 := by norm_num
theorem hc11065667 : (K28Cubic.c1 : ZMod 1065667) ≠ 0 := by decide
theorem hpExp1065667 : ¬ 1065667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065677 : Nat.Prime 1065677 := by norm_num
theorem hc11065677 : (K28Cubic.c1 : ZMod 1065677) ≠ 0 := by decide
theorem hpExp1065677 : ¬ 1065677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065683 : Nat.Prime 1065683 := by norm_num
theorem hc11065683 : (K28Cubic.c1 : ZMod 1065683) ≠ 0 := by decide
theorem hpExp1065683 : ¬ 1065683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065763 : Nat.Prime 1065763 := by norm_num
theorem hc11065763 : (K28Cubic.c1 : ZMod 1065763) ≠ 0 := by decide
theorem hpExp1065763 : ¬ 1065763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065773 : Nat.Prime 1065773 := by norm_num
theorem hc11065773 : (K28Cubic.c1 : ZMod 1065773) ≠ 0 := by decide
theorem hpExp1065773 : ¬ 1065773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065791 : Nat.Prime 1065791 := by norm_num
theorem hc11065791 : (K28Cubic.c1 : ZMod 1065791) ≠ 0 := by decide
theorem hpExp1065791 : ¬ 1065791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065809 : Nat.Prime 1065809 := by norm_num
theorem hc11065809 : (K28Cubic.c1 : ZMod 1065809) ≠ 0 := by decide
theorem hpExp1065809 : ¬ 1065809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065817 : Nat.Prime 1065817 := by norm_num
theorem hc11065817 : (K28Cubic.c1 : ZMod 1065817) ≠ 0 := by decide
theorem hpExp1065817 : ¬ 1065817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065821 : Nat.Prime 1065821 := by norm_num
theorem hc11065821 : (K28Cubic.c1 : ZMod 1065821) ≠ 0 := by decide
theorem hpExp1065821 : ¬ 1065821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065829 : Nat.Prime 1065829 := by norm_num
theorem hc11065829 : (K28Cubic.c1 : ZMod 1065829) ≠ 0 := by decide
theorem hpExp1065829 : ¬ 1065829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065839 : Nat.Prime 1065839 := by norm_num
theorem hc11065839 : (K28Cubic.c1 : ZMod 1065839) ≠ 0 := by decide
theorem hpExp1065839 : ¬ 1065839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065847 : Nat.Prime 1065847 := by norm_num
theorem hc11065847 : (K28Cubic.c1 : ZMod 1065847) ≠ 0 := by decide
theorem hpExp1065847 : ¬ 1065847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065851 : Nat.Prime 1065851 := by norm_num
theorem hc11065851 : (K28Cubic.c1 : ZMod 1065851) ≠ 0 := by decide
theorem hpExp1065851 : ¬ 1065851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065893 : Nat.Prime 1065893 := by norm_num
theorem hc11065893 : (K28Cubic.c1 : ZMod 1065893) ≠ 0 := by decide
theorem hpExp1065893 : ¬ 1065893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065899 : Nat.Prime 1065899 := by norm_num
theorem hc11065899 : (K28Cubic.c1 : ZMod 1065899) ≠ 0 := by decide
theorem hpExp1065899 : ¬ 1065899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065937 : Nat.Prime 1065937 := by norm_num
theorem hc11065937 : (K28Cubic.c1 : ZMod 1065937) ≠ 0 := by decide
theorem hpExp1065937 : ¬ 1065937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065941 : Nat.Prime 1065941 := by norm_num
theorem hc11065941 : (K28Cubic.c1 : ZMod 1065941) ≠ 0 := by decide
theorem hpExp1065941 : ¬ 1065941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065949 : Nat.Prime 1065949 := by norm_num
theorem hc11065949 : (K28Cubic.c1 : ZMod 1065949) ≠ 0 := by decide
theorem hpExp1065949 : ¬ 1065949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065973 : Nat.Prime 1065973 := by norm_num
theorem hc11065973 : (K28Cubic.c1 : ZMod 1065973) ≠ 0 := by decide
theorem hpExp1065973 : ¬ 1065973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065979 : Nat.Prime 1065979 := by norm_num
theorem hc11065979 : (K28Cubic.c1 : ZMod 1065979) ≠ 0 := by decide
theorem hpExp1065979 : ¬ 1065979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066001 : Nat.Prime 1066001 := by norm_num
theorem hc11066001 : (K28Cubic.c1 : ZMod 1066001) ≠ 0 := by decide
theorem hpExp1066001 : ¬ 1066001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066031 : Nat.Prime 1066031 := by norm_num
theorem hc11066031 : (K28Cubic.c1 : ZMod 1066031) ≠ 0 := by decide
theorem hpExp1066031 : ¬ 1066031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066063 : Nat.Prime 1066063 := by norm_num
theorem hc11066063 : (K28Cubic.c1 : ZMod 1066063) ≠ 0 := by decide
theorem hpExp1066063 : ¬ 1066063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066067 : Nat.Prime 1066067 := by norm_num
theorem hc11066067 : (K28Cubic.c1 : ZMod 1066067) ≠ 0 := by decide
theorem hpExp1066067 : ¬ 1066067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066111 : Nat.Prime 1066111 := by norm_num
theorem hc11066111 : (K28Cubic.c1 : ZMod 1066111) ≠ 0 := by decide
theorem hpExp1066111 : ¬ 1066111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066139 : Nat.Prime 1066139 := by norm_num
theorem hc11066139 : (K28Cubic.c1 : ZMod 1066139) ≠ 0 := by decide
theorem hpExp1066139 : ¬ 1066139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066141 : Nat.Prime 1066141 := by norm_num
theorem hc11066141 : (K28Cubic.c1 : ZMod 1066141) ≠ 0 := by decide
theorem hpExp1066141 : ¬ 1066141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066157 : Nat.Prime 1066157 := by norm_num
theorem hc11066157 : (K28Cubic.c1 : ZMod 1066157) ≠ 0 := by decide
theorem hpExp1066157 : ¬ 1066157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066159 : Nat.Prime 1066159 := by norm_num
theorem hc11066159 : (K28Cubic.c1 : ZMod 1066159) ≠ 0 := by decide
theorem hpExp1066159 : ¬ 1066159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066217 : Nat.Prime 1066217 := by norm_num
theorem hc11066217 : (K28Cubic.c1 : ZMod 1066217) ≠ 0 := by decide
theorem hpExp1066217 : ¬ 1066217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066231 : Nat.Prime 1066231 := by norm_num
theorem hc11066231 : (K28Cubic.c1 : ZMod 1066231) ≠ 0 := by decide
theorem hpExp1066231 : ¬ 1066231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066237 : Nat.Prime 1066237 := by norm_num
theorem hc11066237 : (K28Cubic.c1 : ZMod 1066237) ≠ 0 := by decide
theorem hpExp1066237 : ¬ 1066237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066267 : Nat.Prime 1066267 := by norm_num
theorem hc11066267 : (K28Cubic.c1 : ZMod 1066267) ≠ 0 := by decide
theorem hpExp1066267 : ¬ 1066267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066279 : Nat.Prime 1066279 := by norm_num
theorem hc11066279 : (K28Cubic.c1 : ZMod 1066279) ≠ 0 := by decide
theorem hpExp1066279 : ¬ 1066279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066297 : Nat.Prime 1066297 := by norm_num
theorem hc11066297 : (K28Cubic.c1 : ZMod 1066297) ≠ 0 := by decide
theorem hpExp1066297 : ¬ 1066297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066313 : Nat.Prime 1066313 := by norm_num
theorem hc11066313 : (K28Cubic.c1 : ZMod 1066313) ≠ 0 := by decide
theorem hpExp1066313 : ¬ 1066313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066319 : Nat.Prime 1066319 := by norm_num
theorem hc11066319 : (K28Cubic.c1 : ZMod 1066319) ≠ 0 := by decide
theorem hpExp1066319 : ¬ 1066319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066327 : Nat.Prime 1066327 := by norm_num
theorem hc11066327 : (K28Cubic.c1 : ZMod 1066327) ≠ 0 := by decide
theorem hpExp1066327 : ¬ 1066327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066333 : Nat.Prime 1066333 := by norm_num
theorem hc11066333 : (K28Cubic.c1 : ZMod 1066333) ≠ 0 := by decide
theorem hpExp1066333 : ¬ 1066333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066343 : Nat.Prime 1066343 := by norm_num
theorem hc11066343 : (K28Cubic.c1 : ZMod 1066343) ≠ 0 := by decide
theorem hpExp1066343 : ¬ 1066343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066399 : Nat.Prime 1066399 := by norm_num
theorem hc11066399 : (K28Cubic.c1 : ZMod 1066399) ≠ 0 := by decide
theorem hpExp1066399 : ¬ 1066399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066409 : Nat.Prime 1066409 := by norm_num
theorem hc11066409 : (K28Cubic.c1 : ZMod 1066409) ≠ 0 := by decide
theorem hpExp1066409 : ¬ 1066409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066411 : Nat.Prime 1066411 := by norm_num
theorem hc11066411 : (K28Cubic.c1 : ZMod 1066411) ≠ 0 := by decide
theorem hpExp1066411 : ¬ 1066411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066423 : Nat.Prime 1066423 := by norm_num
theorem hc11066423 : (K28Cubic.c1 : ZMod 1066423) ≠ 0 := by decide
theorem hpExp1066423 : ¬ 1066423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066433 : Nat.Prime 1066433 := by norm_num
theorem hc11066433 : (K28Cubic.c1 : ZMod 1066433) ≠ 0 := by decide
theorem hpExp1066433 : ¬ 1066433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066447 : Nat.Prime 1066447 := by norm_num
theorem hc11066447 : (K28Cubic.c1 : ZMod 1066447) ≠ 0 := by decide
theorem hpExp1066447 : ¬ 1066447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066523 : Nat.Prime 1066523 := by norm_num
theorem hc11066523 : (K28Cubic.c1 : ZMod 1066523) ≠ 0 := by decide
theorem hpExp1066523 : ¬ 1066523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066561 : Nat.Prime 1066561 := by norm_num
theorem hc11066561 : (K28Cubic.c1 : ZMod 1066561) ≠ 0 := by decide
theorem hpExp1066561 : ¬ 1066561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066577 : Nat.Prime 1066577 := by norm_num
theorem hc11066577 : (K28Cubic.c1 : ZMod 1066577) ≠ 0 := by decide
theorem hpExp1066577 : ¬ 1066577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066619 : Nat.Prime 1066619 := by norm_num
theorem hc11066619 : (K28Cubic.c1 : ZMod 1066619) ≠ 0 := by decide
theorem hpExp1066619 : ¬ 1066619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066621 : Nat.Prime 1066621 := by norm_num
theorem hc11066621 : (K28Cubic.c1 : ZMod 1066621) ≠ 0 := by decide
theorem hpExp1066621 : ¬ 1066621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066643 : Nat.Prime 1066643 := by norm_num
theorem hc11066643 : (K28Cubic.c1 : ZMod 1066643) ≠ 0 := by decide
theorem hpExp1066643 : ¬ 1066643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066651 : Nat.Prime 1066651 := by norm_num
theorem hc11066651 : (K28Cubic.c1 : ZMod 1066651) ≠ 0 := by decide
theorem hpExp1066651 : ¬ 1066651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066687 : Nat.Prime 1066687 := by norm_num
theorem hc11066687 : (K28Cubic.c1 : ZMod 1066687) ≠ 0 := by decide
theorem hpExp1066687 : ¬ 1066687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066721 : Nat.Prime 1066721 := by norm_num
theorem hc11066721 : (K28Cubic.c1 : ZMod 1066721) ≠ 0 := by decide
theorem hpExp1066721 : ¬ 1066721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066753 : Nat.Prime 1066753 := by norm_num
theorem hc11066753 : (K28Cubic.c1 : ZMod 1066753) ≠ 0 := by decide
theorem hpExp1066753 : ¬ 1066753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066757 : Nat.Prime 1066757 := by norm_num
theorem hc11066757 : (K28Cubic.c1 : ZMod 1066757) ≠ 0 := by decide
theorem hpExp1066757 : ¬ 1066757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066777 : Nat.Prime 1066777 := by norm_num
theorem hc11066777 : (K28Cubic.c1 : ZMod 1066777) ≠ 0 := by decide
theorem hpExp1066777 : ¬ 1066777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066789 : Nat.Prime 1066789 := by norm_num
theorem hc11066789 : (K28Cubic.c1 : ZMod 1066789) ≠ 0 := by decide
theorem hpExp1066789 : ¬ 1066789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066817 : Nat.Prime 1066817 := by norm_num
theorem hc11066817 : (K28Cubic.c1 : ZMod 1066817) ≠ 0 := by decide
theorem hpExp1066817 : ¬ 1066817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066847 : Nat.Prime 1066847 := by norm_num
theorem hc11066847 : (K28Cubic.c1 : ZMod 1066847) ≠ 0 := by decide
theorem hpExp1066847 : ¬ 1066847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066883 : Nat.Prime 1066883 := by norm_num
theorem hc11066883 : (K28Cubic.c1 : ZMod 1066883) ≠ 0 := by decide
theorem hpExp1066883 : ¬ 1066883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066889 : Nat.Prime 1066889 := by norm_num
theorem hc11066889 : (K28Cubic.c1 : ZMod 1066889) ≠ 0 := by decide
theorem hpExp1066889 : ¬ 1066889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066909 : Nat.Prime 1066909 := by norm_num
theorem hc11066909 : (K28Cubic.c1 : ZMod 1066909) ≠ 0 := by decide
theorem hpExp1066909 : ¬ 1066909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066973 : Nat.Prime 1066973 := by norm_num
theorem hc11066973 : (K28Cubic.c1 : ZMod 1066973) ≠ 0 := by decide
theorem hpExp1066973 : ¬ 1066973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066987 : Nat.Prime 1066987 := by norm_num
theorem hc11066987 : (K28Cubic.c1 : ZMod 1066987) ≠ 0 := by decide
theorem hpExp1066987 : ¬ 1066987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1066999 : Nat.Prime 1066999 := by norm_num
theorem hc11066999 : (K28Cubic.c1 : ZMod 1066999) ≠ 0 := by decide
theorem hpExp1066999 : ¬ 1066999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1066999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067009 : Nat.Prime 1067009 := by norm_num
theorem hc11067009 : (K28Cubic.c1 : ZMod 1067009) ≠ 0 := by decide
theorem hpExp1067009 : ¬ 1067009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067023 : Nat.Prime 1067023 := by norm_num
theorem hc11067023 : (K28Cubic.c1 : ZMod 1067023) ≠ 0 := by decide
theorem hpExp1067023 : ¬ 1067023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067029 : Nat.Prime 1067029 := by norm_num
theorem hc11067029 : (K28Cubic.c1 : ZMod 1067029) ≠ 0 := by decide
theorem hpExp1067029 : ¬ 1067029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067047 : Nat.Prime 1067047 := by norm_num
theorem hc11067047 : (K28Cubic.c1 : ZMod 1067047) ≠ 0 := by decide
theorem hpExp1067047 : ¬ 1067047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067057 : Nat.Prime 1067057 := by norm_num
theorem hc11067057 : (K28Cubic.c1 : ZMod 1067057) ≠ 0 := by decide
theorem hpExp1067057 : ¬ 1067057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067063 : Nat.Prime 1067063 := by norm_num
theorem hc11067063 : (K28Cubic.c1 : ZMod 1067063) ≠ 0 := by decide
theorem hpExp1067063 : ¬ 1067063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067069 : Nat.Prime 1067069 := by norm_num
theorem hc11067069 : (K28Cubic.c1 : ZMod 1067069) ≠ 0 := by decide
theorem hpExp1067069 : ¬ 1067069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067083 : Nat.Prime 1067083 := by norm_num
theorem hc11067083 : (K28Cubic.c1 : ZMod 1067083) ≠ 0 := by decide
theorem hpExp1067083 : ¬ 1067083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067137 : Nat.Prime 1067137 := by norm_num
theorem hc11067137 : (K28Cubic.c1 : ZMod 1067137) ≠ 0 := by decide
theorem hpExp1067137 : ¬ 1067137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067147 : Nat.Prime 1067147 := by norm_num
theorem hc11067147 : (K28Cubic.c1 : ZMod 1067147) ≠ 0 := by decide
theorem hpExp1067147 : ¬ 1067147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067159 : Nat.Prime 1067159 := by norm_num
theorem hc11067159 : (K28Cubic.c1 : ZMod 1067159) ≠ 0 := by decide
theorem hpExp1067159 : ¬ 1067159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067179 : Nat.Prime 1067179 := by norm_num
theorem hc11067179 : (K28Cubic.c1 : ZMod 1067179) ≠ 0 := by decide
theorem hpExp1067179 : ¬ 1067179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067203 : Nat.Prime 1067203 := by norm_num
theorem hc11067203 : (K28Cubic.c1 : ZMod 1067203) ≠ 0 := by decide
theorem hpExp1067203 : ¬ 1067203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067207 : Nat.Prime 1067207 := by norm_num
theorem hc11067207 : (K28Cubic.c1 : ZMod 1067207) ≠ 0 := by decide
theorem hpExp1067207 : ¬ 1067207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067293 : Nat.Prime 1067293 := by norm_num
theorem hc11067293 : (K28Cubic.c1 : ZMod 1067293) ≠ 0 := by decide
theorem hpExp1067293 : ¬ 1067293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067327 : Nat.Prime 1067327 := by norm_num
theorem hc11067327 : (K28Cubic.c1 : ZMod 1067327) ≠ 0 := by decide
theorem hpExp1067327 : ¬ 1067327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067329 : Nat.Prime 1067329 := by norm_num
theorem hc11067329 : (K28Cubic.c1 : ZMod 1067329) ≠ 0 := by decide
theorem hpExp1067329 : ¬ 1067329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067347 : Nat.Prime 1067347 := by norm_num
theorem hc11067347 : (K28Cubic.c1 : ZMod 1067347) ≠ 0 := by decide
theorem hpExp1067347 : ¬ 1067347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067351 : Nat.Prime 1067351 := by norm_num
theorem hc11067351 : (K28Cubic.c1 : ZMod 1067351) ≠ 0 := by decide
theorem hpExp1067351 : ¬ 1067351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067359 : Nat.Prime 1067359 := by norm_num
theorem hc11067359 : (K28Cubic.c1 : ZMod 1067359) ≠ 0 := by decide
theorem hpExp1067359 : ¬ 1067359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067371 : Nat.Prime 1067371 := by norm_num
theorem hc11067371 : (K28Cubic.c1 : ZMod 1067371) ≠ 0 := by decide
theorem hpExp1067371 : ¬ 1067371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067383 : Nat.Prime 1067383 := by norm_num
theorem hc11067383 : (K28Cubic.c1 : ZMod 1067383) ≠ 0 := by decide
theorem hpExp1067383 : ¬ 1067383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067387 : Nat.Prime 1067387 := by norm_num
theorem hc11067387 : (K28Cubic.c1 : ZMod 1067387) ≠ 0 := by decide
theorem hpExp1067387 : ¬ 1067387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067411 : Nat.Prime 1067411 := by norm_num
theorem hc11067411 : (K28Cubic.c1 : ZMod 1067411) ≠ 0 := by decide
theorem hpExp1067411 : ¬ 1067411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067441 : Nat.Prime 1067441 := by norm_num
theorem hc11067441 : (K28Cubic.c1 : ZMod 1067441) ≠ 0 := by decide
theorem hpExp1067441 : ¬ 1067441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067459 : Nat.Prime 1067459 := by norm_num
theorem hc11067459 : (K28Cubic.c1 : ZMod 1067459) ≠ 0 := by decide
theorem hpExp1067459 : ¬ 1067459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067471 : Nat.Prime 1067471 := by norm_num
theorem hc11067471 : (K28Cubic.c1 : ZMod 1067471) ≠ 0 := by decide
theorem hpExp1067471 : ¬ 1067471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067489 : Nat.Prime 1067489 := by norm_num
theorem hc11067489 : (K28Cubic.c1 : ZMod 1067489) ≠ 0 := by decide
theorem hpExp1067489 : ¬ 1067489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067491 : Nat.Prime 1067491 := by norm_num
theorem hc11067491 : (K28Cubic.c1 : ZMod 1067491) ≠ 0 := by decide
theorem hpExp1067491 : ¬ 1067491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067509 : Nat.Prime 1067509 := by norm_num
theorem hc11067509 : (K28Cubic.c1 : ZMod 1067509) ≠ 0 := by decide
theorem hpExp1067509 : ¬ 1067509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067537 : Nat.Prime 1067537 := by norm_num
theorem hc11067537 : (K28Cubic.c1 : ZMod 1067537) ≠ 0 := by decide
theorem hpExp1067537 : ¬ 1067537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067567 : Nat.Prime 1067567 := by norm_num
theorem hc11067567 : (K28Cubic.c1 : ZMod 1067567) ≠ 0 := by decide
theorem hpExp1067567 : ¬ 1067567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067593 : Nat.Prime 1067593 := by norm_num
theorem hc11067593 : (K28Cubic.c1 : ZMod 1067593) ≠ 0 := by decide
theorem hpExp1067593 : ¬ 1067593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067597 : Nat.Prime 1067597 := by norm_num
theorem hc11067597 : (K28Cubic.c1 : ZMod 1067597) ≠ 0 := by decide
theorem hpExp1067597 : ¬ 1067597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067611 : Nat.Prime 1067611 := by norm_num
theorem hc11067611 : (K28Cubic.c1 : ZMod 1067611) ≠ 0 := by decide
theorem hpExp1067611 : ¬ 1067611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067621 : Nat.Prime 1067621 := by norm_num
theorem hc11067621 : (K28Cubic.c1 : ZMod 1067621) ≠ 0 := by decide
theorem hpExp1067621 : ¬ 1067621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067639 : Nat.Prime 1067639 := by norm_num
theorem hc11067639 : (K28Cubic.c1 : ZMod 1067639) ≠ 0 := by decide
theorem hpExp1067639 : ¬ 1067639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067669 : Nat.Prime 1067669 := by norm_num
theorem hc11067669 : (K28Cubic.c1 : ZMod 1067669) ≠ 0 := by decide
theorem hpExp1067669 : ¬ 1067669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067707 : Nat.Prime 1067707 := by norm_num
theorem hc11067707 : (K28Cubic.c1 : ZMod 1067707) ≠ 0 := by decide
theorem hpExp1067707 : ¬ 1067707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067741 : Nat.Prime 1067741 := by norm_num
theorem hc11067741 : (K28Cubic.c1 : ZMod 1067741) ≠ 0 := by decide
theorem hpExp1067741 : ¬ 1067741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067761 : Nat.Prime 1067761 := by norm_num
theorem hc11067761 : (K28Cubic.c1 : ZMod 1067761) ≠ 0 := by decide
theorem hpExp1067761 : ¬ 1067761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067767 : Nat.Prime 1067767 := by norm_num
theorem hc11067767 : (K28Cubic.c1 : ZMod 1067767) ≠ 0 := by decide
theorem hpExp1067767 : ¬ 1067767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067777 : Nat.Prime 1067777 := by norm_num
theorem hc11067777 : (K28Cubic.c1 : ZMod 1067777) ≠ 0 := by decide
theorem hpExp1067777 : ¬ 1067777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067837 : Nat.Prime 1067837 := by norm_num
theorem hc11067837 : (K28Cubic.c1 : ZMod 1067837) ≠ 0 := by decide
theorem hpExp1067837 : ¬ 1067837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067849 : Nat.Prime 1067849 := by norm_num
theorem hc11067849 : (K28Cubic.c1 : ZMod 1067849) ≠ 0 := by decide
theorem hpExp1067849 : ¬ 1067849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067879 : Nat.Prime 1067879 := by norm_num
theorem hc11067879 : (K28Cubic.c1 : ZMod 1067879) ≠ 0 := by decide
theorem hpExp1067879 : ¬ 1067879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067893 : Nat.Prime 1067893 := by norm_num
theorem hc11067893 : (K28Cubic.c1 : ZMod 1067893) ≠ 0 := by decide
theorem hpExp1067893 : ¬ 1067893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067903 : Nat.Prime 1067903 := by norm_num
theorem hc11067903 : (K28Cubic.c1 : ZMod 1067903) ≠ 0 := by decide
theorem hpExp1067903 : ¬ 1067903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067909 : Nat.Prime 1067909 := by norm_num
theorem hc11067909 : (K28Cubic.c1 : ZMod 1067909) ≠ 0 := by decide
theorem hpExp1067909 : ¬ 1067909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067951 : Nat.Prime 1067951 := by norm_num
theorem hc11067951 : (K28Cubic.c1 : ZMod 1067951) ≠ 0 := by decide
theorem hpExp1067951 : ¬ 1067951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1067987 : Nat.Prime 1067987 := by norm_num
theorem hc11067987 : (K28Cubic.c1 : ZMod 1067987) ≠ 0 := by decide
theorem hpExp1067987 : ¬ 1067987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1067987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068037 : Nat.Prime 1068037 := by norm_num
theorem hc11068037 : (K28Cubic.c1 : ZMod 1068037) ≠ 0 := by decide
theorem hpExp1068037 : ¬ 1068037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068061 : Nat.Prime 1068061 := by norm_num
theorem hc11068061 : (K28Cubic.c1 : ZMod 1068061) ≠ 0 := by decide
theorem hpExp1068061 : ¬ 1068061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068101 : Nat.Prime 1068101 := by norm_num
theorem hc11068101 : (K28Cubic.c1 : ZMod 1068101) ≠ 0 := by decide
theorem hpExp1068101 : ¬ 1068101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068203 : Nat.Prime 1068203 := by norm_num
theorem hc11068203 : (K28Cubic.c1 : ZMod 1068203) ≠ 0 := by decide
theorem hpExp1068203 : ¬ 1068203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068247 : Nat.Prime 1068247 := by norm_num
theorem hc11068247 : (K28Cubic.c1 : ZMod 1068247) ≠ 0 := by decide
theorem hpExp1068247 : ¬ 1068247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068251 : Nat.Prime 1068251 := by norm_num
theorem hc11068251 : (K28Cubic.c1 : ZMod 1068251) ≠ 0 := by decide
theorem hpExp1068251 : ¬ 1068251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068253 : Nat.Prime 1068253 := by norm_num
theorem hc11068253 : (K28Cubic.c1 : ZMod 1068253) ≠ 0 := by decide
theorem hpExp1068253 : ¬ 1068253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068259 : Nat.Prime 1068259 := by norm_num
theorem hc11068259 : (K28Cubic.c1 : ZMod 1068259) ≠ 0 := by decide
theorem hpExp1068259 : ¬ 1068259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068271 : Nat.Prime 1068271 := by norm_num
theorem hc11068271 : (K28Cubic.c1 : ZMod 1068271) ≠ 0 := by decide
theorem hpExp1068271 : ¬ 1068271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068311 : Nat.Prime 1068311 := by norm_num
theorem hc11068311 : (K28Cubic.c1 : ZMod 1068311) ≠ 0 := by decide
theorem hpExp1068311 : ¬ 1068311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068329 : Nat.Prime 1068329 := by norm_num
theorem hc11068329 : (K28Cubic.c1 : ZMod 1068329) ≠ 0 := by decide
theorem hpExp1068329 : ¬ 1068329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068343 : Nat.Prime 1068343 := by norm_num
theorem hc11068343 : (K28Cubic.c1 : ZMod 1068343) ≠ 0 := by decide
theorem hpExp1068343 : ¬ 1068343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068407 : Nat.Prime 1068407 := by norm_num
theorem hc11068407 : (K28Cubic.c1 : ZMod 1068407) ≠ 0 := by decide
theorem hpExp1068407 : ¬ 1068407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068409 : Nat.Prime 1068409 := by norm_num
theorem hc11068409 : (K28Cubic.c1 : ZMod 1068409) ≠ 0 := by decide
theorem hpExp1068409 : ¬ 1068409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068481 : Nat.Prime 1068481 := by norm_num
theorem hc11068481 : (K28Cubic.c1 : ZMod 1068481) ≠ 0 := by decide
theorem hpExp1068481 : ¬ 1068481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068497 : Nat.Prime 1068497 := by norm_num
theorem hc11068497 : (K28Cubic.c1 : ZMod 1068497) ≠ 0 := by decide
theorem hpExp1068497 : ¬ 1068497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068499 : Nat.Prime 1068499 := by norm_num
theorem hc11068499 : (K28Cubic.c1 : ZMod 1068499) ≠ 0 := by decide
theorem hpExp1068499 : ¬ 1068499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068517 : Nat.Prime 1068517 := by norm_num
theorem hc11068517 : (K28Cubic.c1 : ZMod 1068517) ≠ 0 := by decide
theorem hpExp1068517 : ¬ 1068517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068559 : Nat.Prime 1068559 := by norm_num
theorem hc11068559 : (K28Cubic.c1 : ZMod 1068559) ≠ 0 := by decide
theorem hpExp1068559 : ¬ 1068559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068577 : Nat.Prime 1068577 := by norm_num
theorem hc11068577 : (K28Cubic.c1 : ZMod 1068577) ≠ 0 := by decide
theorem hpExp1068577 : ¬ 1068577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068589 : Nat.Prime 1068589 := by norm_num
theorem hc11068589 : (K28Cubic.c1 : ZMod 1068589) ≠ 0 := by decide
theorem hpExp1068589 : ¬ 1068589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068629 : Nat.Prime 1068629 := by norm_num
theorem hc11068629 : (K28Cubic.c1 : ZMod 1068629) ≠ 0 := by decide
theorem hpExp1068629 : ¬ 1068629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068631 : Nat.Prime 1068631 := by norm_num
theorem hc11068631 : (K28Cubic.c1 : ZMod 1068631) ≠ 0 := by decide
theorem hpExp1068631 : ¬ 1068631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068701 : Nat.Prime 1068701 := by norm_num
theorem hc11068701 : (K28Cubic.c1 : ZMod 1068701) ≠ 0 := by decide
theorem hpExp1068701 : ¬ 1068701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068703 : Nat.Prime 1068703 := by norm_num
theorem hc11068703 : (K28Cubic.c1 : ZMod 1068703) ≠ 0 := by decide
theorem hpExp1068703 : ¬ 1068703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068707 : Nat.Prime 1068707 := by norm_num
theorem hc11068707 : (K28Cubic.c1 : ZMod 1068707) ≠ 0 := by decide
theorem hpExp1068707 : ¬ 1068707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068713 : Nat.Prime 1068713 := by norm_num
theorem hc11068713 : (K28Cubic.c1 : ZMod 1068713) ≠ 0 := by decide
theorem hpExp1068713 : ¬ 1068713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068719 : Nat.Prime 1068719 := by norm_num
theorem hc11068719 : (K28Cubic.c1 : ZMod 1068719) ≠ 0 := by decide
theorem hpExp1068719 : ¬ 1068719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068721 : Nat.Prime 1068721 := by norm_num
theorem hc11068721 : (K28Cubic.c1 : ZMod 1068721) ≠ 0 := by decide
theorem hpExp1068721 : ¬ 1068721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068751 : Nat.Prime 1068751 := by norm_num
theorem hc11068751 : (K28Cubic.c1 : ZMod 1068751) ≠ 0 := by decide
theorem hpExp1068751 : ¬ 1068751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068757 : Nat.Prime 1068757 := by norm_num
theorem hc11068757 : (K28Cubic.c1 : ZMod 1068757) ≠ 0 := by decide
theorem hpExp1068757 : ¬ 1068757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068761 : Nat.Prime 1068761 := by norm_num
theorem hc11068761 : (K28Cubic.c1 : ZMod 1068761) ≠ 0 := by decide
theorem hpExp1068761 : ¬ 1068761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068779 : Nat.Prime 1068779 := by norm_num
theorem hc11068779 : (K28Cubic.c1 : ZMod 1068779) ≠ 0 := by decide
theorem hpExp1068779 : ¬ 1068779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068803 : Nat.Prime 1068803 := by norm_num
theorem hc11068803 : (K28Cubic.c1 : ZMod 1068803) ≠ 0 := by decide
theorem hpExp1068803 : ¬ 1068803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068811 : Nat.Prime 1068811 := by norm_num
theorem hc11068811 : (K28Cubic.c1 : ZMod 1068811) ≠ 0 := by decide
theorem hpExp1068811 : ¬ 1068811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068817 : Nat.Prime 1068817 := by norm_num
theorem hc11068817 : (K28Cubic.c1 : ZMod 1068817) ≠ 0 := by decide
theorem hpExp1068817 : ¬ 1068817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068871 : Nat.Prime 1068871 := by norm_num
theorem hc11068871 : (K28Cubic.c1 : ZMod 1068871) ≠ 0 := by decide
theorem hpExp1068871 : ¬ 1068871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068877 : Nat.Prime 1068877 := by norm_num
theorem hc11068877 : (K28Cubic.c1 : ZMod 1068877) ≠ 0 := by decide
theorem hpExp1068877 : ¬ 1068877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068887 : Nat.Prime 1068887 := by norm_num
theorem hc11068887 : (K28Cubic.c1 : ZMod 1068887) ≠ 0 := by decide
theorem hpExp1068887 : ¬ 1068887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068941 : Nat.Prime 1068941 := by norm_num
theorem hc11068941 : (K28Cubic.c1 : ZMod 1068941) ≠ 0 := by decide
theorem hpExp1068941 : ¬ 1068941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1068989 : Nat.Prime 1068989 := by norm_num
theorem hc11068989 : (K28Cubic.c1 : ZMod 1068989) ≠ 0 := by decide
theorem hpExp1068989 : ¬ 1068989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1068989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069001 : Nat.Prime 1069001 := by norm_num
theorem hc11069001 : (K28Cubic.c1 : ZMod 1069001) ≠ 0 := by decide
theorem hpExp1069001 : ¬ 1069001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069007 : Nat.Prime 1069007 := by norm_num
theorem hc11069007 : (K28Cubic.c1 : ZMod 1069007) ≠ 0 := by decide
theorem hpExp1069007 : ¬ 1069007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069039 : Nat.Prime 1069039 := by norm_num
theorem hc11069039 : (K28Cubic.c1 : ZMod 1069039) ≠ 0 := by decide
theorem hpExp1069039 : ¬ 1069039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069099 : Nat.Prime 1069099 := by norm_num
theorem hc11069099 : (K28Cubic.c1 : ZMod 1069099) ≠ 0 := by decide
theorem hpExp1069099 : ¬ 1069099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069127 : Nat.Prime 1069127 := by norm_num
theorem hc11069127 : (K28Cubic.c1 : ZMod 1069127) ≠ 0 := by decide
theorem hpExp1069127 : ¬ 1069127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069129 : Nat.Prime 1069129 := by norm_num
theorem hc11069129 : (K28Cubic.c1 : ZMod 1069129) ≠ 0 := by decide
theorem hpExp1069129 : ¬ 1069129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069171 : Nat.Prime 1069171 := by norm_num
theorem hc11069171 : (K28Cubic.c1 : ZMod 1069171) ≠ 0 := by decide
theorem hpExp1069171 : ¬ 1069171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069183 : Nat.Prime 1069183 := by norm_num
theorem hc11069183 : (K28Cubic.c1 : ZMod 1069183) ≠ 0 := by decide
theorem hpExp1069183 : ¬ 1069183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069199 : Nat.Prime 1069199 := by norm_num
theorem hc11069199 : (K28Cubic.c1 : ZMod 1069199) ≠ 0 := by decide
theorem hpExp1069199 : ¬ 1069199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069207 : Nat.Prime 1069207 := by norm_num
theorem hc11069207 : (K28Cubic.c1 : ZMod 1069207) ≠ 0 := by decide
theorem hpExp1069207 : ¬ 1069207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069217 : Nat.Prime 1069217 := by norm_num
theorem hc11069217 : (K28Cubic.c1 : ZMod 1069217) ≠ 0 := by decide
theorem hpExp1069217 : ¬ 1069217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069219 : Nat.Prime 1069219 := by norm_num
theorem hc11069219 : (K28Cubic.c1 : ZMod 1069219) ≠ 0 := by decide
theorem hpExp1069219 : ¬ 1069219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069267 : Nat.Prime 1069267 := by norm_num
theorem hc11069267 : (K28Cubic.c1 : ZMod 1069267) ≠ 0 := by decide
theorem hpExp1069267 : ¬ 1069267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069273 : Nat.Prime 1069273 := by norm_num
theorem hc11069273 : (K28Cubic.c1 : ZMod 1069273) ≠ 0 := by decide
theorem hpExp1069273 : ¬ 1069273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069303 : Nat.Prime 1069303 := by norm_num
theorem hc11069303 : (K28Cubic.c1 : ZMod 1069303) ≠ 0 := by decide
theorem hpExp1069303 : ¬ 1069303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069349 : Nat.Prime 1069349 := by norm_num
theorem hc11069349 : (K28Cubic.c1 : ZMod 1069349) ≠ 0 := by decide
theorem hpExp1069349 : ¬ 1069349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block83200

/-- Raw-root certificates 83200 through 83455; original columns are stored explicitly. -/
def cert83200 : Fin 256 → RootCert := ![
  { original := ⟨83217, by norm_num⟩, p := 1065569, hp := Block83200.hp1065569, r := 54772, t := 899802, hrt := by decide, hc1 := Block83200.hc11065569, hpExp := Block83200.hpExp1065569, ht := by decide },
  { original := ⟨83218, by norm_num⟩, p := 1065569, hp := Block83200.hp1065569, r := 406242, t := 896741, hrt := by decide, hc1 := Block83200.hc11065569, hpExp := Block83200.hpExp1065569, ht := by decide },
  { original := ⟨83219, by norm_num⟩, p := 1065569, hp := Block83200.hp1065569, r := 831520, t := 334595, hrt := by decide, hc1 := Block83200.hc11065569, hpExp := Block83200.hpExp1065569, ht := by decide },
  { original := ⟨83220, by norm_num⟩, p := 1065593, hp := Block83200.hp1065593, r := 190820, t := 604466, hrt := by decide, hc1 := Block83200.hc11065593, hpExp := Block83200.hpExp1065593, ht := by decide },
  { original := ⟨83221, by norm_num⟩, p := 1065629, hp := Block83200.hp1065629, r := 183939, t := 1048393, hrt := by decide, hc1 := Block83200.hc11065629, hpExp := Block83200.hpExp1065629, ht := by decide },
  { original := ⟨83222, by norm_num⟩, p := 1065629, hp := Block83200.hp1065629, r := 526591, t := 681398, hrt := by decide, hc1 := Block83200.hc11065629, hpExp := Block83200.hpExp1065629, ht := by decide },
  { original := ⟨83223, by norm_num⟩, p := 1065629, hp := Block83200.hp1065629, r := 1016144, t := 401467, hrt := by decide, hc1 := Block83200.hc11065629, hpExp := Block83200.hpExp1065629, ht := by decide },
  { original := ⟨83224, by norm_num⟩, p := 1065667, hp := Block83200.hp1065667, r := 193770, t := 617518, hrt := by decide, hc1 := Block83200.hc11065667, hpExp := Block83200.hpExp1065667, ht := by decide },
  { original := ⟨83225, by norm_num⟩, p := 1065677, hp := Block83200.hp1065677, r := 480407, t := 785044, hrt := by decide, hc1 := Block83200.hc11065677, hpExp := Block83200.hpExp1065677, ht := by decide },
  { original := ⟨83226, by norm_num⟩, p := 1065677, hp := Block83200.hp1065677, r := 830689, t := 941865, hrt := by decide, hc1 := Block83200.hc11065677, hpExp := Block83200.hpExp1065677, ht := by decide },
  { original := ⟨83227, by norm_num⟩, p := 1065677, hp := Block83200.hp1065677, r := 975624, t := 404445, hrt := by decide, hc1 := Block83200.hc11065677, hpExp := Block83200.hpExp1065677, ht := by decide },
  { original := ⟨83228, by norm_num⟩, p := 1065683, hp := Block83200.hp1065683, r := 76028, t := 508358, hrt := by decide, hc1 := Block83200.hc11065683, hpExp := Block83200.hpExp1065683, ht := by decide },
  { original := ⟨83229, by norm_num⟩, p := 1065763, hp := Block83200.hp1065763, r := 581216, t := 649356, hrt := by decide, hc1 := Block83200.hc11065763, hpExp := Block83200.hpExp1065763, ht := by decide },
  { original := ⟨83230, by norm_num⟩, p := 1065773, hp := Block83200.hp1065773, r := 936051, t := 930719, hrt := by decide, hc1 := Block83200.hc11065773, hpExp := Block83200.hpExp1065773, ht := by decide },
  { original := ⟨83231, by norm_num⟩, p := 1065791, hp := Block83200.hp1065791, r := 275044, t := 159095, hrt := by decide, hc1 := Block83200.hc11065791, hpExp := Block83200.hpExp1065791, ht := by decide },
  { original := ⟨83232, by norm_num⟩, p := 1065791, hp := Block83200.hp1065791, r := 522356, t := 863508, hrt := by decide, hc1 := Block83200.hc11065791, hpExp := Block83200.hpExp1065791, ht := by decide },
  { original := ⟨83233, by norm_num⟩, p := 1065791, hp := Block83200.hp1065791, r := 621520, t := 43188, hrt := by decide, hc1 := Block83200.hc11065791, hpExp := Block83200.hpExp1065791, ht := by decide },
  { original := ⟨83234, by norm_num⟩, p := 1065809, hp := Block83200.hp1065809, r := 501224, t := 178937, hrt := by decide, hc1 := Block83200.hc11065809, hpExp := Block83200.hpExp1065809, ht := by decide },
  { original := ⟨83235, by norm_num⟩, p := 1065817, hp := Block83200.hp1065817, r := 81444, t := 16161, hrt := by decide, hc1 := Block83200.hc11065817, hpExp := Block83200.hpExp1065817, ht := by decide },
  { original := ⟨83236, by norm_num⟩, p := 1065821, hp := Block83200.hp1065821, r := 9359, t := 199472, hrt := by decide, hc1 := Block83200.hc11065821, hpExp := Block83200.hpExp1065821, ht := by decide },
  { original := ⟨83237, by norm_num⟩, p := 1065829, hp := Block83200.hp1065829, r := 397191, t := 448299, hrt := by decide, hc1 := Block83200.hc11065829, hpExp := Block83200.hpExp1065829, ht := by decide },
  { original := ⟨83238, by norm_num⟩, p := 1065839, hp := Block83200.hp1065839, r := 517537, t := 846224, hrt := by decide, hc1 := Block83200.hc11065839, hpExp := Block83200.hpExp1065839, ht := by decide },
  { original := ⟨83239, by norm_num⟩, p := 1065847, hp := Block83200.hp1065847, r := 693060, t := 291261, hrt := by decide, hc1 := Block83200.hc11065847, hpExp := Block83200.hpExp1065847, ht := by decide },
  { original := ⟨83240, by norm_num⟩, p := 1065851, hp := Block83200.hp1065851, r := 369013, t := 916454, hrt := by decide, hc1 := Block83200.hc11065851, hpExp := Block83200.hpExp1065851, ht := by decide },
  { original := ⟨83241, by norm_num⟩, p := 1065851, hp := Block83200.hp1065851, r := 480929, t := 768420, hrt := by decide, hc1 := Block83200.hc11065851, hpExp := Block83200.hpExp1065851, ht := by decide },
  { original := ⟨83242, by norm_num⟩, p := 1065851, hp := Block83200.hp1065851, r := 906305, t := 446828, hrt := by decide, hc1 := Block83200.hc11065851, hpExp := Block83200.hpExp1065851, ht := by decide },
  { original := ⟨83243, by norm_num⟩, p := 1065893, hp := Block83200.hp1065893, r := 607034, t := 786440, hrt := by decide, hc1 := Block83200.hc11065893, hpExp := Block83200.hpExp1065893, ht := by decide },
  { original := ⟨83244, by norm_num⟩, p := 1065893, hp := Block83200.hp1065893, r := 870736, t := 795304, hrt := by decide, hc1 := Block83200.hc11065893, hpExp := Block83200.hpExp1065893, ht := by decide },
  { original := ⟨83245, by norm_num⟩, p := 1065893, hp := Block83200.hp1065893, r := 978259, t := 550042, hrt := by decide, hc1 := Block83200.hc11065893, hpExp := Block83200.hpExp1065893, ht := by decide },
  { original := ⟨83246, by norm_num⟩, p := 1065899, hp := Block83200.hp1065899, r := 921711, t := 230515, hrt := by decide, hc1 := Block83200.hc11065899, hpExp := Block83200.hpExp1065899, ht := by decide },
  { original := ⟨83247, by norm_num⟩, p := 1065937, hp := Block83200.hp1065937, r := 237280, t := 84535, hrt := by decide, hc1 := Block83200.hc11065937, hpExp := Block83200.hpExp1065937, ht := by decide },
  { original := ⟨83248, by norm_num⟩, p := 1065941, hp := Block83200.hp1065941, r := 816637, t := 404281, hrt := by decide, hc1 := Block83200.hc11065941, hpExp := Block83200.hpExp1065941, ht := by decide },
  { original := ⟨83249, by norm_num⟩, p := 1065949, hp := Block83200.hp1065949, r := 248554, t := 891253, hrt := by decide, hc1 := Block83200.hc11065949, hpExp := Block83200.hpExp1065949, ht := by decide },
  { original := ⟨83250, by norm_num⟩, p := 1065949, hp := Block83200.hp1065949, r := 994748, t := 124564, hrt := by decide, hc1 := Block83200.hc11065949, hpExp := Block83200.hpExp1065949, ht := by decide },
  { original := ⟨83251, by norm_num⟩, p := 1065949, hp := Block83200.hp1065949, r := 1040439, t := 50132, hrt := by decide, hc1 := Block83200.hc11065949, hpExp := Block83200.hpExp1065949, ht := by decide },
  { original := ⟨83252, by norm_num⟩, p := 1065973, hp := Block83200.hp1065973, r := 468982, t := 132052, hrt := by decide, hc1 := Block83200.hc11065973, hpExp := Block83200.hpExp1065973, ht := by decide },
  { original := ⟨83253, by norm_num⟩, p := 1065979, hp := Block83200.hp1065979, r := 23151, t := 737598, hrt := by decide, hc1 := Block83200.hc11065979, hpExp := Block83200.hpExp1065979, ht := by decide },
  { original := ⟨83254, by norm_num⟩, p := 1065979, hp := Block83200.hp1065979, r := 32327, t := 277089, hrt := by decide, hc1 := Block83200.hc11065979, hpExp := Block83200.hpExp1065979, ht := by decide },
  { original := ⟨83255, by norm_num⟩, p := 1065979, hp := Block83200.hp1065979, r := 359521, t := 51292, hrt := by decide, hc1 := Block83200.hc11065979, hpExp := Block83200.hpExp1065979, ht := by decide },
  { original := ⟨83256, by norm_num⟩, p := 1066001, hp := Block83200.hp1066001, r := 211669, t := 313909, hrt := by decide, hc1 := Block83200.hc11066001, hpExp := Block83200.hpExp1066001, ht := by decide },
  { original := ⟨83257, by norm_num⟩, p := 1066031, hp := Block83200.hp1066031, r := 908116, t := 674506, hrt := by decide, hc1 := Block83200.hc11066031, hpExp := Block83200.hpExp1066031, ht := by decide },
  { original := ⟨83258, by norm_num⟩, p := 1066063, hp := Block83200.hp1066063, r := 684789, t := 80308, hrt := by decide, hc1 := Block83200.hc11066063, hpExp := Block83200.hpExp1066063, ht := by decide },
  { original := ⟨83259, by norm_num⟩, p := 1066067, hp := Block83200.hp1066067, r := 368451, t := 557216, hrt := by decide, hc1 := Block83200.hc11066067, hpExp := Block83200.hpExp1066067, ht := by decide },
  { original := ⟨83260, by norm_num⟩, p := 1066111, hp := Block83200.hp1066111, r := 106483, t := 93203, hrt := by decide, hc1 := Block83200.hc11066111, hpExp := Block83200.hpExp1066111, ht := by decide },
  { original := ⟨83261, by norm_num⟩, p := 1066111, hp := Block83200.hp1066111, r := 141735, t := 395316, hrt := by decide, hc1 := Block83200.hc11066111, hpExp := Block83200.hpExp1066111, ht := by decide },
  { original := ⟨83262, by norm_num⟩, p := 1066111, hp := Block83200.hp1066111, r := 301310, t := 577592, hrt := by decide, hc1 := Block83200.hc11066111, hpExp := Block83200.hpExp1066111, ht := by decide },
  { original := ⟨83263, by norm_num⟩, p := 1066139, hp := Block83200.hp1066139, r := 531225, t := 299360, hrt := by decide, hc1 := Block83200.hc11066139, hpExp := Block83200.hpExp1066139, ht := by decide },
  { original := ⟨83264, by norm_num⟩, p := 1066141, hp := Block83200.hp1066141, r := 362229, t := 368159, hrt := by decide, hc1 := Block83200.hc11066141, hpExp := Block83200.hpExp1066141, ht := by decide },
  { original := ⟨83265, by norm_num⟩, p := 1066141, hp := Block83200.hp1066141, r := 610332, t := 558473, hrt := by decide, hc1 := Block83200.hc11066141, hpExp := Block83200.hpExp1066141, ht := by decide },
  { original := ⟨83266, by norm_num⟩, p := 1066141, hp := Block83200.hp1066141, r := 1051033, t := 139509, hrt := by decide, hc1 := Block83200.hc11066141, hpExp := Block83200.hpExp1066141, ht := by decide },
  { original := ⟨83267, by norm_num⟩, p := 1066157, hp := Block83200.hp1066157, r := 540791, t := 568056, hrt := by decide, hc1 := Block83200.hc11066157, hpExp := Block83200.hpExp1066157, ht := by decide },
  { original := ⟨83268, by norm_num⟩, p := 1066157, hp := Block83200.hp1066157, r := 687743, t := 514593, hrt := by decide, hc1 := Block83200.hc11066157, hpExp := Block83200.hpExp1066157, ht := by decide },
  { original := ⟨83269, by norm_num⟩, p := 1066157, hp := Block83200.hp1066157, r := 986179, t := 1049665, hrt := by decide, hc1 := Block83200.hc11066157, hpExp := Block83200.hpExp1066157, ht := by decide },
  { original := ⟨83270, by norm_num⟩, p := 1066159, hp := Block83200.hp1066159, r := 877660, t := 1025473, hrt := by decide, hc1 := Block83200.hc11066159, hpExp := Block83200.hpExp1066159, ht := by decide },
  { original := ⟨83271, by norm_num⟩, p := 1066217, hp := Block83200.hp1066217, r := 349315, t := 328599, hrt := by decide, hc1 := Block83200.hc11066217, hpExp := Block83200.hpExp1066217, ht := by decide },
  { original := ⟨83272, by norm_num⟩, p := 1066231, hp := Block83200.hp1066231, r := 300595, t := 85870, hrt := by decide, hc1 := Block83200.hc11066231, hpExp := Block83200.hpExp1066231, ht := by decide },
  { original := ⟨83273, by norm_num⟩, p := 1066231, hp := Block83200.hp1066231, r := 656157, t := 1014802, hrt := by decide, hc1 := Block83200.hc11066231, hpExp := Block83200.hpExp1066231, ht := by decide },
  { original := ⟨83274, by norm_num⟩, p := 1066231, hp := Block83200.hp1066231, r := 923679, t := 1031790, hrt := by decide, hc1 := Block83200.hc11066231, hpExp := Block83200.hpExp1066231, ht := by decide },
  { original := ⟨83275, by norm_num⟩, p := 1066237, hp := Block83200.hp1066237, r := 749576, t := 262107, hrt := by decide, hc1 := Block83200.hc11066237, hpExp := Block83200.hpExp1066237, ht := by decide },
  { original := ⟨83276, by norm_num⟩, p := 1066267, hp := Block83200.hp1066267, r := 594807, t := 48061, hrt := by decide, hc1 := Block83200.hc11066267, hpExp := Block83200.hpExp1066267, ht := by decide },
  { original := ⟨83277, by norm_num⟩, p := 1066279, hp := Block83200.hp1066279, r := 24126, t := 793383, hrt := by decide, hc1 := Block83200.hc11066279, hpExp := Block83200.hpExp1066279, ht := by decide },
  { original := ⟨83278, by norm_num⟩, p := 1066297, hp := Block83200.hp1066297, r := 177831, t := 757363, hrt := by decide, hc1 := Block83200.hc11066297, hpExp := Block83200.hpExp1066297, ht := by decide },
  { original := ⟨83279, by norm_num⟩, p := 1066313, hp := Block83200.hp1066313, r := 270392, t := 610583, hrt := by decide, hc1 := Block83200.hc11066313, hpExp := Block83200.hpExp1066313, ht := by decide },
  { original := ⟨83280, by norm_num⟩, p := 1066319, hp := Block83200.hp1066319, r := 22793, t := 975885, hrt := by decide, hc1 := Block83200.hc11066319, hpExp := Block83200.hpExp1066319, ht := by decide },
  { original := ⟨83281, by norm_num⟩, p := 1066327, hp := Block83200.hp1066327, r := 47679, t := 549601, hrt := by decide, hc1 := Block83200.hc11066327, hpExp := Block83200.hpExp1066327, ht := by decide },
  { original := ⟨83282, by norm_num⟩, p := 1066327, hp := Block83200.hp1066327, r := 48489, t := 900661, hrt := by decide, hc1 := Block83200.hc11066327, hpExp := Block83200.hpExp1066327, ht := by decide },
  { original := ⟨83283, by norm_num⟩, p := 1066327, hp := Block83200.hp1066327, r := 198977, t := 682392, hrt := by decide, hc1 := Block83200.hc11066327, hpExp := Block83200.hpExp1066327, ht := by decide },
  { original := ⟨83284, by norm_num⟩, p := 1066333, hp := Block83200.hp1066333, r := 1017891, t := 818339, hrt := by decide, hc1 := Block83200.hc11066333, hpExp := Block83200.hpExp1066333, ht := by decide },
  { original := ⟨83285, by norm_num⟩, p := 1066343, hp := Block83200.hp1066343, r := 925403, t := 261989, hrt := by decide, hc1 := Block83200.hc11066343, hpExp := Block83200.hpExp1066343, ht := by decide },
  { original := ⟨83286, by norm_num⟩, p := 1066399, hp := Block83200.hp1066399, r := 542874, t := 523404, hrt := by decide, hc1 := Block83200.hc11066399, hpExp := Block83200.hpExp1066399, ht := by decide },
  { original := ⟨83287, by norm_num⟩, p := 1066409, hp := Block83200.hp1066409, r := 379743, t := 481411, hrt := by decide, hc1 := Block83200.hc11066409, hpExp := Block83200.hpExp1066409, ht := by decide },
  { original := ⟨83288, by norm_num⟩, p := 1066411, hp := Block83200.hp1066411, r := 1007230, t := 216465, hrt := by decide, hc1 := Block83200.hc11066411, hpExp := Block83200.hpExp1066411, ht := by decide },
  { original := ⟨83289, by norm_num⟩, p := 1066423, hp := Block83200.hp1066423, r := 926412, t := 590951, hrt := by decide, hc1 := Block83200.hc11066423, hpExp := Block83200.hpExp1066423, ht := by decide },
  { original := ⟨83290, by norm_num⟩, p := 1066433, hp := Block83200.hp1066433, r := 819266, t := 918421, hrt := by decide, hc1 := Block83200.hc11066433, hpExp := Block83200.hpExp1066433, ht := by decide },
  { original := ⟨83291, by norm_num⟩, p := 1066447, hp := Block83200.hp1066447, r := 874264, t := 868852, hrt := by decide, hc1 := Block83200.hc11066447, hpExp := Block83200.hpExp1066447, ht := by decide },
  { original := ⟨83292, by norm_num⟩, p := 1066523, hp := Block83200.hp1066523, r := 467040, t := 4445, hrt := by decide, hc1 := Block83200.hc11066523, hpExp := Block83200.hpExp1066523, ht := by decide },
  { original := ⟨83293, by norm_num⟩, p := 1066523, hp := Block83200.hp1066523, r := 614556, t := 462775, hrt := by decide, hc1 := Block83200.hc11066523, hpExp := Block83200.hpExp1066523, ht := by decide },
  { original := ⟨83294, by norm_num⟩, p := 1066523, hp := Block83200.hp1066523, r := 718753, t := 599303, hrt := by decide, hc1 := Block83200.hc11066523, hpExp := Block83200.hpExp1066523, ht := by decide },
  { original := ⟨83295, by norm_num⟩, p := 1066561, hp := Block83200.hp1066561, r := 595814, t := 697298, hrt := by decide, hc1 := Block83200.hc11066561, hpExp := Block83200.hpExp1066561, ht := by decide },
  { original := ⟨83296, by norm_num⟩, p := 1066577, hp := Block83200.hp1066577, r := 20593, t := 919284, hrt := by decide, hc1 := Block83200.hc11066577, hpExp := Block83200.hpExp1066577, ht := by decide },
  { original := ⟨83297, by norm_num⟩, p := 1066577, hp := Block83200.hp1066577, r := 187604, t := 634954, hrt := by decide, hc1 := Block83200.hc11066577, hpExp := Block83200.hpExp1066577, ht := by decide },
  { original := ⟨83298, by norm_num⟩, p := 1066577, hp := Block83200.hp1066577, r := 814769, t := 578916, hrt := by decide, hc1 := Block83200.hc11066577, hpExp := Block83200.hpExp1066577, ht := by decide },
  { original := ⟨83299, by norm_num⟩, p := 1066619, hp := Block83200.hp1066619, r := 322597, t := 338905, hrt := by decide, hc1 := Block83200.hc11066619, hpExp := Block83200.hpExp1066619, ht := by decide },
  { original := ⟨83300, by norm_num⟩, p := 1066619, hp := Block83200.hp1066619, r := 959089, t := 424691, hrt := by decide, hc1 := Block83200.hc11066619, hpExp := Block83200.hpExp1066619, ht := by decide },
  { original := ⟨83301, by norm_num⟩, p := 1066619, hp := Block83200.hp1066619, r := 964536, t := 303023, hrt := by decide, hc1 := Block83200.hc11066619, hpExp := Block83200.hpExp1066619, ht := by decide },
  { original := ⟨83302, by norm_num⟩, p := 1066621, hp := Block83200.hp1066621, r := 753913, t := 821193, hrt := by decide, hc1 := Block83200.hc11066621, hpExp := Block83200.hpExp1066621, ht := by decide },
  { original := ⟨83303, by norm_num⟩, p := 1066643, hp := Block83200.hp1066643, r := 139202, t := 1037965, hrt := by decide, hc1 := Block83200.hc11066643, hpExp := Block83200.hpExp1066643, ht := by decide },
  { original := ⟨83304, by norm_num⟩, p := 1066651, hp := Block83200.hp1066651, r := 486929, t := 65231, hrt := by decide, hc1 := Block83200.hc11066651, hpExp := Block83200.hpExp1066651, ht := by decide },
  { original := ⟨83305, by norm_num⟩, p := 1066651, hp := Block83200.hp1066651, r := 526243, t := 939663, hrt := by decide, hc1 := Block83200.hc11066651, hpExp := Block83200.hpExp1066651, ht := by decide },
  { original := ⟨83306, by norm_num⟩, p := 1066651, hp := Block83200.hp1066651, r := 626296, t := 61757, hrt := by decide, hc1 := Block83200.hc11066651, hpExp := Block83200.hpExp1066651, ht := by decide },
  { original := ⟨83307, by norm_num⟩, p := 1066687, hp := Block83200.hp1066687, r := 337808, t := 255359, hrt := by decide, hc1 := Block83200.hc11066687, hpExp := Block83200.hpExp1066687, ht := by decide },
  { original := ⟨83308, by norm_num⟩, p := 1066721, hp := Block83200.hp1066721, r := 366277, t := 965772, hrt := by decide, hc1 := Block83200.hc11066721, hpExp := Block83200.hpExp1066721, ht := by decide },
  { original := ⟨83309, by norm_num⟩, p := 1066721, hp := Block83200.hp1066721, r := 570967, t := 273279, hrt := by decide, hc1 := Block83200.hc11066721, hpExp := Block83200.hpExp1066721, ht := by decide },
  { original := ⟨83310, by norm_num⟩, p := 1066721, hp := Block83200.hp1066721, r := 791317, t := 894391, hrt := by decide, hc1 := Block83200.hc11066721, hpExp := Block83200.hpExp1066721, ht := by decide },
  { original := ⟨83311, by norm_num⟩, p := 1066753, hp := Block83200.hp1066753, r := 538445, t := 675124, hrt := by decide, hc1 := Block83200.hc11066753, hpExp := Block83200.hpExp1066753, ht := by decide },
  { original := ⟨83312, by norm_num⟩, p := 1066757, hp := Block83200.hp1066757, r := 461718, t := 606532, hrt := by decide, hc1 := Block83200.hc11066757, hpExp := Block83200.hpExp1066757, ht := by decide },
  { original := ⟨83313, by norm_num⟩, p := 1066757, hp := Block83200.hp1066757, r := 652179, t := 277435, hrt := by decide, hc1 := Block83200.hc11066757, hpExp := Block83200.hpExp1066757, ht := by decide },
  { original := ⟨83314, by norm_num⟩, p := 1066757, hp := Block83200.hp1066757, r := 865899, t := 182790, hrt := by decide, hc1 := Block83200.hc11066757, hpExp := Block83200.hpExp1066757, ht := by decide },
  { original := ⟨83315, by norm_num⟩, p := 1066777, hp := Block83200.hp1066777, r := 27661, t := 35669, hrt := by decide, hc1 := Block83200.hc11066777, hpExp := Block83200.hpExp1066777, ht := by decide },
  { original := ⟨83316, by norm_num⟩, p := 1066777, hp := Block83200.hp1066777, r := 39619, t := 522256, hrt := by decide, hc1 := Block83200.hc11066777, hpExp := Block83200.hpExp1066777, ht := by decide },
  { original := ⟨83317, by norm_num⟩, p := 1066777, hp := Block83200.hp1066777, r := 539763, t := 508852, hrt := by decide, hc1 := Block83200.hc11066777, hpExp := Block83200.hpExp1066777, ht := by decide },
  { original := ⟨83318, by norm_num⟩, p := 1066789, hp := Block83200.hp1066789, r := 544085, t := 278163, hrt := by decide, hc1 := Block83200.hc11066789, hpExp := Block83200.hpExp1066789, ht := by decide },
  { original := ⟨83319, by norm_num⟩, p := 1066817, hp := Block83200.hp1066817, r := 255893, t := 1027432, hrt := by decide, hc1 := Block83200.hc11066817, hpExp := Block83200.hpExp1066817, ht := by decide },
  { original := ⟨83320, by norm_num⟩, p := 1066847, hp := Block83200.hp1066847, r := 708258, t := 197785, hrt := by decide, hc1 := Block83200.hc11066847, hpExp := Block83200.hpExp1066847, ht := by decide },
  { original := ⟨83321, by norm_num⟩, p := 1066883, hp := Block83200.hp1066883, r := 631543, t := 551571, hrt := by decide, hc1 := Block83200.hc11066883, hpExp := Block83200.hpExp1066883, ht := by decide },
  { original := ⟨83322, by norm_num⟩, p := 1066889, hp := Block83200.hp1066889, r := 171400, t := 891584, hrt := by decide, hc1 := Block83200.hc11066889, hpExp := Block83200.hpExp1066889, ht := by decide },
  { original := ⟨83323, by norm_num⟩, p := 1066889, hp := Block83200.hp1066889, r := 430747, t := 680997, hrt := by decide, hc1 := Block83200.hc11066889, hpExp := Block83200.hpExp1066889, ht := by decide },
  { original := ⟨83324, by norm_num⟩, p := 1066889, hp := Block83200.hp1066889, r := 755600, t := 561197, hrt := by decide, hc1 := Block83200.hc11066889, hpExp := Block83200.hpExp1066889, ht := by decide },
  { original := ⟨83325, by norm_num⟩, p := 1066909, hp := Block83200.hp1066909, r := 126028, t := 976838, hrt := by decide, hc1 := Block83200.hc11066909, hpExp := Block83200.hpExp1066909, ht := by decide },
  { original := ⟨83326, by norm_num⟩, p := 1066973, hp := Block83200.hp1066973, r := 140937, t := 71445, hrt := by decide, hc1 := Block83200.hc11066973, hpExp := Block83200.hpExp1066973, ht := by decide },
  { original := ⟨83327, by norm_num⟩, p := 1066987, hp := Block83200.hp1066987, r := 897051, t := 1055878, hrt := by decide, hc1 := Block83200.hc11066987, hpExp := Block83200.hpExp1066987, ht := by decide },
  { original := ⟨83328, by norm_num⟩, p := 1066999, hp := Block83200.hp1066999, r := 899820, t := 1035122, hrt := by decide, hc1 := Block83200.hc11066999, hpExp := Block83200.hpExp1066999, ht := by decide },
  { original := ⟨83329, by norm_num⟩, p := 1067009, hp := Block83200.hp1067009, r := 451819, t := 610891, hrt := by decide, hc1 := Block83200.hc11067009, hpExp := Block83200.hpExp1067009, ht := by decide },
  { original := ⟨83330, by norm_num⟩, p := 1067023, hp := Block83200.hp1067023, r := 775649, t := 280584, hrt := by decide, hc1 := Block83200.hc11067023, hpExp := Block83200.hpExp1067023, ht := by decide },
  { original := ⟨83331, by norm_num⟩, p := 1067029, hp := Block83200.hp1067029, r := 785767, t := 311896, hrt := by decide, hc1 := Block83200.hc11067029, hpExp := Block83200.hpExp1067029, ht := by decide },
  { original := ⟨83332, by norm_num⟩, p := 1067047, hp := Block83200.hp1067047, r := 1013882, t := 502685, hrt := by decide, hc1 := Block83200.hc11067047, hpExp := Block83200.hpExp1067047, ht := by decide },
  { original := ⟨83333, by norm_num⟩, p := 1067057, hp := Block83200.hp1067057, r := 783952, t := 884891, hrt := by decide, hc1 := Block83200.hc11067057, hpExp := Block83200.hpExp1067057, ht := by decide },
  { original := ⟨83334, by norm_num⟩, p := 1067063, hp := Block83200.hp1067063, r := 448740, t := 169974, hrt := by decide, hc1 := Block83200.hc11067063, hpExp := Block83200.hpExp1067063, ht := by decide },
  { original := ⟨83335, by norm_num⟩, p := 1067069, hp := Block83200.hp1067069, r := 766168, t := 891992, hrt := by decide, hc1 := Block83200.hc11067069, hpExp := Block83200.hpExp1067069, ht := by decide },
  { original := ⟨83336, by norm_num⟩, p := 1067083, hp := Block83200.hp1067083, r := 1033004, t := 970637, hrt := by decide, hc1 := Block83200.hc11067083, hpExp := Block83200.hpExp1067083, ht := by decide },
  { original := ⟨83337, by norm_num⟩, p := 1067137, hp := Block83200.hp1067137, r := 543308, t := 384761, hrt := by decide, hc1 := Block83200.hc11067137, hpExp := Block83200.hpExp1067137, ht := by decide },
  { original := ⟨83338, by norm_num⟩, p := 1067147, hp := Block83200.hp1067147, r := 1014635, t := 585592, hrt := by decide, hc1 := Block83200.hc11067147, hpExp := Block83200.hpExp1067147, ht := by decide },
  { original := ⟨83339, by norm_num⟩, p := 1067159, hp := Block83200.hp1067159, r := 310186, t := 243617, hrt := by decide, hc1 := Block83200.hc11067159, hpExp := Block83200.hpExp1067159, ht := by decide },
  { original := ⟨83340, by norm_num⟩, p := 1067159, hp := Block83200.hp1067159, r := 668917, t := 915757, hrt := by decide, hc1 := Block83200.hc11067159, hpExp := Block83200.hpExp1067159, ht := by decide },
  { original := ⟨83341, by norm_num⟩, p := 1067159, hp := Block83200.hp1067159, r := 767153, t := 974944, hrt := by decide, hc1 := Block83200.hc11067159, hpExp := Block83200.hpExp1067159, ht := by decide },
  { original := ⟨83342, by norm_num⟩, p := 1067179, hp := Block83200.hp1067179, r := 1059090, t := 468639, hrt := by decide, hc1 := Block83200.hc11067179, hpExp := Block83200.hpExp1067179, ht := by decide },
  { original := ⟨83343, by norm_num⟩, p := 1067203, hp := Block83200.hp1067203, r := 574627, t := 37109, hrt := by decide, hc1 := Block83200.hc11067203, hpExp := Block83200.hpExp1067203, ht := by decide },
  { original := ⟨83344, by norm_num⟩, p := 1067207, hp := Block83200.hp1067207, r := 1037506, t := 1062181, hrt := by decide, hc1 := Block83200.hc11067207, hpExp := Block83200.hpExp1067207, ht := by decide },
  { original := ⟨83345, by norm_num⟩, p := 1067293, hp := Block83200.hp1067293, r := 712970, t := 970405, hrt := by decide, hc1 := Block83200.hc11067293, hpExp := Block83200.hpExp1067293, ht := by decide },
  { original := ⟨83346, by norm_num⟩, p := 1067293, hp := Block83200.hp1067293, r := 909245, t := 707422, hrt := by decide, hc1 := Block83200.hc11067293, hpExp := Block83200.hpExp1067293, ht := by decide },
  { original := ⟨83347, by norm_num⟩, p := 1067293, hp := Block83200.hp1067293, r := 963542, t := 456759, hrt := by decide, hc1 := Block83200.hc11067293, hpExp := Block83200.hpExp1067293, ht := by decide },
  { original := ⟨83348, by norm_num⟩, p := 1067327, hp := Block83200.hp1067327, r := 755207, t := 46521, hrt := by decide, hc1 := Block83200.hc11067327, hpExp := Block83200.hpExp1067327, ht := by decide },
  { original := ⟨83349, by norm_num⟩, p := 1067329, hp := Block83200.hp1067329, r := 201468, t := 504704, hrt := by decide, hc1 := Block83200.hc11067329, hpExp := Block83200.hpExp1067329, ht := by decide },
  { original := ⟨83350, by norm_num⟩, p := 1067347, hp := Block83200.hp1067347, r := 6010, t := 865152, hrt := by decide, hc1 := Block83200.hc11067347, hpExp := Block83200.hpExp1067347, ht := by decide },
  { original := ⟨83351, by norm_num⟩, p := 1067351, hp := Block83200.hp1067351, r := 23044, t := 652674, hrt := by decide, hc1 := Block83200.hc11067351, hpExp := Block83200.hpExp1067351, ht := by decide },
  { original := ⟨83352, by norm_num⟩, p := 1067359, hp := Block83200.hp1067359, r := 422913, t := 729140, hrt := by decide, hc1 := Block83200.hc11067359, hpExp := Block83200.hpExp1067359, ht := by decide },
  { original := ⟨83353, by norm_num⟩, p := 1067371, hp := Block83200.hp1067371, r := 1063475, t := 842270, hrt := by decide, hc1 := Block83200.hc11067371, hpExp := Block83200.hpExp1067371, ht := by decide },
  { original := ⟨83354, by norm_num⟩, p := 1067383, hp := Block83200.hp1067383, r := 249093, t := 997835, hrt := by decide, hc1 := Block83200.hc11067383, hpExp := Block83200.hpExp1067383, ht := by decide },
  { original := ⟨83355, by norm_num⟩, p := 1067387, hp := Block83200.hp1067387, r := 130024, t := 836408, hrt := by decide, hc1 := Block83200.hc11067387, hpExp := Block83200.hpExp1067387, ht := by decide },
  { original := ⟨83356, by norm_num⟩, p := 1067411, hp := Block83200.hp1067411, r := 798551, t := 761307, hrt := by decide, hc1 := Block83200.hc11067411, hpExp := Block83200.hpExp1067411, ht := by decide },
  { original := ⟨83357, by norm_num⟩, p := 1067441, hp := Block83200.hp1067441, r := 346184, t := 912323, hrt := by decide, hc1 := Block83200.hc11067441, hpExp := Block83200.hpExp1067441, ht := by decide },
  { original := ⟨83358, by norm_num⟩, p := 1067459, hp := Block83200.hp1067459, r := 619430, t := 963930, hrt := by decide, hc1 := Block83200.hc11067459, hpExp := Block83200.hpExp1067459, ht := by decide },
  { original := ⟨83359, by norm_num⟩, p := 1067471, hp := Block83200.hp1067471, r := 201830, t := 614692, hrt := by decide, hc1 := Block83200.hc11067471, hpExp := Block83200.hpExp1067471, ht := by decide },
  { original := ⟨83360, by norm_num⟩, p := 1067471, hp := Block83200.hp1067471, r := 228106, t := 579292, hrt := by decide, hc1 := Block83200.hc11067471, hpExp := Block83200.hpExp1067471, ht := by decide },
  { original := ⟨83361, by norm_num⟩, p := 1067471, hp := Block83200.hp1067471, r := 607858, t := 940958, hrt := by decide, hc1 := Block83200.hc11067471, hpExp := Block83200.hpExp1067471, ht := by decide },
  { original := ⟨83362, by norm_num⟩, p := 1067489, hp := Block83200.hp1067489, r := 128333, t := 810191, hrt := by decide, hc1 := Block83200.hc11067489, hpExp := Block83200.hpExp1067489, ht := by decide },
  { original := ⟨83363, by norm_num⟩, p := 1067491, hp := Block83200.hp1067491, r := 854006, t := 15193, hrt := by decide, hc1 := Block83200.hc11067491, hpExp := Block83200.hpExp1067491, ht := by decide },
  { original := ⟨83364, by norm_num⟩, p := 1067509, hp := Block83200.hp1067509, r := 424180, t := 679862, hrt := by decide, hc1 := Block83200.hc11067509, hpExp := Block83200.hpExp1067509, ht := by decide },
  { original := ⟨83365, by norm_num⟩, p := 1067537, hp := Block83200.hp1067537, r := 701273, t := 99636, hrt := by decide, hc1 := Block83200.hc11067537, hpExp := Block83200.hpExp1067537, ht := by decide },
  { original := ⟨83366, by norm_num⟩, p := 1067567, hp := Block83200.hp1067567, r := 236266, t := 249972, hrt := by decide, hc1 := Block83200.hc11067567, hpExp := Block83200.hpExp1067567, ht := by decide },
  { original := ⟨83367, by norm_num⟩, p := 1067593, hp := Block83200.hp1067593, r := 1033568, t := 103221, hrt := by decide, hc1 := Block83200.hc11067593, hpExp := Block83200.hpExp1067593, ht := by decide },
  { original := ⟨83368, by norm_num⟩, p := 1067597, hp := Block83200.hp1067597, r := 543939, t := 763868, hrt := by decide, hc1 := Block83200.hc11067597, hpExp := Block83200.hpExp1067597, ht := by decide },
  { original := ⟨83369, by norm_num⟩, p := 1067611, hp := Block83200.hp1067611, r := 47420, t := 905341, hrt := by decide, hc1 := Block83200.hc11067611, hpExp := Block83200.hpExp1067611, ht := by decide },
  { original := ⟨83370, by norm_num⟩, p := 1067611, hp := Block83200.hp1067611, r := 233349, t := 160833, hrt := by decide, hc1 := Block83200.hc11067611, hpExp := Block83200.hpExp1067611, ht := by decide },
  { original := ⟨83371, by norm_num⟩, p := 1067611, hp := Block83200.hp1067611, r := 987726, t := 1437, hrt := by decide, hc1 := Block83200.hc11067611, hpExp := Block83200.hpExp1067611, ht := by decide },
  { original := ⟨83372, by norm_num⟩, p := 1067621, hp := Block83200.hp1067621, r := 774384, t := 641471, hrt := by decide, hc1 := Block83200.hc11067621, hpExp := Block83200.hpExp1067621, ht := by decide },
  { original := ⟨83373, by norm_num⟩, p := 1067639, hp := Block83200.hp1067639, r := 108082, t := 29228, hrt := by decide, hc1 := Block83200.hc11067639, hpExp := Block83200.hpExp1067639, ht := by decide },
  { original := ⟨83374, by norm_num⟩, p := 1067639, hp := Block83200.hp1067639, r := 788394, t := 923757, hrt := by decide, hc1 := Block83200.hc11067639, hpExp := Block83200.hpExp1067639, ht := by decide },
  { original := ⟨83375, by norm_num⟩, p := 1067639, hp := Block83200.hp1067639, r := 1022483, t := 114654, hrt := by decide, hc1 := Block83200.hc11067639, hpExp := Block83200.hpExp1067639, ht := by decide },
  { original := ⟨83376, by norm_num⟩, p := 1067669, hp := Block83200.hp1067669, r := 10730, t := 793583, hrt := by decide, hc1 := Block83200.hc11067669, hpExp := Block83200.hpExp1067669, ht := by decide },
  { original := ⟨83377, by norm_num⟩, p := 1067669, hp := Block83200.hp1067669, r := 507194, t := 154183, hrt := by decide, hc1 := Block83200.hc11067669, hpExp := Block83200.hpExp1067669, ht := by decide },
  { original := ⟨83378, by norm_num⟩, p := 1067669, hp := Block83200.hp1067669, r := 783813, t := 119903, hrt := by decide, hc1 := Block83200.hc11067669, hpExp := Block83200.hpExp1067669, ht := by decide },
  { original := ⟨83379, by norm_num⟩, p := 1067707, hp := Block83200.hp1067707, r := 140528, t := 379378, hrt := by decide, hc1 := Block83200.hc11067707, hpExp := Block83200.hpExp1067707, ht := by decide },
  { original := ⟨83380, by norm_num⟩, p := 1067741, hp := Block83200.hp1067741, r := 410850, t := 284670, hrt := by decide, hc1 := Block83200.hc11067741, hpExp := Block83200.hpExp1067741, ht := by decide },
  { original := ⟨83381, by norm_num⟩, p := 1067761, hp := Block83200.hp1067761, r := 458483, t := 638284, hrt := by decide, hc1 := Block83200.hc11067761, hpExp := Block83200.hpExp1067761, ht := by decide },
  { original := ⟨83382, by norm_num⟩, p := 1067767, hp := Block83200.hp1067767, r := 623123, t := 188046, hrt := by decide, hc1 := Block83200.hc11067767, hpExp := Block83200.hpExp1067767, ht := by decide },
  { original := ⟨83383, by norm_num⟩, p := 1067777, hp := Block83200.hp1067777, r := 710711, t := 818231, hrt := by decide, hc1 := Block83200.hc11067777, hpExp := Block83200.hpExp1067777, ht := by decide },
  { original := ⟨83384, by norm_num⟩, p := 1067837, hp := Block83200.hp1067837, r := 33372, t := 351306, hrt := by decide, hc1 := Block83200.hc11067837, hpExp := Block83200.hpExp1067837, ht := by decide },
  { original := ⟨83385, by norm_num⟩, p := 1067837, hp := Block83200.hp1067837, r := 341748, t := 486121, hrt := by decide, hc1 := Block83200.hc11067837, hpExp := Block83200.hpExp1067837, ht := by decide },
  { original := ⟨83386, by norm_num⟩, p := 1067837, hp := Block83200.hp1067837, r := 543627, t := 230410, hrt := by decide, hc1 := Block83200.hc11067837, hpExp := Block83200.hpExp1067837, ht := by decide },
  { original := ⟨83387, by norm_num⟩, p := 1067849, hp := Block83200.hp1067849, r := 1049858, t := 341318, hrt := by decide, hc1 := Block83200.hc11067849, hpExp := Block83200.hpExp1067849, ht := by decide },
  { original := ⟨83388, by norm_num⟩, p := 1067879, hp := Block83200.hp1067879, r := 580574, t := 641498, hrt := by decide, hc1 := Block83200.hc11067879, hpExp := Block83200.hpExp1067879, ht := by decide },
  { original := ⟨83389, by norm_num⟩, p := 1067893, hp := Block83200.hp1067893, r := 183213, t := 714895, hrt := by decide, hc1 := Block83200.hc11067893, hpExp := Block83200.hpExp1067893, ht := by decide },
  { original := ⟨83390, by norm_num⟩, p := 1067903, hp := Block83200.hp1067903, r := 400138, t := 537525, hrt := by decide, hc1 := Block83200.hc11067903, hpExp := Block83200.hpExp1067903, ht := by decide },
  { original := ⟨83391, by norm_num⟩, p := 1067909, hp := Block83200.hp1067909, r := 121175, t := 908350, hrt := by decide, hc1 := Block83200.hc11067909, hpExp := Block83200.hpExp1067909, ht := by decide },
  { original := ⟨83392, by norm_num⟩, p := 1067951, hp := Block83200.hp1067951, r := 849544, t := 145625, hrt := by decide, hc1 := Block83200.hc11067951, hpExp := Block83200.hpExp1067951, ht := by decide },
  { original := ⟨83393, by norm_num⟩, p := 1067987, hp := Block83200.hp1067987, r := 125209, t := 452641, hrt := by decide, hc1 := Block83200.hc11067987, hpExp := Block83200.hpExp1067987, ht := by decide },
  { original := ⟨83394, by norm_num⟩, p := 1068037, hp := Block83200.hp1068037, r := 632799, t := 302645, hrt := by decide, hc1 := Block83200.hc11068037, hpExp := Block83200.hpExp1068037, ht := by decide },
  { original := ⟨83395, by norm_num⟩, p := 1068061, hp := Block83200.hp1068061, r := 465111, t := 191187, hrt := by decide, hc1 := Block83200.hc11068061, hpExp := Block83200.hpExp1068061, ht := by decide },
  { original := ⟨83396, by norm_num⟩, p := 1068101, hp := Block83200.hp1068101, r := 932310, t := 156935, hrt := by decide, hc1 := Block83200.hc11068101, hpExp := Block83200.hpExp1068101, ht := by decide },
  { original := ⟨83397, by norm_num⟩, p := 1068203, hp := Block83200.hp1068203, r := 174503, t := 775693, hrt := by decide, hc1 := Block83200.hc11068203, hpExp := Block83200.hpExp1068203, ht := by decide },
  { original := ⟨83398, by norm_num⟩, p := 1068247, hp := Block83200.hp1068247, r := 7887, t := 794591, hrt := by decide, hc1 := Block83200.hc11068247, hpExp := Block83200.hpExp1068247, ht := by decide },
  { original := ⟨83399, by norm_num⟩, p := 1068247, hp := Block83200.hp1068247, r := 509759, t := 553181, hrt := by decide, hc1 := Block83200.hc11068247, hpExp := Block83200.hpExp1068247, ht := by decide },
  { original := ⟨83400, by norm_num⟩, p := 1068247, hp := Block83200.hp1068247, r := 815470, t := 788722, hrt := by decide, hc1 := Block83200.hc11068247, hpExp := Block83200.hpExp1068247, ht := by decide },
  { original := ⟨83401, by norm_num⟩, p := 1068251, hp := Block83200.hp1068251, r := 1023194, t := 954064, hrt := by decide, hc1 := Block83200.hc11068251, hpExp := Block83200.hpExp1068251, ht := by decide },
  { original := ⟨83402, by norm_num⟩, p := 1068253, hp := Block83200.hp1068253, r := 615734, t := 72884, hrt := by decide, hc1 := Block83200.hc11068253, hpExp := Block83200.hpExp1068253, ht := by decide },
  { original := ⟨83403, by norm_num⟩, p := 1068259, hp := Block83200.hp1068259, r := 992247, t := 151051, hrt := by decide, hc1 := Block83200.hc11068259, hpExp := Block83200.hpExp1068259, ht := by decide },
  { original := ⟨83404, by norm_num⟩, p := 1068271, hp := Block83200.hp1068271, r := 99499, t := 276093, hrt := by decide, hc1 := Block83200.hc11068271, hpExp := Block83200.hpExp1068271, ht := by decide },
  { original := ⟨83405, by norm_num⟩, p := 1068311, hp := Block83200.hp1068311, r := 855106, t := 961467, hrt := by decide, hc1 := Block83200.hc11068311, hpExp := Block83200.hpExp1068311, ht := by decide },
  { original := ⟨83406, by norm_num⟩, p := 1068329, hp := Block83200.hp1068329, r := 96708, t := 889809, hrt := by decide, hc1 := Block83200.hc11068329, hpExp := Block83200.hpExp1068329, ht := by decide },
  { original := ⟨83407, by norm_num⟩, p := 1068329, hp := Block83200.hp1068329, r := 315189, t := 600310, hrt := by decide, hc1 := Block83200.hc11068329, hpExp := Block83200.hpExp1068329, ht := by decide },
  { original := ⟨83408, by norm_num⟩, p := 1068329, hp := Block83200.hp1068329, r := 515367, t := 646539, hrt := by decide, hc1 := Block83200.hc11068329, hpExp := Block83200.hpExp1068329, ht := by decide },
  { original := ⟨83409, by norm_num⟩, p := 1068343, hp := Block83200.hp1068343, r := 564366, t := 252107, hrt := by decide, hc1 := Block83200.hc11068343, hpExp := Block83200.hpExp1068343, ht := by decide },
  { original := ⟨83410, by norm_num⟩, p := 1068407, hp := Block83200.hp1068407, r := 460229, t := 325999, hrt := by decide, hc1 := Block83200.hc11068407, hpExp := Block83200.hpExp1068407, ht := by decide },
  { original := ⟨83411, by norm_num⟩, p := 1068409, hp := Block83200.hp1068409, r := 291425, t := 910013, hrt := by decide, hc1 := Block83200.hc11068409, hpExp := Block83200.hpExp1068409, ht := by decide },
  { original := ⟨83412, by norm_num⟩, p := 1068481, hp := Block83200.hp1068481, r := 762678, t := 213068, hrt := by decide, hc1 := Block83200.hc11068481, hpExp := Block83200.hpExp1068481, ht := by decide },
  { original := ⟨83413, by norm_num⟩, p := 1068497, hp := Block83200.hp1068497, r := 590413, t := 18771, hrt := by decide, hc1 := Block83200.hc11068497, hpExp := Block83200.hpExp1068497, ht := by decide },
  { original := ⟨83414, by norm_num⟩, p := 1068497, hp := Block83200.hp1068497, r := 789486, t := 432112, hrt := by decide, hc1 := Block83200.hc11068497, hpExp := Block83200.hpExp1068497, ht := by decide },
  { original := ⟨83415, by norm_num⟩, p := 1068497, hp := Block83200.hp1068497, r := 850679, t := 617614, hrt := by decide, hc1 := Block83200.hc11068497, hpExp := Block83200.hpExp1068497, ht := by decide },
  { original := ⟨83416, by norm_num⟩, p := 1068499, hp := Block83200.hp1068499, r := 76603, t := 24874, hrt := by decide, hc1 := Block83200.hc11068499, hpExp := Block83200.hpExp1068499, ht := by decide },
  { original := ⟨83417, by norm_num⟩, p := 1068499, hp := Block83200.hp1068499, r := 99988, t := 98275, hrt := by decide, hc1 := Block83200.hc11068499, hpExp := Block83200.hpExp1068499, ht := by decide },
  { original := ⟨83418, by norm_num⟩, p := 1068499, hp := Block83200.hp1068499, r := 136307, t := 945350, hrt := by decide, hc1 := Block83200.hc11068499, hpExp := Block83200.hpExp1068499, ht := by decide },
  { original := ⟨83419, by norm_num⟩, p := 1068517, hp := Block83200.hp1068517, r := 1062210, t := 375945, hrt := by decide, hc1 := Block83200.hc11068517, hpExp := Block83200.hpExp1068517, ht := by decide },
  { original := ⟨83420, by norm_num⟩, p := 1068559, hp := Block83200.hp1068559, r := 247827, t := 796017, hrt := by decide, hc1 := Block83200.hc11068559, hpExp := Block83200.hpExp1068559, ht := by decide },
  { original := ⟨83421, by norm_num⟩, p := 1068577, hp := Block83200.hp1068577, r := 226413, t := 900290, hrt := by decide, hc1 := Block83200.hc11068577, hpExp := Block83200.hpExp1068577, ht := by decide },
  { original := ⟨83422, by norm_num⟩, p := 1068589, hp := Block83200.hp1068589, r := 161783, t := 865023, hrt := by decide, hc1 := Block83200.hc11068589, hpExp := Block83200.hpExp1068589, ht := by decide },
  { original := ⟨83423, by norm_num⟩, p := 1068629, hp := Block83200.hp1068629, r := 214160, t := 562459, hrt := by decide, hc1 := Block83200.hc11068629, hpExp := Block83200.hpExp1068629, ht := by decide },
  { original := ⟨83424, by norm_num⟩, p := 1068631, hp := Block83200.hp1068631, r := 95483, t := 878247, hrt := by decide, hc1 := Block83200.hc11068631, hpExp := Block83200.hpExp1068631, ht := by decide },
  { original := ⟨83425, by norm_num⟩, p := 1068631, hp := Block83200.hp1068631, r := 691651, t := 738972, hrt := by decide, hc1 := Block83200.hc11068631, hpExp := Block83200.hpExp1068631, ht := by decide },
  { original := ⟨83426, by norm_num⟩, p := 1068631, hp := Block83200.hp1068631, r := 876751, t := 520043, hrt := by decide, hc1 := Block83200.hc11068631, hpExp := Block83200.hpExp1068631, ht := by decide },
  { original := ⟨83427, by norm_num⟩, p := 1068701, hp := Block83200.hp1068701, r := 419743, t := 890253, hrt := by decide, hc1 := Block83200.hc11068701, hpExp := Block83200.hpExp1068701, ht := by decide },
  { original := ⟨83428, by norm_num⟩, p := 1068701, hp := Block83200.hp1068701, r := 738848, t := 100753, hrt := by decide, hc1 := Block83200.hc11068701, hpExp := Block83200.hpExp1068701, ht := by decide },
  { original := ⟨83429, by norm_num⟩, p := 1068701, hp := Block83200.hp1068701, r := 884087, t := 77695, hrt := by decide, hc1 := Block83200.hc11068701, hpExp := Block83200.hpExp1068701, ht := by decide },
  { original := ⟨83430, by norm_num⟩, p := 1068703, hp := Block83200.hp1068703, r := 96487, t := 954784, hrt := by decide, hc1 := Block83200.hc11068703, hpExp := Block83200.hpExp1068703, ht := by decide },
  { original := ⟨83431, by norm_num⟩, p := 1068707, hp := Block83200.hp1068707, r := 570146, t := 286520, hrt := by decide, hc1 := Block83200.hc11068707, hpExp := Block83200.hpExp1068707, ht := by decide },
  { original := ⟨83432, by norm_num⟩, p := 1068713, hp := Block83200.hp1068713, r := 513355, t := 313274, hrt := by decide, hc1 := Block83200.hc11068713, hpExp := Block83200.hpExp1068713, ht := by decide },
  { original := ⟨83433, by norm_num⟩, p := 1068719, hp := Block83200.hp1068719, r := 966195, t := 566402, hrt := by decide, hc1 := Block83200.hc11068719, hpExp := Block83200.hpExp1068719, ht := by decide },
  { original := ⟨83434, by norm_num⟩, p := 1068721, hp := Block83200.hp1068721, r := 372916, t := 676796, hrt := by decide, hc1 := Block83200.hc11068721, hpExp := Block83200.hpExp1068721, ht := by decide },
  { original := ⟨83435, by norm_num⟩, p := 1068751, hp := Block83200.hp1068751, r := 613723, t := 411296, hrt := by decide, hc1 := Block83200.hc11068751, hpExp := Block83200.hpExp1068751, ht := by decide },
  { original := ⟨83436, by norm_num⟩, p := 1068757, hp := Block83200.hp1068757, r := 153825, t := 198628, hrt := by decide, hc1 := Block83200.hc11068757, hpExp := Block83200.hpExp1068757, ht := by decide },
  { original := ⟨83437, by norm_num⟩, p := 1068761, hp := Block83200.hp1068761, r := 520309, t := 619892, hrt := by decide, hc1 := Block83200.hc11068761, hpExp := Block83200.hpExp1068761, ht := by decide },
  { original := ⟨83438, by norm_num⟩, p := 1068779, hp := Block83200.hp1068779, r := 220664, t := 994667, hrt := by decide, hc1 := Block83200.hc11068779, hpExp := Block83200.hpExp1068779, ht := by decide },
  { original := ⟨83439, by norm_num⟩, p := 1068803, hp := Block83200.hp1068803, r := 522682, t := 950921, hrt := by decide, hc1 := Block83200.hc11068803, hpExp := Block83200.hpExp1068803, ht := by decide },
  { original := ⟨83440, by norm_num⟩, p := 1068811, hp := Block83200.hp1068811, r := 317502, t := 711642, hrt := by decide, hc1 := Block83200.hc11068811, hpExp := Block83200.hpExp1068811, ht := by decide },
  { original := ⟨83441, by norm_num⟩, p := 1068817, hp := Block83200.hp1068817, r := 145943, t := 298124, hrt := by decide, hc1 := Block83200.hc11068817, hpExp := Block83200.hpExp1068817, ht := by decide },
  { original := ⟨83442, by norm_num⟩, p := 1068871, hp := Block83200.hp1068871, r := 257957, t := 788951, hrt := by decide, hc1 := Block83200.hc11068871, hpExp := Block83200.hpExp1068871, ht := by decide },
  { original := ⟨83443, by norm_num⟩, p := 1068871, hp := Block83200.hp1068871, r := 474321, t := 1056059, hrt := by decide, hc1 := Block83200.hc11068871, hpExp := Block83200.hpExp1068871, ht := by decide },
  { original := ⟨83444, by norm_num⟩, p := 1068871, hp := Block83200.hp1068871, r := 960189, t := 292732, hrt := by decide, hc1 := Block83200.hc11068871, hpExp := Block83200.hpExp1068871, ht := by decide },
  { original := ⟨83445, by norm_num⟩, p := 1068877, hp := Block83200.hp1068877, r := 776188, t := 466745, hrt := by decide, hc1 := Block83200.hc11068877, hpExp := Block83200.hpExp1068877, ht := by decide },
  { original := ⟨83446, by norm_num⟩, p := 1068887, hp := Block83200.hp1068887, r := 323976, t := 659540, hrt := by decide, hc1 := Block83200.hc11068887, hpExp := Block83200.hpExp1068887, ht := by decide },
  { original := ⟨83447, by norm_num⟩, p := 1068941, hp := Block83200.hp1068941, r := 289165, t := 106758, hrt := by decide, hc1 := Block83200.hc11068941, hpExp := Block83200.hpExp1068941, ht := by decide },
  { original := ⟨83448, by norm_num⟩, p := 1068989, hp := Block83200.hp1068989, r := 113496, t := 372568, hrt := by decide, hc1 := Block83200.hc11068989, hpExp := Block83200.hpExp1068989, ht := by decide },
  { original := ⟨83449, by norm_num⟩, p := 1069001, hp := Block83200.hp1069001, r := 537112, t := 487097, hrt := by decide, hc1 := Block83200.hc11069001, hpExp := Block83200.hpExp1069001, ht := by decide },
  { original := ⟨83450, by norm_num⟩, p := 1069007, hp := Block83200.hp1069007, r := 537276, t := 731784, hrt := by decide, hc1 := Block83200.hc11069007, hpExp := Block83200.hpExp1069007, ht := by decide },
  { original := ⟨83451, by norm_num⟩, p := 1069039, hp := Block83200.hp1069039, r := 177895, t := 195784, hrt := by decide, hc1 := Block83200.hc11069039, hpExp := Block83200.hpExp1069039, ht := by decide },
  { original := ⟨83452, by norm_num⟩, p := 1069099, hp := Block83200.hp1069099, r := 460203, t := 723379, hrt := by decide, hc1 := Block83200.hc11069099, hpExp := Block83200.hpExp1069099, ht := by decide },
  { original := ⟨83453, by norm_num⟩, p := 1069099, hp := Block83200.hp1069099, r := 900128, t := 277974, hrt := by decide, hc1 := Block83200.hc11069099, hpExp := Block83200.hpExp1069099, ht := by decide },
  { original := ⟨83454, by norm_num⟩, p := 1069099, hp := Block83200.hp1069099, r := 1002721, t := 67746, hrt := by decide, hc1 := Block83200.hc11069099, hpExp := Block83200.hpExp1069099, ht := by decide },
  { original := ⟨83455, by norm_num⟩, p := 1069127, hp := Block83200.hp1069127, r := 661142, t := 958997, hrt := by decide, hc1 := Block83200.hc11069127, hpExp := Block83200.hpExp1069127, ht := by decide },
  { original := ⟨83456, by norm_num⟩, p := 1069127, hp := Block83200.hp1069127, r := 814195, t := 444541, hrt := by decide, hc1 := Block83200.hc11069127, hpExp := Block83200.hpExp1069127, ht := by decide },
  { original := ⟨83457, by norm_num⟩, p := 1069127, hp := Block83200.hp1069127, r := 952868, t := 734716, hrt := by decide, hc1 := Block83200.hc11069127, hpExp := Block83200.hpExp1069127, ht := by decide },
  { original := ⟨83458, by norm_num⟩, p := 1069129, hp := Block83200.hp1069129, r := 822446, t := 602342, hrt := by decide, hc1 := Block83200.hc11069129, hpExp := Block83200.hpExp1069129, ht := by decide },
  { original := ⟨83459, by norm_num⟩, p := 1069171, hp := Block83200.hp1069171, r := 341759, t := 558301, hrt := by decide, hc1 := Block83200.hc11069171, hpExp := Block83200.hpExp1069171, ht := by decide },
  { original := ⟨83460, by norm_num⟩, p := 1069171, hp := Block83200.hp1069171, r := 582103, t := 731743, hrt := by decide, hc1 := Block83200.hc11069171, hpExp := Block83200.hpExp1069171, ht := by decide },
  { original := ⟨83461, by norm_num⟩, p := 1069171, hp := Block83200.hp1069171, r := 730499, t := 848298, hrt := by decide, hc1 := Block83200.hc11069171, hpExp := Block83200.hpExp1069171, ht := by decide },
  { original := ⟨83462, by norm_num⟩, p := 1069183, hp := Block83200.hp1069183, r := 538001, t := 536993, hrt := by decide, hc1 := Block83200.hc11069183, hpExp := Block83200.hpExp1069183, ht := by decide },
  { original := ⟨83463, by norm_num⟩, p := 1069199, hp := Block83200.hp1069199, r := 459078, t := 924250, hrt := by decide, hc1 := Block83200.hc11069199, hpExp := Block83200.hpExp1069199, ht := by decide },
  { original := ⟨83464, by norm_num⟩, p := 1069207, hp := Block83200.hp1069207, r := 331481, t := 398568, hrt := by decide, hc1 := Block83200.hc11069207, hpExp := Block83200.hpExp1069207, ht := by decide },
  { original := ⟨83465, by norm_num⟩, p := 1069217, hp := Block83200.hp1069217, r := 282907, t := 565435, hrt := by decide, hc1 := Block83200.hc11069217, hpExp := Block83200.hpExp1069217, ht := by decide },
  { original := ⟨83466, by norm_num⟩, p := 1069219, hp := Block83200.hp1069219, r := 550133, t := 495655, hrt := by decide, hc1 := Block83200.hc11069219, hpExp := Block83200.hpExp1069219, ht := by decide },
  { original := ⟨83467, by norm_num⟩, p := 1069267, hp := Block83200.hp1069267, r := 471069, t := 722727, hrt := by decide, hc1 := Block83200.hc11069267, hpExp := Block83200.hpExp1069267, ht := by decide },
  { original := ⟨83468, by norm_num⟩, p := 1069273, hp := Block83200.hp1069273, r := 491531, t := 295221, hrt := by decide, hc1 := Block83200.hc11069273, hpExp := Block83200.hpExp1069273, ht := by decide },
  { original := ⟨83469, by norm_num⟩, p := 1069303, hp := Block83200.hp1069303, r := 777084, t := 505250, hrt := by decide, hc1 := Block83200.hc11069303, hpExp := Block83200.hpExp1069303, ht := by decide },
  { original := ⟨83470, by norm_num⟩, p := 1069303, hp := Block83200.hp1069303, r := 969282, t := 937971, hrt := by decide, hc1 := Block83200.hc11069303, hpExp := Block83200.hpExp1069303, ht := by decide },
  { original := ⟨83471, by norm_num⟩, p := 1069303, hp := Block83200.hp1069303, r := 973486, t := 695385, hrt := by decide, hc1 := Block83200.hc11069303, hpExp := Block83200.hpExp1069303, ht := by decide },
  { original := ⟨83472, by norm_num⟩, p := 1069349, hp := Block83200.hp1069349, r := 1010620, t := 211411, hrt := by decide, hc1 := Block83200.hc11069349, hpExp := Block83200.hpExp1069349, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime83200 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert83200 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert83200_original : CertSeq 83200 cert83200 := by intro i; fin_cases i <;> rfl

theorem cert83200_rawRoot (i : Fin 256) : rawEval (cert83200 i).p (cert83200 i).r = 0 := by
  exact cert_rawRoot (cert83200 i)

@[simp] theorem prime83200_absNorm (i : Fin 256) :
    (prime83200 i).asIdeal.absNorm = (cert83200 i).p := by
  simp [prime83200]

@[simp] theorem prime83200_inertiaDeg (i : Fin 256) :
    (prime83200 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime83200]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert83200_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert83200_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83200_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83200_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
