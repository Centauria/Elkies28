import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block91136
theorem hp1177621 : Nat.Prime 1177621 := by norm_num
theorem hc11177621 : (K28Cubic.c1 : ZMod 1177621) ≠ 0 := by decide
theorem hpExp1177621 : ¬ 1177621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177637 : Nat.Prime 1177637 := by norm_num
theorem hc11177637 : (K28Cubic.c1 : ZMod 1177637) ≠ 0 := by decide
theorem hpExp1177637 : ¬ 1177637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177651 : Nat.Prime 1177651 := by norm_num
theorem hc11177651 : (K28Cubic.c1 : ZMod 1177651) ≠ 0 := by decide
theorem hpExp1177651 : ¬ 1177651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177681 : Nat.Prime 1177681 := by norm_num
theorem hc11177681 : (K28Cubic.c1 : ZMod 1177681) ≠ 0 := by decide
theorem hpExp1177681 : ¬ 1177681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177717 : Nat.Prime 1177717 := by norm_num
theorem hc11177717 : (K28Cubic.c1 : ZMod 1177717) ≠ 0 := by decide
theorem hpExp1177717 : ¬ 1177717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177751 : Nat.Prime 1177751 := by norm_num
theorem hc11177751 : (K28Cubic.c1 : ZMod 1177751) ≠ 0 := by decide
theorem hpExp1177751 : ¬ 1177751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177763 : Nat.Prime 1177763 := by norm_num
theorem hc11177763 : (K28Cubic.c1 : ZMod 1177763) ≠ 0 := by decide
theorem hpExp1177763 : ¬ 1177763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177769 : Nat.Prime 1177769 := by norm_num
theorem hc11177769 : (K28Cubic.c1 : ZMod 1177769) ≠ 0 := by decide
theorem hpExp1177769 : ¬ 1177769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177801 : Nat.Prime 1177801 := by norm_num
theorem hc11177801 : (K28Cubic.c1 : ZMod 1177801) ≠ 0 := by decide
theorem hpExp1177801 : ¬ 1177801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177877 : Nat.Prime 1177877 := by norm_num
theorem hc11177877 : (K28Cubic.c1 : ZMod 1177877) ≠ 0 := by decide
theorem hpExp1177877 : ¬ 1177877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177901 : Nat.Prime 1177901 := by norm_num
theorem hc11177901 : (K28Cubic.c1 : ZMod 1177901) ≠ 0 := by decide
theorem hpExp1177901 : ¬ 1177901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177919 : Nat.Prime 1177919 := by norm_num
theorem hc11177919 : (K28Cubic.c1 : ZMod 1177919) ≠ 0 := by decide
theorem hpExp1177919 : ¬ 1177919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177949 : Nat.Prime 1177949 := by norm_num
theorem hc11177949 : (K28Cubic.c1 : ZMod 1177949) ≠ 0 := by decide
theorem hpExp1177949 : ¬ 1177949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177987 : Nat.Prime 1177987 := by norm_num
theorem hc11177987 : (K28Cubic.c1 : ZMod 1177987) ≠ 0 := by decide
theorem hpExp1177987 : ¬ 1177987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1177997 : Nat.Prime 1177997 := by norm_num
theorem hc11177997 : (K28Cubic.c1 : ZMod 1177997) ≠ 0 := by decide
theorem hpExp1177997 : ¬ 1177997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1177997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178017 : Nat.Prime 1178017 := by norm_num
theorem hc11178017 : (K28Cubic.c1 : ZMod 1178017) ≠ 0 := by decide
theorem hpExp1178017 : ¬ 1178017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178033 : Nat.Prime 1178033 := by norm_num
theorem hc11178033 : (K28Cubic.c1 : ZMod 1178033) ≠ 0 := by decide
theorem hpExp1178033 : ¬ 1178033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178039 : Nat.Prime 1178039 := by norm_num
theorem hc11178039 : (K28Cubic.c1 : ZMod 1178039) ≠ 0 := by decide
theorem hpExp1178039 : ¬ 1178039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178059 : Nat.Prime 1178059 := by norm_num
theorem hc11178059 : (K28Cubic.c1 : ZMod 1178059) ≠ 0 := by decide
theorem hpExp1178059 : ¬ 1178059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178087 : Nat.Prime 1178087 := by norm_num
theorem hc11178087 : (K28Cubic.c1 : ZMod 1178087) ≠ 0 := by decide
theorem hpExp1178087 : ¬ 1178087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178101 : Nat.Prime 1178101 := by norm_num
theorem hc11178101 : (K28Cubic.c1 : ZMod 1178101) ≠ 0 := by decide
theorem hpExp1178101 : ¬ 1178101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178113 : Nat.Prime 1178113 := by norm_num
theorem hc11178113 : (K28Cubic.c1 : ZMod 1178113) ≠ 0 := by decide
theorem hpExp1178113 : ¬ 1178113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178123 : Nat.Prime 1178123 := by norm_num
theorem hc11178123 : (K28Cubic.c1 : ZMod 1178123) ≠ 0 := by decide
theorem hpExp1178123 : ¬ 1178123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178159 : Nat.Prime 1178159 := by norm_num
theorem hc11178159 : (K28Cubic.c1 : ZMod 1178159) ≠ 0 := by decide
theorem hpExp1178159 : ¬ 1178159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178161 : Nat.Prime 1178161 := by norm_num
theorem hc11178161 : (K28Cubic.c1 : ZMod 1178161) ≠ 0 := by decide
theorem hpExp1178161 : ¬ 1178161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178167 : Nat.Prime 1178167 := by norm_num
theorem hc11178167 : (K28Cubic.c1 : ZMod 1178167) ≠ 0 := by decide
theorem hpExp1178167 : ¬ 1178167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178173 : Nat.Prime 1178173 := by norm_num
theorem hc11178173 : (K28Cubic.c1 : ZMod 1178173) ≠ 0 := by decide
theorem hpExp1178173 : ¬ 1178173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178189 : Nat.Prime 1178189 := by norm_num
theorem hc11178189 : (K28Cubic.c1 : ZMod 1178189) ≠ 0 := by decide
theorem hpExp1178189 : ¬ 1178189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178197 : Nat.Prime 1178197 := by norm_num
theorem hc11178197 : (K28Cubic.c1 : ZMod 1178197) ≠ 0 := by decide
theorem hpExp1178197 : ¬ 1178197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178201 : Nat.Prime 1178201 := by norm_num
theorem hc11178201 : (K28Cubic.c1 : ZMod 1178201) ≠ 0 := by decide
theorem hpExp1178201 : ¬ 1178201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178207 : Nat.Prime 1178207 := by norm_num
theorem hc11178207 : (K28Cubic.c1 : ZMod 1178207) ≠ 0 := by decide
theorem hpExp1178207 : ¬ 1178207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178213 : Nat.Prime 1178213 := by norm_num
theorem hc11178213 : (K28Cubic.c1 : ZMod 1178213) ≠ 0 := by decide
theorem hpExp1178213 : ¬ 1178213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178227 : Nat.Prime 1178227 := by norm_num
theorem hc11178227 : (K28Cubic.c1 : ZMod 1178227) ≠ 0 := by decide
theorem hpExp1178227 : ¬ 1178227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178231 : Nat.Prime 1178231 := by norm_num
theorem hc11178231 : (K28Cubic.c1 : ZMod 1178231) ≠ 0 := by decide
theorem hpExp1178231 : ¬ 1178231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178239 : Nat.Prime 1178239 := by norm_num
theorem hc11178239 : (K28Cubic.c1 : ZMod 1178239) ≠ 0 := by decide
theorem hpExp1178239 : ¬ 1178239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178269 : Nat.Prime 1178269 := by norm_num
theorem hc11178269 : (K28Cubic.c1 : ZMod 1178269) ≠ 0 := by decide
theorem hpExp1178269 : ¬ 1178269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178273 : Nat.Prime 1178273 := by norm_num
theorem hc11178273 : (K28Cubic.c1 : ZMod 1178273) ≠ 0 := by decide
theorem hpExp1178273 : ¬ 1178273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178297 : Nat.Prime 1178297 := by norm_num
theorem hc11178297 : (K28Cubic.c1 : ZMod 1178297) ≠ 0 := by decide
theorem hpExp1178297 : ¬ 1178297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178363 : Nat.Prime 1178363 := by norm_num
theorem hc11178363 : (K28Cubic.c1 : ZMod 1178363) ≠ 0 := by decide
theorem hpExp1178363 : ¬ 1178363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178369 : Nat.Prime 1178369 := by norm_num
theorem hc11178369 : (K28Cubic.c1 : ZMod 1178369) ≠ 0 := by decide
theorem hpExp1178369 : ¬ 1178369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178371 : Nat.Prime 1178371 := by norm_num
theorem hc11178371 : (K28Cubic.c1 : ZMod 1178371) ≠ 0 := by decide
theorem hpExp1178371 : ¬ 1178371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178377 : Nat.Prime 1178377 := by norm_num
theorem hc11178377 : (K28Cubic.c1 : ZMod 1178377) ≠ 0 := by decide
theorem hpExp1178377 : ¬ 1178377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178393 : Nat.Prime 1178393 := by norm_num
theorem hc11178393 : (K28Cubic.c1 : ZMod 1178393) ≠ 0 := by decide
theorem hpExp1178393 : ¬ 1178393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178417 : Nat.Prime 1178417 := by norm_num
theorem hc11178417 : (K28Cubic.c1 : ZMod 1178417) ≠ 0 := by decide
theorem hpExp1178417 : ¬ 1178417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178447 : Nat.Prime 1178447 := by norm_num
theorem hc11178447 : (K28Cubic.c1 : ZMod 1178447) ≠ 0 := by decide
theorem hpExp1178447 : ¬ 1178447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178461 : Nat.Prime 1178461 := by norm_num
theorem hc11178461 : (K28Cubic.c1 : ZMod 1178461) ≠ 0 := by decide
theorem hpExp1178461 : ¬ 1178461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178479 : Nat.Prime 1178479 := by norm_num
theorem hc11178479 : (K28Cubic.c1 : ZMod 1178479) ≠ 0 := by decide
theorem hpExp1178479 : ¬ 1178479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178483 : Nat.Prime 1178483 := by norm_num
theorem hc11178483 : (K28Cubic.c1 : ZMod 1178483) ≠ 0 := by decide
theorem hpExp1178483 : ¬ 1178483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178521 : Nat.Prime 1178521 := by norm_num
theorem hc11178521 : (K28Cubic.c1 : ZMod 1178521) ≠ 0 := by decide
theorem hpExp1178521 : ¬ 1178521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178533 : Nat.Prime 1178533 := by norm_num
theorem hc11178533 : (K28Cubic.c1 : ZMod 1178533) ≠ 0 := by decide
theorem hpExp1178533 : ¬ 1178533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178537 : Nat.Prime 1178537 := by norm_num
theorem hc11178537 : (K28Cubic.c1 : ZMod 1178537) ≠ 0 := by decide
theorem hpExp1178537 : ¬ 1178537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178549 : Nat.Prime 1178549 := by norm_num
theorem hc11178549 : (K28Cubic.c1 : ZMod 1178549) ≠ 0 := by decide
theorem hpExp1178549 : ¬ 1178549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178591 : Nat.Prime 1178591 := by norm_num
theorem hc11178591 : (K28Cubic.c1 : ZMod 1178591) ≠ 0 := by decide
theorem hpExp1178591 : ¬ 1178591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178609 : Nat.Prime 1178609 := by norm_num
theorem hc11178609 : (K28Cubic.c1 : ZMod 1178609) ≠ 0 := by decide
theorem hpExp1178609 : ¬ 1178609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178641 : Nat.Prime 1178641 := by norm_num
theorem hc11178641 : (K28Cubic.c1 : ZMod 1178641) ≠ 0 := by decide
theorem hpExp1178641 : ¬ 1178641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178669 : Nat.Prime 1178669 := by norm_num
theorem hc11178669 : (K28Cubic.c1 : ZMod 1178669) ≠ 0 := by decide
theorem hpExp1178669 : ¬ 1178669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178689 : Nat.Prime 1178689 := by norm_num
theorem hc11178689 : (K28Cubic.c1 : ZMod 1178689) ≠ 0 := by decide
theorem hpExp1178689 : ¬ 1178689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178707 : Nat.Prime 1178707 := by norm_num
theorem hc11178707 : (K28Cubic.c1 : ZMod 1178707) ≠ 0 := by decide
theorem hpExp1178707 : ¬ 1178707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178711 : Nat.Prime 1178711 := by norm_num
theorem hc11178711 : (K28Cubic.c1 : ZMod 1178711) ≠ 0 := by decide
theorem hpExp1178711 : ¬ 1178711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178717 : Nat.Prime 1178717 := by norm_num
theorem hc11178717 : (K28Cubic.c1 : ZMod 1178717) ≠ 0 := by decide
theorem hpExp1178717 : ¬ 1178717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178719 : Nat.Prime 1178719 := by norm_num
theorem hc11178719 : (K28Cubic.c1 : ZMod 1178719) ≠ 0 := by decide
theorem hpExp1178719 : ¬ 1178719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178753 : Nat.Prime 1178753 := by norm_num
theorem hc11178753 : (K28Cubic.c1 : ZMod 1178753) ≠ 0 := by decide
theorem hpExp1178753 : ¬ 1178753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178767 : Nat.Prime 1178767 := by norm_num
theorem hc11178767 : (K28Cubic.c1 : ZMod 1178767) ≠ 0 := by decide
theorem hpExp1178767 : ¬ 1178767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178803 : Nat.Prime 1178803 := by norm_num
theorem hc11178803 : (K28Cubic.c1 : ZMod 1178803) ≠ 0 := by decide
theorem hpExp1178803 : ¬ 1178803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178809 : Nat.Prime 1178809 := by norm_num
theorem hc11178809 : (K28Cubic.c1 : ZMod 1178809) ≠ 0 := by decide
theorem hpExp1178809 : ¬ 1178809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178843 : Nat.Prime 1178843 := by norm_num
theorem hc11178843 : (K28Cubic.c1 : ZMod 1178843) ≠ 0 := by decide
theorem hpExp1178843 : ¬ 1178843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178851 : Nat.Prime 1178851 := by norm_num
theorem hc11178851 : (K28Cubic.c1 : ZMod 1178851) ≠ 0 := by decide
theorem hpExp1178851 : ¬ 1178851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178887 : Nat.Prime 1178887 := by norm_num
theorem hc11178887 : (K28Cubic.c1 : ZMod 1178887) ≠ 0 := by decide
theorem hpExp1178887 : ¬ 1178887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178897 : Nat.Prime 1178897 := by norm_num
theorem hc11178897 : (K28Cubic.c1 : ZMod 1178897) ≠ 0 := by decide
theorem hpExp1178897 : ¬ 1178897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178909 : Nat.Prime 1178909 := by norm_num
theorem hc11178909 : (K28Cubic.c1 : ZMod 1178909) ≠ 0 := by decide
theorem hpExp1178909 : ¬ 1178909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178927 : Nat.Prime 1178927 := by norm_num
theorem hc11178927 : (K28Cubic.c1 : ZMod 1178927) ≠ 0 := by decide
theorem hpExp1178927 : ¬ 1178927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178939 : Nat.Prime 1178939 := by norm_num
theorem hc11178939 : (K28Cubic.c1 : ZMod 1178939) ≠ 0 := by decide
theorem hpExp1178939 : ¬ 1178939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178963 : Nat.Prime 1178963 := by norm_num
theorem hc11178963 : (K28Cubic.c1 : ZMod 1178963) ≠ 0 := by decide
theorem hpExp1178963 : ¬ 1178963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178971 : Nat.Prime 1178971 := by norm_num
theorem hc11178971 : (K28Cubic.c1 : ZMod 1178971) ≠ 0 := by decide
theorem hpExp1178971 : ¬ 1178971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178981 : Nat.Prime 1178981 := by norm_num
theorem hc11178981 : (K28Cubic.c1 : ZMod 1178981) ≠ 0 := by decide
theorem hpExp1178981 : ¬ 1178981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1178993 : Nat.Prime 1178993 := by norm_num
theorem hc11178993 : (K28Cubic.c1 : ZMod 1178993) ≠ 0 := by decide
theorem hpExp1178993 : ¬ 1178993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1178993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179011 : Nat.Prime 1179011 := by norm_num
theorem hc11179011 : (K28Cubic.c1 : ZMod 1179011) ≠ 0 := by decide
theorem hpExp1179011 : ¬ 1179011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179019 : Nat.Prime 1179019 := by norm_num
theorem hc11179019 : (K28Cubic.c1 : ZMod 1179019) ≠ 0 := by decide
theorem hpExp1179019 : ¬ 1179019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179047 : Nat.Prime 1179047 := by norm_num
theorem hc11179047 : (K28Cubic.c1 : ZMod 1179047) ≠ 0 := by decide
theorem hpExp1179047 : ¬ 1179047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179173 : Nat.Prime 1179173 := by norm_num
theorem hc11179173 : (K28Cubic.c1 : ZMod 1179173) ≠ 0 := by decide
theorem hpExp1179173 : ¬ 1179173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179193 : Nat.Prime 1179193 := by norm_num
theorem hc11179193 : (K28Cubic.c1 : ZMod 1179193) ≠ 0 := by decide
theorem hpExp1179193 : ¬ 1179193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179251 : Nat.Prime 1179251 := by norm_num
theorem hc11179251 : (K28Cubic.c1 : ZMod 1179251) ≠ 0 := by decide
theorem hpExp1179251 : ¬ 1179251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179263 : Nat.Prime 1179263 := by norm_num
theorem hc11179263 : (K28Cubic.c1 : ZMod 1179263) ≠ 0 := by decide
theorem hpExp1179263 : ¬ 1179263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179281 : Nat.Prime 1179281 := by norm_num
theorem hc11179281 : (K28Cubic.c1 : ZMod 1179281) ≠ 0 := by decide
theorem hpExp1179281 : ¬ 1179281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179289 : Nat.Prime 1179289 := by norm_num
theorem hc11179289 : (K28Cubic.c1 : ZMod 1179289) ≠ 0 := by decide
theorem hpExp1179289 : ¬ 1179289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179293 : Nat.Prime 1179293 := by norm_num
theorem hc11179293 : (K28Cubic.c1 : ZMod 1179293) ≠ 0 := by decide
theorem hpExp1179293 : ¬ 1179293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179317 : Nat.Prime 1179317 := by norm_num
theorem hc11179317 : (K28Cubic.c1 : ZMod 1179317) ≠ 0 := by decide
theorem hpExp1179317 : ¬ 1179317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179319 : Nat.Prime 1179319 := by norm_num
theorem hc11179319 : (K28Cubic.c1 : ZMod 1179319) ≠ 0 := by decide
theorem hpExp1179319 : ¬ 1179319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179323 : Nat.Prime 1179323 := by norm_num
theorem hc11179323 : (K28Cubic.c1 : ZMod 1179323) ≠ 0 := by decide
theorem hpExp1179323 : ¬ 1179323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179329 : Nat.Prime 1179329 := by norm_num
theorem hc11179329 : (K28Cubic.c1 : ZMod 1179329) ≠ 0 := by decide
theorem hpExp1179329 : ¬ 1179329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179383 : Nat.Prime 1179383 := by norm_num
theorem hc11179383 : (K28Cubic.c1 : ZMod 1179383) ≠ 0 := by decide
theorem hpExp1179383 : ¬ 1179383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179389 : Nat.Prime 1179389 := by norm_num
theorem hc11179389 : (K28Cubic.c1 : ZMod 1179389) ≠ 0 := by decide
theorem hpExp1179389 : ¬ 1179389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179403 : Nat.Prime 1179403 := by norm_num
theorem hc11179403 : (K28Cubic.c1 : ZMod 1179403) ≠ 0 := by decide
theorem hpExp1179403 : ¬ 1179403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179413 : Nat.Prime 1179413 := by norm_num
theorem hc11179413 : (K28Cubic.c1 : ZMod 1179413) ≠ 0 := by decide
theorem hpExp1179413 : ¬ 1179413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179419 : Nat.Prime 1179419 := by norm_num
theorem hc11179419 : (K28Cubic.c1 : ZMod 1179419) ≠ 0 := by decide
theorem hpExp1179419 : ¬ 1179419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179421 : Nat.Prime 1179421 := by norm_num
theorem hc11179421 : (K28Cubic.c1 : ZMod 1179421) ≠ 0 := by decide
theorem hpExp1179421 : ¬ 1179421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179491 : Nat.Prime 1179491 := by norm_num
theorem hc11179491 : (K28Cubic.c1 : ZMod 1179491) ≠ 0 := by decide
theorem hpExp1179491 : ¬ 1179491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179499 : Nat.Prime 1179499 := by norm_num
theorem hc11179499 : (K28Cubic.c1 : ZMod 1179499) ≠ 0 := by decide
theorem hpExp1179499 : ¬ 1179499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179527 : Nat.Prime 1179527 := by norm_num
theorem hc11179527 : (K28Cubic.c1 : ZMod 1179527) ≠ 0 := by decide
theorem hpExp1179527 : ¬ 1179527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179547 : Nat.Prime 1179547 := by norm_num
theorem hc11179547 : (K28Cubic.c1 : ZMod 1179547) ≠ 0 := by decide
theorem hpExp1179547 : ¬ 1179547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179551 : Nat.Prime 1179551 := by norm_num
theorem hc11179551 : (K28Cubic.c1 : ZMod 1179551) ≠ 0 := by decide
theorem hpExp1179551 : ¬ 1179551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179553 : Nat.Prime 1179553 := by norm_num
theorem hc11179553 : (K28Cubic.c1 : ZMod 1179553) ≠ 0 := by decide
theorem hpExp1179553 : ¬ 1179553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179569 : Nat.Prime 1179569 := by norm_num
theorem hc11179569 : (K28Cubic.c1 : ZMod 1179569) ≠ 0 := by decide
theorem hpExp1179569 : ¬ 1179569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179589 : Nat.Prime 1179589 := by norm_num
theorem hc11179589 : (K28Cubic.c1 : ZMod 1179589) ≠ 0 := by decide
theorem hpExp1179589 : ¬ 1179589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179599 : Nat.Prime 1179599 := by norm_num
theorem hc11179599 : (K28Cubic.c1 : ZMod 1179599) ≠ 0 := by decide
theorem hpExp1179599 : ¬ 1179599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179637 : Nat.Prime 1179637 := by norm_num
theorem hc11179637 : (K28Cubic.c1 : ZMod 1179637) ≠ 0 := by decide
theorem hpExp1179637 : ¬ 1179637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179641 : Nat.Prime 1179641 := by norm_num
theorem hc11179641 : (K28Cubic.c1 : ZMod 1179641) ≠ 0 := by decide
theorem hpExp1179641 : ¬ 1179641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179677 : Nat.Prime 1179677 := by norm_num
theorem hc11179677 : (K28Cubic.c1 : ZMod 1179677) ≠ 0 := by decide
theorem hpExp1179677 : ¬ 1179677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179757 : Nat.Prime 1179757 := by norm_num
theorem hc11179757 : (K28Cubic.c1 : ZMod 1179757) ≠ 0 := by decide
theorem hpExp1179757 : ¬ 1179757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179793 : Nat.Prime 1179793 := by norm_num
theorem hc11179793 : (K28Cubic.c1 : ZMod 1179793) ≠ 0 := by decide
theorem hpExp1179793 : ¬ 1179793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179839 : Nat.Prime 1179839 := by norm_num
theorem hc11179839 : (K28Cubic.c1 : ZMod 1179839) ≠ 0 := by decide
theorem hpExp1179839 : ¬ 1179839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179847 : Nat.Prime 1179847 := by norm_num
theorem hc11179847 : (K28Cubic.c1 : ZMod 1179847) ≠ 0 := by decide
theorem hpExp1179847 : ¬ 1179847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179859 : Nat.Prime 1179859 := by norm_num
theorem hc11179859 : (K28Cubic.c1 : ZMod 1179859) ≠ 0 := by decide
theorem hpExp1179859 : ¬ 1179859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179863 : Nat.Prime 1179863 := by norm_num
theorem hc11179863 : (K28Cubic.c1 : ZMod 1179863) ≠ 0 := by decide
theorem hpExp1179863 : ¬ 1179863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179869 : Nat.Prime 1179869 := by norm_num
theorem hc11179869 : (K28Cubic.c1 : ZMod 1179869) ≠ 0 := by decide
theorem hpExp1179869 : ¬ 1179869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179883 : Nat.Prime 1179883 := by norm_num
theorem hc11179883 : (K28Cubic.c1 : ZMod 1179883) ≠ 0 := by decide
theorem hpExp1179883 : ¬ 1179883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179901 : Nat.Prime 1179901 := by norm_num
theorem hc11179901 : (K28Cubic.c1 : ZMod 1179901) ≠ 0 := by decide
theorem hpExp1179901 : ¬ 1179901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179907 : Nat.Prime 1179907 := by norm_num
theorem hc11179907 : (K28Cubic.c1 : ZMod 1179907) ≠ 0 := by decide
theorem hpExp1179907 : ¬ 1179907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179929 : Nat.Prime 1179929 := by norm_num
theorem hc11179929 : (K28Cubic.c1 : ZMod 1179929) ≠ 0 := by decide
theorem hpExp1179929 : ¬ 1179929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179961 : Nat.Prime 1179961 := by norm_num
theorem hc11179961 : (K28Cubic.c1 : ZMod 1179961) ≠ 0 := by decide
theorem hpExp1179961 : ¬ 1179961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179979 : Nat.Prime 1179979 := by norm_num
theorem hc11179979 : (K28Cubic.c1 : ZMod 1179979) ≠ 0 := by decide
theorem hpExp1179979 : ¬ 1179979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179989 : Nat.Prime 1179989 := by norm_num
theorem hc11179989 : (K28Cubic.c1 : ZMod 1179989) ≠ 0 := by decide
theorem hpExp1179989 : ¬ 1179989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1179991 : Nat.Prime 1179991 := by norm_num
theorem hc11179991 : (K28Cubic.c1 : ZMod 1179991) ≠ 0 := by decide
theorem hpExp1179991 : ¬ 1179991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1179991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180009 : Nat.Prime 1180009 := by norm_num
theorem hc11180009 : (K28Cubic.c1 : ZMod 1180009) ≠ 0 := by decide
theorem hpExp1180009 : ¬ 1180009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180027 : Nat.Prime 1180027 := by norm_num
theorem hc11180027 : (K28Cubic.c1 : ZMod 1180027) ≠ 0 := by decide
theorem hpExp1180027 : ¬ 1180027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180073 : Nat.Prime 1180073 := by norm_num
theorem hc11180073 : (K28Cubic.c1 : ZMod 1180073) ≠ 0 := by decide
theorem hpExp1180073 : ¬ 1180073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180093 : Nat.Prime 1180093 := by norm_num
theorem hc11180093 : (K28Cubic.c1 : ZMod 1180093) ≠ 0 := by decide
theorem hpExp1180093 : ¬ 1180093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180099 : Nat.Prime 1180099 := by norm_num
theorem hc11180099 : (K28Cubic.c1 : ZMod 1180099) ≠ 0 := by decide
theorem hpExp1180099 : ¬ 1180099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180111 : Nat.Prime 1180111 := by norm_num
theorem hc11180111 : (K28Cubic.c1 : ZMod 1180111) ≠ 0 := by decide
theorem hpExp1180111 : ¬ 1180111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180117 : Nat.Prime 1180117 := by norm_num
theorem hc11180117 : (K28Cubic.c1 : ZMod 1180117) ≠ 0 := by decide
theorem hpExp1180117 : ¬ 1180117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180121 : Nat.Prime 1180121 := by norm_num
theorem hc11180121 : (K28Cubic.c1 : ZMod 1180121) ≠ 0 := by decide
theorem hpExp1180121 : ¬ 1180121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180133 : Nat.Prime 1180133 := by norm_num
theorem hc11180133 : (K28Cubic.c1 : ZMod 1180133) ≠ 0 := by decide
theorem hpExp1180133 : ¬ 1180133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180159 : Nat.Prime 1180159 := by norm_num
theorem hc11180159 : (K28Cubic.c1 : ZMod 1180159) ≠ 0 := by decide
theorem hpExp1180159 : ¬ 1180159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180171 : Nat.Prime 1180171 := by norm_num
theorem hc11180171 : (K28Cubic.c1 : ZMod 1180171) ≠ 0 := by decide
theorem hpExp1180171 : ¬ 1180171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180219 : Nat.Prime 1180219 := by norm_num
theorem hc11180219 : (K28Cubic.c1 : ZMod 1180219) ≠ 0 := by decide
theorem hpExp1180219 : ¬ 1180219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180253 : Nat.Prime 1180253 := by norm_num
theorem hc11180253 : (K28Cubic.c1 : ZMod 1180253) ≠ 0 := by decide
theorem hpExp1180253 : ¬ 1180253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180279 : Nat.Prime 1180279 := by norm_num
theorem hc11180279 : (K28Cubic.c1 : ZMod 1180279) ≠ 0 := by decide
theorem hpExp1180279 : ¬ 1180279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180303 : Nat.Prime 1180303 := by norm_num
theorem hc11180303 : (K28Cubic.c1 : ZMod 1180303) ≠ 0 := by decide
theorem hpExp1180303 : ¬ 1180303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180351 : Nat.Prime 1180351 := by norm_num
theorem hc11180351 : (K28Cubic.c1 : ZMod 1180351) ≠ 0 := by decide
theorem hpExp1180351 : ¬ 1180351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180381 : Nat.Prime 1180381 := by norm_num
theorem hc11180381 : (K28Cubic.c1 : ZMod 1180381) ≠ 0 := by decide
theorem hpExp1180381 : ¬ 1180381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180391 : Nat.Prime 1180391 := by norm_num
theorem hc11180391 : (K28Cubic.c1 : ZMod 1180391) ≠ 0 := by decide
theorem hpExp1180391 : ¬ 1180391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180397 : Nat.Prime 1180397 := by norm_num
theorem hc11180397 : (K28Cubic.c1 : ZMod 1180397) ≠ 0 := by decide
theorem hpExp1180397 : ¬ 1180397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180447 : Nat.Prime 1180447 := by norm_num
theorem hc11180447 : (K28Cubic.c1 : ZMod 1180447) ≠ 0 := by decide
theorem hpExp1180447 : ¬ 1180447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180477 : Nat.Prime 1180477 := by norm_num
theorem hc11180477 : (K28Cubic.c1 : ZMod 1180477) ≠ 0 := by decide
theorem hpExp1180477 : ¬ 1180477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180493 : Nat.Prime 1180493 := by norm_num
theorem hc11180493 : (K28Cubic.c1 : ZMod 1180493) ≠ 0 := by decide
theorem hpExp1180493 : ¬ 1180493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180507 : Nat.Prime 1180507 := by norm_num
theorem hc11180507 : (K28Cubic.c1 : ZMod 1180507) ≠ 0 := by decide
theorem hpExp1180507 : ¬ 1180507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180519 : Nat.Prime 1180519 := by norm_num
theorem hc11180519 : (K28Cubic.c1 : ZMod 1180519) ≠ 0 := by decide
theorem hpExp1180519 : ¬ 1180519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180549 : Nat.Prime 1180549 := by norm_num
theorem hc11180549 : (K28Cubic.c1 : ZMod 1180549) ≠ 0 := by decide
theorem hpExp1180549 : ¬ 1180549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180577 : Nat.Prime 1180577 := by norm_num
theorem hc11180577 : (K28Cubic.c1 : ZMod 1180577) ≠ 0 := by decide
theorem hpExp1180577 : ¬ 1180577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180591 : Nat.Prime 1180591 := by norm_num
theorem hc11180591 : (K28Cubic.c1 : ZMod 1180591) ≠ 0 := by decide
theorem hpExp1180591 : ¬ 1180591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180631 : Nat.Prime 1180631 := by norm_num
theorem hc11180631 : (K28Cubic.c1 : ZMod 1180631) ≠ 0 := by decide
theorem hpExp1180631 : ¬ 1180631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180637 : Nat.Prime 1180637 := by norm_num
theorem hc11180637 : (K28Cubic.c1 : ZMod 1180637) ≠ 0 := by decide
theorem hpExp1180637 : ¬ 1180637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180643 : Nat.Prime 1180643 := by norm_num
theorem hc11180643 : (K28Cubic.c1 : ZMod 1180643) ≠ 0 := by decide
theorem hpExp1180643 : ¬ 1180643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180691 : Nat.Prime 1180691 := by norm_num
theorem hc11180691 : (K28Cubic.c1 : ZMod 1180691) ≠ 0 := by decide
theorem hpExp1180691 : ¬ 1180691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180721 : Nat.Prime 1180721 := by norm_num
theorem hc11180721 : (K28Cubic.c1 : ZMod 1180721) ≠ 0 := by decide
theorem hpExp1180721 : ¬ 1180721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180727 : Nat.Prime 1180727 := by norm_num
theorem hc11180727 : (K28Cubic.c1 : ZMod 1180727) ≠ 0 := by decide
theorem hpExp1180727 : ¬ 1180727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180733 : Nat.Prime 1180733 := by norm_num
theorem hc11180733 : (K28Cubic.c1 : ZMod 1180733) ≠ 0 := by decide
theorem hpExp1180733 : ¬ 1180733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180771 : Nat.Prime 1180771 := by norm_num
theorem hc11180771 : (K28Cubic.c1 : ZMod 1180771) ≠ 0 := by decide
theorem hpExp1180771 : ¬ 1180771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180799 : Nat.Prime 1180799 := by norm_num
theorem hc11180799 : (K28Cubic.c1 : ZMod 1180799) ≠ 0 := by decide
theorem hpExp1180799 : ¬ 1180799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180811 : Nat.Prime 1180811 := by norm_num
theorem hc11180811 : (K28Cubic.c1 : ZMod 1180811) ≠ 0 := by decide
theorem hpExp1180811 : ¬ 1180811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180819 : Nat.Prime 1180819 := by norm_num
theorem hc11180819 : (K28Cubic.c1 : ZMod 1180819) ≠ 0 := by decide
theorem hpExp1180819 : ¬ 1180819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block91136

/-- Raw-root certificates 91136 through 91391; original columns are stored explicitly. -/
def cert91136 : Fin 256 → RootCert := ![
  { original := ⟨91153, by norm_num⟩, p := 1177621, hp := Block91136.hp1177621, r := 1161393, t := 437705, hrt := by decide, hc1 := Block91136.hc11177621, hpExp := Block91136.hpExp1177621, ht := by decide },
  { original := ⟨91154, by norm_num⟩, p := 1177637, hp := Block91136.hp1177637, r := 657139, t := 1151100, hrt := by decide, hc1 := Block91136.hc11177637, hpExp := Block91136.hpExp1177637, ht := by decide },
  { original := ⟨91155, by norm_num⟩, p := 1177651, hp := Block91136.hp1177651, r := 645903, t := 221642, hrt := by decide, hc1 := Block91136.hc11177651, hpExp := Block91136.hpExp1177651, ht := by decide },
  { original := ⟨91156, by norm_num⟩, p := 1177681, hp := Block91136.hp1177681, r := 569017, t := 1069118, hrt := by decide, hc1 := Block91136.hc11177681, hpExp := Block91136.hpExp1177681, ht := by decide },
  { original := ⟨91157, by norm_num⟩, p := 1177717, hp := Block91136.hp1177717, r := 1052742, t := 569868, hrt := by decide, hc1 := Block91136.hc11177717, hpExp := Block91136.hpExp1177717, ht := by decide },
  { original := ⟨91158, by norm_num⟩, p := 1177751, hp := Block91136.hp1177751, r := 557229, t := 416866, hrt := by decide, hc1 := Block91136.hc11177751, hpExp := Block91136.hpExp1177751, ht := by decide },
  { original := ⟨91159, by norm_num⟩, p := 1177751, hp := Block91136.hp1177751, r := 1033980, t := 1100756, hrt := by decide, hc1 := Block91136.hc11177751, hpExp := Block91136.hpExp1177751, ht := by decide },
  { original := ⟨91160, by norm_num⟩, p := 1177751, hp := Block91136.hp1177751, r := 1134698, t := 837880, hrt := by decide, hc1 := Block91136.hc11177751, hpExp := Block91136.hpExp1177751, ht := by decide },
  { original := ⟨91161, by norm_num⟩, p := 1177763, hp := Block91136.hp1177763, r := 237081, t := 990064, hrt := by decide, hc1 := Block91136.hc11177763, hpExp := Block91136.hpExp1177763, ht := by decide },
  { original := ⟨91162, by norm_num⟩, p := 1177763, hp := Block91136.hp1177763, r := 295047, t := 250539, hrt := by decide, hc1 := Block91136.hc11177763, hpExp := Block91136.hpExp1177763, ht := by decide },
  { original := ⟨91163, by norm_num⟩, p := 1177763, hp := Block91136.hp1177763, r := 1104436, t := 1114923, hrt := by decide, hc1 := Block91136.hc11177763, hpExp := Block91136.hpExp1177763, ht := by decide },
  { original := ⟨91164, by norm_num⟩, p := 1177769, hp := Block91136.hp1177769, r := 406000, t := 716874, hrt := by decide, hc1 := Block91136.hc11177769, hpExp := Block91136.hpExp1177769, ht := by decide },
  { original := ⟨91165, by norm_num⟩, p := 1177801, hp := Block91136.hp1177801, r := 30156, t := 1017471, hrt := by decide, hc1 := Block91136.hc11177801, hpExp := Block91136.hpExp1177801, ht := by decide },
  { original := ⟨91166, by norm_num⟩, p := 1177801, hp := Block91136.hp1177801, r := 435298, t := 636879, hrt := by decide, hc1 := Block91136.hc11177801, hpExp := Block91136.hpExp1177801, ht := by decide },
  { original := ⟨91167, by norm_num⟩, p := 1177801, hp := Block91136.hp1177801, r := 1131072, t := 701252, hrt := by decide, hc1 := Block91136.hc11177801, hpExp := Block91136.hpExp1177801, ht := by decide },
  { original := ⟨91168, by norm_num⟩, p := 1177877, hp := Block91136.hp1177877, r := 655610, t := 552365, hrt := by decide, hc1 := Block91136.hc11177877, hpExp := Block91136.hpExp1177877, ht := by decide },
  { original := ⟨91169, by norm_num⟩, p := 1177901, hp := Block91136.hp1177901, r := 936210, t := 405490, hrt := by decide, hc1 := Block91136.hc11177901, hpExp := Block91136.hpExp1177901, ht := by decide },
  { original := ⟨91170, by norm_num⟩, p := 1177919, hp := Block91136.hp1177919, r := 1015313, t := 500948, hrt := by decide, hc1 := Block91136.hc11177919, hpExp := Block91136.hpExp1177919, ht := by decide },
  { original := ⟨91171, by norm_num⟩, p := 1177949, hp := Block91136.hp1177949, r := 48592, t := 1114313, hrt := by decide, hc1 := Block91136.hc11177949, hpExp := Block91136.hpExp1177949, ht := by decide },
  { original := ⟨91172, by norm_num⟩, p := 1177987, hp := Block91136.hp1177987, r := 517615, t := 779305, hrt := by decide, hc1 := Block91136.hc11177987, hpExp := Block91136.hpExp1177987, ht := by decide },
  { original := ⟨91173, by norm_num⟩, p := 1177997, hp := Block91136.hp1177997, r := 286421, t := 471824, hrt := by decide, hc1 := Block91136.hc11177997, hpExp := Block91136.hpExp1177997, ht := by decide },
  { original := ⟨91174, by norm_num⟩, p := 1178017, hp := Block91136.hp1178017, r := 389020, t := 370747, hrt := by decide, hc1 := Block91136.hc11178017, hpExp := Block91136.hpExp1178017, ht := by decide },
  { original := ⟨91175, by norm_num⟩, p := 1178033, hp := Block91136.hp1178033, r := 711710, t := 102210, hrt := by decide, hc1 := Block91136.hc11178033, hpExp := Block91136.hpExp1178033, ht := by decide },
  { original := ⟨91176, by norm_num⟩, p := 1178039, hp := Block91136.hp1178039, r := 772504, t := 19903, hrt := by decide, hc1 := Block91136.hc11178039, hpExp := Block91136.hpExp1178039, ht := by decide },
  { original := ⟨91177, by norm_num⟩, p := 1178039, hp := Block91136.hp1178039, r := 990317, t := 633786, hrt := by decide, hc1 := Block91136.hc11178039, hpExp := Block91136.hpExp1178039, ht := by decide },
  { original := ⟨91178, by norm_num⟩, p := 1178039, hp := Block91136.hp1178039, r := 1004170, t := 524350, hrt := by decide, hc1 := Block91136.hc11178039, hpExp := Block91136.hpExp1178039, ht := by decide },
  { original := ⟨91179, by norm_num⟩, p := 1178059, hp := Block91136.hp1178059, r := 124520, t := 202837, hrt := by decide, hc1 := Block91136.hc11178059, hpExp := Block91136.hpExp1178059, ht := by decide },
  { original := ⟨91180, by norm_num⟩, p := 1178087, hp := Block91136.hp1178087, r := 268882, t := 244710, hrt := by decide, hc1 := Block91136.hc11178087, hpExp := Block91136.hpExp1178087, ht := by decide },
  { original := ⟨91181, by norm_num⟩, p := 1178087, hp := Block91136.hp1178087, r := 294550, t := 205739, hrt := by decide, hc1 := Block91136.hc11178087, hpExp := Block91136.hpExp1178087, ht := by decide },
  { original := ⟨91182, by norm_num⟩, p := 1178087, hp := Block91136.hp1178087, r := 373327, t := 727638, hrt := by decide, hc1 := Block91136.hc11178087, hpExp := Block91136.hpExp1178087, ht := by decide },
  { original := ⟨91183, by norm_num⟩, p := 1178101, hp := Block91136.hp1178101, r := 1099225, t := 960152, hrt := by decide, hc1 := Block91136.hc11178101, hpExp := Block91136.hpExp1178101, ht := by decide },
  { original := ⟨91184, by norm_num⟩, p := 1178113, hp := Block91136.hp1178113, r := 1039619, t := 341925, hrt := by decide, hc1 := Block91136.hc11178113, hpExp := Block91136.hpExp1178113, ht := by decide },
  { original := ⟨91185, by norm_num⟩, p := 1178123, hp := Block91136.hp1178123, r := 1074763, t := 1033904, hrt := by decide, hc1 := Block91136.hc11178123, hpExp := Block91136.hpExp1178123, ht := by decide },
  { original := ⟨91186, by norm_num⟩, p := 1178159, hp := Block91136.hp1178159, r := 467401, t := 1093372, hrt := by decide, hc1 := Block91136.hc11178159, hpExp := Block91136.hpExp1178159, ht := by decide },
  { original := ⟨91187, by norm_num⟩, p := 1178161, hp := Block91136.hp1178161, r := 328252, t := 355178, hrt := by decide, hc1 := Block91136.hc11178161, hpExp := Block91136.hpExp1178161, ht := by decide },
  { original := ⟨91188, by norm_num⟩, p := 1178167, hp := Block91136.hp1178167, r := 251941, t := 246026, hrt := by decide, hc1 := Block91136.hc11178167, hpExp := Block91136.hpExp1178167, ht := by decide },
  { original := ⟨91189, by norm_num⟩, p := 1178167, hp := Block91136.hp1178167, r := 614894, t := 302822, hrt := by decide, hc1 := Block91136.hc11178167, hpExp := Block91136.hpExp1178167, ht := by decide },
  { original := ⟨91190, by norm_num⟩, p := 1178167, hp := Block91136.hp1178167, r := 988855, t := 629319, hrt := by decide, hc1 := Block91136.hc11178167, hpExp := Block91136.hpExp1178167, ht := by decide },
  { original := ⟨91191, by norm_num⟩, p := 1178173, hp := Block91136.hp1178173, r := 1011993, t := 1048956, hrt := by decide, hc1 := Block91136.hc11178173, hpExp := Block91136.hpExp1178173, ht := by decide },
  { original := ⟨91192, by norm_num⟩, p := 1178189, hp := Block91136.hp1178189, r := 158580, t := 588100, hrt := by decide, hc1 := Block91136.hc11178189, hpExp := Block91136.hpExp1178189, ht := by decide },
  { original := ⟨91193, by norm_num⟩, p := 1178197, hp := Block91136.hp1178197, r := 1150968, t := 389649, hrt := by decide, hc1 := Block91136.hc11178197, hpExp := Block91136.hpExp1178197, ht := by decide },
  { original := ⟨91194, by norm_num⟩, p := 1178201, hp := Block91136.hp1178201, r := 861092, t := 992362, hrt := by decide, hc1 := Block91136.hc11178201, hpExp := Block91136.hpExp1178201, ht := by decide },
  { original := ⟨91195, by norm_num⟩, p := 1178207, hp := Block91136.hp1178207, r := 41302, t := 718163, hrt := by decide, hc1 := Block91136.hc11178207, hpExp := Block91136.hpExp1178207, ht := by decide },
  { original := ⟨91196, by norm_num⟩, p := 1178207, hp := Block91136.hp1178207, r := 693768, t := 727103, hrt := by decide, hc1 := Block91136.hc11178207, hpExp := Block91136.hpExp1178207, ht := by decide },
  { original := ⟨91197, by norm_num⟩, p := 1178207, hp := Block91136.hp1178207, r := 911250, t := 911148, hrt := by decide, hc1 := Block91136.hc11178207, hpExp := Block91136.hpExp1178207, ht := by decide },
  { original := ⟨91198, by norm_num⟩, p := 1178213, hp := Block91136.hp1178213, r := 1065452, t := 173057, hrt := by decide, hc1 := Block91136.hc11178213, hpExp := Block91136.hpExp1178213, ht := by decide },
  { original := ⟨91199, by norm_num⟩, p := 1178227, hp := Block91136.hp1178227, r := 110611, t := 398837, hrt := by decide, hc1 := Block91136.hc11178227, hpExp := Block91136.hpExp1178227, ht := by decide },
  { original := ⟨91200, by norm_num⟩, p := 1178227, hp := Block91136.hp1178227, r := 163172, t := 183395, hrt := by decide, hc1 := Block91136.hc11178227, hpExp := Block91136.hpExp1178227, ht := by decide },
  { original := ⟨91201, by norm_num⟩, p := 1178227, hp := Block91136.hp1178227, r := 1059138, t := 595995, hrt := by decide, hc1 := Block91136.hc11178227, hpExp := Block91136.hpExp1178227, ht := by decide },
  { original := ⟨91202, by norm_num⟩, p := 1178231, hp := Block91136.hp1178231, r := 535714, t := 733331, hrt := by decide, hc1 := Block91136.hc11178231, hpExp := Block91136.hpExp1178231, ht := by decide },
  { original := ⟨91203, by norm_num⟩, p := 1178239, hp := Block91136.hp1178239, r := 1122342, t := 270976, hrt := by decide, hc1 := Block91136.hc11178239, hpExp := Block91136.hpExp1178239, ht := by decide },
  { original := ⟨91204, by norm_num⟩, p := 1178269, hp := Block91136.hp1178269, r := 1101230, t := 17155, hrt := by decide, hc1 := Block91136.hc11178269, hpExp := Block91136.hpExp1178269, ht := by decide },
  { original := ⟨91205, by norm_num⟩, p := 1178273, hp := Block91136.hp1178273, r := 96758, t := 287849, hrt := by decide, hc1 := Block91136.hc11178273, hpExp := Block91136.hpExp1178273, ht := by decide },
  { original := ⟨91206, by norm_num⟩, p := 1178297, hp := Block91136.hp1178297, r := 144810, t := 679529, hrt := by decide, hc1 := Block91136.hc11178297, hpExp := Block91136.hpExp1178297, ht := by decide },
  { original := ⟨91207, by norm_num⟩, p := 1178297, hp := Block91136.hp1178297, r := 224427, t := 266600, hrt := by decide, hc1 := Block91136.hc11178297, hpExp := Block91136.hpExp1178297, ht := by decide },
  { original := ⟨91208, by norm_num⟩, p := 1178297, hp := Block91136.hp1178297, r := 888934, t := 232168, hrt := by decide, hc1 := Block91136.hc11178297, hpExp := Block91136.hpExp1178297, ht := by decide },
  { original := ⟨91209, by norm_num⟩, p := 1178363, hp := Block91136.hp1178363, r := 321094, t := 395776, hrt := by decide, hc1 := Block91136.hc11178363, hpExp := Block91136.hpExp1178363, ht := by decide },
  { original := ⟨91210, by norm_num⟩, p := 1178369, hp := Block91136.hp1178369, r := 141711, t := 865723, hrt := by decide, hc1 := Block91136.hc11178369, hpExp := Block91136.hpExp1178369, ht := by decide },
  { original := ⟨91211, by norm_num⟩, p := 1178371, hp := Block91136.hp1178371, r := 441120, t := 52713, hrt := by decide, hc1 := Block91136.hc11178371, hpExp := Block91136.hpExp1178371, ht := by decide },
  { original := ⟨91212, by norm_num⟩, p := 1178371, hp := Block91136.hp1178371, r := 941355, t := 616940, hrt := by decide, hc1 := Block91136.hc11178371, hpExp := Block91136.hpExp1178371, ht := by decide },
  { original := ⟨91213, by norm_num⟩, p := 1178371, hp := Block91136.hp1178371, r := 1079088, t := 508718, hrt := by decide, hc1 := Block91136.hc11178371, hpExp := Block91136.hpExp1178371, ht := by decide },
  { original := ⟨91214, by norm_num⟩, p := 1178377, hp := Block91136.hp1178377, r := 900596, t := 627818, hrt := by decide, hc1 := Block91136.hc11178377, hpExp := Block91136.hpExp1178377, ht := by decide },
  { original := ⟨91215, by norm_num⟩, p := 1178393, hp := Block91136.hp1178393, r := 145736, t := 467875, hrt := by decide, hc1 := Block91136.hc11178393, hpExp := Block91136.hpExp1178393, ht := by decide },
  { original := ⟨91216, by norm_num⟩, p := 1178417, hp := Block91136.hp1178417, r := 480740, t := 727712, hrt := by decide, hc1 := Block91136.hc11178417, hpExp := Block91136.hpExp1178417, ht := by decide },
  { original := ⟨91217, by norm_num⟩, p := 1178417, hp := Block91136.hp1178417, r := 1132911, t := 838201, hrt := by decide, hc1 := Block91136.hc11178417, hpExp := Block91136.hpExp1178417, ht := by decide },
  { original := ⟨91218, by norm_num⟩, p := 1178417, hp := Block91136.hp1178417, r := 1165439, t := 790921, hrt := by decide, hc1 := Block91136.hc11178417, hpExp := Block91136.hpExp1178417, ht := by decide },
  { original := ⟨91219, by norm_num⟩, p := 1178447, hp := Block91136.hp1178447, r := 965246, t := 924650, hrt := by decide, hc1 := Block91136.hc11178447, hpExp := Block91136.hpExp1178447, ht := by decide },
  { original := ⟨91220, by norm_num⟩, p := 1178461, hp := Block91136.hp1178461, r := 540689, t := 976412, hrt := by decide, hc1 := Block91136.hc11178461, hpExp := Block91136.hpExp1178461, ht := by decide },
  { original := ⟨91221, by norm_num⟩, p := 1178479, hp := Block91136.hp1178479, r := 506367, t := 647711, hrt := by decide, hc1 := Block91136.hc11178479, hpExp := Block91136.hpExp1178479, ht := by decide },
  { original := ⟨91222, by norm_num⟩, p := 1178479, hp := Block91136.hp1178479, r := 536306, t := 678327, hrt := by decide, hc1 := Block91136.hc11178479, hpExp := Block91136.hpExp1178479, ht := by decide },
  { original := ⟨91223, by norm_num⟩, p := 1178479, hp := Block91136.hp1178479, r := 1098622, t := 1030920, hrt := by decide, hc1 := Block91136.hc11178479, hpExp := Block91136.hpExp1178479, ht := by decide },
  { original := ⟨91224, by norm_num⟩, p := 1178483, hp := Block91136.hp1178483, r := 823968, t := 1107522, hrt := by decide, hc1 := Block91136.hc11178483, hpExp := Block91136.hpExp1178483, ht := by decide },
  { original := ⟨91225, by norm_num⟩, p := 1178521, hp := Block91136.hp1178521, r := 385872, t := 409983, hrt := by decide, hc1 := Block91136.hc11178521, hpExp := Block91136.hpExp1178521, ht := by decide },
  { original := ⟨91226, by norm_num⟩, p := 1178533, hp := Block91136.hp1178533, r := 535842, t := 1121729, hrt := by decide, hc1 := Block91136.hc11178533, hpExp := Block91136.hpExp1178533, ht := by decide },
  { original := ⟨91227, by norm_num⟩, p := 1178533, hp := Block91136.hp1178533, r := 660245, t := 436597, hrt := by decide, hc1 := Block91136.hc11178533, hpExp := Block91136.hpExp1178533, ht := by decide },
  { original := ⟨91228, by norm_num⟩, p := 1178533, hp := Block91136.hp1178533, r := 1107881, t := 798740, hrt := by decide, hc1 := Block91136.hc11178533, hpExp := Block91136.hpExp1178533, ht := by decide },
  { original := ⟨91229, by norm_num⟩, p := 1178537, hp := Block91136.hp1178537, r := 54112, t := 120198, hrt := by decide, hc1 := Block91136.hc11178537, hpExp := Block91136.hpExp1178537, ht := by decide },
  { original := ⟨91230, by norm_num⟩, p := 1178549, hp := Block91136.hp1178549, r := 142925, t := 583217, hrt := by decide, hc1 := Block91136.hc11178549, hpExp := Block91136.hpExp1178549, ht := by decide },
  { original := ⟨91231, by norm_num⟩, p := 1178549, hp := Block91136.hp1178549, r := 246207, t := 908348, hrt := by decide, hc1 := Block91136.hc11178549, hpExp := Block91136.hpExp1178549, ht := by decide },
  { original := ⟨91232, by norm_num⟩, p := 1178549, hp := Block91136.hp1178549, r := 652954, t := 865533, hrt := by decide, hc1 := Block91136.hc11178549, hpExp := Block91136.hpExp1178549, ht := by decide },
  { original := ⟨91233, by norm_num⟩, p := 1178591, hp := Block91136.hp1178591, r := 521363, t := 376992, hrt := by decide, hc1 := Block91136.hc11178591, hpExp := Block91136.hpExp1178591, ht := by decide },
  { original := ⟨91234, by norm_num⟩, p := 1178609, hp := Block91136.hp1178609, r := 85545, t := 719135, hrt := by decide, hc1 := Block91136.hc11178609, hpExp := Block91136.hpExp1178609, ht := by decide },
  { original := ⟨91235, by norm_num⟩, p := 1178609, hp := Block91136.hp1178609, r := 566181, t := 762130, hrt := by decide, hc1 := Block91136.hc11178609, hpExp := Block91136.hpExp1178609, ht := by decide },
  { original := ⟨91236, by norm_num⟩, p := 1178609, hp := Block91136.hp1178609, r := 929809, t := 875953, hrt := by decide, hc1 := Block91136.hc11178609, hpExp := Block91136.hpExp1178609, ht := by decide },
  { original := ⟨91237, by norm_num⟩, p := 1178641, hp := Block91136.hp1178641, r := 666445, t := 733071, hrt := by decide, hc1 := Block91136.hc11178641, hpExp := Block91136.hpExp1178641, ht := by decide },
  { original := ⟨91238, by norm_num⟩, p := 1178669, hp := Block91136.hp1178669, r := 625217, t := 779414, hrt := by decide, hc1 := Block91136.hc11178669, hpExp := Block91136.hpExp1178669, ht := by decide },
  { original := ⟨91239, by norm_num⟩, p := 1178689, hp := Block91136.hp1178689, r := 268718, t := 867062, hrt := by decide, hc1 := Block91136.hc11178689, hpExp := Block91136.hpExp1178689, ht := by decide },
  { original := ⟨91240, by norm_num⟩, p := 1178689, hp := Block91136.hp1178689, r := 925891, t := 799658, hrt := by decide, hc1 := Block91136.hc11178689, hpExp := Block91136.hpExp1178689, ht := by decide },
  { original := ⟨91241, by norm_num⟩, p := 1178689, hp := Block91136.hp1178689, r := 1100419, t := 690658, hrt := by decide, hc1 := Block91136.hc11178689, hpExp := Block91136.hpExp1178689, ht := by decide },
  { original := ⟨91242, by norm_num⟩, p := 1178707, hp := Block91136.hp1178707, r := 466249, t := 98387, hrt := by decide, hc1 := Block91136.hc11178707, hpExp := Block91136.hpExp1178707, ht := by decide },
  { original := ⟨91243, by norm_num⟩, p := 1178711, hp := Block91136.hp1178711, r := 1037048, t := 1111848, hrt := by decide, hc1 := Block91136.hc11178711, hpExp := Block91136.hpExp1178711, ht := by decide },
  { original := ⟨91244, by norm_num⟩, p := 1178717, hp := Block91136.hp1178717, r := 300040, t := 711747, hrt := by decide, hc1 := Block91136.hc11178717, hpExp := Block91136.hpExp1178717, ht := by decide },
  { original := ⟨91245, by norm_num⟩, p := 1178717, hp := Block91136.hp1178717, r := 422528, t := 373548, hrt := by decide, hc1 := Block91136.hc11178717, hpExp := Block91136.hpExp1178717, ht := by decide },
  { original := ⟨91246, by norm_num⟩, p := 1178717, hp := Block91136.hp1178717, r := 685843, t := 93422, hrt := by decide, hc1 := Block91136.hc11178717, hpExp := Block91136.hpExp1178717, ht := by decide },
  { original := ⟨91247, by norm_num⟩, p := 1178719, hp := Block91136.hp1178719, r := 555835, t := 1139399, hrt := by decide, hc1 := Block91136.hc11178719, hpExp := Block91136.hpExp1178719, ht := by decide },
  { original := ⟨91248, by norm_num⟩, p := 1178719, hp := Block91136.hp1178719, r := 723340, t := 997968, hrt := by decide, hc1 := Block91136.hc11178719, hpExp := Block91136.hpExp1178719, ht := by decide },
  { original := ⟨91249, by norm_num⟩, p := 1178719, hp := Block91136.hp1178719, r := 775555, t := 220071, hrt := by decide, hc1 := Block91136.hc11178719, hpExp := Block91136.hpExp1178719, ht := by decide },
  { original := ⟨91250, by norm_num⟩, p := 1178753, hp := Block91136.hp1178753, r := 643829, t := 558044, hrt := by decide, hc1 := Block91136.hc11178753, hpExp := Block91136.hpExp1178753, ht := by decide },
  { original := ⟨91251, by norm_num⟩, p := 1178753, hp := Block91136.hp1178753, r := 698571, t := 21818, hrt := by decide, hc1 := Block91136.hc11178753, hpExp := Block91136.hpExp1178753, ht := by decide },
  { original := ⟨91252, by norm_num⟩, p := 1178753, hp := Block91136.hp1178753, r := 1031948, t := 598891, hrt := by decide, hc1 := Block91136.hc11178753, hpExp := Block91136.hpExp1178753, ht := by decide },
  { original := ⟨91253, by norm_num⟩, p := 1178767, hp := Block91136.hp1178767, r := 258734, t := 373658, hrt := by decide, hc1 := Block91136.hc11178767, hpExp := Block91136.hpExp1178767, ht := by decide },
  { original := ⟨91254, by norm_num⟩, p := 1178803, hp := Block91136.hp1178803, r := 800118, t := 1045728, hrt := by decide, hc1 := Block91136.hc11178803, hpExp := Block91136.hpExp1178803, ht := by decide },
  { original := ⟨91255, by norm_num⟩, p := 1178809, hp := Block91136.hp1178809, r := 586908, t := 1011919, hrt := by decide, hc1 := Block91136.hc11178809, hpExp := Block91136.hpExp1178809, ht := by decide },
  { original := ⟨91256, by norm_num⟩, p := 1178843, hp := Block91136.hp1178843, r := 490483, t := 812897, hrt := by decide, hc1 := Block91136.hc11178843, hpExp := Block91136.hpExp1178843, ht := by decide },
  { original := ⟨91257, by norm_num⟩, p := 1178851, hp := Block91136.hp1178851, r := 199735, t := 1001252, hrt := by decide, hc1 := Block91136.hc11178851, hpExp := Block91136.hpExp1178851, ht := by decide },
  { original := ⟨91258, by norm_num⟩, p := 1178851, hp := Block91136.hp1178851, r := 984991, t := 609805, hrt := by decide, hc1 := Block91136.hc11178851, hpExp := Block91136.hpExp1178851, ht := by decide },
  { original := ⟨91259, by norm_num⟩, p := 1178851, hp := Block91136.hp1178851, r := 1012568, t := 746645, hrt := by decide, hc1 := Block91136.hc11178851, hpExp := Block91136.hpExp1178851, ht := by decide },
  { original := ⟨91260, by norm_num⟩, p := 1178887, hp := Block91136.hp1178887, r := 1149997, t := 596743, hrt := by decide, hc1 := Block91136.hc11178887, hpExp := Block91136.hpExp1178887, ht := by decide },
  { original := ⟨91261, by norm_num⟩, p := 1178897, hp := Block91136.hp1178897, r := 1168051, t := 1131566, hrt := by decide, hc1 := Block91136.hc11178897, hpExp := Block91136.hpExp1178897, ht := by decide },
  { original := ⟨91262, by norm_num⟩, p := 1178909, hp := Block91136.hp1178909, r := 56722, t := 355558, hrt := by decide, hc1 := Block91136.hc11178909, hpExp := Block91136.hpExp1178909, ht := by decide },
  { original := ⟨91263, by norm_num⟩, p := 1178927, hp := Block91136.hp1178927, r := 90271, t := 762156, hrt := by decide, hc1 := Block91136.hc11178927, hpExp := Block91136.hpExp1178927, ht := by decide },
  { original := ⟨91264, by norm_num⟩, p := 1178939, hp := Block91136.hp1178939, r := 499593, t := 1171584, hrt := by decide, hc1 := Block91136.hc11178939, hpExp := Block91136.hpExp1178939, ht := by decide },
  { original := ⟨91265, by norm_num⟩, p := 1178963, hp := Block91136.hp1178963, r := 214184, t := 1135790, hrt := by decide, hc1 := Block91136.hc11178963, hpExp := Block91136.hpExp1178963, ht := by decide },
  { original := ⟨91266, by norm_num⟩, p := 1178971, hp := Block91136.hp1178971, r := 682730, t := 872085, hrt := by decide, hc1 := Block91136.hc11178971, hpExp := Block91136.hpExp1178971, ht := by decide },
  { original := ⟨91267, by norm_num⟩, p := 1178981, hp := Block91136.hp1178981, r := 100414, t := 967568, hrt := by decide, hc1 := Block91136.hc11178981, hpExp := Block91136.hpExp1178981, ht := by decide },
  { original := ⟨91268, by norm_num⟩, p := 1178981, hp := Block91136.hp1178981, r := 106978, t := 208703, hrt := by decide, hc1 := Block91136.hc11178981, hpExp := Block91136.hpExp1178981, ht := by decide },
  { original := ⟨91269, by norm_num⟩, p := 1178981, hp := Block91136.hp1178981, r := 426307, t := 2710, hrt := by decide, hc1 := Block91136.hc11178981, hpExp := Block91136.hpExp1178981, ht := by decide },
  { original := ⟨91270, by norm_num⟩, p := 1178993, hp := Block91136.hp1178993, r := 414176, t := 1176430, hrt := by decide, hc1 := Block91136.hc11178993, hpExp := Block91136.hpExp1178993, ht := by decide },
  { original := ⟨91271, by norm_num⟩, p := 1179011, hp := Block91136.hp1179011, r := 14952, t := 624912, hrt := by decide, hc1 := Block91136.hc11179011, hpExp := Block91136.hpExp1179011, ht := by decide },
  { original := ⟨91272, by norm_num⟩, p := 1179011, hp := Block91136.hp1179011, r := 699310, t := 697719, hrt := by decide, hc1 := Block91136.hc11179011, hpExp := Block91136.hpExp1179011, ht := by decide },
  { original := ⟨91273, by norm_num⟩, p := 1179011, hp := Block91136.hp1179011, r := 949907, t := 1035391, hrt := by decide, hc1 := Block91136.hc11179011, hpExp := Block91136.hpExp1179011, ht := by decide },
  { original := ⟨91274, by norm_num⟩, p := 1179019, hp := Block91136.hp1179019, r := 548218, t := 984324, hrt := by decide, hc1 := Block91136.hc11179019, hpExp := Block91136.hpExp1179019, ht := by decide },
  { original := ⟨91275, by norm_num⟩, p := 1179019, hp := Block91136.hp1179019, r := 616669, t := 348129, hrt := by decide, hc1 := Block91136.hc11179019, hpExp := Block91136.hpExp1179019, ht := by decide },
  { original := ⟨91276, by norm_num⟩, p := 1179019, hp := Block91136.hp1179019, r := 1035579, t := 1025585, hrt := by decide, hc1 := Block91136.hc11179019, hpExp := Block91136.hpExp1179019, ht := by decide },
  { original := ⟨91277, by norm_num⟩, p := 1179047, hp := Block91136.hp1179047, r := 699008, t := 477561, hrt := by decide, hc1 := Block91136.hc11179047, hpExp := Block91136.hpExp1179047, ht := by decide },
  { original := ⟨91278, by norm_num⟩, p := 1179173, hp := Block91136.hp1179173, r := 793583, t := 1027153, hrt := by decide, hc1 := Block91136.hc11179173, hpExp := Block91136.hpExp1179173, ht := by decide },
  { original := ⟨91279, by norm_num⟩, p := 1179193, hp := Block91136.hp1179193, r := 1127496, t := 806951, hrt := by decide, hc1 := Block91136.hc11179193, hpExp := Block91136.hpExp1179193, ht := by decide },
  { original := ⟨91280, by norm_num⟩, p := 1179251, hp := Block91136.hp1179251, r := 342254, t := 14009, hrt := by decide, hc1 := Block91136.hc11179251, hpExp := Block91136.hpExp1179251, ht := by decide },
  { original := ⟨91281, by norm_num⟩, p := 1179263, hp := Block91136.hp1179263, r := 30451, t := 378578, hrt := by decide, hc1 := Block91136.hc11179263, hpExp := Block91136.hpExp1179263, ht := by decide },
  { original := ⟨91282, by norm_num⟩, p := 1179281, hp := Block91136.hp1179281, r := 120709, t := 600031, hrt := by decide, hc1 := Block91136.hc11179281, hpExp := Block91136.hpExp1179281, ht := by decide },
  { original := ⟨91283, by norm_num⟩, p := 1179281, hp := Block91136.hp1179281, r := 620536, t := 669697, hrt := by decide, hc1 := Block91136.hc11179281, hpExp := Block91136.hpExp1179281, ht := by decide },
  { original := ⟨91284, by norm_num⟩, p := 1179281, hp := Block91136.hp1179281, r := 848792, t := 1088834, hrt := by decide, hc1 := Block91136.hc11179281, hpExp := Block91136.hpExp1179281, ht := by decide },
  { original := ⟨91285, by norm_num⟩, p := 1179289, hp := Block91136.hp1179289, r := 1091343, t := 638533, hrt := by decide, hc1 := Block91136.hc11179289, hpExp := Block91136.hpExp1179289, ht := by decide },
  { original := ⟨91286, by norm_num⟩, p := 1179293, hp := Block91136.hp1179293, r := 861875, t := 784198, hrt := by decide, hc1 := Block91136.hc11179293, hpExp := Block91136.hpExp1179293, ht := by decide },
  { original := ⟨91287, by norm_num⟩, p := 1179317, hp := Block91136.hp1179317, r := 282312, t := 938544, hrt := by decide, hc1 := Block91136.hc11179317, hpExp := Block91136.hpExp1179317, ht := by decide },
  { original := ⟨91288, by norm_num⟩, p := 1179317, hp := Block91136.hp1179317, r := 396839, t := 1093452, hrt := by decide, hc1 := Block91136.hc11179317, hpExp := Block91136.hpExp1179317, ht := by decide },
  { original := ⟨91289, by norm_num⟩, p := 1179317, hp := Block91136.hp1179317, r := 595222, t := 326638, hrt := by decide, hc1 := Block91136.hc11179317, hpExp := Block91136.hpExp1179317, ht := by decide },
  { original := ⟨91290, by norm_num⟩, p := 1179319, hp := Block91136.hp1179319, r := 404587, t := 1059120, hrt := by decide, hc1 := Block91136.hc11179319, hpExp := Block91136.hpExp1179319, ht := by decide },
  { original := ⟨91291, by norm_num⟩, p := 1179319, hp := Block91136.hp1179319, r := 686138, t := 623790, hrt := by decide, hc1 := Block91136.hc11179319, hpExp := Block91136.hpExp1179319, ht := by decide },
  { original := ⟨91292, by norm_num⟩, p := 1179319, hp := Block91136.hp1179319, r := 917251, t := 675728, hrt := by decide, hc1 := Block91136.hc11179319, hpExp := Block91136.hpExp1179319, ht := by decide },
  { original := ⟨91293, by norm_num⟩, p := 1179323, hp := Block91136.hp1179323, r := 179451, t := 426633, hrt := by decide, hc1 := Block91136.hc11179323, hpExp := Block91136.hpExp1179323, ht := by decide },
  { original := ⟨91294, by norm_num⟩, p := 1179323, hp := Block91136.hp1179323, r := 1080225, t := 861600, hrt := by decide, hc1 := Block91136.hc11179323, hpExp := Block91136.hpExp1179323, ht := by decide },
  { original := ⟨91295, by norm_num⟩, p := 1179323, hp := Block91136.hp1179323, r := 1162265, t := 1070413, hrt := by decide, hc1 := Block91136.hc11179323, hpExp := Block91136.hpExp1179323, ht := by decide },
  { original := ⟨91296, by norm_num⟩, p := 1179329, hp := Block91136.hp1179329, r := 277736, t := 112524, hrt := by decide, hc1 := Block91136.hc11179329, hpExp := Block91136.hpExp1179329, ht := by decide },
  { original := ⟨91297, by norm_num⟩, p := 1179329, hp := Block91136.hp1179329, r := 660703, t := 559522, hrt := by decide, hc1 := Block91136.hc11179329, hpExp := Block91136.hpExp1179329, ht := by decide },
  { original := ⟨91298, by norm_num⟩, p := 1179329, hp := Block91136.hp1179329, r := 916023, t := 507283, hrt := by decide, hc1 := Block91136.hc11179329, hpExp := Block91136.hpExp1179329, ht := by decide },
  { original := ⟨91299, by norm_num⟩, p := 1179383, hp := Block91136.hp1179383, r := 205299, t := 952983, hrt := by decide, hc1 := Block91136.hc11179383, hpExp := Block91136.hpExp1179383, ht := by decide },
  { original := ⟨91300, by norm_num⟩, p := 1179383, hp := Block91136.hp1179383, r := 911732, t := 581601, hrt := by decide, hc1 := Block91136.hc11179383, hpExp := Block91136.hpExp1179383, ht := by decide },
  { original := ⟨91301, by norm_num⟩, p := 1179383, hp := Block91136.hp1179383, r := 1122261, t := 824182, hrt := by decide, hc1 := Block91136.hc11179383, hpExp := Block91136.hpExp1179383, ht := by decide },
  { original := ⟨91302, by norm_num⟩, p := 1179389, hp := Block91136.hp1179389, r := 207485, t := 1135795, hrt := by decide, hc1 := Block91136.hc11179389, hpExp := Block91136.hpExp1179389, ht := by decide },
  { original := ⟨91303, by norm_num⟩, p := 1179389, hp := Block91136.hp1179389, r := 257606, t := 455116, hrt := by decide, hc1 := Block91136.hc11179389, hpExp := Block91136.hpExp1179389, ht := by decide },
  { original := ⟨91304, by norm_num⟩, p := 1179389, hp := Block91136.hp1179389, r := 812459, t := 767867, hrt := by decide, hc1 := Block91136.hc11179389, hpExp := Block91136.hpExp1179389, ht := by decide },
  { original := ⟨91305, by norm_num⟩, p := 1179403, hp := Block91136.hp1179403, r := 860310, t := 63212, hrt := by decide, hc1 := Block91136.hc11179403, hpExp := Block91136.hpExp1179403, ht := by decide },
  { original := ⟨91306, by norm_num⟩, p := 1179413, hp := Block91136.hp1179413, r := 1071420, t := 134333, hrt := by decide, hc1 := Block91136.hc11179413, hpExp := Block91136.hpExp1179413, ht := by decide },
  { original := ⟨91307, by norm_num⟩, p := 1179419, hp := Block91136.hp1179419, r := 1132523, t := 570071, hrt := by decide, hc1 := Block91136.hc11179419, hpExp := Block91136.hpExp1179419, ht := by decide },
  { original := ⟨91308, by norm_num⟩, p := 1179421, hp := Block91136.hp1179421, r := 450582, t := 621483, hrt := by decide, hc1 := Block91136.hc11179421, hpExp := Block91136.hpExp1179421, ht := by decide },
  { original := ⟨91309, by norm_num⟩, p := 1179491, hp := Block91136.hp1179491, r := 830103, t := 5936, hrt := by decide, hc1 := Block91136.hc11179491, hpExp := Block91136.hpExp1179491, ht := by decide },
  { original := ⟨91310, by norm_num⟩, p := 1179499, hp := Block91136.hp1179499, r := 678055, t := 658192, hrt := by decide, hc1 := Block91136.hc11179499, hpExp := Block91136.hpExp1179499, ht := by decide },
  { original := ⟨91311, by norm_num⟩, p := 1179527, hp := Block91136.hp1179527, r := 912925, t := 986728, hrt := by decide, hc1 := Block91136.hc11179527, hpExp := Block91136.hpExp1179527, ht := by decide },
  { original := ⟨91312, by norm_num⟩, p := 1179547, hp := Block91136.hp1179547, r := 10874, t := 710777, hrt := by decide, hc1 := Block91136.hc11179547, hpExp := Block91136.hpExp1179547, ht := by decide },
  { original := ⟨91313, by norm_num⟩, p := 1179547, hp := Block91136.hp1179547, r := 928259, t := 1069489, hrt := by decide, hc1 := Block91136.hc11179547, hpExp := Block91136.hpExp1179547, ht := by decide },
  { original := ⟨91314, by norm_num⟩, p := 1179547, hp := Block91136.hp1179547, r := 954245, t := 578828, hrt := by decide, hc1 := Block91136.hc11179547, hpExp := Block91136.hpExp1179547, ht := by decide },
  { original := ⟨91315, by norm_num⟩, p := 1179551, hp := Block91136.hp1179551, r := 247718, t := 1124620, hrt := by decide, hc1 := Block91136.hc11179551, hpExp := Block91136.hpExp1179551, ht := by decide },
  { original := ⟨91316, by norm_num⟩, p := 1179553, hp := Block91136.hp1179553, r := 833168, t := 925012, hrt := by decide, hc1 := Block91136.hc11179553, hpExp := Block91136.hpExp1179553, ht := by decide },
  { original := ⟨91317, by norm_num⟩, p := 1179569, hp := Block91136.hp1179569, r := 290287, t := 132259, hrt := by decide, hc1 := Block91136.hc11179569, hpExp := Block91136.hpExp1179569, ht := by decide },
  { original := ⟨91318, by norm_num⟩, p := 1179589, hp := Block91136.hp1179589, r := 229704, t := 1051495, hrt := by decide, hc1 := Block91136.hc11179589, hpExp := Block91136.hpExp1179589, ht := by decide },
  { original := ⟨91319, by norm_num⟩, p := 1179589, hp := Block91136.hp1179589, r := 321289, t := 94217, hrt := by decide, hc1 := Block91136.hc11179589, hpExp := Block91136.hpExp1179589, ht := by decide },
  { original := ⟨91320, by norm_num⟩, p := 1179589, hp := Block91136.hp1179589, r := 1137060, t := 33877, hrt := by decide, hc1 := Block91136.hc11179589, hpExp := Block91136.hpExp1179589, ht := by decide },
  { original := ⟨91321, by norm_num⟩, p := 1179599, hp := Block91136.hp1179599, r := 958100, t := 31311, hrt := by decide, hc1 := Block91136.hc11179599, hpExp := Block91136.hpExp1179599, ht := by decide },
  { original := ⟨91322, by norm_num⟩, p := 1179637, hp := Block91136.hp1179637, r := 761359, t := 8758, hrt := by decide, hc1 := Block91136.hc11179637, hpExp := Block91136.hpExp1179637, ht := by decide },
  { original := ⟨91323, by norm_num⟩, p := 1179641, hp := Block91136.hp1179641, r := 353233, t := 772820, hrt := by decide, hc1 := Block91136.hc11179641, hpExp := Block91136.hpExp1179641, ht := by decide },
  { original := ⟨91324, by norm_num⟩, p := 1179677, hp := Block91136.hp1179677, r := 691327, t := 137926, hrt := by decide, hc1 := Block91136.hc11179677, hpExp := Block91136.hpExp1179677, ht := by decide },
  { original := ⟨91325, by norm_num⟩, p := 1179757, hp := Block91136.hp1179757, r := 309712, t := 315909, hrt := by decide, hc1 := Block91136.hc11179757, hpExp := Block91136.hpExp1179757, ht := by decide },
  { original := ⟨91326, by norm_num⟩, p := 1179793, hp := Block91136.hp1179793, r := 1169098, t := 1078560, hrt := by decide, hc1 := Block91136.hc11179793, hpExp := Block91136.hpExp1179793, ht := by decide },
  { original := ⟨91327, by norm_num⟩, p := 1179839, hp := Block91136.hp1179839, r := 280214, t := 986801, hrt := by decide, hc1 := Block91136.hc11179839, hpExp := Block91136.hpExp1179839, ht := by decide },
  { original := ⟨91328, by norm_num⟩, p := 1179839, hp := Block91136.hp1179839, r := 624988, t := 450068, hrt := by decide, hc1 := Block91136.hc11179839, hpExp := Block91136.hpExp1179839, ht := by decide },
  { original := ⟨91329, by norm_num⟩, p := 1179839, hp := Block91136.hp1179839, r := 1073728, t := 922809, hrt := by decide, hc1 := Block91136.hc11179839, hpExp := Block91136.hpExp1179839, ht := by decide },
  { original := ⟨91330, by norm_num⟩, p := 1179847, hp := Block91136.hp1179847, r := 98934, t := 57265, hrt := by decide, hc1 := Block91136.hc11179847, hpExp := Block91136.hpExp1179847, ht := by decide },
  { original := ⟨91331, by norm_num⟩, p := 1179847, hp := Block91136.hp1179847, r := 373312, t := 159734, hrt := by decide, hc1 := Block91136.hc11179847, hpExp := Block91136.hpExp1179847, ht := by decide },
  { original := ⟨91332, by norm_num⟩, p := 1179847, hp := Block91136.hp1179847, r := 813917, t := 962848, hrt := by decide, hc1 := Block91136.hc11179847, hpExp := Block91136.hpExp1179847, ht := by decide },
  { original := ⟨91333, by norm_num⟩, p := 1179859, hp := Block91136.hp1179859, r := 1075898, t := 986544, hrt := by decide, hc1 := Block91136.hc11179859, hpExp := Block91136.hpExp1179859, ht := by decide },
  { original := ⟨91334, by norm_num⟩, p := 1179859, hp := Block91136.hp1179859, r := 1089954, t := 568134, hrt := by decide, hc1 := Block91136.hc11179859, hpExp := Block91136.hpExp1179859, ht := by decide },
  { original := ⟨91335, by norm_num⟩, p := 1179859, hp := Block91136.hp1179859, r := 1104622, t := 805040, hrt := by decide, hc1 := Block91136.hc11179859, hpExp := Block91136.hpExp1179859, ht := by decide },
  { original := ⟨91336, by norm_num⟩, p := 1179863, hp := Block91136.hp1179863, r := 433160, t := 669947, hrt := by decide, hc1 := Block91136.hc11179863, hpExp := Block91136.hpExp1179863, ht := by decide },
  { original := ⟨91337, by norm_num⟩, p := 1179869, hp := Block91136.hp1179869, r := 849087, t := 413544, hrt := by decide, hc1 := Block91136.hc11179869, hpExp := Block91136.hpExp1179869, ht := by decide },
  { original := ⟨91338, by norm_num⟩, p := 1179883, hp := Block91136.hp1179883, r := 97140, t := 710384, hrt := by decide, hc1 := Block91136.hc11179883, hpExp := Block91136.hpExp1179883, ht := by decide },
  { original := ⟨91339, by norm_num⟩, p := 1179883, hp := Block91136.hp1179883, r := 542006, t := 956465, hrt := by decide, hc1 := Block91136.hc11179883, hpExp := Block91136.hpExp1179883, ht := by decide },
  { original := ⟨91340, by norm_num⟩, p := 1179883, hp := Block91136.hp1179883, r := 1065367, t := 692917, hrt := by decide, hc1 := Block91136.hc11179883, hpExp := Block91136.hpExp1179883, ht := by decide },
  { original := ⟨91341, by norm_num⟩, p := 1179901, hp := Block91136.hp1179901, r := 820112, t := 179426, hrt := by decide, hc1 := Block91136.hc11179901, hpExp := Block91136.hpExp1179901, ht := by decide },
  { original := ⟨91342, by norm_num⟩, p := 1179901, hp := Block91136.hp1179901, r := 952809, t := 1002900, hrt := by decide, hc1 := Block91136.hc11179901, hpExp := Block91136.hpExp1179901, ht := by decide },
  { original := ⟨91343, by norm_num⟩, p := 1179901, hp := Block91136.hp1179901, r := 971633, t := 1177476, hrt := by decide, hc1 := Block91136.hc11179901, hpExp := Block91136.hpExp1179901, ht := by decide },
  { original := ⟨91344, by norm_num⟩, p := 1179907, hp := Block91136.hp1179907, r := 68250, t := 457877, hrt := by decide, hc1 := Block91136.hc11179907, hpExp := Block91136.hpExp1179907, ht := by decide },
  { original := ⟨91345, by norm_num⟩, p := 1179929, hp := Block91136.hp1179929, r := 1009409, t := 1057742, hrt := by decide, hc1 := Block91136.hc11179929, hpExp := Block91136.hpExp1179929, ht := by decide },
  { original := ⟨91346, by norm_num⟩, p := 1179961, hp := Block91136.hp1179961, r := 656428, t := 772212, hrt := by decide, hc1 := Block91136.hc11179961, hpExp := Block91136.hpExp1179961, ht := by decide },
  { original := ⟨91347, by norm_num⟩, p := 1179979, hp := Block91136.hp1179979, r := 1161974, t := 1092196, hrt := by decide, hc1 := Block91136.hc11179979, hpExp := Block91136.hpExp1179979, ht := by decide },
  { original := ⟨91348, by norm_num⟩, p := 1179989, hp := Block91136.hp1179989, r := 840246, t := 1044197, hrt := by decide, hc1 := Block91136.hc11179989, hpExp := Block91136.hpExp1179989, ht := by decide },
  { original := ⟨91349, by norm_num⟩, p := 1179991, hp := Block91136.hp1179991, r := 1114259, t := 341373, hrt := by decide, hc1 := Block91136.hc11179991, hpExp := Block91136.hpExp1179991, ht := by decide },
  { original := ⟨91350, by norm_num⟩, p := 1180009, hp := Block91136.hp1180009, r := 614975, t := 952058, hrt := by decide, hc1 := Block91136.hc11180009, hpExp := Block91136.hpExp1180009, ht := by decide },
  { original := ⟨91351, by norm_num⟩, p := 1180027, hp := Block91136.hp1180027, r := 236729, t := 613570, hrt := by decide, hc1 := Block91136.hc11180027, hpExp := Block91136.hpExp1180027, ht := by decide },
  { original := ⟨91352, by norm_num⟩, p := 1180027, hp := Block91136.hp1180027, r := 641085, t := 369299, hrt := by decide, hc1 := Block91136.hc11180027, hpExp := Block91136.hpExp1180027, ht := by decide },
  { original := ⟨91353, by norm_num⟩, p := 1180027, hp := Block91136.hp1180027, r := 1147581, t := 197158, hrt := by decide, hc1 := Block91136.hc11180027, hpExp := Block91136.hpExp1180027, ht := by decide },
  { original := ⟨91354, by norm_num⟩, p := 1180073, hp := Block91136.hp1180073, r := 763881, t := 351825, hrt := by decide, hc1 := Block91136.hc11180073, hpExp := Block91136.hpExp1180073, ht := by decide },
  { original := ⟨91355, by norm_num⟩, p := 1180093, hp := Block91136.hp1180093, r := 163604, t := 318691, hrt := by decide, hc1 := Block91136.hc11180093, hpExp := Block91136.hpExp1180093, ht := by decide },
  { original := ⟨91356, by norm_num⟩, p := 1180093, hp := Block91136.hp1180093, r := 932347, t := 61788, hrt := by decide, hc1 := Block91136.hc11180093, hpExp := Block91136.hpExp1180093, ht := by decide },
  { original := ⟨91357, by norm_num⟩, p := 1180093, hp := Block91136.hp1180093, r := 1094334, t := 799614, hrt := by decide, hc1 := Block91136.hc11180093, hpExp := Block91136.hpExp1180093, ht := by decide },
  { original := ⟨91358, by norm_num⟩, p := 1180099, hp := Block91136.hp1180099, r := 957437, t := 941435, hrt := by decide, hc1 := Block91136.hc11180099, hpExp := Block91136.hpExp1180099, ht := by decide },
  { original := ⟨91359, by norm_num⟩, p := 1180111, hp := Block91136.hp1180111, r := 1057882, t := 228722, hrt := by decide, hc1 := Block91136.hc11180111, hpExp := Block91136.hpExp1180111, ht := by decide },
  { original := ⟨91360, by norm_num⟩, p := 1180117, hp := Block91136.hp1180117, r := 187781, t := 464880, hrt := by decide, hc1 := Block91136.hc11180117, hpExp := Block91136.hpExp1180117, ht := by decide },
  { original := ⟨91361, by norm_num⟩, p := 1180121, hp := Block91136.hp1180121, r := 710407, t := 295640, hrt := by decide, hc1 := Block91136.hc11180121, hpExp := Block91136.hpExp1180121, ht := by decide },
  { original := ⟨91362, by norm_num⟩, p := 1180121, hp := Block91136.hp1180121, r := 776905, t := 142181, hrt := by decide, hc1 := Block91136.hc11180121, hpExp := Block91136.hpExp1180121, ht := by decide },
  { original := ⟨91363, by norm_num⟩, p := 1180121, hp := Block91136.hp1180121, r := 1012248, t := 742300, hrt := by decide, hc1 := Block91136.hc11180121, hpExp := Block91136.hpExp1180121, ht := by decide },
  { original := ⟨91364, by norm_num⟩, p := 1180133, hp := Block91136.hp1180133, r := 208676, t := 879318, hrt := by decide, hc1 := Block91136.hc11180133, hpExp := Block91136.hpExp1180133, ht := by decide },
  { original := ⟨91365, by norm_num⟩, p := 1180159, hp := Block91136.hp1180159, r := 75244, t := 513506, hrt := by decide, hc1 := Block91136.hc11180159, hpExp := Block91136.hpExp1180159, ht := by decide },
  { original := ⟨91366, by norm_num⟩, p := 1180159, hp := Block91136.hp1180159, r := 662483, t := 1006799, hrt := by decide, hc1 := Block91136.hc11180159, hpExp := Block91136.hpExp1180159, ht := by decide },
  { original := ⟨91367, by norm_num⟩, p := 1180159, hp := Block91136.hp1180159, r := 996163, t := 840013, hrt := by decide, hc1 := Block91136.hc11180159, hpExp := Block91136.hpExp1180159, ht := by decide },
  { original := ⟨91368, by norm_num⟩, p := 1180171, hp := Block91136.hp1180171, r := 339013, t := 951258, hrt := by decide, hc1 := Block91136.hc11180171, hpExp := Block91136.hpExp1180171, ht := by decide },
  { original := ⟨91369, by norm_num⟩, p := 1180219, hp := Block91136.hp1180219, r := 893403, t := 787135, hrt := by decide, hc1 := Block91136.hc11180219, hpExp := Block91136.hpExp1180219, ht := by decide },
  { original := ⟨91370, by norm_num⟩, p := 1180219, hp := Block91136.hp1180219, r := 904971, t := 134135, hrt := by decide, hc1 := Block91136.hc11180219, hpExp := Block91136.hpExp1180219, ht := by decide },
  { original := ⟨91371, by norm_num⟩, p := 1180219, hp := Block91136.hp1180219, r := 1163760, t := 258949, hrt := by decide, hc1 := Block91136.hc11180219, hpExp := Block91136.hpExp1180219, ht := by decide },
  { original := ⟨91372, by norm_num⟩, p := 1180253, hp := Block91136.hp1180253, r := 1141819, t := 1084557, hrt := by decide, hc1 := Block91136.hc11180253, hpExp := Block91136.hpExp1180253, ht := by decide },
  { original := ⟨91373, by norm_num⟩, p := 1180279, hp := Block91136.hp1180279, r := 504989, t := 90612, hrt := by decide, hc1 := Block91136.hc11180279, hpExp := Block91136.hpExp1180279, ht := by decide },
  { original := ⟨91374, by norm_num⟩, p := 1180303, hp := Block91136.hp1180303, r := 587930, t := 30631, hrt := by decide, hc1 := Block91136.hc11180303, hpExp := Block91136.hpExp1180303, ht := by decide },
  { original := ⟨91375, by norm_num⟩, p := 1180351, hp := Block91136.hp1180351, r := 321604, t := 662707, hrt := by decide, hc1 := Block91136.hc11180351, hpExp := Block91136.hpExp1180351, ht := by decide },
  { original := ⟨91376, by norm_num⟩, p := 1180381, hp := Block91136.hp1180381, r := 814619, t := 773580, hrt := by decide, hc1 := Block91136.hc11180381, hpExp := Block91136.hpExp1180381, ht := by decide },
  { original := ⟨91377, by norm_num⟩, p := 1180391, hp := Block91136.hp1180391, r := 959196, t := 391096, hrt := by decide, hc1 := Block91136.hc11180391, hpExp := Block91136.hpExp1180391, ht := by decide },
  { original := ⟨91378, by norm_num⟩, p := 1180397, hp := Block91136.hp1180397, r := 962530, t := 296172, hrt := by decide, hc1 := Block91136.hc11180397, hpExp := Block91136.hpExp1180397, ht := by decide },
  { original := ⟨91379, by norm_num⟩, p := 1180447, hp := Block91136.hp1180447, r := 563253, t := 732258, hrt := by decide, hc1 := Block91136.hc11180447, hpExp := Block91136.hpExp1180447, ht := by decide },
  { original := ⟨91380, by norm_num⟩, p := 1180447, hp := Block91136.hp1180447, r := 831654, t := 883084, hrt := by decide, hc1 := Block91136.hc11180447, hpExp := Block91136.hpExp1180447, ht := by decide },
  { original := ⟨91381, by norm_num⟩, p := 1180447, hp := Block91136.hp1180447, r := 1119319, t := 745552, hrt := by decide, hc1 := Block91136.hc11180447, hpExp := Block91136.hpExp1180447, ht := by decide },
  { original := ⟨91382, by norm_num⟩, p := 1180477, hp := Block91136.hp1180477, r := 568918, t := 380348, hrt := by decide, hc1 := Block91136.hc11180477, hpExp := Block91136.hpExp1180477, ht := by decide },
  { original := ⟨91383, by norm_num⟩, p := 1180493, hp := Block91136.hp1180493, r := 93869, t := 617968, hrt := by decide, hc1 := Block91136.hc11180493, hpExp := Block91136.hpExp1180493, ht := by decide },
  { original := ⟨91384, by norm_num⟩, p := 1180493, hp := Block91136.hp1180493, r := 509396, t := 413442, hrt := by decide, hc1 := Block91136.hc11180493, hpExp := Block91136.hpExp1180493, ht := by decide },
  { original := ⟨91385, by norm_num⟩, p := 1180493, hp := Block91136.hp1180493, r := 589324, t := 149083, hrt := by decide, hc1 := Block91136.hc11180493, hpExp := Block91136.hpExp1180493, ht := by decide },
  { original := ⟨91386, by norm_num⟩, p := 1180507, hp := Block91136.hp1180507, r := 313933, t := 38165, hrt := by decide, hc1 := Block91136.hc11180507, hpExp := Block91136.hpExp1180507, ht := by decide },
  { original := ⟨91387, by norm_num⟩, p := 1180519, hp := Block91136.hp1180519, r := 722761, t := 833702, hrt := by decide, hc1 := Block91136.hc11180519, hpExp := Block91136.hpExp1180519, ht := by decide },
  { original := ⟨91388, by norm_num⟩, p := 1180549, hp := Block91136.hp1180549, r := 1179954, t := 945806, hrt := by decide, hc1 := Block91136.hc11180549, hpExp := Block91136.hpExp1180549, ht := by decide },
  { original := ⟨91389, by norm_num⟩, p := 1180577, hp := Block91136.hp1180577, r := 616713, t := 556709, hrt := by decide, hc1 := Block91136.hc11180577, hpExp := Block91136.hpExp1180577, ht := by decide },
  { original := ⟨91390, by norm_num⟩, p := 1180591, hp := Block91136.hp1180591, r := 571376, t := 34845, hrt := by decide, hc1 := Block91136.hc11180591, hpExp := Block91136.hpExp1180591, ht := by decide },
  { original := ⟨91391, by norm_num⟩, p := 1180631, hp := Block91136.hp1180631, r := 79405, t := 324473, hrt := by decide, hc1 := Block91136.hc11180631, hpExp := Block91136.hpExp1180631, ht := by decide },
  { original := ⟨91392, by norm_num⟩, p := 1180637, hp := Block91136.hp1180637, r := 211943, t := 844179, hrt := by decide, hc1 := Block91136.hc11180637, hpExp := Block91136.hpExp1180637, ht := by decide },
  { original := ⟨91393, by norm_num⟩, p := 1180643, hp := Block91136.hp1180643, r := 171921, t := 914192, hrt := by decide, hc1 := Block91136.hc11180643, hpExp := Block91136.hpExp1180643, ht := by decide },
  { original := ⟨91394, by norm_num⟩, p := 1180691, hp := Block91136.hp1180691, r := 52084, t := 151349, hrt := by decide, hc1 := Block91136.hc11180691, hpExp := Block91136.hpExp1180691, ht := by decide },
  { original := ⟨91395, by norm_num⟩, p := 1180721, hp := Block91136.hp1180721, r := 73866, t := 280343, hrt := by decide, hc1 := Block91136.hc11180721, hpExp := Block91136.hpExp1180721, ht := by decide },
  { original := ⟨91396, by norm_num⟩, p := 1180721, hp := Block91136.hp1180721, r := 949395, t := 647406, hrt := by decide, hc1 := Block91136.hc11180721, hpExp := Block91136.hpExp1180721, ht := by decide },
  { original := ⟨91397, by norm_num⟩, p := 1180721, hp := Block91136.hp1180721, r := 964610, t := 252972, hrt := by decide, hc1 := Block91136.hc11180721, hpExp := Block91136.hpExp1180721, ht := by decide },
  { original := ⟨91398, by norm_num⟩, p := 1180727, hp := Block91136.hp1180727, r := 661478, t := 431787, hrt := by decide, hc1 := Block91136.hc11180727, hpExp := Block91136.hpExp1180727, ht := by decide },
  { original := ⟨91399, by norm_num⟩, p := 1180733, hp := Block91136.hp1180733, r := 734461, t := 298977, hrt := by decide, hc1 := Block91136.hc11180733, hpExp := Block91136.hpExp1180733, ht := by decide },
  { original := ⟨91400, by norm_num⟩, p := 1180771, hp := Block91136.hp1180771, r := 228818, t := 564078, hrt := by decide, hc1 := Block91136.hc11180771, hpExp := Block91136.hpExp1180771, ht := by decide },
  { original := ⟨91401, by norm_num⟩, p := 1180771, hp := Block91136.hp1180771, r := 611208, t := 955094, hrt := by decide, hc1 := Block91136.hc11180771, hpExp := Block91136.hpExp1180771, ht := by decide },
  { original := ⟨91402, by norm_num⟩, p := 1180771, hp := Block91136.hp1180771, r := 889045, t := 842370, hrt := by decide, hc1 := Block91136.hc11180771, hpExp := Block91136.hpExp1180771, ht := by decide },
  { original := ⟨91403, by norm_num⟩, p := 1180799, hp := Block91136.hp1180799, r := 455354, t := 574732, hrt := by decide, hc1 := Block91136.hc11180799, hpExp := Block91136.hpExp1180799, ht := by decide },
  { original := ⟨91404, by norm_num⟩, p := 1180811, hp := Block91136.hp1180811, r := 233254, t := 312161, hrt := by decide, hc1 := Block91136.hc11180811, hpExp := Block91136.hpExp1180811, ht := by decide },
  { original := ⟨91405, by norm_num⟩, p := 1180811, hp := Block91136.hp1180811, r := 426205, t := 564530, hrt := by decide, hc1 := Block91136.hc11180811, hpExp := Block91136.hpExp1180811, ht := by decide },
  { original := ⟨91406, by norm_num⟩, p := 1180811, hp := Block91136.hp1180811, r := 1115799, t := 304120, hrt := by decide, hc1 := Block91136.hc11180811, hpExp := Block91136.hpExp1180811, ht := by decide },
  { original := ⟨91407, by norm_num⟩, p := 1180819, hp := Block91136.hp1180819, r := 470069, t := 803204, hrt := by decide, hc1 := Block91136.hc11180819, hpExp := Block91136.hpExp1180819, ht := by decide },
  { original := ⟨91408, by norm_num⟩, p := 1180819, hp := Block91136.hp1180819, r := 611659, t := 118520, hrt := by decide, hc1 := Block91136.hc11180819, hpExp := Block91136.hpExp1180819, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime91136 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert91136 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert91136_original : CertSeq 91136 cert91136 := by intro i; fin_cases i <;> rfl

theorem cert91136_rawRoot (i : Fin 256) : rawEval (cert91136 i).p (cert91136 i).r = 0 := by
  exact cert_rawRoot (cert91136 i)

@[simp] theorem prime91136_absNorm (i : Fin 256) :
    (prime91136 i).asIdeal.absNorm = (cert91136 i).p := by
  simp [prime91136]

@[simp] theorem prime91136_inertiaDeg (i : Fin 256) :
    (prime91136 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime91136]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert91136_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert91136_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91136_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91136_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
