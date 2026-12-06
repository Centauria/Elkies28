import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block88064
theorem hp1134043 : Nat.Prime 1134043 := by norm_num
theorem hc11134043 : (K28Cubic.c1 : ZMod 1134043) ≠ 0 := by decide
theorem hpExp1134043 : ¬ 1134043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134059 : Nat.Prime 1134059 := by norm_num
theorem hc11134059 : (K28Cubic.c1 : ZMod 1134059) ≠ 0 := by decide
theorem hpExp1134059 : ¬ 1134059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134071 : Nat.Prime 1134071 := by norm_num
theorem hc11134071 : (K28Cubic.c1 : ZMod 1134071) ≠ 0 := by decide
theorem hpExp1134071 : ¬ 1134071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134137 : Nat.Prime 1134137 := by norm_num
theorem hc11134137 : (K28Cubic.c1 : ZMod 1134137) ≠ 0 := by decide
theorem hpExp1134137 : ¬ 1134137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134149 : Nat.Prime 1134149 := by norm_num
theorem hc11134149 : (K28Cubic.c1 : ZMod 1134149) ≠ 0 := by decide
theorem hpExp1134149 : ¬ 1134149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134151 : Nat.Prime 1134151 := by norm_num
theorem hc11134151 : (K28Cubic.c1 : ZMod 1134151) ≠ 0 := by decide
theorem hpExp1134151 : ¬ 1134151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134163 : Nat.Prime 1134163 := by norm_num
theorem hc11134163 : (K28Cubic.c1 : ZMod 1134163) ≠ 0 := by decide
theorem hpExp1134163 : ¬ 1134163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134169 : Nat.Prime 1134169 := by norm_num
theorem hc11134169 : (K28Cubic.c1 : ZMod 1134169) ≠ 0 := by decide
theorem hpExp1134169 : ¬ 1134169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134179 : Nat.Prime 1134179 := by norm_num
theorem hc11134179 : (K28Cubic.c1 : ZMod 1134179) ≠ 0 := by decide
theorem hpExp1134179 : ¬ 1134179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134193 : Nat.Prime 1134193 := by norm_num
theorem hc11134193 : (K28Cubic.c1 : ZMod 1134193) ≠ 0 := by decide
theorem hpExp1134193 : ¬ 1134193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134241 : Nat.Prime 1134241 := by norm_num
theorem hc11134241 : (K28Cubic.c1 : ZMod 1134241) ≠ 0 := by decide
theorem hpExp1134241 : ¬ 1134241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134247 : Nat.Prime 1134247 := by norm_num
theorem hc11134247 : (K28Cubic.c1 : ZMod 1134247) ≠ 0 := by decide
theorem hpExp1134247 : ¬ 1134247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134271 : Nat.Prime 1134271 := by norm_num
theorem hc11134271 : (K28Cubic.c1 : ZMod 1134271) ≠ 0 := by decide
theorem hpExp1134271 : ¬ 1134271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134283 : Nat.Prime 1134283 := by norm_num
theorem hc11134283 : (K28Cubic.c1 : ZMod 1134283) ≠ 0 := by decide
theorem hpExp1134283 : ¬ 1134283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134299 : Nat.Prime 1134299 := by norm_num
theorem hc11134299 : (K28Cubic.c1 : ZMod 1134299) ≠ 0 := by decide
theorem hpExp1134299 : ¬ 1134299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134311 : Nat.Prime 1134311 := by norm_num
theorem hc11134311 : (K28Cubic.c1 : ZMod 1134311) ≠ 0 := by decide
theorem hpExp1134311 : ¬ 1134311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134389 : Nat.Prime 1134389 := by norm_num
theorem hc11134389 : (K28Cubic.c1 : ZMod 1134389) ≠ 0 := by decide
theorem hpExp1134389 : ¬ 1134389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134391 : Nat.Prime 1134391 := by norm_num
theorem hc11134391 : (K28Cubic.c1 : ZMod 1134391) ≠ 0 := by decide
theorem hpExp1134391 : ¬ 1134391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134403 : Nat.Prime 1134403 := by norm_num
theorem hc11134403 : (K28Cubic.c1 : ZMod 1134403) ≠ 0 := by decide
theorem hpExp1134403 : ¬ 1134403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134437 : Nat.Prime 1134437 := by norm_num
theorem hc11134437 : (K28Cubic.c1 : ZMod 1134437) ≠ 0 := by decide
theorem hpExp1134437 : ¬ 1134437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134449 : Nat.Prime 1134449 := by norm_num
theorem hc11134449 : (K28Cubic.c1 : ZMod 1134449) ≠ 0 := by decide
theorem hpExp1134449 : ¬ 1134449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134467 : Nat.Prime 1134467 := by norm_num
theorem hc11134467 : (K28Cubic.c1 : ZMod 1134467) ≠ 0 := by decide
theorem hpExp1134467 : ¬ 1134467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134479 : Nat.Prime 1134479 := by norm_num
theorem hc11134479 : (K28Cubic.c1 : ZMod 1134479) ≠ 0 := by decide
theorem hpExp1134479 : ¬ 1134479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134481 : Nat.Prime 1134481 := by norm_num
theorem hc11134481 : (K28Cubic.c1 : ZMod 1134481) ≠ 0 := by decide
theorem hpExp1134481 : ¬ 1134481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134517 : Nat.Prime 1134517 := by norm_num
theorem hc11134517 : (K28Cubic.c1 : ZMod 1134517) ≠ 0 := by decide
theorem hpExp1134517 : ¬ 1134517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134541 : Nat.Prime 1134541 := by norm_num
theorem hc11134541 : (K28Cubic.c1 : ZMod 1134541) ≠ 0 := by decide
theorem hpExp1134541 : ¬ 1134541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134557 : Nat.Prime 1134557 := by norm_num
theorem hc11134557 : (K28Cubic.c1 : ZMod 1134557) ≠ 0 := by decide
theorem hpExp1134557 : ¬ 1134557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134559 : Nat.Prime 1134559 := by norm_num
theorem hc11134559 : (K28Cubic.c1 : ZMod 1134559) ≠ 0 := by decide
theorem hpExp1134559 : ¬ 1134559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134587 : Nat.Prime 1134587 := by norm_num
theorem hc11134587 : (K28Cubic.c1 : ZMod 1134587) ≠ 0 := by decide
theorem hpExp1134587 : ¬ 1134587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134611 : Nat.Prime 1134611 := by norm_num
theorem hc11134611 : (K28Cubic.c1 : ZMod 1134611) ≠ 0 := by decide
theorem hpExp1134611 : ¬ 1134611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134619 : Nat.Prime 1134619 := by norm_num
theorem hc11134619 : (K28Cubic.c1 : ZMod 1134619) ≠ 0 := by decide
theorem hpExp1134619 : ¬ 1134619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134673 : Nat.Prime 1134673 := by norm_num
theorem hc11134673 : (K28Cubic.c1 : ZMod 1134673) ≠ 0 := by decide
theorem hpExp1134673 : ¬ 1134673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134697 : Nat.Prime 1134697 := by norm_num
theorem hc11134697 : (K28Cubic.c1 : ZMod 1134697) ≠ 0 := by decide
theorem hpExp1134697 : ¬ 1134697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134719 : Nat.Prime 1134719 := by norm_num
theorem hc11134719 : (K28Cubic.c1 : ZMod 1134719) ≠ 0 := by decide
theorem hpExp1134719 : ¬ 1134719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134769 : Nat.Prime 1134769 := by norm_num
theorem hc11134769 : (K28Cubic.c1 : ZMod 1134769) ≠ 0 := by decide
theorem hpExp1134769 : ¬ 1134769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134781 : Nat.Prime 1134781 := by norm_num
theorem hc11134781 : (K28Cubic.c1 : ZMod 1134781) ≠ 0 := by decide
theorem hpExp1134781 : ¬ 1134781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134811 : Nat.Prime 1134811 := by norm_num
theorem hc11134811 : (K28Cubic.c1 : ZMod 1134811) ≠ 0 := by decide
theorem hpExp1134811 : ¬ 1134811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134821 : Nat.Prime 1134821 := by norm_num
theorem hc11134821 : (K28Cubic.c1 : ZMod 1134821) ≠ 0 := by decide
theorem hpExp1134821 : ¬ 1134821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134841 : Nat.Prime 1134841 := by norm_num
theorem hc11134841 : (K28Cubic.c1 : ZMod 1134841) ≠ 0 := by decide
theorem hpExp1134841 : ¬ 1134841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134863 : Nat.Prime 1134863 := by norm_num
theorem hc11134863 : (K28Cubic.c1 : ZMod 1134863) ≠ 0 := by decide
theorem hpExp1134863 : ¬ 1134863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134871 : Nat.Prime 1134871 := by norm_num
theorem hc11134871 : (K28Cubic.c1 : ZMod 1134871) ≠ 0 := by decide
theorem hpExp1134871 : ¬ 1134871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134877 : Nat.Prime 1134877 := by norm_num
theorem hc11134877 : (K28Cubic.c1 : ZMod 1134877) ≠ 0 := by decide
theorem hpExp1134877 : ¬ 1134877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134907 : Nat.Prime 1134907 := by norm_num
theorem hc11134907 : (K28Cubic.c1 : ZMod 1134907) ≠ 0 := by decide
theorem hpExp1134907 : ¬ 1134907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134929 : Nat.Prime 1134929 := by norm_num
theorem hc11134929 : (K28Cubic.c1 : ZMod 1134929) ≠ 0 := by decide
theorem hpExp1134929 : ¬ 1134929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134967 : Nat.Prime 1134967 := by norm_num
theorem hc11134967 : (K28Cubic.c1 : ZMod 1134967) ≠ 0 := by decide
theorem hpExp1134967 : ¬ 1134967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1134989 : Nat.Prime 1134989 := by norm_num
theorem hc11134989 : (K28Cubic.c1 : ZMod 1134989) ≠ 0 := by decide
theorem hpExp1134989 : ¬ 1134989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1134989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135007 : Nat.Prime 1135007 := by norm_num
theorem hc11135007 : (K28Cubic.c1 : ZMod 1135007) ≠ 0 := by decide
theorem hpExp1135007 : ¬ 1135007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135009 : Nat.Prime 1135009 := by norm_num
theorem hc11135009 : (K28Cubic.c1 : ZMod 1135009) ≠ 0 := by decide
theorem hpExp1135009 : ¬ 1135009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135061 : Nat.Prime 1135061 := by norm_num
theorem hc11135061 : (K28Cubic.c1 : ZMod 1135061) ≠ 0 := by decide
theorem hpExp1135061 : ¬ 1135061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135063 : Nat.Prime 1135063 := by norm_num
theorem hc11135063 : (K28Cubic.c1 : ZMod 1135063) ≠ 0 := by decide
theorem hpExp1135063 : ¬ 1135063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135081 : Nat.Prime 1135081 := by norm_num
theorem hc11135081 : (K28Cubic.c1 : ZMod 1135081) ≠ 0 := by decide
theorem hpExp1135081 : ¬ 1135081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135091 : Nat.Prime 1135091 := by norm_num
theorem hc11135091 : (K28Cubic.c1 : ZMod 1135091) ≠ 0 := by decide
theorem hpExp1135091 : ¬ 1135091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135093 : Nat.Prime 1135093 := by norm_num
theorem hc11135093 : (K28Cubic.c1 : ZMod 1135093) ≠ 0 := by decide
theorem hpExp1135093 : ¬ 1135093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135103 : Nat.Prime 1135103 := by norm_num
theorem hc11135103 : (K28Cubic.c1 : ZMod 1135103) ≠ 0 := by decide
theorem hpExp1135103 : ¬ 1135103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135159 : Nat.Prime 1135159 := by norm_num
theorem hc11135159 : (K28Cubic.c1 : ZMod 1135159) ≠ 0 := by decide
theorem hpExp1135159 : ¬ 1135159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135171 : Nat.Prime 1135171 := by norm_num
theorem hc11135171 : (K28Cubic.c1 : ZMod 1135171) ≠ 0 := by decide
theorem hpExp1135171 : ¬ 1135171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135187 : Nat.Prime 1135187 := by norm_num
theorem hc11135187 : (K28Cubic.c1 : ZMod 1135187) ≠ 0 := by decide
theorem hpExp1135187 : ¬ 1135187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135201 : Nat.Prime 1135201 := by norm_num
theorem hc11135201 : (K28Cubic.c1 : ZMod 1135201) ≠ 0 := by decide
theorem hpExp1135201 : ¬ 1135201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135229 : Nat.Prime 1135229 := by norm_num
theorem hc11135229 : (K28Cubic.c1 : ZMod 1135229) ≠ 0 := by decide
theorem hpExp1135229 : ¬ 1135229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135237 : Nat.Prime 1135237 := by norm_num
theorem hc11135237 : (K28Cubic.c1 : ZMod 1135237) ≠ 0 := by decide
theorem hpExp1135237 : ¬ 1135237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135261 : Nat.Prime 1135261 := by norm_num
theorem hc11135261 : (K28Cubic.c1 : ZMod 1135261) ≠ 0 := by decide
theorem hpExp1135261 : ¬ 1135261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135279 : Nat.Prime 1135279 := by norm_num
theorem hc11135279 : (K28Cubic.c1 : ZMod 1135279) ≠ 0 := by decide
theorem hpExp1135279 : ¬ 1135279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135283 : Nat.Prime 1135283 := by norm_num
theorem hc11135283 : (K28Cubic.c1 : ZMod 1135283) ≠ 0 := by decide
theorem hpExp1135283 : ¬ 1135283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135327 : Nat.Prime 1135327 := by norm_num
theorem hc11135327 : (K28Cubic.c1 : ZMod 1135327) ≠ 0 := by decide
theorem hpExp1135327 : ¬ 1135327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135333 : Nat.Prime 1135333 := by norm_num
theorem hc11135333 : (K28Cubic.c1 : ZMod 1135333) ≠ 0 := by decide
theorem hpExp1135333 : ¬ 1135333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135339 : Nat.Prime 1135339 := by norm_num
theorem hc11135339 : (K28Cubic.c1 : ZMod 1135339) ≠ 0 := by decide
theorem hpExp1135339 : ¬ 1135339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135367 : Nat.Prime 1135367 := by norm_num
theorem hc11135367 : (K28Cubic.c1 : ZMod 1135367) ≠ 0 := by decide
theorem hpExp1135367 : ¬ 1135367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135403 : Nat.Prime 1135403 := by norm_num
theorem hc11135403 : (K28Cubic.c1 : ZMod 1135403) ≠ 0 := by decide
theorem hpExp1135403 : ¬ 1135403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135411 : Nat.Prime 1135411 := by norm_num
theorem hc11135411 : (K28Cubic.c1 : ZMod 1135411) ≠ 0 := by decide
theorem hpExp1135411 : ¬ 1135411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135427 : Nat.Prime 1135427 := by norm_num
theorem hc11135427 : (K28Cubic.c1 : ZMod 1135427) ≠ 0 := by decide
theorem hpExp1135427 : ¬ 1135427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135483 : Nat.Prime 1135483 := by norm_num
theorem hc11135483 : (K28Cubic.c1 : ZMod 1135483) ≠ 0 := by decide
theorem hpExp1135483 : ¬ 1135483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135531 : Nat.Prime 1135531 := by norm_num
theorem hc11135531 : (K28Cubic.c1 : ZMod 1135531) ≠ 0 := by decide
theorem hpExp1135531 : ¬ 1135531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135597 : Nat.Prime 1135597 := by norm_num
theorem hc11135597 : (K28Cubic.c1 : ZMod 1135597) ≠ 0 := by decide
theorem hpExp1135597 : ¬ 1135597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135619 : Nat.Prime 1135619 := by norm_num
theorem hc11135619 : (K28Cubic.c1 : ZMod 1135619) ≠ 0 := by decide
theorem hpExp1135619 : ¬ 1135619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135633 : Nat.Prime 1135633 := by norm_num
theorem hc11135633 : (K28Cubic.c1 : ZMod 1135633) ≠ 0 := by decide
theorem hpExp1135633 : ¬ 1135633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135643 : Nat.Prime 1135643 := by norm_num
theorem hc11135643 : (K28Cubic.c1 : ZMod 1135643) ≠ 0 := by decide
theorem hpExp1135643 : ¬ 1135643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135657 : Nat.Prime 1135657 := by norm_num
theorem hc11135657 : (K28Cubic.c1 : ZMod 1135657) ≠ 0 := by decide
theorem hpExp1135657 : ¬ 1135657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135699 : Nat.Prime 1135699 := by norm_num
theorem hc11135699 : (K28Cubic.c1 : ZMod 1135699) ≠ 0 := by decide
theorem hpExp1135699 : ¬ 1135699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135703 : Nat.Prime 1135703 := by norm_num
theorem hc11135703 : (K28Cubic.c1 : ZMod 1135703) ≠ 0 := by decide
theorem hpExp1135703 : ¬ 1135703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135711 : Nat.Prime 1135711 := by norm_num
theorem hc11135711 : (K28Cubic.c1 : ZMod 1135711) ≠ 0 := by decide
theorem hpExp1135711 : ¬ 1135711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135721 : Nat.Prime 1135721 := by norm_num
theorem hc11135721 : (K28Cubic.c1 : ZMod 1135721) ≠ 0 := by decide
theorem hpExp1135721 : ¬ 1135721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135733 : Nat.Prime 1135733 := by norm_num
theorem hc11135733 : (K28Cubic.c1 : ZMod 1135733) ≠ 0 := by decide
theorem hpExp1135733 : ¬ 1135733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135751 : Nat.Prime 1135751 := by norm_num
theorem hc11135751 : (K28Cubic.c1 : ZMod 1135751) ≠ 0 := by decide
theorem hpExp1135751 : ¬ 1135751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135777 : Nat.Prime 1135777 := by norm_num
theorem hc11135777 : (K28Cubic.c1 : ZMod 1135777) ≠ 0 := by decide
theorem hpExp1135777 : ¬ 1135777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135859 : Nat.Prime 1135859 := by norm_num
theorem hc11135859 : (K28Cubic.c1 : ZMod 1135859) ≠ 0 := by decide
theorem hpExp1135859 : ¬ 1135859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135861 : Nat.Prime 1135861 := by norm_num
theorem hc11135861 : (K28Cubic.c1 : ZMod 1135861) ≠ 0 := by decide
theorem hpExp1135861 : ¬ 1135861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135873 : Nat.Prime 1135873 := by norm_num
theorem hc11135873 : (K28Cubic.c1 : ZMod 1135873) ≠ 0 := by decide
theorem hpExp1135873 : ¬ 1135873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135879 : Nat.Prime 1135879 := by norm_num
theorem hc11135879 : (K28Cubic.c1 : ZMod 1135879) ≠ 0 := by decide
theorem hpExp1135879 : ¬ 1135879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135891 : Nat.Prime 1135891 := by norm_num
theorem hc11135891 : (K28Cubic.c1 : ZMod 1135891) ≠ 0 := by decide
theorem hpExp1135891 : ¬ 1135891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135903 : Nat.Prime 1135903 := by norm_num
theorem hc11135903 : (K28Cubic.c1 : ZMod 1135903) ≠ 0 := by decide
theorem hpExp1135903 : ¬ 1135903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135913 : Nat.Prime 1135913 := by norm_num
theorem hc11135913 : (K28Cubic.c1 : ZMod 1135913) ≠ 0 := by decide
theorem hpExp1135913 : ¬ 1135913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135919 : Nat.Prime 1135919 := by norm_num
theorem hc11135919 : (K28Cubic.c1 : ZMod 1135919) ≠ 0 := by decide
theorem hpExp1135919 : ¬ 1135919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135951 : Nat.Prime 1135951 := by norm_num
theorem hc11135951 : (K28Cubic.c1 : ZMod 1135951) ≠ 0 := by decide
theorem hpExp1135951 : ¬ 1135951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135963 : Nat.Prime 1135963 := by norm_num
theorem hc11135963 : (K28Cubic.c1 : ZMod 1135963) ≠ 0 := by decide
theorem hpExp1135963 : ¬ 1135963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135969 : Nat.Prime 1135969 := by norm_num
theorem hc11135969 : (K28Cubic.c1 : ZMod 1135969) ≠ 0 := by decide
theorem hpExp1135969 : ¬ 1135969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1135997 : Nat.Prime 1135997 := by norm_num
theorem hc11135997 : (K28Cubic.c1 : ZMod 1135997) ≠ 0 := by decide
theorem hpExp1135997 : ¬ 1135997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1135997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136063 : Nat.Prime 1136063 := by norm_num
theorem hc11136063 : (K28Cubic.c1 : ZMod 1136063) ≠ 0 := by decide
theorem hpExp1136063 : ¬ 1136063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136077 : Nat.Prime 1136077 := by norm_num
theorem hc11136077 : (K28Cubic.c1 : ZMod 1136077) ≠ 0 := by decide
theorem hpExp1136077 : ¬ 1136077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136081 : Nat.Prime 1136081 := by norm_num
theorem hc11136081 : (K28Cubic.c1 : ZMod 1136081) ≠ 0 := by decide
theorem hpExp1136081 : ¬ 1136081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136089 : Nat.Prime 1136089 := by norm_num
theorem hc11136089 : (K28Cubic.c1 : ZMod 1136089) ≠ 0 := by decide
theorem hpExp1136089 : ¬ 1136089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136123 : Nat.Prime 1136123 := by norm_num
theorem hc11136123 : (K28Cubic.c1 : ZMod 1136123) ≠ 0 := by decide
theorem hpExp1136123 : ¬ 1136123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136147 : Nat.Prime 1136147 := by norm_num
theorem hc11136147 : (K28Cubic.c1 : ZMod 1136147) ≠ 0 := by decide
theorem hpExp1136147 : ¬ 1136147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136153 : Nat.Prime 1136153 := by norm_num
theorem hc11136153 : (K28Cubic.c1 : ZMod 1136153) ≠ 0 := by decide
theorem hpExp1136153 : ¬ 1136153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136183 : Nat.Prime 1136183 := by norm_num
theorem hc11136183 : (K28Cubic.c1 : ZMod 1136183) ≠ 0 := by decide
theorem hpExp1136183 : ¬ 1136183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136203 : Nat.Prime 1136203 := by norm_num
theorem hc11136203 : (K28Cubic.c1 : ZMod 1136203) ≠ 0 := by decide
theorem hpExp1136203 : ¬ 1136203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136221 : Nat.Prime 1136221 := by norm_num
theorem hc11136221 : (K28Cubic.c1 : ZMod 1136221) ≠ 0 := by decide
theorem hpExp1136221 : ¬ 1136221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136227 : Nat.Prime 1136227 := by norm_num
theorem hc11136227 : (K28Cubic.c1 : ZMod 1136227) ≠ 0 := by decide
theorem hpExp1136227 : ¬ 1136227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136231 : Nat.Prime 1136231 := by norm_num
theorem hc11136231 : (K28Cubic.c1 : ZMod 1136231) ≠ 0 := by decide
theorem hpExp1136231 : ¬ 1136231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136237 : Nat.Prime 1136237 := by norm_num
theorem hc11136237 : (K28Cubic.c1 : ZMod 1136237) ≠ 0 := by decide
theorem hpExp1136237 : ¬ 1136237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136287 : Nat.Prime 1136287 := by norm_num
theorem hc11136287 : (K28Cubic.c1 : ZMod 1136287) ≠ 0 := by decide
theorem hpExp1136287 : ¬ 1136287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136299 : Nat.Prime 1136299 := by norm_num
theorem hc11136299 : (K28Cubic.c1 : ZMod 1136299) ≠ 0 := by decide
theorem hpExp1136299 : ¬ 1136299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136327 : Nat.Prime 1136327 := by norm_num
theorem hc11136327 : (K28Cubic.c1 : ZMod 1136327) ≠ 0 := by decide
theorem hpExp1136327 : ¬ 1136327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136329 : Nat.Prime 1136329 := by norm_num
theorem hc11136329 : (K28Cubic.c1 : ZMod 1136329) ≠ 0 := by decide
theorem hpExp1136329 : ¬ 1136329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136363 : Nat.Prime 1136363 := by norm_num
theorem hc11136363 : (K28Cubic.c1 : ZMod 1136363) ≠ 0 := by decide
theorem hpExp1136363 : ¬ 1136363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136383 : Nat.Prime 1136383 := by norm_num
theorem hc11136383 : (K28Cubic.c1 : ZMod 1136383) ≠ 0 := by decide
theorem hpExp1136383 : ¬ 1136383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136389 : Nat.Prime 1136389 := by norm_num
theorem hc11136389 : (K28Cubic.c1 : ZMod 1136389) ≠ 0 := by decide
theorem hpExp1136389 : ¬ 1136389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136393 : Nat.Prime 1136393 := by norm_num
theorem hc11136393 : (K28Cubic.c1 : ZMod 1136393) ≠ 0 := by decide
theorem hpExp1136393 : ¬ 1136393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136411 : Nat.Prime 1136411 := by norm_num
theorem hc11136411 : (K28Cubic.c1 : ZMod 1136411) ≠ 0 := by decide
theorem hpExp1136411 : ¬ 1136411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136417 : Nat.Prime 1136417 := by norm_num
theorem hc11136417 : (K28Cubic.c1 : ZMod 1136417) ≠ 0 := by decide
theorem hpExp1136417 : ¬ 1136417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136449 : Nat.Prime 1136449 := by norm_num
theorem hc11136449 : (K28Cubic.c1 : ZMod 1136449) ≠ 0 := by decide
theorem hpExp1136449 : ¬ 1136449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136461 : Nat.Prime 1136461 := by norm_num
theorem hc11136461 : (K28Cubic.c1 : ZMod 1136461) ≠ 0 := by decide
theorem hpExp1136461 : ¬ 1136461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136483 : Nat.Prime 1136483 := by norm_num
theorem hc11136483 : (K28Cubic.c1 : ZMod 1136483) ≠ 0 := by decide
theorem hpExp1136483 : ¬ 1136483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136557 : Nat.Prime 1136557 := by norm_num
theorem hc11136557 : (K28Cubic.c1 : ZMod 1136557) ≠ 0 := by decide
theorem hpExp1136557 : ¬ 1136557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136579 : Nat.Prime 1136579 := by norm_num
theorem hc11136579 : (K28Cubic.c1 : ZMod 1136579) ≠ 0 := by decide
theorem hpExp1136579 : ¬ 1136579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136587 : Nat.Prime 1136587 := by norm_num
theorem hc11136587 : (K28Cubic.c1 : ZMod 1136587) ≠ 0 := by decide
theorem hpExp1136587 : ¬ 1136587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136609 : Nat.Prime 1136609 := by norm_num
theorem hc11136609 : (K28Cubic.c1 : ZMod 1136609) ≠ 0 := by decide
theorem hpExp1136609 : ¬ 1136609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136617 : Nat.Prime 1136617 := by norm_num
theorem hc11136617 : (K28Cubic.c1 : ZMod 1136617) ≠ 0 := by decide
theorem hpExp1136617 : ¬ 1136617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136627 : Nat.Prime 1136627 := by norm_num
theorem hc11136627 : (K28Cubic.c1 : ZMod 1136627) ≠ 0 := by decide
theorem hpExp1136627 : ¬ 1136627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136647 : Nat.Prime 1136647 := by norm_num
theorem hc11136647 : (K28Cubic.c1 : ZMod 1136647) ≠ 0 := by decide
theorem hpExp1136647 : ¬ 1136647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136659 : Nat.Prime 1136659 := by norm_num
theorem hc11136659 : (K28Cubic.c1 : ZMod 1136659) ≠ 0 := by decide
theorem hpExp1136659 : ¬ 1136659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136717 : Nat.Prime 1136717 := by norm_num
theorem hc11136717 : (K28Cubic.c1 : ZMod 1136717) ≠ 0 := by decide
theorem hpExp1136717 : ¬ 1136717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136719 : Nat.Prime 1136719 := by norm_num
theorem hc11136719 : (K28Cubic.c1 : ZMod 1136719) ≠ 0 := by decide
theorem hpExp1136719 : ¬ 1136719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136741 : Nat.Prime 1136741 := by norm_num
theorem hc11136741 : (K28Cubic.c1 : ZMod 1136741) ≠ 0 := by decide
theorem hpExp1136741 : ¬ 1136741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136809 : Nat.Prime 1136809 := by norm_num
theorem hc11136809 : (K28Cubic.c1 : ZMod 1136809) ≠ 0 := by decide
theorem hpExp1136809 : ¬ 1136809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136813 : Nat.Prime 1136813 := by norm_num
theorem hc11136813 : (K28Cubic.c1 : ZMod 1136813) ≠ 0 := by decide
theorem hpExp1136813 : ¬ 1136813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136833 : Nat.Prime 1136833 := by norm_num
theorem hc11136833 : (K28Cubic.c1 : ZMod 1136833) ≠ 0 := by decide
theorem hpExp1136833 : ¬ 1136833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136843 : Nat.Prime 1136843 := by norm_num
theorem hc11136843 : (K28Cubic.c1 : ZMod 1136843) ≠ 0 := by decide
theorem hpExp1136843 : ¬ 1136843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136869 : Nat.Prime 1136869 := by norm_num
theorem hc11136869 : (K28Cubic.c1 : ZMod 1136869) ≠ 0 := by decide
theorem hpExp1136869 : ¬ 1136869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136897 : Nat.Prime 1136897 := by norm_num
theorem hc11136897 : (K28Cubic.c1 : ZMod 1136897) ≠ 0 := by decide
theorem hpExp1136897 : ¬ 1136897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136917 : Nat.Prime 1136917 := by norm_num
theorem hc11136917 : (K28Cubic.c1 : ZMod 1136917) ≠ 0 := by decide
theorem hpExp1136917 : ¬ 1136917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136939 : Nat.Prime 1136939 := by norm_num
theorem hc11136939 : (K28Cubic.c1 : ZMod 1136939) ≠ 0 := by decide
theorem hpExp1136939 : ¬ 1136939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136951 : Nat.Prime 1136951 := by norm_num
theorem hc11136951 : (K28Cubic.c1 : ZMod 1136951) ≠ 0 := by decide
theorem hpExp1136951 : ¬ 1136951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136969 : Nat.Prime 1136969 := by norm_num
theorem hc11136969 : (K28Cubic.c1 : ZMod 1136969) ≠ 0 := by decide
theorem hpExp1136969 : ¬ 1136969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136981 : Nat.Prime 1136981 := by norm_num
theorem hc11136981 : (K28Cubic.c1 : ZMod 1136981) ≠ 0 := by decide
theorem hpExp1136981 : ¬ 1136981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1136983 : Nat.Prime 1136983 := by norm_num
theorem hc11136983 : (K28Cubic.c1 : ZMod 1136983) ≠ 0 := by decide
theorem hpExp1136983 : ¬ 1136983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1136983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137029 : Nat.Prime 1137029 := by norm_num
theorem hc11137029 : (K28Cubic.c1 : ZMod 1137029) ≠ 0 := by decide
theorem hpExp1137029 : ¬ 1137029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137109 : Nat.Prime 1137109 := by norm_num
theorem hc11137109 : (K28Cubic.c1 : ZMod 1137109) ≠ 0 := by decide
theorem hpExp1137109 : ¬ 1137109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137137 : Nat.Prime 1137137 := by norm_num
theorem hc11137137 : (K28Cubic.c1 : ZMod 1137137) ≠ 0 := by decide
theorem hpExp1137137 : ¬ 1137137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137139 : Nat.Prime 1137139 := by norm_num
theorem hc11137139 : (K28Cubic.c1 : ZMod 1137139) ≠ 0 := by decide
theorem hpExp1137139 : ¬ 1137139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137163 : Nat.Prime 1137163 := by norm_num
theorem hc11137163 : (K28Cubic.c1 : ZMod 1137163) ≠ 0 := by decide
theorem hpExp1137163 : ¬ 1137163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137203 : Nat.Prime 1137203 := by norm_num
theorem hc11137203 : (K28Cubic.c1 : ZMod 1137203) ≠ 0 := by decide
theorem hpExp1137203 : ¬ 1137203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137209 : Nat.Prime 1137209 := by norm_num
theorem hc11137209 : (K28Cubic.c1 : ZMod 1137209) ≠ 0 := by decide
theorem hpExp1137209 : ¬ 1137209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137263 : Nat.Prime 1137263 := by norm_num
theorem hc11137263 : (K28Cubic.c1 : ZMod 1137263) ≠ 0 := by decide
theorem hpExp1137263 : ¬ 1137263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137271 : Nat.Prime 1137271 := by norm_num
theorem hc11137271 : (K28Cubic.c1 : ZMod 1137271) ≠ 0 := by decide
theorem hpExp1137271 : ¬ 1137271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137313 : Nat.Prime 1137313 := by norm_num
theorem hc11137313 : (K28Cubic.c1 : ZMod 1137313) ≠ 0 := by decide
theorem hpExp1137313 : ¬ 1137313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137329 : Nat.Prime 1137329 := by norm_num
theorem hc11137329 : (K28Cubic.c1 : ZMod 1137329) ≠ 0 := by decide
theorem hpExp1137329 : ¬ 1137329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137337 : Nat.Prime 1137337 := by norm_num
theorem hc11137337 : (K28Cubic.c1 : ZMod 1137337) ≠ 0 := by decide
theorem hpExp1137337 : ¬ 1137337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137341 : Nat.Prime 1137341 := by norm_num
theorem hc11137341 : (K28Cubic.c1 : ZMod 1137341) ≠ 0 := by decide
theorem hpExp1137341 : ¬ 1137341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137407 : Nat.Prime 1137407 := by norm_num
theorem hc11137407 : (K28Cubic.c1 : ZMod 1137407) ≠ 0 := by decide
theorem hpExp1137407 : ¬ 1137407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137427 : Nat.Prime 1137427 := by norm_num
theorem hc11137427 : (K28Cubic.c1 : ZMod 1137427) ≠ 0 := by decide
theorem hpExp1137427 : ¬ 1137427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137439 : Nat.Prime 1137439 := by norm_num
theorem hc11137439 : (K28Cubic.c1 : ZMod 1137439) ≠ 0 := by decide
theorem hpExp1137439 : ¬ 1137439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137503 : Nat.Prime 1137503 := by norm_num
theorem hc11137503 : (K28Cubic.c1 : ZMod 1137503) ≠ 0 := by decide
theorem hpExp1137503 : ¬ 1137503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137527 : Nat.Prime 1137527 := by norm_num
theorem hc11137527 : (K28Cubic.c1 : ZMod 1137527) ≠ 0 := by decide
theorem hpExp1137527 : ¬ 1137527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137547 : Nat.Prime 1137547 := by norm_num
theorem hc11137547 : (K28Cubic.c1 : ZMod 1137547) ≠ 0 := by decide
theorem hpExp1137547 : ¬ 1137547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137613 : Nat.Prime 1137613 := by norm_num
theorem hc11137613 : (K28Cubic.c1 : ZMod 1137613) ≠ 0 := by decide
theorem hpExp1137613 : ¬ 1137613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137629 : Nat.Prime 1137629 := by norm_num
theorem hc11137629 : (K28Cubic.c1 : ZMod 1137629) ≠ 0 := by decide
theorem hpExp1137629 : ¬ 1137629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137659 : Nat.Prime 1137659 := by norm_num
theorem hc11137659 : (K28Cubic.c1 : ZMod 1137659) ≠ 0 := by decide
theorem hpExp1137659 : ¬ 1137659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137677 : Nat.Prime 1137677 := by norm_num
theorem hc11137677 : (K28Cubic.c1 : ZMod 1137677) ≠ 0 := by decide
theorem hpExp1137677 : ¬ 1137677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137707 : Nat.Prime 1137707 := by norm_num
theorem hc11137707 : (K28Cubic.c1 : ZMod 1137707) ≠ 0 := by decide
theorem hpExp1137707 : ¬ 1137707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137733 : Nat.Prime 1137733 := by norm_num
theorem hc11137733 : (K28Cubic.c1 : ZMod 1137733) ≠ 0 := by decide
theorem hpExp1137733 : ¬ 1137733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137743 : Nat.Prime 1137743 := by norm_num
theorem hc11137743 : (K28Cubic.c1 : ZMod 1137743) ≠ 0 := by decide
theorem hpExp1137743 : ¬ 1137743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137767 : Nat.Prime 1137767 := by norm_num
theorem hc11137767 : (K28Cubic.c1 : ZMod 1137767) ≠ 0 := by decide
theorem hpExp1137767 : ¬ 1137767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137781 : Nat.Prime 1137781 := by norm_num
theorem hc11137781 : (K28Cubic.c1 : ZMod 1137781) ≠ 0 := by decide
theorem hpExp1137781 : ¬ 1137781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137803 : Nat.Prime 1137803 := by norm_num
theorem hc11137803 : (K28Cubic.c1 : ZMod 1137803) ≠ 0 := by decide
theorem hpExp1137803 : ¬ 1137803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137809 : Nat.Prime 1137809 := by norm_num
theorem hc11137809 : (K28Cubic.c1 : ZMod 1137809) ≠ 0 := by decide
theorem hpExp1137809 : ¬ 1137809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137811 : Nat.Prime 1137811 := by norm_num
theorem hc11137811 : (K28Cubic.c1 : ZMod 1137811) ≠ 0 := by decide
theorem hpExp1137811 : ¬ 1137811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137817 : Nat.Prime 1137817 := by norm_num
theorem hc11137817 : (K28Cubic.c1 : ZMod 1137817) ≠ 0 := by decide
theorem hpExp1137817 : ¬ 1137817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1137859 : Nat.Prime 1137859 := by norm_num
theorem hc11137859 : (K28Cubic.c1 : ZMod 1137859) ≠ 0 := by decide
theorem hpExp1137859 : ¬ 1137859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1137859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block88064

/-- Raw-root certificates 88064 through 88319; original columns are stored explicitly. -/
def cert88064 : Fin 256 → RootCert := ![
  { original := ⟨88081, by norm_num⟩, p := 1134043, hp := Block88064.hp1134043, r := 901733, t := 557752, hrt := by decide, hc1 := Block88064.hc11134043, hpExp := Block88064.hpExp1134043, ht := by decide },
  { original := ⟨88082, by norm_num⟩, p := 1134059, hp := Block88064.hp1134059, r := 427326, t := 961025, hrt := by decide, hc1 := Block88064.hc11134059, hpExp := Block88064.hpExp1134059, ht := by decide },
  { original := ⟨88083, by norm_num⟩, p := 1134071, hp := Block88064.hp1134071, r := 1128055, t := 705857, hrt := by decide, hc1 := Block88064.hc11134071, hpExp := Block88064.hpExp1134071, ht := by decide },
  { original := ⟨88084, by norm_num⟩, p := 1134137, hp := Block88064.hp1134137, r := 683090, t := 548851, hrt := by decide, hc1 := Block88064.hc11134137, hpExp := Block88064.hpExp1134137, ht := by decide },
  { original := ⟨88085, by norm_num⟩, p := 1134149, hp := Block88064.hp1134149, r := 1076576, t := 773057, hrt := by decide, hc1 := Block88064.hc11134149, hpExp := Block88064.hpExp1134149, ht := by decide },
  { original := ⟨88086, by norm_num⟩, p := 1134151, hp := Block88064.hp1134151, r := 1019289, t := 568375, hrt := by decide, hc1 := Block88064.hc11134151, hpExp := Block88064.hpExp1134151, ht := by decide },
  { original := ⟨88087, by norm_num⟩, p := 1134163, hp := Block88064.hp1134163, r := 9870, t := 451335, hrt := by decide, hc1 := Block88064.hc11134163, hpExp := Block88064.hpExp1134163, ht := by decide },
  { original := ⟨88088, by norm_num⟩, p := 1134169, hp := Block88064.hp1134169, r := 392648, t := 658028, hrt := by decide, hc1 := Block88064.hc11134169, hpExp := Block88064.hpExp1134169, ht := by decide },
  { original := ⟨88089, by norm_num⟩, p := 1134179, hp := Block88064.hp1134179, r := 436785, t := 139967, hrt := by decide, hc1 := Block88064.hc11134179, hpExp := Block88064.hpExp1134179, ht := by decide },
  { original := ⟨88090, by norm_num⟩, p := 1134193, hp := Block88064.hp1134193, r := 712800, t := 936811, hrt := by decide, hc1 := Block88064.hc11134193, hpExp := Block88064.hpExp1134193, ht := by decide },
  { original := ⟨88091, by norm_num⟩, p := 1134241, hp := Block88064.hp1134241, r := 243683, t := 134828, hrt := by decide, hc1 := Block88064.hc11134241, hpExp := Block88064.hpExp1134241, ht := by decide },
  { original := ⟨88092, by norm_num⟩, p := 1134247, hp := Block88064.hp1134247, r := 361986, t := 559327, hrt := by decide, hc1 := Block88064.hc11134247, hpExp := Block88064.hpExp1134247, ht := by decide },
  { original := ⟨88093, by norm_num⟩, p := 1134271, hp := Block88064.hp1134271, r := 325382, t := 925700, hrt := by decide, hc1 := Block88064.hc11134271, hpExp := Block88064.hpExp1134271, ht := by decide },
  { original := ⟨88094, by norm_num⟩, p := 1134283, hp := Block88064.hp1134283, r := 797789, t := 683446, hrt := by decide, hc1 := Block88064.hc11134283, hpExp := Block88064.hpExp1134283, ht := by decide },
  { original := ⟨88095, by norm_num⟩, p := 1134299, hp := Block88064.hp1134299, r := 561058, t := 26074, hrt := by decide, hc1 := Block88064.hc11134299, hpExp := Block88064.hpExp1134299, ht := by decide },
  { original := ⟨88096, by norm_num⟩, p := 1134311, hp := Block88064.hp1134311, r := 370418, t := 788447, hrt := by decide, hc1 := Block88064.hc11134311, hpExp := Block88064.hpExp1134311, ht := by decide },
  { original := ⟨88097, by norm_num⟩, p := 1134389, hp := Block88064.hp1134389, r := 206172, t := 687058, hrt := by decide, hc1 := Block88064.hc11134389, hpExp := Block88064.hpExp1134389, ht := by decide },
  { original := ⟨88098, by norm_num⟩, p := 1134389, hp := Block88064.hp1134389, r := 422352, t := 534577, hrt := by decide, hc1 := Block88064.hc11134389, hpExp := Block88064.hpExp1134389, ht := by decide },
  { original := ⟨88099, by norm_num⟩, p := 1134389, hp := Block88064.hp1134389, r := 774410, t := 1047143, hrt := by decide, hc1 := Block88064.hc11134389, hpExp := Block88064.hpExp1134389, ht := by decide },
  { original := ⟨88100, by norm_num⟩, p := 1134391, hp := Block88064.hp1134391, r := 328389, t := 467397, hrt := by decide, hc1 := Block88064.hc11134391, hpExp := Block88064.hpExp1134391, ht := by decide },
  { original := ⟨88101, by norm_num⟩, p := 1134403, hp := Block88064.hp1134403, r := 221568, t := 328833, hrt := by decide, hc1 := Block88064.hc11134403, hpExp := Block88064.hpExp1134403, ht := by decide },
  { original := ⟨88102, by norm_num⟩, p := 1134437, hp := Block88064.hp1134437, r := 316072, t := 1002263, hrt := by decide, hc1 := Block88064.hc11134437, hpExp := Block88064.hpExp1134437, ht := by decide },
  { original := ⟨88103, by norm_num⟩, p := 1134449, hp := Block88064.hp1134449, r := 220287, t := 466231, hrt := by decide, hc1 := Block88064.hc11134449, hpExp := Block88064.hpExp1134449, ht := by decide },
  { original := ⟨88104, by norm_num⟩, p := 1134449, hp := Block88064.hp1134449, r := 380650, t := 1015870, hrt := by decide, hc1 := Block88064.hc11134449, hpExp := Block88064.hpExp1134449, ht := by decide },
  { original := ⟨88105, by norm_num⟩, p := 1134449, hp := Block88064.hp1134449, r := 1016866, t := 786797, hrt := by decide, hc1 := Block88064.hc11134449, hpExp := Block88064.hpExp1134449, ht := by decide },
  { original := ⟨88106, by norm_num⟩, p := 1134467, hp := Block88064.hp1134467, r := 713388, t := 293388, hrt := by decide, hc1 := Block88064.hc11134467, hpExp := Block88064.hpExp1134467, ht := by decide },
  { original := ⟨88107, by norm_num⟩, p := 1134479, hp := Block88064.hp1134479, r := 279461, t := 265347, hrt := by decide, hc1 := Block88064.hc11134479, hpExp := Block88064.hpExp1134479, ht := by decide },
  { original := ⟨88108, by norm_num⟩, p := 1134481, hp := Block88064.hp1134481, r := 16586, t := 814450, hrt := by decide, hc1 := Block88064.hc11134481, hpExp := Block88064.hpExp1134481, ht := by decide },
  { original := ⟨88109, by norm_num⟩, p := 1134481, hp := Block88064.hp1134481, r := 703351, t := 747505, hrt := by decide, hc1 := Block88064.hc11134481, hpExp := Block88064.hpExp1134481, ht := by decide },
  { original := ⟨88110, by norm_num⟩, p := 1134481, hp := Block88064.hp1134481, r := 1125330, t := 707007, hrt := by decide, hc1 := Block88064.hc11134481, hpExp := Block88064.hpExp1134481, ht := by decide },
  { original := ⟨88111, by norm_num⟩, p := 1134517, hp := Block88064.hp1134517, r := 19795, t := 861745, hrt := by decide, hc1 := Block88064.hc11134517, hpExp := Block88064.hpExp1134517, ht := by decide },
  { original := ⟨88112, by norm_num⟩, p := 1134541, hp := Block88064.hp1134541, r := 681875, t := 92699, hrt := by decide, hc1 := Block88064.hc11134541, hpExp := Block88064.hpExp1134541, ht := by decide },
  { original := ⟨88113, by norm_num⟩, p := 1134557, hp := Block88064.hp1134557, r := 21390, t := 1016109, hrt := by decide, hc1 := Block88064.hc11134557, hpExp := Block88064.hpExp1134557, ht := by decide },
  { original := ⟨88114, by norm_num⟩, p := 1134559, hp := Block88064.hp1134559, r := 956498, t := 558267, hrt := by decide, hc1 := Block88064.hc11134559, hpExp := Block88064.hpExp1134559, ht := by decide },
  { original := ⟨88115, by norm_num⟩, p := 1134587, hp := Block88064.hp1134587, r := 1130751, t := 131265, hrt := by decide, hc1 := Block88064.hc11134587, hpExp := Block88064.hpExp1134587, ht := by decide },
  { original := ⟨88116, by norm_num⟩, p := 1134611, hp := Block88064.hp1134611, r := 50681, t := 502702, hrt := by decide, hc1 := Block88064.hc11134611, hpExp := Block88064.hpExp1134611, ht := by decide },
  { original := ⟨88117, by norm_num⟩, p := 1134611, hp := Block88064.hp1134611, r := 858742, t := 758647, hrt := by decide, hc1 := Block88064.hc11134611, hpExp := Block88064.hpExp1134611, ht := by decide },
  { original := ⟨88118, by norm_num⟩, p := 1134611, hp := Block88064.hp1134611, r := 1126190, t := 1007873, hrt := by decide, hc1 := Block88064.hc11134611, hpExp := Block88064.hpExp1134611, ht := by decide },
  { original := ⟨88119, by norm_num⟩, p := 1134619, hp := Block88064.hp1134619, r := 840959, t := 136116, hrt := by decide, hc1 := Block88064.hc11134619, hpExp := Block88064.hpExp1134619, ht := by decide },
  { original := ⟨88120, by norm_num⟩, p := 1134673, hp := Block88064.hp1134673, r := 200009, t := 642123, hrt := by decide, hc1 := Block88064.hc11134673, hpExp := Block88064.hpExp1134673, ht := by decide },
  { original := ⟨88121, by norm_num⟩, p := 1134697, hp := Block88064.hp1134697, r := 204246, t := 569104, hrt := by decide, hc1 := Block88064.hc11134697, hpExp := Block88064.hpExp1134697, ht := by decide },
  { original := ⟨88122, by norm_num⟩, p := 1134697, hp := Block88064.hp1134697, r := 697160, t := 475218, hrt := by decide, hc1 := Block88064.hc11134697, hpExp := Block88064.hpExp1134697, ht := by decide },
  { original := ⟨88123, by norm_num⟩, p := 1134697, hp := Block88064.hp1134697, r := 721191, t := 90375, hrt := by decide, hc1 := Block88064.hc11134697, hpExp := Block88064.hpExp1134697, ht := by decide },
  { original := ⟨88124, by norm_num⟩, p := 1134719, hp := Block88064.hp1134719, r := 1004266, t := 35996, hrt := by decide, hc1 := Block88064.hc11134719, hpExp := Block88064.hpExp1134719, ht := by decide },
  { original := ⟨88125, by norm_num⟩, p := 1134769, hp := Block88064.hp1134769, r := 150801, t := 195046, hrt := by decide, hc1 := Block88064.hc11134769, hpExp := Block88064.hpExp1134769, ht := by decide },
  { original := ⟨88126, by norm_num⟩, p := 1134781, hp := Block88064.hp1134781, r := 444550, t := 110151, hrt := by decide, hc1 := Block88064.hc11134781, hpExp := Block88064.hpExp1134781, ht := by decide },
  { original := ⟨88127, by norm_num⟩, p := 1134811, hp := Block88064.hp1134811, r := 772351, t := 236176, hrt := by decide, hc1 := Block88064.hc11134811, hpExp := Block88064.hpExp1134811, ht := by decide },
  { original := ⟨88128, by norm_num⟩, p := 1134821, hp := Block88064.hp1134821, r := 219869, t := 457139, hrt := by decide, hc1 := Block88064.hc11134821, hpExp := Block88064.hpExp1134821, ht := by decide },
  { original := ⟨88129, by norm_num⟩, p := 1134841, hp := Block88064.hp1134841, r := 622193, t := 521115, hrt := by decide, hc1 := Block88064.hc11134841, hpExp := Block88064.hpExp1134841, ht := by decide },
  { original := ⟨88130, by norm_num⟩, p := 1134841, hp := Block88064.hp1134841, r := 705062, t := 1107557, hrt := by decide, hc1 := Block88064.hc11134841, hpExp := Block88064.hpExp1134841, ht := by decide },
  { original := ⟨88131, by norm_num⟩, p := 1134841, hp := Block88064.hp1134841, r := 1088416, t := 641010, hrt := by decide, hc1 := Block88064.hc11134841, hpExp := Block88064.hpExp1134841, ht := by decide },
  { original := ⟨88132, by norm_num⟩, p := 1134863, hp := Block88064.hp1134863, r := 95923, t := 766963, hrt := by decide, hc1 := Block88064.hc11134863, hpExp := Block88064.hpExp1134863, ht := by decide },
  { original := ⟨88133, by norm_num⟩, p := 1134863, hp := Block88064.hp1134863, r := 748856, t := 85968, hrt := by decide, hc1 := Block88064.hc11134863, hpExp := Block88064.hpExp1134863, ht := by decide },
  { original := ⟨88134, by norm_num⟩, p := 1134863, hp := Block88064.hp1134863, r := 865181, t := 281932, hrt := by decide, hc1 := Block88064.hc11134863, hpExp := Block88064.hpExp1134863, ht := by decide },
  { original := ⟨88135, by norm_num⟩, p := 1134871, hp := Block88064.hp1134871, r := 1017780, t := 11536, hrt := by decide, hc1 := Block88064.hc11134871, hpExp := Block88064.hpExp1134871, ht := by decide },
  { original := ⟨88136, by norm_num⟩, p := 1134877, hp := Block88064.hp1134877, r := 900958, t := 313468, hrt := by decide, hc1 := Block88064.hc11134877, hpExp := Block88064.hpExp1134877, ht := by decide },
  { original := ⟨88137, by norm_num⟩, p := 1134907, hp := Block88064.hp1134907, r := 387167, t := 471182, hrt := by decide, hc1 := Block88064.hc11134907, hpExp := Block88064.hpExp1134907, ht := by decide },
  { original := ⟨88138, by norm_num⟩, p := 1134929, hp := Block88064.hp1134929, r := 919070, t := 716087, hrt := by decide, hc1 := Block88064.hc11134929, hpExp := Block88064.hpExp1134929, ht := by decide },
  { original := ⟨88139, by norm_num⟩, p := 1134967, hp := Block88064.hp1134967, r := 398212, t := 333700, hrt := by decide, hc1 := Block88064.hc11134967, hpExp := Block88064.hpExp1134967, ht := by decide },
  { original := ⟨88140, by norm_num⟩, p := 1134989, hp := Block88064.hp1134989, r := 249057, t := 169123, hrt := by decide, hc1 := Block88064.hc11134989, hpExp := Block88064.hpExp1134989, ht := by decide },
  { original := ⟨88141, by norm_num⟩, p := 1135007, hp := Block88064.hp1135007, r := 1061833, t := 261518, hrt := by decide, hc1 := Block88064.hc11135007, hpExp := Block88064.hpExp1135007, ht := by decide },
  { original := ⟨88142, by norm_num⟩, p := 1135009, hp := Block88064.hp1135009, r := 660098, t := 165933, hrt := by decide, hc1 := Block88064.hc11135009, hpExp := Block88064.hpExp1135009, ht := by decide },
  { original := ⟨88143, by norm_num⟩, p := 1135061, hp := Block88064.hp1135061, r := 389319, t := 731514, hrt := by decide, hc1 := Block88064.hc11135061, hpExp := Block88064.hpExp1135061, ht := by decide },
  { original := ⟨88144, by norm_num⟩, p := 1135063, hp := Block88064.hp1135063, r := 175531, t := 21747, hrt := by decide, hc1 := Block88064.hc11135063, hpExp := Block88064.hpExp1135063, ht := by decide },
  { original := ⟨88145, by norm_num⟩, p := 1135081, hp := Block88064.hp1135081, r := 301636, t := 944854, hrt := by decide, hc1 := Block88064.hc11135081, hpExp := Block88064.hpExp1135081, ht := by decide },
  { original := ⟨88146, by norm_num⟩, p := 1135091, hp := Block88064.hp1135091, r := 404549, t := 687098, hrt := by decide, hc1 := Block88064.hc11135091, hpExp := Block88064.hpExp1135091, ht := by decide },
  { original := ⟨88147, by norm_num⟩, p := 1135091, hp := Block88064.hp1135091, r := 801071, t := 1122610, hrt := by decide, hc1 := Block88064.hc11135091, hpExp := Block88064.hpExp1135091, ht := by decide },
  { original := ⟨88148, by norm_num⟩, p := 1135091, hp := Block88064.hp1135091, r := 893251, t := 460474, hrt := by decide, hc1 := Block88064.hc11135091, hpExp := Block88064.hpExp1135091, ht := by decide },
  { original := ⟨88149, by norm_num⟩, p := 1135093, hp := Block88064.hp1135093, r := 255492, t := 1076731, hrt := by decide, hc1 := Block88064.hc11135093, hpExp := Block88064.hpExp1135093, ht := by decide },
  { original := ⟨88150, by norm_num⟩, p := 1135093, hp := Block88064.hp1135093, r := 447709, t := 141297, hrt := by decide, hc1 := Block88064.hc11135093, hpExp := Block88064.hpExp1135093, ht := by decide },
  { original := ⟨88151, by norm_num⟩, p := 1135093, hp := Block88064.hp1135093, r := 753903, t := 1052158, hrt := by decide, hc1 := Block88064.hc11135093, hpExp := Block88064.hpExp1135093, ht := by decide },
  { original := ⟨88152, by norm_num⟩, p := 1135103, hp := Block88064.hp1135103, r := 839311, t := 727486, hrt := by decide, hc1 := Block88064.hc11135103, hpExp := Block88064.hpExp1135103, ht := by decide },
  { original := ⟨88153, by norm_num⟩, p := 1135159, hp := Block88064.hp1135159, r := 1109118, t := 437464, hrt := by decide, hc1 := Block88064.hc11135159, hpExp := Block88064.hpExp1135159, ht := by decide },
  { original := ⟨88154, by norm_num⟩, p := 1135171, hp := Block88064.hp1135171, r := 604522, t := 450465, hrt := by decide, hc1 := Block88064.hc11135171, hpExp := Block88064.hpExp1135171, ht := by decide },
  { original := ⟨88155, by norm_num⟩, p := 1135187, hp := Block88064.hp1135187, r := 874589, t := 109771, hrt := by decide, hc1 := Block88064.hc11135187, hpExp := Block88064.hpExp1135187, ht := by decide },
  { original := ⟨88156, by norm_num⟩, p := 1135201, hp := Block88064.hp1135201, r := 200189, t := 406065, hrt := by decide, hc1 := Block88064.hc11135201, hpExp := Block88064.hpExp1135201, ht := by decide },
  { original := ⟨88157, by norm_num⟩, p := 1135229, hp := Block88064.hp1135229, r := 787989, t := 172886, hrt := by decide, hc1 := Block88064.hc11135229, hpExp := Block88064.hpExp1135229, ht := by decide },
  { original := ⟨88158, by norm_num⟩, p := 1135237, hp := Block88064.hp1135237, r := 422838, t := 91314, hrt := by decide, hc1 := Block88064.hc11135237, hpExp := Block88064.hpExp1135237, ht := by decide },
  { original := ⟨88159, by norm_num⟩, p := 1135237, hp := Block88064.hp1135237, r := 590088, t := 559451, hrt := by decide, hc1 := Block88064.hc11135237, hpExp := Block88064.hpExp1135237, ht := by decide },
  { original := ⟨88160, by norm_num⟩, p := 1135237, hp := Block88064.hp1135237, r := 810118, t := 484472, hrt := by decide, hc1 := Block88064.hc11135237, hpExp := Block88064.hpExp1135237, ht := by decide },
  { original := ⟨88161, by norm_num⟩, p := 1135261, hp := Block88064.hp1135261, r := 617259, t := 147917, hrt := by decide, hc1 := Block88064.hc11135261, hpExp := Block88064.hpExp1135261, ht := by decide },
  { original := ⟨88162, by norm_num⟩, p := 1135279, hp := Block88064.hp1135279, r := 402728, t := 891190, hrt := by decide, hc1 := Block88064.hc11135279, hpExp := Block88064.hpExp1135279, ht := by decide },
  { original := ⟨88163, by norm_num⟩, p := 1135283, hp := Block88064.hp1135283, r := 327762, t := 11149, hrt := by decide, hc1 := Block88064.hc11135283, hpExp := Block88064.hpExp1135283, ht := by decide },
  { original := ⟨88164, by norm_num⟩, p := 1135283, hp := Block88064.hp1135283, r := 535867, t := 267073, hrt := by decide, hc1 := Block88064.hc11135283, hpExp := Block88064.hpExp1135283, ht := by decide },
  { original := ⟨88165, by norm_num⟩, p := 1135283, hp := Block88064.hp1135283, r := 616251, t := 857061, hrt := by decide, hc1 := Block88064.hc11135283, hpExp := Block88064.hpExp1135283, ht := by decide },
  { original := ⟨88166, by norm_num⟩, p := 1135327, hp := Block88064.hp1135327, r := 347390, t := 128989, hrt := by decide, hc1 := Block88064.hc11135327, hpExp := Block88064.hpExp1135327, ht := by decide },
  { original := ⟨88167, by norm_num⟩, p := 1135333, hp := Block88064.hp1135333, r := 585799, t := 747853, hrt := by decide, hc1 := Block88064.hc11135333, hpExp := Block88064.hpExp1135333, ht := by decide },
  { original := ⟨88168, by norm_num⟩, p := 1135339, hp := Block88064.hp1135339, r := 579876, t := 737211, hrt := by decide, hc1 := Block88064.hc11135339, hpExp := Block88064.hpExp1135339, ht := by decide },
  { original := ⟨88169, by norm_num⟩, p := 1135367, hp := Block88064.hp1135367, r := 98822, t := 185512, hrt := by decide, hc1 := Block88064.hc11135367, hpExp := Block88064.hpExp1135367, ht := by decide },
  { original := ⟨88170, by norm_num⟩, p := 1135367, hp := Block88064.hp1135367, r := 473993, t := 580170, hrt := by decide, hc1 := Block88064.hc11135367, hpExp := Block88064.hpExp1135367, ht := by decide },
  { original := ⟨88171, by norm_num⟩, p := 1135367, hp := Block88064.hp1135367, r := 655131, t := 369685, hrt := by decide, hc1 := Block88064.hc11135367, hpExp := Block88064.hpExp1135367, ht := by decide },
  { original := ⟨88172, by norm_num⟩, p := 1135403, hp := Block88064.hp1135403, r := 133463, t := 455468, hrt := by decide, hc1 := Block88064.hc11135403, hpExp := Block88064.hpExp1135403, ht := by decide },
  { original := ⟨88173, by norm_num⟩, p := 1135411, hp := Block88064.hp1135411, r := 898882, t := 495519, hrt := by decide, hc1 := Block88064.hc11135411, hpExp := Block88064.hpExp1135411, ht := by decide },
  { original := ⟨88174, by norm_num⟩, p := 1135427, hp := Block88064.hp1135427, r := 94265, t := 1052544, hrt := by decide, hc1 := Block88064.hc11135427, hpExp := Block88064.hpExp1135427, ht := by decide },
  { original := ⟨88175, by norm_num⟩, p := 1135483, hp := Block88064.hp1135483, r := 915274, t := 186583, hrt := by decide, hc1 := Block88064.hc11135483, hpExp := Block88064.hpExp1135483, ht := by decide },
  { original := ⟨88176, by norm_num⟩, p := 1135531, hp := Block88064.hp1135531, r := 137323, t := 197261, hrt := by decide, hc1 := Block88064.hc11135531, hpExp := Block88064.hpExp1135531, ht := by decide },
  { original := ⟨88177, by norm_num⟩, p := 1135531, hp := Block88064.hp1135531, r := 796891, t := 592130, hrt := by decide, hc1 := Block88064.hc11135531, hpExp := Block88064.hpExp1135531, ht := by decide },
  { original := ⟨88178, by norm_num⟩, p := 1135531, hp := Block88064.hp1135531, r := 1028863, t := 346140, hrt := by decide, hc1 := Block88064.hc11135531, hpExp := Block88064.hpExp1135531, ht := by decide },
  { original := ⟨88179, by norm_num⟩, p := 1135597, hp := Block88064.hp1135597, r := 264818, t := 976315, hrt := by decide, hc1 := Block88064.hc11135597, hpExp := Block88064.hpExp1135597, ht := by decide },
  { original := ⟨88180, by norm_num⟩, p := 1135619, hp := Block88064.hp1135619, r := 103489, t := 1011661, hrt := by decide, hc1 := Block88064.hc11135619, hpExp := Block88064.hpExp1135619, ht := by decide },
  { original := ⟨88181, by norm_num⟩, p := 1135619, hp := Block88064.hp1135619, r := 154509, t := 379004, hrt := by decide, hc1 := Block88064.hc11135619, hpExp := Block88064.hpExp1135619, ht := by decide },
  { original := ⟨88182, by norm_num⟩, p := 1135619, hp := Block88064.hp1135619, r := 1042436, t := 880573, hrt := by decide, hc1 := Block88064.hc11135619, hpExp := Block88064.hpExp1135619, ht := by decide },
  { original := ⟨88183, by norm_num⟩, p := 1135633, hp := Block88064.hp1135633, r := 44320, t := 1078527, hrt := by decide, hc1 := Block88064.hc11135633, hpExp := Block88064.hpExp1135633, ht := by decide },
  { original := ⟨88184, by norm_num⟩, p := 1135633, hp := Block88064.hp1135633, r := 585044, t := 270846, hrt := by decide, hc1 := Block88064.hc11135633, hpExp := Block88064.hpExp1135633, ht := by decide },
  { original := ⟨88185, by norm_num⟩, p := 1135633, hp := Block88064.hp1135633, r := 1023392, t := 921893, hrt := by decide, hc1 := Block88064.hc11135633, hpExp := Block88064.hpExp1135633, ht := by decide },
  { original := ⟨88186, by norm_num⟩, p := 1135643, hp := Block88064.hp1135643, r := 415119, t := 368764, hrt := by decide, hc1 := Block88064.hc11135643, hpExp := Block88064.hpExp1135643, ht := by decide },
  { original := ⟨88187, by norm_num⟩, p := 1135657, hp := Block88064.hp1135657, r := 770392, t := 1116016, hrt := by decide, hc1 := Block88064.hc11135657, hpExp := Block88064.hpExp1135657, ht := by decide },
  { original := ⟨88188, by norm_num⟩, p := 1135657, hp := Block88064.hp1135657, r := 823289, t := 268916, hrt := by decide, hc1 := Block88064.hc11135657, hpExp := Block88064.hpExp1135657, ht := by decide },
  { original := ⟨88189, by norm_num⟩, p := 1135657, hp := Block88064.hp1135657, r := 1088636, t := 886382, hrt := by decide, hc1 := Block88064.hc11135657, hpExp := Block88064.hpExp1135657, ht := by decide },
  { original := ⟨88190, by norm_num⟩, p := 1135699, hp := Block88064.hp1135699, r := 177955, t := 565966, hrt := by decide, hc1 := Block88064.hc11135699, hpExp := Block88064.hpExp1135699, ht := by decide },
  { original := ⟨88191, by norm_num⟩, p := 1135703, hp := Block88064.hp1135703, r := 807251, t := 289466, hrt := by decide, hc1 := Block88064.hc11135703, hpExp := Block88064.hpExp1135703, ht := by decide },
  { original := ⟨88192, by norm_num⟩, p := 1135711, hp := Block88064.hp1135711, r := 615713, t := 230731, hrt := by decide, hc1 := Block88064.hc11135711, hpExp := Block88064.hpExp1135711, ht := by decide },
  { original := ⟨88193, by norm_num⟩, p := 1135721, hp := Block88064.hp1135721, r := 376974, t := 377308, hrt := by decide, hc1 := Block88064.hc11135721, hpExp := Block88064.hpExp1135721, ht := by decide },
  { original := ⟨88194, by norm_num⟩, p := 1135721, hp := Block88064.hp1135721, r := 623274, t := 575893, hrt := by decide, hc1 := Block88064.hc11135721, hpExp := Block88064.hpExp1135721, ht := by decide },
  { original := ⟨88195, by norm_num⟩, p := 1135721, hp := Block88064.hp1135721, r := 1053551, t := 182520, hrt := by decide, hc1 := Block88064.hc11135721, hpExp := Block88064.hpExp1135721, ht := by decide },
  { original := ⟨88196, by norm_num⟩, p := 1135733, hp := Block88064.hp1135733, r := 472372, t := 246163, hrt := by decide, hc1 := Block88064.hc11135733, hpExp := Block88064.hpExp1135733, ht := by decide },
  { original := ⟨88197, by norm_num⟩, p := 1135733, hp := Block88064.hp1135733, r := 962783, t := 372462, hrt := by decide, hc1 := Block88064.hc11135733, hpExp := Block88064.hpExp1135733, ht := by decide },
  { original := ⟨88198, by norm_num⟩, p := 1135733, hp := Block88064.hp1135733, r := 1099111, t := 517108, hrt := by decide, hc1 := Block88064.hc11135733, hpExp := Block88064.hpExp1135733, ht := by decide },
  { original := ⟨88199, by norm_num⟩, p := 1135751, hp := Block88064.hp1135751, r := 475822, t := 33438, hrt := by decide, hc1 := Block88064.hc11135751, hpExp := Block88064.hpExp1135751, ht := by decide },
  { original := ⟨88200, by norm_num⟩, p := 1135777, hp := Block88064.hp1135777, r := 756318, t := 801986, hrt := by decide, hc1 := Block88064.hc11135777, hpExp := Block88064.hpExp1135777, ht := by decide },
  { original := ⟨88201, by norm_num⟩, p := 1135859, hp := Block88064.hp1135859, r := 563488, t := 11457, hrt := by decide, hc1 := Block88064.hc11135859, hpExp := Block88064.hpExp1135859, ht := by decide },
  { original := ⟨88202, by norm_num⟩, p := 1135861, hp := Block88064.hp1135861, r := 302455, t := 868810, hrt := by decide, hc1 := Block88064.hc11135861, hpExp := Block88064.hpExp1135861, ht := by decide },
  { original := ⟨88203, by norm_num⟩, p := 1135861, hp := Block88064.hp1135861, r := 521009, t := 668732, hrt := by decide, hc1 := Block88064.hc11135861, hpExp := Block88064.hpExp1135861, ht := by decide },
  { original := ⟨88204, by norm_num⟩, p := 1135861, hp := Block88064.hp1135861, r := 714047, t := 734180, hrt := by decide, hc1 := Block88064.hc11135861, hpExp := Block88064.hpExp1135861, ht := by decide },
  { original := ⟨88205, by norm_num⟩, p := 1135873, hp := Block88064.hp1135873, r := 1081848, t := 931981, hrt := by decide, hc1 := Block88064.hc11135873, hpExp := Block88064.hpExp1135873, ht := by decide },
  { original := ⟨88206, by norm_num⟩, p := 1135879, hp := Block88064.hp1135879, r := 403857, t := 32593, hrt := by decide, hc1 := Block88064.hc11135879, hpExp := Block88064.hpExp1135879, ht := by decide },
  { original := ⟨88207, by norm_num⟩, p := 1135879, hp := Block88064.hp1135879, r := 768570, t := 618264, hrt := by decide, hc1 := Block88064.hc11135879, hpExp := Block88064.hpExp1135879, ht := by decide },
  { original := ⟨88208, by norm_num⟩, p := 1135879, hp := Block88064.hp1135879, r := 909795, t := 485022, hrt := by decide, hc1 := Block88064.hc11135879, hpExp := Block88064.hpExp1135879, ht := by decide },
  { original := ⟨88209, by norm_num⟩, p := 1135891, hp := Block88064.hp1135891, r := 172570, t := 240752, hrt := by decide, hc1 := Block88064.hc11135891, hpExp := Block88064.hpExp1135891, ht := by decide },
  { original := ⟨88210, by norm_num⟩, p := 1135891, hp := Block88064.hp1135891, r := 892679, t := 1008399, hrt := by decide, hc1 := Block88064.hc11135891, hpExp := Block88064.hpExp1135891, ht := by decide },
  { original := ⟨88211, by norm_num⟩, p := 1135891, hp := Block88064.hp1135891, r := 1078982, t := 1022631, hrt := by decide, hc1 := Block88064.hc11135891, hpExp := Block88064.hpExp1135891, ht := by decide },
  { original := ⟨88212, by norm_num⟩, p := 1135903, hp := Block88064.hp1135903, r := 818328, t := 28287, hrt := by decide, hc1 := Block88064.hc11135903, hpExp := Block88064.hpExp1135903, ht := by decide },
  { original := ⟨88213, by norm_num⟩, p := 1135913, hp := Block88064.hp1135913, r := 1108972, t := 809132, hrt := by decide, hc1 := Block88064.hc11135913, hpExp := Block88064.hpExp1135913, ht := by decide },
  { original := ⟨88214, by norm_num⟩, p := 1135919, hp := Block88064.hp1135919, r := 483119, t := 803383, hrt := by decide, hc1 := Block88064.hc11135919, hpExp := Block88064.hpExp1135919, ht := by decide },
  { original := ⟨88215, by norm_num⟩, p := 1135951, hp := Block88064.hp1135951, r := 110223, t := 170847, hrt := by decide, hc1 := Block88064.hc11135951, hpExp := Block88064.hpExp1135951, ht := by decide },
  { original := ⟨88216, by norm_num⟩, p := 1135951, hp := Block88064.hp1135951, r := 769810, t := 567052, hrt := by decide, hc1 := Block88064.hc11135951, hpExp := Block88064.hpExp1135951, ht := by decide },
  { original := ⟨88217, by norm_num⟩, p := 1135951, hp := Block88064.hp1135951, r := 776621, t := 398052, hrt := by decide, hc1 := Block88064.hc11135951, hpExp := Block88064.hpExp1135951, ht := by decide },
  { original := ⟨88218, by norm_num⟩, p := 1135963, hp := Block88064.hp1135963, r := 121559, t := 518315, hrt := by decide, hc1 := Block88064.hc11135963, hpExp := Block88064.hpExp1135963, ht := by decide },
  { original := ⟨88219, by norm_num⟩, p := 1135969, hp := Block88064.hp1135969, r := 831357, t := 960735, hrt := by decide, hc1 := Block88064.hc11135969, hpExp := Block88064.hpExp1135969, ht := by decide },
  { original := ⟨88220, by norm_num⟩, p := 1135997, hp := Block88064.hp1135997, r := 59427, t := 1110693, hrt := by decide, hc1 := Block88064.hc11135997, hpExp := Block88064.hpExp1135997, ht := by decide },
  { original := ⟨88221, by norm_num⟩, p := 1135997, hp := Block88064.hp1135997, r := 306768, t := 570503, hrt := by decide, hc1 := Block88064.hc11135997, hpExp := Block88064.hpExp1135997, ht := by decide },
  { original := ⟨88222, by norm_num⟩, p := 1135997, hp := Block88064.hp1135997, r := 834287, t := 590798, hrt := by decide, hc1 := Block88064.hc11135997, hpExp := Block88064.hpExp1135997, ht := by decide },
  { original := ⟨88223, by norm_num⟩, p := 1136063, hp := Block88064.hp1136063, r := 846800, t := 54186, hrt := by decide, hc1 := Block88064.hc11136063, hpExp := Block88064.hpExp1136063, ht := by decide },
  { original := ⟨88224, by norm_num⟩, p := 1136077, hp := Block88064.hp1136077, r := 110695, t := 871439, hrt := by decide, hc1 := Block88064.hc11136077, hpExp := Block88064.hpExp1136077, ht := by decide },
  { original := ⟨88225, by norm_num⟩, p := 1136081, hp := Block88064.hp1136081, r := 265149, t := 803148, hrt := by decide, hc1 := Block88064.hc11136081, hpExp := Block88064.hpExp1136081, ht := by decide },
  { original := ⟨88226, by norm_num⟩, p := 1136081, hp := Block88064.hp1136081, r := 641839, t := 72344, hrt := by decide, hc1 := Block88064.hc11136081, hpExp := Block88064.hpExp1136081, ht := by decide },
  { original := ⟨88227, by norm_num⟩, p := 1136081, hp := Block88064.hp1136081, r := 938844, t := 260589, hrt := by decide, hc1 := Block88064.hc11136081, hpExp := Block88064.hpExp1136081, ht := by decide },
  { original := ⟨88228, by norm_num⟩, p := 1136089, hp := Block88064.hp1136089, r := 911086, t := 624953, hrt := by decide, hc1 := Block88064.hc11136089, hpExp := Block88064.hpExp1136089, ht := by decide },
  { original := ⟨88229, by norm_num⟩, p := 1136123, hp := Block88064.hp1136123, r := 688705, t := 15291, hrt := by decide, hc1 := Block88064.hc11136123, hpExp := Block88064.hpExp1136123, ht := by decide },
  { original := ⟨88230, by norm_num⟩, p := 1136147, hp := Block88064.hp1136147, r := 504804, t := 401766, hrt := by decide, hc1 := Block88064.hc11136147, hpExp := Block88064.hpExp1136147, ht := by decide },
  { original := ⟨88231, by norm_num⟩, p := 1136153, hp := Block88064.hp1136153, r := 176119, t := 1040119, hrt := by decide, hc1 := Block88064.hc11136153, hpExp := Block88064.hpExp1136153, ht := by decide },
  { original := ⟨88232, by norm_num⟩, p := 1136153, hp := Block88064.hp1136153, r := 824404, t := 235679, hrt := by decide, hc1 := Block88064.hc11136153, hpExp := Block88064.hpExp1136153, ht := by decide },
  { original := ⟨88233, by norm_num⟩, p := 1136153, hp := Block88064.hp1136153, r := 903522, t := 996508, hrt := by decide, hc1 := Block88064.hc11136153, hpExp := Block88064.hpExp1136153, ht := by decide },
  { original := ⟨88234, by norm_num⟩, p := 1136183, hp := Block88064.hp1136183, r := 11748, t := 1045272, hrt := by decide, hc1 := Block88064.hc11136183, hpExp := Block88064.hpExp1136183, ht := by decide },
  { original := ⟨88235, by norm_num⟩, p := 1136203, hp := Block88064.hp1136203, r := 668118, t := 717711, hrt := by decide, hc1 := Block88064.hc11136203, hpExp := Block88064.hpExp1136203, ht := by decide },
  { original := ⟨88236, by norm_num⟩, p := 1136221, hp := Block88064.hp1136221, r := 516938, t := 350565, hrt := by decide, hc1 := Block88064.hc11136221, hpExp := Block88064.hpExp1136221, ht := by decide },
  { original := ⟨88237, by norm_num⟩, p := 1136227, hp := Block88064.hp1136227, r := 737599, t := 416060, hrt := by decide, hc1 := Block88064.hc11136227, hpExp := Block88064.hpExp1136227, ht := by decide },
  { original := ⟨88238, by norm_num⟩, p := 1136231, hp := Block88064.hp1136231, r := 522568, t := 1055027, hrt := by decide, hc1 := Block88064.hc11136231, hpExp := Block88064.hpExp1136231, ht := by decide },
  { original := ⟨88239, by norm_num⟩, p := 1136237, hp := Block88064.hp1136237, r := 502889, t := 58850, hrt := by decide, hc1 := Block88064.hc11136237, hpExp := Block88064.hpExp1136237, ht := by decide },
  { original := ⟨88240, by norm_num⟩, p := 1136287, hp := Block88064.hp1136287, r := 235989, t := 188595, hrt := by decide, hc1 := Block88064.hc11136287, hpExp := Block88064.hpExp1136287, ht := by decide },
  { original := ⟨88241, by norm_num⟩, p := 1136287, hp := Block88064.hp1136287, r := 826959, t := 98712, hrt := by decide, hc1 := Block88064.hc11136287, hpExp := Block88064.hpExp1136287, ht := by decide },
  { original := ⟨88242, by norm_num⟩, p := 1136287, hp := Block88064.hp1136287, r := 981823, t := 848980, hrt := by decide, hc1 := Block88064.hc11136287, hpExp := Block88064.hpExp1136287, ht := by decide },
  { original := ⟨88243, by norm_num⟩, p := 1136299, hp := Block88064.hp1136299, r := 654512, t := 967810, hrt := by decide, hc1 := Block88064.hc11136299, hpExp := Block88064.hpExp1136299, ht := by decide },
  { original := ⟨88244, by norm_num⟩, p := 1136327, hp := Block88064.hp1136327, r := 347823, t := 396445, hrt := by decide, hc1 := Block88064.hc11136327, hpExp := Block88064.hpExp1136327, ht := by decide },
  { original := ⟨88245, by norm_num⟩, p := 1136327, hp := Block88064.hp1136327, r := 432487, t := 208208, hrt := by decide, hc1 := Block88064.hc11136327, hpExp := Block88064.hpExp1136327, ht := by decide },
  { original := ⟨88246, by norm_num⟩, p := 1136327, hp := Block88064.hp1136327, r := 621795, t := 531674, hrt := by decide, hc1 := Block88064.hc11136327, hpExp := Block88064.hpExp1136327, ht := by decide },
  { original := ⟨88247, by norm_num⟩, p := 1136329, hp := Block88064.hp1136329, r := 1056192, t := 677829, hrt := by decide, hc1 := Block88064.hc11136329, hpExp := Block88064.hpExp1136329, ht := by decide },
  { original := ⟨88248, by norm_num⟩, p := 1136363, hp := Block88064.hp1136363, r := 147631, t := 71197, hrt := by decide, hc1 := Block88064.hc11136363, hpExp := Block88064.hpExp1136363, ht := by decide },
  { original := ⟨88249, by norm_num⟩, p := 1136383, hp := Block88064.hp1136383, r := 137626, t := 388606, hrt := by decide, hc1 := Block88064.hc11136383, hpExp := Block88064.hpExp1136383, ht := by decide },
  { original := ⟨88250, by norm_num⟩, p := 1136383, hp := Block88064.hp1136383, r := 320059, t := 787578, hrt := by decide, hc1 := Block88064.hc11136383, hpExp := Block88064.hpExp1136383, ht := by decide },
  { original := ⟨88251, by norm_num⟩, p := 1136383, hp := Block88064.hp1136383, r := 687313, t := 1096582, hrt := by decide, hc1 := Block88064.hc11136383, hpExp := Block88064.hpExp1136383, ht := by decide },
  { original := ⟨88252, by norm_num⟩, p := 1136389, hp := Block88064.hp1136389, r := 86766, t := 362062, hrt := by decide, hc1 := Block88064.hc11136389, hpExp := Block88064.hpExp1136389, ht := by decide },
  { original := ⟨88253, by norm_num⟩, p := 1136393, hp := Block88064.hp1136393, r := 1124582, t := 284447, hrt := by decide, hc1 := Block88064.hc11136393, hpExp := Block88064.hpExp1136393, ht := by decide },
  { original := ⟨88254, by norm_num⟩, p := 1136411, hp := Block88064.hp1136411, r := 518565, t := 433619, hrt := by decide, hc1 := Block88064.hc11136411, hpExp := Block88064.hpExp1136411, ht := by decide },
  { original := ⟨88255, by norm_num⟩, p := 1136417, hp := Block88064.hp1136417, r := 173256, t := 1065782, hrt := by decide, hc1 := Block88064.hc11136417, hpExp := Block88064.hpExp1136417, ht := by decide },
  { original := ⟨88256, by norm_num⟩, p := 1136449, hp := Block88064.hp1136449, r := 454427, t := 255903, hrt := by decide, hc1 := Block88064.hc11136449, hpExp := Block88064.hpExp1136449, ht := by decide },
  { original := ⟨88257, by norm_num⟩, p := 1136461, hp := Block88064.hp1136461, r := 1120075, t := 483992, hrt := by decide, hc1 := Block88064.hc11136461, hpExp := Block88064.hpExp1136461, ht := by decide },
  { original := ⟨88258, by norm_num⟩, p := 1136483, hp := Block88064.hp1136483, r := 393353, t := 626945, hrt := by decide, hc1 := Block88064.hc11136483, hpExp := Block88064.hpExp1136483, ht := by decide },
  { original := ⟨88259, by norm_num⟩, p := 1136557, hp := Block88064.hp1136557, r := 568054, t := 715690, hrt := by decide, hc1 := Block88064.hc11136557, hpExp := Block88064.hpExp1136557, ht := by decide },
  { original := ⟨88260, by norm_num⟩, p := 1136557, hp := Block88064.hp1136557, r := 1013474, t := 530313, hrt := by decide, hc1 := Block88064.hc11136557, hpExp := Block88064.hpExp1136557, ht := by decide },
  { original := ⟨88261, by norm_num⟩, p := 1136557, hp := Block88064.hp1136557, r := 1070992, t := 1027111, hrt := by decide, hc1 := Block88064.hc11136557, hpExp := Block88064.hpExp1136557, ht := by decide },
  { original := ⟨88262, by norm_num⟩, p := 1136579, hp := Block88064.hp1136579, r := 159709, t := 730302, hrt := by decide, hc1 := Block88064.hc11136579, hpExp := Block88064.hpExp1136579, ht := by decide },
  { original := ⟨88263, by norm_num⟩, p := 1136587, hp := Block88064.hp1136587, r := 373690, t := 442025, hrt := by decide, hc1 := Block88064.hc11136587, hpExp := Block88064.hpExp1136587, ht := by decide },
  { original := ⟨88264, by norm_num⟩, p := 1136609, hp := Block88064.hp1136609, r := 1054167, t := 62990, hrt := by decide, hc1 := Block88064.hc11136609, hpExp := Block88064.hpExp1136609, ht := by decide },
  { original := ⟨88265, by norm_num⟩, p := 1136617, hp := Block88064.hp1136617, r := 118468, t := 465237, hrt := by decide, hc1 := Block88064.hc11136617, hpExp := Block88064.hpExp1136617, ht := by decide },
  { original := ⟨88266, by norm_num⟩, p := 1136617, hp := Block88064.hp1136617, r := 201546, t := 340469, hrt := by decide, hc1 := Block88064.hc11136617, hpExp := Block88064.hpExp1136617, ht := by decide },
  { original := ⟨88267, by norm_num⟩, p := 1136617, hp := Block88064.hp1136617, r := 1046271, t := 330911, hrt := by decide, hc1 := Block88064.hc11136617, hpExp := Block88064.hpExp1136617, ht := by decide },
  { original := ⟨88268, by norm_num⟩, p := 1136627, hp := Block88064.hp1136627, r := 56500, t := 414528, hrt := by decide, hc1 := Block88064.hc11136627, hpExp := Block88064.hpExp1136627, ht := by decide },
  { original := ⟨88269, by norm_num⟩, p := 1136627, hp := Block88064.hp1136627, r := 195115, t := 540116, hrt := by decide, hc1 := Block88064.hc11136627, hpExp := Block88064.hpExp1136627, ht := by decide },
  { original := ⟨88270, by norm_num⟩, p := 1136627, hp := Block88064.hp1136627, r := 969015, t := 181983, hrt := by decide, hc1 := Block88064.hc11136627, hpExp := Block88064.hpExp1136627, ht := by decide },
  { original := ⟨88271, by norm_num⟩, p := 1136647, hp := Block88064.hp1136647, r := 536205, t := 918566, hrt := by decide, hc1 := Block88064.hc11136647, hpExp := Block88064.hpExp1136647, ht := by decide },
  { original := ⟨88272, by norm_num⟩, p := 1136659, hp := Block88064.hp1136659, r := 1109691, t := 1026585, hrt := by decide, hc1 := Block88064.hc11136659, hpExp := Block88064.hpExp1136659, ht := by decide },
  { original := ⟨88273, by norm_num⟩, p := 1136717, hp := Block88064.hp1136717, r := 380087, t := 230112, hrt := by decide, hc1 := Block88064.hc11136717, hpExp := Block88064.hpExp1136717, ht := by decide },
  { original := ⟨88274, by norm_num⟩, p := 1136719, hp := Block88064.hp1136719, r := 1101837, t := 423365, hrt := by decide, hc1 := Block88064.hc11136719, hpExp := Block88064.hpExp1136719, ht := by decide },
  { original := ⟨88275, by norm_num⟩, p := 1136741, hp := Block88064.hp1136741, r := 275539, t := 692635, hrt := by decide, hc1 := Block88064.hc11136741, hpExp := Block88064.hpExp1136741, ht := by decide },
  { original := ⟨88276, by norm_num⟩, p := 1136809, hp := Block88064.hp1136809, r := 552337, t := 1119453, hrt := by decide, hc1 := Block88064.hc11136809, hpExp := Block88064.hpExp1136809, ht := by decide },
  { original := ⟨88277, by norm_num⟩, p := 1136813, hp := Block88064.hp1136813, r := 302001, t := 586970, hrt := by decide, hc1 := Block88064.hc11136813, hpExp := Block88064.hpExp1136813, ht := by decide },
  { original := ⟨88278, by norm_num⟩, p := 1136833, hp := Block88064.hp1136833, r := 185449, t := 68379, hrt := by decide, hc1 := Block88064.hc11136833, hpExp := Block88064.hpExp1136833, ht := by decide },
  { original := ⟨88279, by norm_num⟩, p := 1136843, hp := Block88064.hp1136843, r := 395767, t := 423212, hrt := by decide, hc1 := Block88064.hc11136843, hpExp := Block88064.hpExp1136843, ht := by decide },
  { original := ⟨88280, by norm_num⟩, p := 1136869, hp := Block88064.hp1136869, r := 1120744, t := 22475, hrt := by decide, hc1 := Block88064.hc11136869, hpExp := Block88064.hpExp1136869, ht := by decide },
  { original := ⟨88281, by norm_num⟩, p := 1136897, hp := Block88064.hp1136897, r := 589269, t := 459468, hrt := by decide, hc1 := Block88064.hc11136897, hpExp := Block88064.hpExp1136897, ht := by decide },
  { original := ⟨88282, by norm_num⟩, p := 1136917, hp := Block88064.hp1136917, r := 1015326, t := 362128, hrt := by decide, hc1 := Block88064.hc11136917, hpExp := Block88064.hpExp1136917, ht := by decide },
  { original := ⟨88283, by norm_num⟩, p := 1136939, hp := Block88064.hp1136939, r := 1130020, t := 1020925, hrt := by decide, hc1 := Block88064.hc11136939, hpExp := Block88064.hpExp1136939, ht := by decide },
  { original := ⟨88284, by norm_num⟩, p := 1136951, hp := Block88064.hp1136951, r := 163547, t := 701618, hrt := by decide, hc1 := Block88064.hc11136951, hpExp := Block88064.hpExp1136951, ht := by decide },
  { original := ⟨88285, by norm_num⟩, p := 1136951, hp := Block88064.hp1136951, r := 243090, t := 1130251, hrt := by decide, hc1 := Block88064.hc11136951, hpExp := Block88064.hpExp1136951, ht := by decide },
  { original := ⟨88286, by norm_num⟩, p := 1136951, hp := Block88064.hp1136951, r := 880641, t := 442033, hrt := by decide, hc1 := Block88064.hc11136951, hpExp := Block88064.hpExp1136951, ht := by decide },
  { original := ⟨88287, by norm_num⟩, p := 1136969, hp := Block88064.hp1136969, r := 527048, t := 165077, hrt := by decide, hc1 := Block88064.hc11136969, hpExp := Block88064.hpExp1136969, ht := by decide },
  { original := ⟨88288, by norm_num⟩, p := 1136981, hp := Block88064.hp1136981, r := 738498, t := 314016, hrt := by decide, hc1 := Block88064.hc11136981, hpExp := Block88064.hpExp1136981, ht := by decide },
  { original := ⟨88289, by norm_num⟩, p := 1136983, hp := Block88064.hp1136983, r := 26183, t := 153442, hrt := by decide, hc1 := Block88064.hc11136983, hpExp := Block88064.hpExp1136983, ht := by decide },
  { original := ⟨88290, by norm_num⟩, p := 1136983, hp := Block88064.hp1136983, r := 89023, t := 762577, hrt := by decide, hc1 := Block88064.hc11136983, hpExp := Block88064.hpExp1136983, ht := by decide },
  { original := ⟨88291, by norm_num⟩, p := 1136983, hp := Block88064.hp1136983, r := 995749, t := 220964, hrt := by decide, hc1 := Block88064.hc11136983, hpExp := Block88064.hpExp1136983, ht := by decide },
  { original := ⟨88292, by norm_num⟩, p := 1137029, hp := Block88064.hp1137029, r := 475536, t := 702641, hrt := by decide, hc1 := Block88064.hc11137029, hpExp := Block88064.hpExp1137029, ht := by decide },
  { original := ⟨88293, by norm_num⟩, p := 1137109, hp := Block88064.hp1137109, r := 195497, t := 565104, hrt := by decide, hc1 := Block88064.hc11137109, hpExp := Block88064.hpExp1137109, ht := by decide },
  { original := ⟨88294, by norm_num⟩, p := 1137109, hp := Block88064.hp1137109, r := 919786, t := 1098796, hrt := by decide, hc1 := Block88064.hc11137109, hpExp := Block88064.hpExp1137109, ht := by decide },
  { original := ⟨88295, by norm_num⟩, p := 1137109, hp := Block88064.hp1137109, r := 960598, t := 610318, hrt := by decide, hc1 := Block88064.hc11137109, hpExp := Block88064.hpExp1137109, ht := by decide },
  { original := ⟨88296, by norm_num⟩, p := 1137137, hp := Block88064.hp1137137, r := 874774, t := 1129976, hrt := by decide, hc1 := Block88064.hc11137137, hpExp := Block88064.hpExp1137137, ht := by decide },
  { original := ⟨88297, by norm_num⟩, p := 1137139, hp := Block88064.hp1137139, r := 1097803, t := 307873, hrt := by decide, hc1 := Block88064.hc11137139, hpExp := Block88064.hpExp1137139, ht := by decide },
  { original := ⟨88298, by norm_num⟩, p := 1137163, hp := Block88064.hp1137163, r := 882048, t := 758398, hrt := by decide, hc1 := Block88064.hc11137163, hpExp := Block88064.hpExp1137163, ht := by decide },
  { original := ⟨88299, by norm_num⟩, p := 1137203, hp := Block88064.hp1137203, r := 5981, t := 924056, hrt := by decide, hc1 := Block88064.hc11137203, hpExp := Block88064.hpExp1137203, ht := by decide },
  { original := ⟨88300, by norm_num⟩, p := 1137209, hp := Block88064.hp1137209, r := 196192, t := 402975, hrt := by decide, hc1 := Block88064.hc11137209, hpExp := Block88064.hpExp1137209, ht := by decide },
  { original := ⟨88301, by norm_num⟩, p := 1137263, hp := Block88064.hp1137263, r := 51903, t := 810985, hrt := by decide, hc1 := Block88064.hc11137263, hpExp := Block88064.hpExp1137263, ht := by decide },
  { original := ⟨88302, by norm_num⟩, p := 1137271, hp := Block88064.hp1137271, r := 693917, t := 172211, hrt := by decide, hc1 := Block88064.hc11137271, hpExp := Block88064.hpExp1137271, ht := by decide },
  { original := ⟨88303, by norm_num⟩, p := 1137313, hp := Block88064.hp1137313, r := 504261, t := 150360, hrt := by decide, hc1 := Block88064.hc11137313, hpExp := Block88064.hpExp1137313, ht := by decide },
  { original := ⟨88304, by norm_num⟩, p := 1137329, hp := Block88064.hp1137329, r := 509744, t := 922138, hrt := by decide, hc1 := Block88064.hc11137329, hpExp := Block88064.hpExp1137329, ht := by decide },
  { original := ⟨88305, by norm_num⟩, p := 1137337, hp := Block88064.hp1137337, r := 81820, t := 438226, hrt := by decide, hc1 := Block88064.hc11137337, hpExp := Block88064.hpExp1137337, ht := by decide },
  { original := ⟨88306, by norm_num⟩, p := 1137341, hp := Block88064.hp1137341, r := 264270, t := 76251, hrt := by decide, hc1 := Block88064.hc11137341, hpExp := Block88064.hpExp1137341, ht := by decide },
  { original := ⟨88307, by norm_num⟩, p := 1137407, hp := Block88064.hp1137407, r := 125879, t := 729083, hrt := by decide, hc1 := Block88064.hc11137407, hpExp := Block88064.hpExp1137407, ht := by decide },
  { original := ⟨88308, by norm_num⟩, p := 1137427, hp := Block88064.hp1137427, r := 741422, t := 574205, hrt := by decide, hc1 := Block88064.hc11137427, hpExp := Block88064.hpExp1137427, ht := by decide },
  { original := ⟨88309, by norm_num⟩, p := 1137439, hp := Block88064.hp1137439, r := 752467, t := 212515, hrt := by decide, hc1 := Block88064.hc11137439, hpExp := Block88064.hpExp1137439, ht := by decide },
  { original := ⟨88310, by norm_num⟩, p := 1137503, hp := Block88064.hp1137503, r := 362571, t := 1029754, hrt := by decide, hc1 := Block88064.hc11137503, hpExp := Block88064.hpExp1137503, ht := by decide },
  { original := ⟨88311, by norm_num⟩, p := 1137527, hp := Block88064.hp1137527, r := 10000, t := 643301, hrt := by decide, hc1 := Block88064.hc11137527, hpExp := Block88064.hpExp1137527, ht := by decide },
  { original := ⟨88312, by norm_num⟩, p := 1137527, hp := Block88064.hp1137527, r := 924011, t := 863746, hrt := by decide, hc1 := Block88064.hc11137527, hpExp := Block88064.hpExp1137527, ht := by decide },
  { original := ⟨88313, by norm_num⟩, p := 1137527, hp := Block88064.hp1137527, r := 976335, t := 768007, hrt := by decide, hc1 := Block88064.hc11137527, hpExp := Block88064.hpExp1137527, ht := by decide },
  { original := ⟨88314, by norm_num⟩, p := 1137547, hp := Block88064.hp1137547, r := 884608, t := 804252, hrt := by decide, hc1 := Block88064.hc11137547, hpExp := Block88064.hpExp1137547, ht := by decide },
  { original := ⟨88315, by norm_num⟩, p := 1137613, hp := Block88064.hp1137613, r := 165567, t := 554709, hrt := by decide, hc1 := Block88064.hc11137613, hpExp := Block88064.hpExp1137613, ht := by decide },
  { original := ⟨88316, by norm_num⟩, p := 1137613, hp := Block88064.hp1137613, r := 415103, t := 954132, hrt := by decide, hc1 := Block88064.hc11137613, hpExp := Block88064.hpExp1137613, ht := by decide },
  { original := ⟨88317, by norm_num⟩, p := 1137613, hp := Block88064.hp1137613, r := 1040565, t := 766385, hrt := by decide, hc1 := Block88064.hc11137613, hpExp := Block88064.hpExp1137613, ht := by decide },
  { original := ⟨88318, by norm_num⟩, p := 1137629, hp := Block88064.hp1137629, r := 502708, t := 645441, hrt := by decide, hc1 := Block88064.hc11137629, hpExp := Block88064.hpExp1137629, ht := by decide },
  { original := ⟨88319, by norm_num⟩, p := 1137659, hp := Block88064.hp1137659, r := 925106, t := 934409, hrt := by decide, hc1 := Block88064.hc11137659, hpExp := Block88064.hpExp1137659, ht := by decide },
  { original := ⟨88320, by norm_num⟩, p := 1137677, hp := Block88064.hp1137677, r := 725498, t := 1016122, hrt := by decide, hc1 := Block88064.hc11137677, hpExp := Block88064.hpExp1137677, ht := by decide },
  { original := ⟨88321, by norm_num⟩, p := 1137707, hp := Block88064.hp1137707, r := 725286, t := 813578, hrt := by decide, hc1 := Block88064.hc11137707, hpExp := Block88064.hpExp1137707, ht := by decide },
  { original := ⟨88322, by norm_num⟩, p := 1137707, hp := Block88064.hp1137707, r := 817821, t := 69096, hrt := by decide, hc1 := Block88064.hc11137707, hpExp := Block88064.hpExp1137707, ht := by decide },
  { original := ⟨88323, by norm_num⟩, p := 1137707, hp := Block88064.hp1137707, r := 989864, t := 255033, hrt := by decide, hc1 := Block88064.hc11137707, hpExp := Block88064.hpExp1137707, ht := by decide },
  { original := ⟨88324, by norm_num⟩, p := 1137733, hp := Block88064.hp1137733, r := 282731, t := 1041846, hrt := by decide, hc1 := Block88064.hc11137733, hpExp := Block88064.hpExp1137733, ht := by decide },
  { original := ⟨88325, by norm_num⟩, p := 1137733, hp := Block88064.hp1137733, r := 555064, t := 639445, hrt := by decide, hc1 := Block88064.hc11137733, hpExp := Block88064.hpExp1137733, ht := by decide },
  { original := ⟨88326, by norm_num⟩, p := 1137733, hp := Block88064.hp1137733, r := 789065, t := 594175, hrt := by decide, hc1 := Block88064.hc11137733, hpExp := Block88064.hpExp1137733, ht := by decide },
  { original := ⟨88327, by norm_num⟩, p := 1137743, hp := Block88064.hp1137743, r := 140663, t := 823808, hrt := by decide, hc1 := Block88064.hc11137743, hpExp := Block88064.hpExp1137743, ht := by decide },
  { original := ⟨88328, by norm_num⟩, p := 1137743, hp := Block88064.hp1137743, r := 186297, t := 531819, hrt := by decide, hc1 := Block88064.hc11137743, hpExp := Block88064.hpExp1137743, ht := by decide },
  { original := ⟨88329, by norm_num⟩, p := 1137743, hp := Block88064.hp1137743, r := 400080, t := 919859, hrt := by decide, hc1 := Block88064.hc11137743, hpExp := Block88064.hpExp1137743, ht := by decide },
  { original := ⟨88330, by norm_num⟩, p := 1137767, hp := Block88064.hp1137767, r := 621790, t := 1008123, hrt := by decide, hc1 := Block88064.hc11137767, hpExp := Block88064.hpExp1137767, ht := by decide },
  { original := ⟨88331, by norm_num⟩, p := 1137781, hp := Block88064.hp1137781, r := 744369, t := 831492, hrt := by decide, hc1 := Block88064.hc11137781, hpExp := Block88064.hpExp1137781, ht := by decide },
  { original := ⟨88332, by norm_num⟩, p := 1137803, hp := Block88064.hp1137803, r := 461579, t := 1011707, hrt := by decide, hc1 := Block88064.hc11137803, hpExp := Block88064.hpExp1137803, ht := by decide },
  { original := ⟨88333, by norm_num⟩, p := 1137809, hp := Block88064.hp1137809, r := 1015873, t := 708110, hrt := by decide, hc1 := Block88064.hc11137809, hpExp := Block88064.hpExp1137809, ht := by decide },
  { original := ⟨88334, by norm_num⟩, p := 1137811, hp := Block88064.hp1137811, r := 249327, t := 778358, hrt := by decide, hc1 := Block88064.hc11137811, hpExp := Block88064.hpExp1137811, ht := by decide },
  { original := ⟨88335, by norm_num⟩, p := 1137817, hp := Block88064.hp1137817, r := 774534, t := 275383, hrt := by decide, hc1 := Block88064.hc11137817, hpExp := Block88064.hpExp1137817, ht := by decide },
  { original := ⟨88336, by norm_num⟩, p := 1137859, hp := Block88064.hp1137859, r := 391608, t := 189274, hrt := by decide, hc1 := Block88064.hc11137859, hpExp := Block88064.hpExp1137859, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime88064 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert88064 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert88064_original : CertSeq 88064 cert88064 := by intro i; fin_cases i <;> rfl

theorem cert88064_rawRoot (i : Fin 256) : rawEval (cert88064 i).p (cert88064 i).r = 0 := by
  exact cert_rawRoot (cert88064 i)

@[simp] theorem prime88064_absNorm (i : Fin 256) :
    (prime88064 i).asIdeal.absNorm = (cert88064 i).p := by
  simp [prime88064]

@[simp] theorem prime88064_inertiaDeg (i : Fin 256) :
    (prime88064 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime88064]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert88064_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert88064_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88064_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime88064_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
