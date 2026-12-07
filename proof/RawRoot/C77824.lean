import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block77824
theorem hp991127 : Nat.Prime 991127 := by norm_num
theorem hc1991127 : (K28Cubic.c1 : ZMod 991127) ≠ 0 := by decide
theorem hpExp991127 : ¬ 991127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991129 : Nat.Prime 991129 := by norm_num
theorem hc1991129 : (K28Cubic.c1 : ZMod 991129) ≠ 0 := by decide
theorem hpExp991129 : ¬ 991129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991147 : Nat.Prime 991147 := by norm_num
theorem hc1991147 : (K28Cubic.c1 : ZMod 991147) ≠ 0 := by decide
theorem hpExp991147 : ¬ 991147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991181 : Nat.Prime 991181 := by norm_num
theorem hc1991181 : (K28Cubic.c1 : ZMod 991181) ≠ 0 := by decide
theorem hpExp991181 : ¬ 991181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991187 : Nat.Prime 991187 := by norm_num
theorem hc1991187 : (K28Cubic.c1 : ZMod 991187) ≠ 0 := by decide
theorem hpExp991187 : ¬ 991187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991223 : Nat.Prime 991223 := by norm_num
theorem hc1991223 : (K28Cubic.c1 : ZMod 991223) ≠ 0 := by decide
theorem hpExp991223 : ¬ 991223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991229 : Nat.Prime 991229 := by norm_num
theorem hc1991229 : (K28Cubic.c1 : ZMod 991229) ≠ 0 := by decide
theorem hpExp991229 : ¬ 991229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991261 : Nat.Prime 991261 := by norm_num
theorem hc1991261 : (K28Cubic.c1 : ZMod 991261) ≠ 0 := by decide
theorem hpExp991261 : ¬ 991261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991313 : Nat.Prime 991313 := by norm_num
theorem hc1991313 : (K28Cubic.c1 : ZMod 991313) ≠ 0 := by decide
theorem hpExp991313 : ¬ 991313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991327 : Nat.Prime 991327 := by norm_num
theorem hc1991327 : (K28Cubic.c1 : ZMod 991327) ≠ 0 := by decide
theorem hpExp991327 : ¬ 991327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991343 : Nat.Prime 991343 := by norm_num
theorem hc1991343 : (K28Cubic.c1 : ZMod 991343) ≠ 0 := by decide
theorem hpExp991343 : ¬ 991343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991387 : Nat.Prime 991387 := by norm_num
theorem hc1991387 : (K28Cubic.c1 : ZMod 991387) ≠ 0 := by decide
theorem hpExp991387 : ¬ 991387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991409 : Nat.Prime 991409 := by norm_num
theorem hc1991409 : (K28Cubic.c1 : ZMod 991409) ≠ 0 := by decide
theorem hpExp991409 : ¬ 991409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991429 : Nat.Prime 991429 := by norm_num
theorem hc1991429 : (K28Cubic.c1 : ZMod 991429) ≠ 0 := by decide
theorem hpExp991429 : ¬ 991429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991447 : Nat.Prime 991447 := by norm_num
theorem hc1991447 : (K28Cubic.c1 : ZMod 991447) ≠ 0 := by decide
theorem hpExp991447 : ¬ 991447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991453 : Nat.Prime 991453 := by norm_num
theorem hc1991453 : (K28Cubic.c1 : ZMod 991453) ≠ 0 := by decide
theorem hpExp991453 : ¬ 991453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991493 : Nat.Prime 991493 := by norm_num
theorem hc1991493 : (K28Cubic.c1 : ZMod 991493) ≠ 0 := by decide
theorem hpExp991493 : ¬ 991493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991499 : Nat.Prime 991499 := by norm_num
theorem hc1991499 : (K28Cubic.c1 : ZMod 991499) ≠ 0 := by decide
theorem hpExp991499 : ¬ 991499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991511 : Nat.Prime 991511 := by norm_num
theorem hc1991511 : (K28Cubic.c1 : ZMod 991511) ≠ 0 := by decide
theorem hpExp991511 : ¬ 991511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991547 : Nat.Prime 991547 := by norm_num
theorem hc1991547 : (K28Cubic.c1 : ZMod 991547) ≠ 0 := by decide
theorem hpExp991547 : ¬ 991547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991567 : Nat.Prime 991567 := by norm_num
theorem hc1991567 : (K28Cubic.c1 : ZMod 991567) ≠ 0 := by decide
theorem hpExp991567 : ¬ 991567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991579 : Nat.Prime 991579 := by norm_num
theorem hc1991579 : (K28Cubic.c1 : ZMod 991579) ≠ 0 := by decide
theorem hpExp991579 : ¬ 991579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991603 : Nat.Prime 991603 := by norm_num
theorem hc1991603 : (K28Cubic.c1 : ZMod 991603) ≠ 0 := by decide
theorem hpExp991603 : ¬ 991603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991633 : Nat.Prime 991633 := by norm_num
theorem hc1991633 : (K28Cubic.c1 : ZMod 991633) ≠ 0 := by decide
theorem hpExp991633 : ¬ 991633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991643 : Nat.Prime 991643 := by norm_num
theorem hc1991643 : (K28Cubic.c1 : ZMod 991643) ≠ 0 := by decide
theorem hpExp991643 : ¬ 991643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991651 : Nat.Prime 991651 := by norm_num
theorem hc1991651 : (K28Cubic.c1 : ZMod 991651) ≠ 0 := by decide
theorem hpExp991651 : ¬ 991651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991693 : Nat.Prime 991693 := by norm_num
theorem hc1991693 : (K28Cubic.c1 : ZMod 991693) ≠ 0 := by decide
theorem hpExp991693 : ¬ 991693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991703 : Nat.Prime 991703 := by norm_num
theorem hc1991703 : (K28Cubic.c1 : ZMod 991703) ≠ 0 := by decide
theorem hpExp991703 : ¬ 991703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991717 : Nat.Prime 991717 := by norm_num
theorem hc1991717 : (K28Cubic.c1 : ZMod 991717) ≠ 0 := by decide
theorem hpExp991717 : ¬ 991717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991733 : Nat.Prime 991733 := by norm_num
theorem hc1991733 : (K28Cubic.c1 : ZMod 991733) ≠ 0 := by decide
theorem hpExp991733 : ¬ 991733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991777 : Nat.Prime 991777 := by norm_num
theorem hc1991777 : (K28Cubic.c1 : ZMod 991777) ≠ 0 := by decide
theorem hpExp991777 : ¬ 991777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991811 : Nat.Prime 991811 := by norm_num
theorem hc1991811 : (K28Cubic.c1 : ZMod 991811) ≠ 0 := by decide
theorem hpExp991811 : ¬ 991811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991867 : Nat.Prime 991867 := by norm_num
theorem hc1991867 : (K28Cubic.c1 : ZMod 991867) ≠ 0 := by decide
theorem hpExp991867 : ¬ 991867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991871 : Nat.Prime 991871 := by norm_num
theorem hc1991871 : (K28Cubic.c1 : ZMod 991871) ≠ 0 := by decide
theorem hpExp991871 : ¬ 991871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991873 : Nat.Prime 991873 := by norm_num
theorem hc1991873 : (K28Cubic.c1 : ZMod 991873) ≠ 0 := by decide
theorem hpExp991873 : ¬ 991873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991883 : Nat.Prime 991883 := by norm_num
theorem hc1991883 : (K28Cubic.c1 : ZMod 991883) ≠ 0 := by decide
theorem hpExp991883 : ¬ 991883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991927 : Nat.Prime 991927 := by norm_num
theorem hc1991927 : (K28Cubic.c1 : ZMod 991927) ≠ 0 := by decide
theorem hpExp991927 : ¬ 991927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991951 : Nat.Prime 991951 := by norm_num
theorem hc1991951 : (K28Cubic.c1 : ZMod 991951) ≠ 0 := by decide
theorem hpExp991951 : ¬ 991951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991957 : Nat.Prime 991957 := by norm_num
theorem hc1991957 : (K28Cubic.c1 : ZMod 991957) ≠ 0 := by decide
theorem hpExp991957 : ¬ 991957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991961 : Nat.Prime 991961 := by norm_num
theorem hc1991961 : (K28Cubic.c1 : ZMod 991961) ≠ 0 := by decide
theorem hpExp991961 : ¬ 991961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991973 : Nat.Prime 991973 := by norm_num
theorem hc1991973 : (K28Cubic.c1 : ZMod 991973) ≠ 0 := by decide
theorem hpExp991973 : ¬ 991973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991979 : Nat.Prime 991979 := by norm_num
theorem hc1991979 : (K28Cubic.c1 : ZMod 991979) ≠ 0 := by decide
theorem hpExp991979 : ¬ 991979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991987 : Nat.Prime 991987 := by norm_num
theorem hc1991987 : (K28Cubic.c1 : ZMod 991987) ≠ 0 := by decide
theorem hpExp991987 : ¬ 991987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991999 : Nat.Prime 991999 := by norm_num
theorem hc1991999 : (K28Cubic.c1 : ZMod 991999) ≠ 0 := by decide
theorem hpExp991999 : ¬ 991999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992011 : Nat.Prime 992011 := by norm_num
theorem hc1992011 : (K28Cubic.c1 : ZMod 992011) ≠ 0 := by decide
theorem hpExp992011 : ¬ 992011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992087 : Nat.Prime 992087 := by norm_num
theorem hc1992087 : (K28Cubic.c1 : ZMod 992087) ≠ 0 := by decide
theorem hpExp992087 : ¬ 992087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992113 : Nat.Prime 992113 := by norm_num
theorem hc1992113 : (K28Cubic.c1 : ZMod 992113) ≠ 0 := by decide
theorem hpExp992113 : ¬ 992113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992141 : Nat.Prime 992141 := by norm_num
theorem hc1992141 : (K28Cubic.c1 : ZMod 992141) ≠ 0 := by decide
theorem hpExp992141 : ¬ 992141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992153 : Nat.Prime 992153 := by norm_num
theorem hc1992153 : (K28Cubic.c1 : ZMod 992153) ≠ 0 := by decide
theorem hpExp992153 : ¬ 992153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992179 : Nat.Prime 992179 := by norm_num
theorem hc1992179 : (K28Cubic.c1 : ZMod 992179) ≠ 0 := by decide
theorem hpExp992179 : ¬ 992179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992219 : Nat.Prime 992219 := by norm_num
theorem hc1992219 : (K28Cubic.c1 : ZMod 992219) ≠ 0 := by decide
theorem hpExp992219 : ¬ 992219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992231 : Nat.Prime 992231 := by norm_num
theorem hc1992231 : (K28Cubic.c1 : ZMod 992231) ≠ 0 := by decide
theorem hpExp992231 : ¬ 992231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992249 : Nat.Prime 992249 := by norm_num
theorem hc1992249 : (K28Cubic.c1 : ZMod 992249) ≠ 0 := by decide
theorem hpExp992249 : ¬ 992249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992263 : Nat.Prime 992263 := by norm_num
theorem hc1992263 : (K28Cubic.c1 : ZMod 992263) ≠ 0 := by decide
theorem hpExp992263 : ¬ 992263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992309 : Nat.Prime 992309 := by norm_num
theorem hc1992309 : (K28Cubic.c1 : ZMod 992309) ≠ 0 := by decide
theorem hpExp992309 : ¬ 992309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992357 : Nat.Prime 992357 := by norm_num
theorem hc1992357 : (K28Cubic.c1 : ZMod 992357) ≠ 0 := by decide
theorem hpExp992357 : ¬ 992357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992363 : Nat.Prime 992363 := by norm_num
theorem hc1992363 : (K28Cubic.c1 : ZMod 992363) ≠ 0 := by decide
theorem hpExp992363 : ¬ 992363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992371 : Nat.Prime 992371 := by norm_num
theorem hc1992371 : (K28Cubic.c1 : ZMod 992371) ≠ 0 := by decide
theorem hpExp992371 : ¬ 992371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992393 : Nat.Prime 992393 := by norm_num
theorem hc1992393 : (K28Cubic.c1 : ZMod 992393) ≠ 0 := by decide
theorem hpExp992393 : ¬ 992393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992417 : Nat.Prime 992417 := by norm_num
theorem hc1992417 : (K28Cubic.c1 : ZMod 992417) ≠ 0 := by decide
theorem hpExp992417 : ¬ 992417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992429 : Nat.Prime 992429 := by norm_num
theorem hc1992429 : (K28Cubic.c1 : ZMod 992429) ≠ 0 := by decide
theorem hpExp992429 : ¬ 992429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992437 : Nat.Prime 992437 := by norm_num
theorem hc1992437 : (K28Cubic.c1 : ZMod 992437) ≠ 0 := by decide
theorem hpExp992437 : ¬ 992437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992441 : Nat.Prime 992441 := by norm_num
theorem hc1992441 : (K28Cubic.c1 : ZMod 992441) ≠ 0 := by decide
theorem hpExp992441 : ¬ 992441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992461 : Nat.Prime 992461 := by norm_num
theorem hc1992461 : (K28Cubic.c1 : ZMod 992461) ≠ 0 := by decide
theorem hpExp992461 : ¬ 992461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992521 : Nat.Prime 992521 := by norm_num
theorem hc1992521 : (K28Cubic.c1 : ZMod 992521) ≠ 0 := by decide
theorem hpExp992521 : ¬ 992521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992539 : Nat.Prime 992539 := by norm_num
theorem hc1992539 : (K28Cubic.c1 : ZMod 992539) ≠ 0 := by decide
theorem hpExp992539 : ¬ 992539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992549 : Nat.Prime 992549 := by norm_num
theorem hc1992549 : (K28Cubic.c1 : ZMod 992549) ≠ 0 := by decide
theorem hpExp992549 : ¬ 992549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992561 : Nat.Prime 992561 := by norm_num
theorem hc1992561 : (K28Cubic.c1 : ZMod 992561) ≠ 0 := by decide
theorem hpExp992561 : ¬ 992561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992623 : Nat.Prime 992623 := by norm_num
theorem hc1992623 : (K28Cubic.c1 : ZMod 992623) ≠ 0 := by decide
theorem hpExp992623 : ¬ 992623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992659 : Nat.Prime 992659 := by norm_num
theorem hc1992659 : (K28Cubic.c1 : ZMod 992659) ≠ 0 := by decide
theorem hpExp992659 : ¬ 992659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992701 : Nat.Prime 992701 := by norm_num
theorem hc1992701 : (K28Cubic.c1 : ZMod 992701) ≠ 0 := by decide
theorem hpExp992701 : ¬ 992701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992707 : Nat.Prime 992707 := by norm_num
theorem hc1992707 : (K28Cubic.c1 : ZMod 992707) ≠ 0 := by decide
theorem hpExp992707 : ¬ 992707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992723 : Nat.Prime 992723 := by norm_num
theorem hc1992723 : (K28Cubic.c1 : ZMod 992723) ≠ 0 := by decide
theorem hpExp992723 : ¬ 992723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992777 : Nat.Prime 992777 := by norm_num
theorem hc1992777 : (K28Cubic.c1 : ZMod 992777) ≠ 0 := by decide
theorem hpExp992777 : ¬ 992777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992819 : Nat.Prime 992819 := by norm_num
theorem hc1992819 : (K28Cubic.c1 : ZMod 992819) ≠ 0 := by decide
theorem hpExp992819 : ¬ 992819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992843 : Nat.Prime 992843 := by norm_num
theorem hc1992843 : (K28Cubic.c1 : ZMod 992843) ≠ 0 := by decide
theorem hpExp992843 : ¬ 992843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992863 : Nat.Prime 992863 := by norm_num
theorem hc1992863 : (K28Cubic.c1 : ZMod 992863) ≠ 0 := by decide
theorem hpExp992863 : ¬ 992863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992867 : Nat.Prime 992867 := by norm_num
theorem hc1992867 : (K28Cubic.c1 : ZMod 992867) ≠ 0 := by decide
theorem hpExp992867 : ¬ 992867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992891 : Nat.Prime 992891 := by norm_num
theorem hc1992891 : (K28Cubic.c1 : ZMod 992891) ≠ 0 := by decide
theorem hpExp992891 : ¬ 992891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992903 : Nat.Prime 992903 := by norm_num
theorem hc1992903 : (K28Cubic.c1 : ZMod 992903) ≠ 0 := by decide
theorem hpExp992903 : ¬ 992903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992917 : Nat.Prime 992917 := by norm_num
theorem hc1992917 : (K28Cubic.c1 : ZMod 992917) ≠ 0 := by decide
theorem hpExp992917 : ¬ 992917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992941 : Nat.Prime 992941 := by norm_num
theorem hc1992941 : (K28Cubic.c1 : ZMod 992941) ≠ 0 := by decide
theorem hpExp992941 : ¬ 992941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp992963 : Nat.Prime 992963 := by norm_num
theorem hc1992963 : (K28Cubic.c1 : ZMod 992963) ≠ 0 := by decide
theorem hpExp992963 : ¬ 992963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 992963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993011 : Nat.Prime 993011 := by norm_num
theorem hc1993011 : (K28Cubic.c1 : ZMod 993011) ≠ 0 := by decide
theorem hpExp993011 : ¬ 993011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993049 : Nat.Prime 993049 := by norm_num
theorem hc1993049 : (K28Cubic.c1 : ZMod 993049) ≠ 0 := by decide
theorem hpExp993049 : ¬ 993049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993103 : Nat.Prime 993103 := by norm_num
theorem hc1993103 : (K28Cubic.c1 : ZMod 993103) ≠ 0 := by decide
theorem hpExp993103 : ¬ 993103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993107 : Nat.Prime 993107 := by norm_num
theorem hc1993107 : (K28Cubic.c1 : ZMod 993107) ≠ 0 := by decide
theorem hpExp993107 : ¬ 993107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993169 : Nat.Prime 993169 := by norm_num
theorem hc1993169 : (K28Cubic.c1 : ZMod 993169) ≠ 0 := by decide
theorem hpExp993169 : ¬ 993169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993197 : Nat.Prime 993197 := by norm_num
theorem hc1993197 : (K28Cubic.c1 : ZMod 993197) ≠ 0 := by decide
theorem hpExp993197 : ¬ 993197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993199 : Nat.Prime 993199 := by norm_num
theorem hc1993199 : (K28Cubic.c1 : ZMod 993199) ≠ 0 := by decide
theorem hpExp993199 : ¬ 993199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993203 : Nat.Prime 993203 := by norm_num
theorem hc1993203 : (K28Cubic.c1 : ZMod 993203) ≠ 0 := by decide
theorem hpExp993203 : ¬ 993203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993217 : Nat.Prime 993217 := by norm_num
theorem hc1993217 : (K28Cubic.c1 : ZMod 993217) ≠ 0 := by decide
theorem hpExp993217 : ¬ 993217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993233 : Nat.Prime 993233 := by norm_num
theorem hc1993233 : (K28Cubic.c1 : ZMod 993233) ≠ 0 := by decide
theorem hpExp993233 : ¬ 993233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993241 : Nat.Prime 993241 := by norm_num
theorem hc1993241 : (K28Cubic.c1 : ZMod 993241) ≠ 0 := by decide
theorem hpExp993241 : ¬ 993241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993247 : Nat.Prime 993247 := by norm_num
theorem hc1993247 : (K28Cubic.c1 : ZMod 993247) ≠ 0 := by decide
theorem hpExp993247 : ¬ 993247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993283 : Nat.Prime 993283 := by norm_num
theorem hc1993283 : (K28Cubic.c1 : ZMod 993283) ≠ 0 := by decide
theorem hpExp993283 : ¬ 993283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993319 : Nat.Prime 993319 := by norm_num
theorem hc1993319 : (K28Cubic.c1 : ZMod 993319) ≠ 0 := by decide
theorem hpExp993319 : ¬ 993319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993323 : Nat.Prime 993323 := by norm_num
theorem hc1993323 : (K28Cubic.c1 : ZMod 993323) ≠ 0 := by decide
theorem hpExp993323 : ¬ 993323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993341 : Nat.Prime 993341 := by norm_num
theorem hc1993341 : (K28Cubic.c1 : ZMod 993341) ≠ 0 := by decide
theorem hpExp993341 : ¬ 993341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993367 : Nat.Prime 993367 := by norm_num
theorem hc1993367 : (K28Cubic.c1 : ZMod 993367) ≠ 0 := by decide
theorem hpExp993367 : ¬ 993367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993397 : Nat.Prime 993397 := by norm_num
theorem hc1993397 : (K28Cubic.c1 : ZMod 993397) ≠ 0 := by decide
theorem hpExp993397 : ¬ 993397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993401 : Nat.Prime 993401 := by norm_num
theorem hc1993401 : (K28Cubic.c1 : ZMod 993401) ≠ 0 := by decide
theorem hpExp993401 : ¬ 993401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993407 : Nat.Prime 993407 := by norm_num
theorem hc1993407 : (K28Cubic.c1 : ZMod 993407) ≠ 0 := by decide
theorem hpExp993407 : ¬ 993407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993431 : Nat.Prime 993431 := by norm_num
theorem hc1993431 : (K28Cubic.c1 : ZMod 993431) ≠ 0 := by decide
theorem hpExp993431 : ¬ 993431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993437 : Nat.Prime 993437 := by norm_num
theorem hc1993437 : (K28Cubic.c1 : ZMod 993437) ≠ 0 := by decide
theorem hpExp993437 : ¬ 993437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993451 : Nat.Prime 993451 := by norm_num
theorem hc1993451 : (K28Cubic.c1 : ZMod 993451) ≠ 0 := by decide
theorem hpExp993451 : ¬ 993451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993467 : Nat.Prime 993467 := by norm_num
theorem hc1993467 : (K28Cubic.c1 : ZMod 993467) ≠ 0 := by decide
theorem hpExp993467 : ¬ 993467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993479 : Nat.Prime 993479 := by norm_num
theorem hc1993479 : (K28Cubic.c1 : ZMod 993479) ≠ 0 := by decide
theorem hpExp993479 : ¬ 993479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993481 : Nat.Prime 993481 := by norm_num
theorem hc1993481 : (K28Cubic.c1 : ZMod 993481) ≠ 0 := by decide
theorem hpExp993481 : ¬ 993481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993493 : Nat.Prime 993493 := by norm_num
theorem hc1993493 : (K28Cubic.c1 : ZMod 993493) ≠ 0 := by decide
theorem hpExp993493 : ¬ 993493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993527 : Nat.Prime 993527 := by norm_num
theorem hc1993527 : (K28Cubic.c1 : ZMod 993527) ≠ 0 := by decide
theorem hpExp993527 : ¬ 993527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993541 : Nat.Prime 993541 := by norm_num
theorem hc1993541 : (K28Cubic.c1 : ZMod 993541) ≠ 0 := by decide
theorem hpExp993541 : ¬ 993541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993557 : Nat.Prime 993557 := by norm_num
theorem hc1993557 : (K28Cubic.c1 : ZMod 993557) ≠ 0 := by decide
theorem hpExp993557 : ¬ 993557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993589 : Nat.Prime 993589 := by norm_num
theorem hc1993589 : (K28Cubic.c1 : ZMod 993589) ≠ 0 := by decide
theorem hpExp993589 : ¬ 993589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993611 : Nat.Prime 993611 := by norm_num
theorem hc1993611 : (K28Cubic.c1 : ZMod 993611) ≠ 0 := by decide
theorem hpExp993611 : ¬ 993611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993617 : Nat.Prime 993617 := by norm_num
theorem hc1993617 : (K28Cubic.c1 : ZMod 993617) ≠ 0 := by decide
theorem hpExp993617 : ¬ 993617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993679 : Nat.Prime 993679 := by norm_num
theorem hc1993679 : (K28Cubic.c1 : ZMod 993679) ≠ 0 := by decide
theorem hpExp993679 : ¬ 993679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993683 : Nat.Prime 993683 := by norm_num
theorem hc1993683 : (K28Cubic.c1 : ZMod 993683) ≠ 0 := by decide
theorem hpExp993683 : ¬ 993683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993703 : Nat.Prime 993703 := by norm_num
theorem hc1993703 : (K28Cubic.c1 : ZMod 993703) ≠ 0 := by decide
theorem hpExp993703 : ¬ 993703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993763 : Nat.Prime 993763 := by norm_num
theorem hc1993763 : (K28Cubic.c1 : ZMod 993763) ≠ 0 := by decide
theorem hpExp993763 : ¬ 993763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993781 : Nat.Prime 993781 := by norm_num
theorem hc1993781 : (K28Cubic.c1 : ZMod 993781) ≠ 0 := by decide
theorem hpExp993781 : ¬ 993781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993793 : Nat.Prime 993793 := by norm_num
theorem hc1993793 : (K28Cubic.c1 : ZMod 993793) ≠ 0 := by decide
theorem hpExp993793 : ¬ 993793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993841 : Nat.Prime 993841 := by norm_num
theorem hc1993841 : (K28Cubic.c1 : ZMod 993841) ≠ 0 := by decide
theorem hpExp993841 : ¬ 993841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993869 : Nat.Prime 993869 := by norm_num
theorem hc1993869 : (K28Cubic.c1 : ZMod 993869) ≠ 0 := by decide
theorem hpExp993869 : ¬ 993869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993907 : Nat.Prime 993907 := by norm_num
theorem hc1993907 : (K28Cubic.c1 : ZMod 993907) ≠ 0 := by decide
theorem hpExp993907 : ¬ 993907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993913 : Nat.Prime 993913 := by norm_num
theorem hc1993913 : (K28Cubic.c1 : ZMod 993913) ≠ 0 := by decide
theorem hpExp993913 : ¬ 993913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993919 : Nat.Prime 993919 := by norm_num
theorem hc1993919 : (K28Cubic.c1 : ZMod 993919) ≠ 0 := by decide
theorem hpExp993919 : ¬ 993919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993943 : Nat.Prime 993943 := by norm_num
theorem hc1993943 : (K28Cubic.c1 : ZMod 993943) ≠ 0 := by decide
theorem hpExp993943 : ¬ 993943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993961 : Nat.Prime 993961 := by norm_num
theorem hc1993961 : (K28Cubic.c1 : ZMod 993961) ≠ 0 := by decide
theorem hpExp993961 : ¬ 993961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993983 : Nat.Prime 993983 := by norm_num
theorem hc1993983 : (K28Cubic.c1 : ZMod 993983) ≠ 0 := by decide
theorem hpExp993983 : ¬ 993983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp993997 : Nat.Prime 993997 := by norm_num
theorem hc1993997 : (K28Cubic.c1 : ZMod 993997) ≠ 0 := by decide
theorem hpExp993997 : ¬ 993997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 993997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994013 : Nat.Prime 994013 := by norm_num
theorem hc1994013 : (K28Cubic.c1 : ZMod 994013) ≠ 0 := by decide
theorem hpExp994013 : ¬ 994013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994027 : Nat.Prime 994027 := by norm_num
theorem hc1994027 : (K28Cubic.c1 : ZMod 994027) ≠ 0 := by decide
theorem hpExp994027 : ¬ 994027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994039 : Nat.Prime 994039 := by norm_num
theorem hc1994039 : (K28Cubic.c1 : ZMod 994039) ≠ 0 := by decide
theorem hpExp994039 : ¬ 994039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994067 : Nat.Prime 994067 := by norm_num
theorem hc1994067 : (K28Cubic.c1 : ZMod 994067) ≠ 0 := by decide
theorem hpExp994067 : ¬ 994067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994069 : Nat.Prime 994069 := by norm_num
theorem hc1994069 : (K28Cubic.c1 : ZMod 994069) ≠ 0 := by decide
theorem hpExp994069 : ¬ 994069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994087 : Nat.Prime 994087 := by norm_num
theorem hc1994087 : (K28Cubic.c1 : ZMod 994087) ≠ 0 := by decide
theorem hpExp994087 : ¬ 994087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994093 : Nat.Prime 994093 := by norm_num
theorem hc1994093 : (K28Cubic.c1 : ZMod 994093) ≠ 0 := by decide
theorem hpExp994093 : ¬ 994093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994141 : Nat.Prime 994141 := by norm_num
theorem hc1994141 : (K28Cubic.c1 : ZMod 994141) ≠ 0 := by decide
theorem hpExp994141 : ¬ 994141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994163 : Nat.Prime 994163 := by norm_num
theorem hc1994163 : (K28Cubic.c1 : ZMod 994163) ≠ 0 := by decide
theorem hpExp994163 : ¬ 994163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994193 : Nat.Prime 994193 := by norm_num
theorem hc1994193 : (K28Cubic.c1 : ZMod 994193) ≠ 0 := by decide
theorem hpExp994193 : ¬ 994193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994229 : Nat.Prime 994229 := by norm_num
theorem hc1994229 : (K28Cubic.c1 : ZMod 994229) ≠ 0 := by decide
theorem hpExp994229 : ¬ 994229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994237 : Nat.Prime 994237 := by norm_num
theorem hc1994237 : (K28Cubic.c1 : ZMod 994237) ≠ 0 := by decide
theorem hpExp994237 : ¬ 994237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994247 : Nat.Prime 994247 := by norm_num
theorem hc1994247 : (K28Cubic.c1 : ZMod 994247) ≠ 0 := by decide
theorem hpExp994247 : ¬ 994247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994307 : Nat.Prime 994307 := by norm_num
theorem hc1994307 : (K28Cubic.c1 : ZMod 994307) ≠ 0 := by decide
theorem hpExp994307 : ¬ 994307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994321 : Nat.Prime 994321 := by norm_num
theorem hc1994321 : (K28Cubic.c1 : ZMod 994321) ≠ 0 := by decide
theorem hpExp994321 : ¬ 994321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994339 : Nat.Prime 994339 := by norm_num
theorem hc1994339 : (K28Cubic.c1 : ZMod 994339) ≠ 0 := by decide
theorem hpExp994339 : ¬ 994339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994369 : Nat.Prime 994369 := by norm_num
theorem hc1994369 : (K28Cubic.c1 : ZMod 994369) ≠ 0 := by decide
theorem hpExp994369 : ¬ 994369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994391 : Nat.Prime 994391 := by norm_num
theorem hc1994391 : (K28Cubic.c1 : ZMod 994391) ≠ 0 := by decide
theorem hpExp994391 : ¬ 994391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994393 : Nat.Prime 994393 := by norm_num
theorem hc1994393 : (K28Cubic.c1 : ZMod 994393) ≠ 0 := by decide
theorem hpExp994393 : ¬ 994393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994417 : Nat.Prime 994417 := by norm_num
theorem hc1994417 : (K28Cubic.c1 : ZMod 994417) ≠ 0 := by decide
theorem hpExp994417 : ¬ 994417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994453 : Nat.Prime 994453 := by norm_num
theorem hc1994453 : (K28Cubic.c1 : ZMod 994453) ≠ 0 := by decide
theorem hpExp994453 : ¬ 994453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994457 : Nat.Prime 994457 := by norm_num
theorem hc1994457 : (K28Cubic.c1 : ZMod 994457) ≠ 0 := by decide
theorem hpExp994457 : ¬ 994457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994471 : Nat.Prime 994471 := by norm_num
theorem hc1994471 : (K28Cubic.c1 : ZMod 994471) ≠ 0 := by decide
theorem hpExp994471 : ¬ 994471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994489 : Nat.Prime 994489 := by norm_num
theorem hc1994489 : (K28Cubic.c1 : ZMod 994489) ≠ 0 := by decide
theorem hpExp994489 : ¬ 994489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994501 : Nat.Prime 994501 := by norm_num
theorem hc1994501 : (K28Cubic.c1 : ZMod 994501) ≠ 0 := by decide
theorem hpExp994501 : ¬ 994501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994549 : Nat.Prime 994549 := by norm_num
theorem hc1994549 : (K28Cubic.c1 : ZMod 994549) ≠ 0 := by decide
theorem hpExp994549 : ¬ 994549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994561 : Nat.Prime 994561 := by norm_num
theorem hc1994561 : (K28Cubic.c1 : ZMod 994561) ≠ 0 := by decide
theorem hpExp994561 : ¬ 994561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994571 : Nat.Prime 994571 := by norm_num
theorem hc1994571 : (K28Cubic.c1 : ZMod 994571) ≠ 0 := by decide
theorem hpExp994571 : ¬ 994571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994579 : Nat.Prime 994579 := by norm_num
theorem hc1994579 : (K28Cubic.c1 : ZMod 994579) ≠ 0 := by decide
theorem hpExp994579 : ¬ 994579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994583 : Nat.Prime 994583 := by norm_num
theorem hc1994583 : (K28Cubic.c1 : ZMod 994583) ≠ 0 := by decide
theorem hpExp994583 : ¬ 994583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994603 : Nat.Prime 994603 := by norm_num
theorem hc1994603 : (K28Cubic.c1 : ZMod 994603) ≠ 0 := by decide
theorem hpExp994603 : ¬ 994603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994621 : Nat.Prime 994621 := by norm_num
theorem hc1994621 : (K28Cubic.c1 : ZMod 994621) ≠ 0 := by decide
theorem hpExp994621 : ¬ 994621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994657 : Nat.Prime 994657 := by norm_num
theorem hc1994657 : (K28Cubic.c1 : ZMod 994657) ≠ 0 := by decide
theorem hpExp994657 : ¬ 994657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994711 : Nat.Prime 994711 := by norm_num
theorem hc1994711 : (K28Cubic.c1 : ZMod 994711) ≠ 0 := by decide
theorem hpExp994711 : ¬ 994711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994723 : Nat.Prime 994723 := by norm_num
theorem hc1994723 : (K28Cubic.c1 : ZMod 994723) ≠ 0 := by decide
theorem hpExp994723 : ¬ 994723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994751 : Nat.Prime 994751 := by norm_num
theorem hc1994751 : (K28Cubic.c1 : ZMod 994751) ≠ 0 := by decide
theorem hpExp994751 : ¬ 994751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994769 : Nat.Prime 994769 := by norm_num
theorem hc1994769 : (K28Cubic.c1 : ZMod 994769) ≠ 0 := by decide
theorem hpExp994769 : ¬ 994769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994793 : Nat.Prime 994793 := by norm_num
theorem hc1994793 : (K28Cubic.c1 : ZMod 994793) ≠ 0 := by decide
theorem hpExp994793 : ¬ 994793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp994811 : Nat.Prime 994811 := by norm_num
theorem hc1994811 : (K28Cubic.c1 : ZMod 994811) ≠ 0 := by decide
theorem hpExp994811 : ¬ 994811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 994811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block77824

/-- Raw-root certificates 77824 through 78079; original columns are stored explicitly. -/
def cert77824 : Fin 256 → RootCert := ![
  { original := ⟨77841, by norm_num⟩, p := 991127, hp := Block77824.hp991127, r := 847276, t := 60316, hrt := by decide, hc1 := Block77824.hc1991127, hpExp := Block77824.hpExp991127, ht := by decide },
  { original := ⟨77842, by norm_num⟩, p := 991129, hp := Block77824.hp991129, r := 233324, t := 84345, hrt := by decide, hc1 := Block77824.hc1991129, hpExp := Block77824.hpExp991129, ht := by decide },
  { original := ⟨77843, by norm_num⟩, p := 991129, hp := Block77824.hp991129, r := 530523, t := 271155, hrt := by decide, hc1 := Block77824.hc1991129, hpExp := Block77824.hpExp991129, ht := by decide },
  { original := ⟨77844, by norm_num⟩, p := 991129, hp := Block77824.hp991129, r := 891018, t := 635629, hrt := by decide, hc1 := Block77824.hc1991129, hpExp := Block77824.hpExp991129, ht := by decide },
  { original := ⟨77845, by norm_num⟩, p := 991147, hp := Block77824.hp991147, r := 704204, t := 354223, hrt := by decide, hc1 := Block77824.hc1991147, hpExp := Block77824.hpExp991147, ht := by decide },
  { original := ⟨77846, by norm_num⟩, p := 991181, hp := Block77824.hp991181, r := 546464, t := 626038, hrt := by decide, hc1 := Block77824.hc1991181, hpExp := Block77824.hpExp991181, ht := by decide },
  { original := ⟨77847, by norm_num⟩, p := 991187, hp := Block77824.hp991187, r := 820353, t := 521753, hrt := by decide, hc1 := Block77824.hc1991187, hpExp := Block77824.hpExp991187, ht := by decide },
  { original := ⟨77848, by norm_num⟩, p := 991223, hp := Block77824.hp991223, r := 63731, t := 421698, hrt := by decide, hc1 := Block77824.hc1991223, hpExp := Block77824.hpExp991223, ht := by decide },
  { original := ⟨77849, by norm_num⟩, p := 991223, hp := Block77824.hp991223, r := 203943, t := 461686, hrt := by decide, hc1 := Block77824.hc1991223, hpExp := Block77824.hpExp991223, ht := by decide },
  { original := ⟨77850, by norm_num⟩, p := 991223, hp := Block77824.hp991223, r := 664680, t := 107839, hrt := by decide, hc1 := Block77824.hc1991223, hpExp := Block77824.hpExp991223, ht := by decide },
  { original := ⟨77851, by norm_num⟩, p := 991229, hp := Block77824.hp991229, r := 484381, t := 699736, hrt := by decide, hc1 := Block77824.hc1991229, hpExp := Block77824.hpExp991229, ht := by decide },
  { original := ⟨77852, by norm_num⟩, p := 991261, hp := Block77824.hp991261, r := 109164, t := 966398, hrt := by decide, hc1 := Block77824.hc1991261, hpExp := Block77824.hpExp991261, ht := by decide },
  { original := ⟨77853, by norm_num⟩, p := 991261, hp := Block77824.hp991261, r := 822234, t := 664363, hrt := by decide, hc1 := Block77824.hc1991261, hpExp := Block77824.hpExp991261, ht := by decide },
  { original := ⟨77854, by norm_num⟩, p := 991261, hp := Block77824.hp991261, r := 944264, t := 351761, hrt := by decide, hc1 := Block77824.hc1991261, hpExp := Block77824.hpExp991261, ht := by decide },
  { original := ⟨77855, by norm_num⟩, p := 991313, hp := Block77824.hp991313, r := 609475, t := 60889, hrt := by decide, hc1 := Block77824.hc1991313, hpExp := Block77824.hpExp991313, ht := by decide },
  { original := ⟨77856, by norm_num⟩, p := 991327, hp := Block77824.hp991327, r := 11741, t := 94284, hrt := by decide, hc1 := Block77824.hc1991327, hpExp := Block77824.hpExp991327, ht := by decide },
  { original := ⟨77857, by norm_num⟩, p := 991343, hp := Block77824.hp991343, r := 307681, t := 415862, hrt := by decide, hc1 := Block77824.hc1991343, hpExp := Block77824.hpExp991343, ht := by decide },
  { original := ⟨77858, by norm_num⟩, p := 991387, hp := Block77824.hp991387, r := 148282, t := 50853, hrt := by decide, hc1 := Block77824.hc1991387, hpExp := Block77824.hpExp991387, ht := by decide },
  { original := ⟨77859, by norm_num⟩, p := 991409, hp := Block77824.hp991409, r := 6701, t := 285730, hrt := by decide, hc1 := Block77824.hc1991409, hpExp := Block77824.hpExp991409, ht := by decide },
  { original := ⟨77860, by norm_num⟩, p := 991409, hp := Block77824.hp991409, r := 495278, t := 173649, hrt := by decide, hc1 := Block77824.hc1991409, hpExp := Block77824.hpExp991409, ht := by decide },
  { original := ⟨77861, by norm_num⟩, p := 991409, hp := Block77824.hp991409, r := 577187, t := 532030, hrt := by decide, hc1 := Block77824.hc1991409, hpExp := Block77824.hpExp991409, ht := by decide },
  { original := ⟨77862, by norm_num⟩, p := 991429, hp := Block77824.hp991429, r := 443956, t := 35903, hrt := by decide, hc1 := Block77824.hc1991429, hpExp := Block77824.hpExp991429, ht := by decide },
  { original := ⟨77863, by norm_num⟩, p := 991429, hp := Block77824.hp991429, r := 515656, t := 653803, hrt := by decide, hc1 := Block77824.hc1991429, hpExp := Block77824.hpExp991429, ht := by decide },
  { original := ⟨77864, by norm_num⟩, p := 991429, hp := Block77824.hp991429, r := 906255, t := 301723, hrt := by decide, hc1 := Block77824.hc1991429, hpExp := Block77824.hpExp991429, ht := by decide },
  { original := ⟨77865, by norm_num⟩, p := 991447, hp := Block77824.hp991447, r := 412074, t := 758113, hrt := by decide, hc1 := Block77824.hc1991447, hpExp := Block77824.hpExp991447, ht := by decide },
  { original := ⟨77866, by norm_num⟩, p := 991447, hp := Block77824.hp991447, r := 530379, t := 589222, hrt := by decide, hc1 := Block77824.hc1991447, hpExp := Block77824.hpExp991447, ht := by decide },
  { original := ⟨77867, by norm_num⟩, p := 991447, hp := Block77824.hp991447, r := 828092, t := 635559, hrt := by decide, hc1 := Block77824.hc1991447, hpExp := Block77824.hpExp991447, ht := by decide },
  { original := ⟨77868, by norm_num⟩, p := 991453, hp := Block77824.hp991453, r := 39659, t := 246162, hrt := by decide, hc1 := Block77824.hc1991453, hpExp := Block77824.hpExp991453, ht := by decide },
  { original := ⟨77869, by norm_num⟩, p := 991493, hp := Block77824.hp991493, r := 482834, t := 170895, hrt := by decide, hc1 := Block77824.hc1991493, hpExp := Block77824.hpExp991493, ht := by decide },
  { original := ⟨77870, by norm_num⟩, p := 991499, hp := Block77824.hp991499, r := 938713, t := 915548, hrt := by decide, hc1 := Block77824.hc1991499, hpExp := Block77824.hpExp991499, ht := by decide },
  { original := ⟨77871, by norm_num⟩, p := 991511, hp := Block77824.hp991511, r := 410556, t := 311306, hrt := by decide, hc1 := Block77824.hc1991511, hpExp := Block77824.hpExp991511, ht := by decide },
  { original := ⟨77872, by norm_num⟩, p := 991547, hp := Block77824.hp991547, r := 293017, t := 933864, hrt := by decide, hc1 := Block77824.hc1991547, hpExp := Block77824.hpExp991547, ht := by decide },
  { original := ⟨77873, by norm_num⟩, p := 991547, hp := Block77824.hp991547, r := 629484, t := 644456, hrt := by decide, hc1 := Block77824.hc1991547, hpExp := Block77824.hpExp991547, ht := by decide },
  { original := ⟨77874, by norm_num⟩, p := 991547, hp := Block77824.hp991547, r := 893825, t := 404774, hrt := by decide, hc1 := Block77824.hc1991547, hpExp := Block77824.hpExp991547, ht := by decide },
  { original := ⟨77875, by norm_num⟩, p := 991567, hp := Block77824.hp991567, r := 155273, t := 489426, hrt := by decide, hc1 := Block77824.hc1991567, hpExp := Block77824.hpExp991567, ht := by decide },
  { original := ⟨77876, by norm_num⟩, p := 991579, hp := Block77824.hp991579, r := 453520, t := 919270, hrt := by decide, hc1 := Block77824.hc1991579, hpExp := Block77824.hpExp991579, ht := by decide },
  { original := ⟨77877, by norm_num⟩, p := 991603, hp := Block77824.hp991603, r := 817267, t := 748313, hrt := by decide, hc1 := Block77824.hc1991603, hpExp := Block77824.hpExp991603, ht := by decide },
  { original := ⟨77878, by norm_num⟩, p := 991633, hp := Block77824.hp991633, r := 930369, t := 13470, hrt := by decide, hc1 := Block77824.hc1991633, hpExp := Block77824.hpExp991633, ht := by decide },
  { original := ⟨77879, by norm_num⟩, p := 991643, hp := Block77824.hp991643, r := 388557, t := 967232, hrt := by decide, hc1 := Block77824.hc1991643, hpExp := Block77824.hpExp991643, ht := by decide },
  { original := ⟨77880, by norm_num⟩, p := 991643, hp := Block77824.hp991643, r := 430394, t := 882881, hrt := by decide, hc1 := Block77824.hc1991643, hpExp := Block77824.hpExp991643, ht := by decide },
  { original := ⟨77881, by norm_num⟩, p := 991643, hp := Block77824.hp991643, r := 492700, t := 133173, hrt := by decide, hc1 := Block77824.hc1991643, hpExp := Block77824.hpExp991643, ht := by decide },
  { original := ⟨77882, by norm_num⟩, p := 991651, hp := Block77824.hp991651, r := 344130, t := 886341, hrt := by decide, hc1 := Block77824.hc1991651, hpExp := Block77824.hpExp991651, ht := by decide },
  { original := ⟨77883, by norm_num⟩, p := 991693, hp := Block77824.hp991693, r := 931867, t := 46312, hrt := by decide, hc1 := Block77824.hc1991693, hpExp := Block77824.hpExp991693, ht := by decide },
  { original := ⟨77884, by norm_num⟩, p := 991703, hp := Block77824.hp991703, r := 744083, t := 151540, hrt := by decide, hc1 := Block77824.hc1991703, hpExp := Block77824.hpExp991703, ht := by decide },
  { original := ⟨77885, by norm_num⟩, p := 991717, hp := Block77824.hp991717, r := 477871, t := 318781, hrt := by decide, hc1 := Block77824.hc1991717, hpExp := Block77824.hpExp991717, ht := by decide },
  { original := ⟨77886, by norm_num⟩, p := 991733, hp := Block77824.hp991733, r := 647245, t := 8770, hrt := by decide, hc1 := Block77824.hc1991733, hpExp := Block77824.hpExp991733, ht := by decide },
  { original := ⟨77887, by norm_num⟩, p := 991777, hp := Block77824.hp991777, r := 505638, t := 222746, hrt := by decide, hc1 := Block77824.hc1991777, hpExp := Block77824.hpExp991777, ht := by decide },
  { original := ⟨77888, by norm_num⟩, p := 991811, hp := Block77824.hp991811, r := 550493, t := 235359, hrt := by decide, hc1 := Block77824.hc1991811, hpExp := Block77824.hpExp991811, ht := by decide },
  { original := ⟨77889, by norm_num⟩, p := 991811, hp := Block77824.hp991811, r := 772784, t := 858949, hrt := by decide, hc1 := Block77824.hc1991811, hpExp := Block77824.hpExp991811, ht := by decide },
  { original := ⟨77890, by norm_num⟩, p := 991811, hp := Block77824.hp991811, r := 884278, t := 889314, hrt := by decide, hc1 := Block77824.hc1991811, hpExp := Block77824.hpExp991811, ht := by decide },
  { original := ⟨77891, by norm_num⟩, p := 991867, hp := Block77824.hp991867, r := 59660, t := 608946, hrt := by decide, hc1 := Block77824.hc1991867, hpExp := Block77824.hpExp991867, ht := by decide },
  { original := ⟨77892, by norm_num⟩, p := 991867, hp := Block77824.hp991867, r := 95614, t := 757403, hrt := by decide, hc1 := Block77824.hc1991867, hpExp := Block77824.hpExp991867, ht := by decide },
  { original := ⟨77893, by norm_num⟩, p := 991867, hp := Block77824.hp991867, r := 863919, t := 617385, hrt := by decide, hc1 := Block77824.hc1991867, hpExp := Block77824.hpExp991867, ht := by decide },
  { original := ⟨77894, by norm_num⟩, p := 991871, hp := Block77824.hp991871, r := 12013, t := 991119, hrt := by decide, hc1 := Block77824.hc1991871, hpExp := Block77824.hpExp991871, ht := by decide },
  { original := ⟨77895, by norm_num⟩, p := 991873, hp := Block77824.hp991873, r := 83235, t := 812343, hrt := by decide, hc1 := Block77824.hc1991873, hpExp := Block77824.hpExp991873, ht := by decide },
  { original := ⟨77896, by norm_num⟩, p := 991883, hp := Block77824.hp991883, r := 863640, t := 322984, hrt := by decide, hc1 := Block77824.hc1991883, hpExp := Block77824.hpExp991883, ht := by decide },
  { original := ⟨77897, by norm_num⟩, p := 991927, hp := Block77824.hp991927, r := 940676, t := 44589, hrt := by decide, hc1 := Block77824.hc1991927, hpExp := Block77824.hpExp991927, ht := by decide },
  { original := ⟨77898, by norm_num⟩, p := 991951, hp := Block77824.hp991951, r := 822564, t := 876870, hrt := by decide, hc1 := Block77824.hc1991951, hpExp := Block77824.hpExp991951, ht := by decide },
  { original := ⟨77899, by norm_num⟩, p := 991957, hp := Block77824.hp991957, r := 269632, t := 981043, hrt := by decide, hc1 := Block77824.hc1991957, hpExp := Block77824.hpExp991957, ht := by decide },
  { original := ⟨77900, by norm_num⟩, p := 991961, hp := Block77824.hp991961, r := 525572, t := 48524, hrt := by decide, hc1 := Block77824.hc1991961, hpExp := Block77824.hpExp991961, ht := by decide },
  { original := ⟨77901, by norm_num⟩, p := 991973, hp := Block77824.hp991973, r := 353742, t := 26684, hrt := by decide, hc1 := Block77824.hc1991973, hpExp := Block77824.hpExp991973, ht := by decide },
  { original := ⟨77902, by norm_num⟩, p := 991973, hp := Block77824.hp991973, r := 427798, t := 421196, hrt := by decide, hc1 := Block77824.hc1991973, hpExp := Block77824.hpExp991973, ht := by decide },
  { original := ⟨77903, by norm_num⟩, p := 991973, hp := Block77824.hp991973, r := 759861, t := 544093, hrt := by decide, hc1 := Block77824.hc1991973, hpExp := Block77824.hpExp991973, ht := by decide },
  { original := ⟨77904, by norm_num⟩, p := 991979, hp := Block77824.hp991979, r := 128075, t := 376553, hrt := by decide, hc1 := Block77824.hc1991979, hpExp := Block77824.hpExp991979, ht := by decide },
  { original := ⟨77905, by norm_num⟩, p := 991979, hp := Block77824.hp991979, r := 405532, t := 553262, hrt := by decide, hc1 := Block77824.hc1991979, hpExp := Block77824.hpExp991979, ht := by decide },
  { original := ⟨77906, by norm_num⟩, p := 991979, hp := Block77824.hp991979, r := 759200, t := 62164, hrt := by decide, hc1 := Block77824.hc1991979, hpExp := Block77824.hpExp991979, ht := by decide },
  { original := ⟨77907, by norm_num⟩, p := 991987, hp := Block77824.hp991987, r := 293342, t := 898312, hrt := by decide, hc1 := Block77824.hc1991987, hpExp := Block77824.hpExp991987, ht := by decide },
  { original := ⟨77908, by norm_num⟩, p := 991999, hp := Block77824.hp991999, r := 525088, t := 864025, hrt := by decide, hc1 := Block77824.hc1991999, hpExp := Block77824.hpExp991999, ht := by decide },
  { original := ⟨77909, by norm_num⟩, p := 992011, hp := Block77824.hp992011, r := 35564, t := 836703, hrt := by decide, hc1 := Block77824.hc1992011, hpExp := Block77824.hpExp992011, ht := by decide },
  { original := ⟨77910, by norm_num⟩, p := 992087, hp := Block77824.hp992087, r := 918815, t := 880408, hrt := by decide, hc1 := Block77824.hc1992087, hpExp := Block77824.hpExp992087, ht := by decide },
  { original := ⟨77911, by norm_num⟩, p := 992113, hp := Block77824.hp992113, r := 474728, t := 744328, hrt := by decide, hc1 := Block77824.hc1992113, hpExp := Block77824.hpExp992113, ht := by decide },
  { original := ⟨77912, by norm_num⟩, p := 992141, hp := Block77824.hp992141, r := 594445, t := 442963, hrt := by decide, hc1 := Block77824.hc1992141, hpExp := Block77824.hpExp992141, ht := by decide },
  { original := ⟨77913, by norm_num⟩, p := 992141, hp := Block77824.hp992141, r := 615723, t := 873692, hrt := by decide, hc1 := Block77824.hc1992141, hpExp := Block77824.hpExp992141, ht := by decide },
  { original := ⟨77914, by norm_num⟩, p := 992141, hp := Block77824.hp992141, r := 895675, t := 667627, hrt := by decide, hc1 := Block77824.hc1992141, hpExp := Block77824.hpExp992141, ht := by decide },
  { original := ⟨77915, by norm_num⟩, p := 992153, hp := Block77824.hp992153, r := 94620, t := 879778, hrt := by decide, hc1 := Block77824.hc1992153, hpExp := Block77824.hpExp992153, ht := by decide },
  { original := ⟨77916, by norm_num⟩, p := 992179, hp := Block77824.hp992179, r := 702751, t := 921377, hrt := by decide, hc1 := Block77824.hc1992179, hpExp := Block77824.hpExp992179, ht := by decide },
  { original := ⟨77917, by norm_num⟩, p := 992179, hp := Block77824.hp992179, r := 838199, t := 473841, hrt := by decide, hc1 := Block77824.hc1992179, hpExp := Block77824.hpExp992179, ht := by decide },
  { original := ⟨77918, by norm_num⟩, p := 992179, hp := Block77824.hp992179, r := 893171, t := 589140, hrt := by decide, hc1 := Block77824.hc1992179, hpExp := Block77824.hpExp992179, ht := by decide },
  { original := ⟨77919, by norm_num⟩, p := 992219, hp := Block77824.hp992219, r := 457925, t := 612146, hrt := by decide, hc1 := Block77824.hc1992219, hpExp := Block77824.hpExp992219, ht := by decide },
  { original := ⟨77920, by norm_num⟩, p := 992231, hp := Block77824.hp992231, r := 522744, t := 181773, hrt := by decide, hc1 := Block77824.hc1992231, hpExp := Block77824.hpExp992231, ht := by decide },
  { original := ⟨77921, by norm_num⟩, p := 992249, hp := Block77824.hp992249, r := 108452, t := 624216, hrt := by decide, hc1 := Block77824.hc1992249, hpExp := Block77824.hpExp992249, ht := by decide },
  { original := ⟨77922, by norm_num⟩, p := 992249, hp := Block77824.hp992249, r := 447745, t := 473007, hrt := by decide, hc1 := Block77824.hc1992249, hpExp := Block77824.hpExp992249, ht := by decide },
  { original := ⟨77923, by norm_num⟩, p := 992249, hp := Block77824.hp992249, r := 514828, t := 887275, hrt := by decide, hc1 := Block77824.hc1992249, hpExp := Block77824.hpExp992249, ht := by decide },
  { original := ⟨77924, by norm_num⟩, p := 992263, hp := Block77824.hp992263, r := 337532, t := 350158, hrt := by decide, hc1 := Block77824.hc1992263, hpExp := Block77824.hpExp992263, ht := by decide },
  { original := ⟨77925, by norm_num⟩, p := 992309, hp := Block77824.hp992309, r := 456353, t := 882732, hrt := by decide, hc1 := Block77824.hc1992309, hpExp := Block77824.hpExp992309, ht := by decide },
  { original := ⟨77926, by norm_num⟩, p := 992357, hp := Block77824.hp992357, r := 584453, t := 445277, hrt := by decide, hc1 := Block77824.hc1992357, hpExp := Block77824.hpExp992357, ht := by decide },
  { original := ⟨77927, by norm_num⟩, p := 992363, hp := Block77824.hp992363, r := 21179, t := 30686, hrt := by decide, hc1 := Block77824.hc1992363, hpExp := Block77824.hpExp992363, ht := by decide },
  { original := ⟨77928, by norm_num⟩, p := 992363, hp := Block77824.hp992363, r := 49424, t := 958930, hrt := by decide, hc1 := Block77824.hc1992363, hpExp := Block77824.hpExp992363, ht := by decide },
  { original := ⟨77929, by norm_num⟩, p := 992363, hp := Block77824.hp992363, r := 257468, t := 2747, hrt := by decide, hc1 := Block77824.hc1992363, hpExp := Block77824.hpExp992363, ht := by decide },
  { original := ⟨77930, by norm_num⟩, p := 992371, hp := Block77824.hp992371, r := 265091, t := 893678, hrt := by decide, hc1 := Block77824.hc1992371, hpExp := Block77824.hpExp992371, ht := by decide },
  { original := ⟨77931, by norm_num⟩, p := 992393, hp := Block77824.hp992393, r := 235294, t := 202668, hrt := by decide, hc1 := Block77824.hc1992393, hpExp := Block77824.hpExp992393, ht := by decide },
  { original := ⟨77932, by norm_num⟩, p := 992393, hp := Block77824.hp992393, r := 479630, t := 309146, hrt := by decide, hc1 := Block77824.hc1992393, hpExp := Block77824.hpExp992393, ht := by decide },
  { original := ⟨77933, by norm_num⟩, p := 992393, hp := Block77824.hp992393, r := 887987, t := 480579, hrt := by decide, hc1 := Block77824.hc1992393, hpExp := Block77824.hpExp992393, ht := by decide },
  { original := ⟨77934, by norm_num⟩, p := 992417, hp := Block77824.hp992417, r := 791348, t := 905584, hrt := by decide, hc1 := Block77824.hc1992417, hpExp := Block77824.hpExp992417, ht := by decide },
  { original := ⟨77935, by norm_num⟩, p := 992429, hp := Block77824.hp992429, r := 982535, t := 518274, hrt := by decide, hc1 := Block77824.hc1992429, hpExp := Block77824.hpExp992429, ht := by decide },
  { original := ⟨77936, by norm_num⟩, p := 992437, hp := Block77824.hp992437, r := 499404, t := 92943, hrt := by decide, hc1 := Block77824.hc1992437, hpExp := Block77824.hpExp992437, ht := by decide },
  { original := ⟨77937, by norm_num⟩, p := 992441, hp := Block77824.hp992441, r := 813346, t := 687405, hrt := by decide, hc1 := Block77824.hc1992441, hpExp := Block77824.hpExp992441, ht := by decide },
  { original := ⟨77938, by norm_num⟩, p := 992461, hp := Block77824.hp992461, r := 186343, t := 98740, hrt := by decide, hc1 := Block77824.hc1992461, hpExp := Block77824.hpExp992461, ht := by decide },
  { original := ⟨77939, by norm_num⟩, p := 992521, hp := Block77824.hp992521, r := 94589, t := 719787, hrt := by decide, hc1 := Block77824.hc1992521, hpExp := Block77824.hpExp992521, ht := by decide },
  { original := ⟨77940, by norm_num⟩, p := 992521, hp := Block77824.hp992521, r := 186212, t := 253633, hrt := by decide, hc1 := Block77824.hc1992521, hpExp := Block77824.hpExp992521, ht := by decide },
  { original := ⟨77941, by norm_num⟩, p := 992521, hp := Block77824.hp992521, r := 560521, t := 19101, hrt := by decide, hc1 := Block77824.hc1992521, hpExp := Block77824.hpExp992521, ht := by decide },
  { original := ⟨77942, by norm_num⟩, p := 992539, hp := Block77824.hp992539, r := 394263, t := 823186, hrt := by decide, hc1 := Block77824.hc1992539, hpExp := Block77824.hpExp992539, ht := by decide },
  { original := ⟨77943, by norm_num⟩, p := 992549, hp := Block77824.hp992549, r := 208113, t := 4387, hrt := by decide, hc1 := Block77824.hc1992549, hpExp := Block77824.hpExp992549, ht := by decide },
  { original := ⟨77944, by norm_num⟩, p := 992561, hp := Block77824.hp992561, r := 75148, t := 828196, hrt := by decide, hc1 := Block77824.hc1992561, hpExp := Block77824.hpExp992561, ht := by decide },
  { original := ⟨77945, by norm_num⟩, p := 992561, hp := Block77824.hp992561, r := 426694, t := 810717, hrt := by decide, hc1 := Block77824.hc1992561, hpExp := Block77824.hpExp992561, ht := by decide },
  { original := ⟨77946, by norm_num⟩, p := 992561, hp := Block77824.hp992561, r := 918505, t := 346209, hrt := by decide, hc1 := Block77824.hc1992561, hpExp := Block77824.hpExp992561, ht := by decide },
  { original := ⟨77947, by norm_num⟩, p := 992623, hp := Block77824.hp992623, r := 851789, t := 145678, hrt := by decide, hc1 := Block77824.hc1992623, hpExp := Block77824.hpExp992623, ht := by decide },
  { original := ⟨77948, by norm_num⟩, p := 992659, hp := Block77824.hp992659, r := 58383, t := 662968, hrt := by decide, hc1 := Block77824.hc1992659, hpExp := Block77824.hpExp992659, ht := by decide },
  { original := ⟨77949, by norm_num⟩, p := 992659, hp := Block77824.hp992659, r := 210720, t := 677278, hrt := by decide, hc1 := Block77824.hc1992659, hpExp := Block77824.hpExp992659, ht := by decide },
  { original := ⟨77950, by norm_num⟩, p := 992659, hp := Block77824.hp992659, r := 776456, t := 645072, hrt := by decide, hc1 := Block77824.hc1992659, hpExp := Block77824.hpExp992659, ht := by decide },
  { original := ⟨77951, by norm_num⟩, p := 992701, hp := Block77824.hp992701, r := 257382, t := 103450, hrt := by decide, hc1 := Block77824.hc1992701, hpExp := Block77824.hpExp992701, ht := by decide },
  { original := ⟨77952, by norm_num⟩, p := 992707, hp := Block77824.hp992707, r := 158362, t := 404601, hrt := by decide, hc1 := Block77824.hc1992707, hpExp := Block77824.hpExp992707, ht := by decide },
  { original := ⟨77953, by norm_num⟩, p := 992723, hp := Block77824.hp992723, r := 919711, t := 168143, hrt := by decide, hc1 := Block77824.hc1992723, hpExp := Block77824.hpExp992723, ht := by decide },
  { original := ⟨77954, by norm_num⟩, p := 992777, hp := Block77824.hp992777, r := 609686, t := 692684, hrt := by decide, hc1 := Block77824.hc1992777, hpExp := Block77824.hpExp992777, ht := by decide },
  { original := ⟨77955, by norm_num⟩, p := 992819, hp := Block77824.hp992819, r := 219725, t := 351821, hrt := by decide, hc1 := Block77824.hc1992819, hpExp := Block77824.hpExp992819, ht := by decide },
  { original := ⟨77956, by norm_num⟩, p := 992843, hp := Block77824.hp992843, r := 67695, t := 561118, hrt := by decide, hc1 := Block77824.hc1992843, hpExp := Block77824.hpExp992843, ht := by decide },
  { original := ⟨77957, by norm_num⟩, p := 992863, hp := Block77824.hp992863, r := 275952, t := 484901, hrt := by decide, hc1 := Block77824.hc1992863, hpExp := Block77824.hpExp992863, ht := by decide },
  { original := ⟨77958, by norm_num⟩, p := 992867, hp := Block77824.hp992867, r := 608176, t := 43250, hrt := by decide, hc1 := Block77824.hc1992867, hpExp := Block77824.hpExp992867, ht := by decide },
  { original := ⟨77959, by norm_num⟩, p := 992891, hp := Block77824.hp992891, r := 956102, t := 807744, hrt := by decide, hc1 := Block77824.hc1992891, hpExp := Block77824.hpExp992891, ht := by decide },
  { original := ⟨77960, by norm_num⟩, p := 992903, hp := Block77824.hp992903, r := 459328, t := 645657, hrt := by decide, hc1 := Block77824.hc1992903, hpExp := Block77824.hpExp992903, ht := by decide },
  { original := ⟨77961, by norm_num⟩, p := 992917, hp := Block77824.hp992917, r := 734959, t := 969850, hrt := by decide, hc1 := Block77824.hc1992917, hpExp := Block77824.hpExp992917, ht := by decide },
  { original := ⟨77962, by norm_num⟩, p := 992941, hp := Block77824.hp992941, r := 891508, t := 291962, hrt := by decide, hc1 := Block77824.hc1992941, hpExp := Block77824.hpExp992941, ht := by decide },
  { original := ⟨77963, by norm_num⟩, p := 992963, hp := Block77824.hp992963, r := 710833, t := 221105, hrt := by decide, hc1 := Block77824.hc1992963, hpExp := Block77824.hpExp992963, ht := by decide },
  { original := ⟨77964, by norm_num⟩, p := 993011, hp := Block77824.hp993011, r := 805361, t := 255811, hrt := by decide, hc1 := Block77824.hc1993011, hpExp := Block77824.hpExp993011, ht := by decide },
  { original := ⟨77965, by norm_num⟩, p := 993049, hp := Block77824.hp993049, r := 579079, t := 144693, hrt := by decide, hc1 := Block77824.hc1993049, hpExp := Block77824.hpExp993049, ht := by decide },
  { original := ⟨77966, by norm_num⟩, p := 993103, hp := Block77824.hp993103, r := 358539, t := 320622, hrt := by decide, hc1 := Block77824.hc1993103, hpExp := Block77824.hpExp993103, ht := by decide },
  { original := ⟨77967, by norm_num⟩, p := 993107, hp := Block77824.hp993107, r := 723263, t := 582791, hrt := by decide, hc1 := Block77824.hc1993107, hpExp := Block77824.hpExp993107, ht := by decide },
  { original := ⟨77968, by norm_num⟩, p := 993169, hp := Block77824.hp993169, r := 823604, t := 981821, hrt := by decide, hc1 := Block77824.hc1993169, hpExp := Block77824.hpExp993169, ht := by decide },
  { original := ⟨77969, by norm_num⟩, p := 993197, hp := Block77824.hp993197, r := 986816, t := 798166, hrt := by decide, hc1 := Block77824.hc1993197, hpExp := Block77824.hpExp993197, ht := by decide },
  { original := ⟨77970, by norm_num⟩, p := 993199, hp := Block77824.hp993199, r := 896851, t := 2177, hrt := by decide, hc1 := Block77824.hc1993199, hpExp := Block77824.hpExp993199, ht := by decide },
  { original := ⟨77971, by norm_num⟩, p := 993203, hp := Block77824.hp993203, r := 673925, t := 828449, hrt := by decide, hc1 := Block77824.hc1993203, hpExp := Block77824.hpExp993203, ht := by decide },
  { original := ⟨77972, by norm_num⟩, p := 993217, hp := Block77824.hp993217, r := 684131, t := 166987, hrt := by decide, hc1 := Block77824.hc1993217, hpExp := Block77824.hpExp993217, ht := by decide },
  { original := ⟨77973, by norm_num⟩, p := 993233, hp := Block77824.hp993233, r := 41018, t := 375863, hrt := by decide, hc1 := Block77824.hc1993233, hpExp := Block77824.hpExp993233, ht := by decide },
  { original := ⟨77974, by norm_num⟩, p := 993241, hp := Block77824.hp993241, r := 918002, t := 537003, hrt := by decide, hc1 := Block77824.hc1993241, hpExp := Block77824.hpExp993241, ht := by decide },
  { original := ⟨77975, by norm_num⟩, p := 993247, hp := Block77824.hp993247, r := 716809, t := 319994, hrt := by decide, hc1 := Block77824.hc1993247, hpExp := Block77824.hpExp993247, ht := by decide },
  { original := ⟨77976, by norm_num⟩, p := 993283, hp := Block77824.hp993283, r := 456943, t := 32445, hrt := by decide, hc1 := Block77824.hc1993283, hpExp := Block77824.hpExp993283, ht := by decide },
  { original := ⟨77977, by norm_num⟩, p := 993319, hp := Block77824.hp993319, r := 985752, t := 932688, hrt := by decide, hc1 := Block77824.hc1993319, hpExp := Block77824.hpExp993319, ht := by decide },
  { original := ⟨77978, by norm_num⟩, p := 993323, hp := Block77824.hp993323, r := 29187, t := 520275, hrt := by decide, hc1 := Block77824.hc1993323, hpExp := Block77824.hpExp993323, ht := by decide },
  { original := ⟨77979, by norm_num⟩, p := 993323, hp := Block77824.hp993323, r := 37425, t := 882739, hrt := by decide, hc1 := Block77824.hc1993323, hpExp := Block77824.hpExp993323, ht := by decide },
  { original := ⟨77980, by norm_num⟩, p := 993323, hp := Block77824.hp993323, r := 627387, t := 583632, hrt := by decide, hc1 := Block77824.hc1993323, hpExp := Block77824.hpExp993323, ht := by decide },
  { original := ⟨77981, by norm_num⟩, p := 993341, hp := Block77824.hp993341, r := 124042, t := 142075, hrt := by decide, hc1 := Block77824.hc1993341, hpExp := Block77824.hpExp993341, ht := by decide },
  { original := ⟨77982, by norm_num⟩, p := 993367, hp := Block77824.hp993367, r := 118519, t := 924428, hrt := by decide, hc1 := Block77824.hc1993367, hpExp := Block77824.hpExp993367, ht := by decide },
  { original := ⟨77983, by norm_num⟩, p := 993397, hp := Block77824.hp993397, r := 475952, t := 766261, hrt := by decide, hc1 := Block77824.hc1993397, hpExp := Block77824.hpExp993397, ht := by decide },
  { original := ⟨77984, by norm_num⟩, p := 993401, hp := Block77824.hp993401, r := 304363, t := 486250, hrt := by decide, hc1 := Block77824.hc1993401, hpExp := Block77824.hpExp993401, ht := by decide },
  { original := ⟨77985, by norm_num⟩, p := 993401, hp := Block77824.hp993401, r := 370734, t := 690175, hrt := by decide, hc1 := Block77824.hc1993401, hpExp := Block77824.hpExp993401, ht := by decide },
  { original := ⟨77986, by norm_num⟩, p := 993401, hp := Block77824.hp993401, r := 812151, t := 810377, hrt := by decide, hc1 := Block77824.hc1993401, hpExp := Block77824.hpExp993401, ht := by decide },
  { original := ⟨77987, by norm_num⟩, p := 993407, hp := Block77824.hp993407, r := 842709, t := 312799, hrt := by decide, hc1 := Block77824.hc1993407, hpExp := Block77824.hpExp993407, ht := by decide },
  { original := ⟨77988, by norm_num⟩, p := 993431, hp := Block77824.hp993431, r := 763626, t := 688693, hrt := by decide, hc1 := Block77824.hc1993431, hpExp := Block77824.hpExp993431, ht := by decide },
  { original := ⟨77989, by norm_num⟩, p := 993437, hp := Block77824.hp993437, r := 248932, t := 528206, hrt := by decide, hc1 := Block77824.hc1993437, hpExp := Block77824.hpExp993437, ht := by decide },
  { original := ⟨77990, by norm_num⟩, p := 993451, hp := Block77824.hp993451, r := 317178, t := 878988, hrt := by decide, hc1 := Block77824.hc1993451, hpExp := Block77824.hpExp993451, ht := by decide },
  { original := ⟨77991, by norm_num⟩, p := 993467, hp := Block77824.hp993467, r := 195697, t := 805265, hrt := by decide, hc1 := Block77824.hc1993467, hpExp := Block77824.hpExp993467, ht := by decide },
  { original := ⟨77992, by norm_num⟩, p := 993479, hp := Block77824.hp993479, r := 32623, t := 369415, hrt := by decide, hc1 := Block77824.hc1993479, hpExp := Block77824.hpExp993479, ht := by decide },
  { original := ⟨77993, by norm_num⟩, p := 993481, hp := Block77824.hp993481, r := 39841, t := 241637, hrt := by decide, hc1 := Block77824.hc1993481, hpExp := Block77824.hpExp993481, ht := by decide },
  { original := ⟨77994, by norm_num⟩, p := 993493, hp := Block77824.hp993493, r := 326227, t := 465830, hrt := by decide, hc1 := Block77824.hc1993493, hpExp := Block77824.hpExp993493, ht := by decide },
  { original := ⟨77995, by norm_num⟩, p := 993527, hp := Block77824.hp993527, r := 83587, t := 924603, hrt := by decide, hc1 := Block77824.hc1993527, hpExp := Block77824.hpExp993527, ht := by decide },
  { original := ⟨77996, by norm_num⟩, p := 993527, hp := Block77824.hp993527, r := 249210, t := 309416, hrt := by decide, hc1 := Block77824.hc1993527, hpExp := Block77824.hpExp993527, ht := by decide },
  { original := ⟨77997, by norm_num⟩, p := 993527, hp := Block77824.hp993527, r := 920633, t := 753035, hrt := by decide, hc1 := Block77824.hc1993527, hpExp := Block77824.hpExp993527, ht := by decide },
  { original := ⟨77998, by norm_num⟩, p := 993541, hp := Block77824.hp993541, r := 919276, t := 471334, hrt := by decide, hc1 := Block77824.hc1993541, hpExp := Block77824.hpExp993541, ht := by decide },
  { original := ⟨77999, by norm_num⟩, p := 993557, hp := Block77824.hp993557, r := 561306, t := 710339, hrt := by decide, hc1 := Block77824.hc1993557, hpExp := Block77824.hpExp993557, ht := by decide },
  { original := ⟨78000, by norm_num⟩, p := 993557, hp := Block77824.hp993557, r := 792876, t := 300731, hrt := by decide, hc1 := Block77824.hc1993557, hpExp := Block77824.hpExp993557, ht := by decide },
  { original := ⟨78001, by norm_num⟩, p := 993557, hp := Block77824.hp993557, r := 818582, t := 976044, hrt := by decide, hc1 := Block77824.hc1993557, hpExp := Block77824.hpExp993557, ht := by decide },
  { original := ⟨78002, by norm_num⟩, p := 993589, hp := Block77824.hp993589, r := 3999, t := 881988, hrt := by decide, hc1 := Block77824.hc1993589, hpExp := Block77824.hpExp993589, ht := by decide },
  { original := ⟨78003, by norm_num⟩, p := 993589, hp := Block77824.hp993589, r := 152858, t := 225259, hrt := by decide, hc1 := Block77824.hc1993589, hpExp := Block77824.hpExp993589, ht := by decide },
  { original := ⟨78004, by norm_num⟩, p := 993589, hp := Block77824.hp993589, r := 403602, t := 879931, hrt := by decide, hc1 := Block77824.hc1993589, hpExp := Block77824.hpExp993589, ht := by decide },
  { original := ⟨78005, by norm_num⟩, p := 993611, hp := Block77824.hp993611, r := 888023, t := 819795, hrt := by decide, hc1 := Block77824.hc1993611, hpExp := Block77824.hpExp993611, ht := by decide },
  { original := ⟨78006, by norm_num⟩, p := 993617, hp := Block77824.hp993617, r := 477375, t := 66582, hrt := by decide, hc1 := Block77824.hc1993617, hpExp := Block77824.hpExp993617, ht := by decide },
  { original := ⟨78007, by norm_num⟩, p := 993679, hp := Block77824.hp993679, r := 53793, t := 581490, hrt := by decide, hc1 := Block77824.hc1993679, hpExp := Block77824.hpExp993679, ht := by decide },
  { original := ⟨78008, by norm_num⟩, p := 993679, hp := Block77824.hp993679, r := 119972, t := 165952, hrt := by decide, hc1 := Block77824.hc1993679, hpExp := Block77824.hpExp993679, ht := by decide },
  { original := ⟨78009, by norm_num⟩, p := 993679, hp := Block77824.hp993679, r := 630057, t := 246237, hrt := by decide, hc1 := Block77824.hc1993679, hpExp := Block77824.hpExp993679, ht := by decide },
  { original := ⟨78010, by norm_num⟩, p := 993683, hp := Block77824.hp993683, r := 492613, t := 495612, hrt := by decide, hc1 := Block77824.hc1993683, hpExp := Block77824.hpExp993683, ht := by decide },
  { original := ⟨78011, by norm_num⟩, p := 993703, hp := Block77824.hp993703, r := 10838, t := 172383, hrt := by decide, hc1 := Block77824.hc1993703, hpExp := Block77824.hpExp993703, ht := by decide },
  { original := ⟨78012, by norm_num⟩, p := 993703, hp := Block77824.hp993703, r := 19906, t := 216761, hrt := by decide, hc1 := Block77824.hc1993703, hpExp := Block77824.hpExp993703, ht := by decide },
  { original := ⟨78013, by norm_num⟩, p := 993703, hp := Block77824.hp993703, r := 68291, t := 604559, hrt := by decide, hc1 := Block77824.hc1993703, hpExp := Block77824.hpExp993703, ht := by decide },
  { original := ⟨78014, by norm_num⟩, p := 993763, hp := Block77824.hp993763, r := 458072, t := 622848, hrt := by decide, hc1 := Block77824.hc1993763, hpExp := Block77824.hpExp993763, ht := by decide },
  { original := ⟨78015, by norm_num⟩, p := 993781, hp := Block77824.hp993781, r := 683795, t := 642342, hrt := by decide, hc1 := Block77824.hc1993781, hpExp := Block77824.hpExp993781, ht := by decide },
  { original := ⟨78016, by norm_num⟩, p := 993781, hp := Block77824.hp993781, r := 752783, t := 245729, hrt := by decide, hc1 := Block77824.hc1993781, hpExp := Block77824.hpExp993781, ht := by decide },
  { original := ⟨78017, by norm_num⟩, p := 993781, hp := Block77824.hp993781, r := 817665, t := 105710, hrt := by decide, hc1 := Block77824.hc1993781, hpExp := Block77824.hpExp993781, ht := by decide },
  { original := ⟨78018, by norm_num⟩, p := 993793, hp := Block77824.hp993793, r := 482681, t := 874860, hrt := by decide, hc1 := Block77824.hc1993793, hpExp := Block77824.hpExp993793, ht := by decide },
  { original := ⟨78019, by norm_num⟩, p := 993841, hp := Block77824.hp993841, r := 593399, t := 300031, hrt := by decide, hc1 := Block77824.hc1993841, hpExp := Block77824.hpExp993841, ht := by decide },
  { original := ⟨78020, by norm_num⟩, p := 993869, hp := Block77824.hp993869, r := 299081, t := 696550, hrt := by decide, hc1 := Block77824.hc1993869, hpExp := Block77824.hpExp993869, ht := by decide },
  { original := ⟨78021, by norm_num⟩, p := 993869, hp := Block77824.hp993869, r := 735064, t := 381857, hrt := by decide, hc1 := Block77824.hc1993869, hpExp := Block77824.hpExp993869, ht := by decide },
  { original := ⟨78022, by norm_num⟩, p := 993869, hp := Block77824.hp993869, r := 805747, t := 909331, hrt := by decide, hc1 := Block77824.hc1993869, hpExp := Block77824.hpExp993869, ht := by decide },
  { original := ⟨78023, by norm_num⟩, p := 993907, hp := Block77824.hp993907, r := 869396, t := 641002, hrt := by decide, hc1 := Block77824.hc1993907, hpExp := Block77824.hpExp993907, ht := by decide },
  { original := ⟨78024, by norm_num⟩, p := 993913, hp := Block77824.hp993913, r := 604511, t := 796650, hrt := by decide, hc1 := Block77824.hc1993913, hpExp := Block77824.hpExp993913, ht := by decide },
  { original := ⟨78025, by norm_num⟩, p := 993919, hp := Block77824.hp993919, r := 303138, t := 454317, hrt := by decide, hc1 := Block77824.hc1993919, hpExp := Block77824.hpExp993919, ht := by decide },
  { original := ⟨78026, by norm_num⟩, p := 993943, hp := Block77824.hp993943, r := 841260, t := 404078, hrt := by decide, hc1 := Block77824.hc1993943, hpExp := Block77824.hpExp993943, ht := by decide },
  { original := ⟨78027, by norm_num⟩, p := 993961, hp := Block77824.hp993961, r := 14516, t := 869628, hrt := by decide, hc1 := Block77824.hc1993961, hpExp := Block77824.hpExp993961, ht := by decide },
  { original := ⟨78028, by norm_num⟩, p := 993961, hp := Block77824.hp993961, r := 360316, t := 132260, hrt := by decide, hc1 := Block77824.hc1993961, hpExp := Block77824.hpExp993961, ht := by decide },
  { original := ⟨78029, by norm_num⟩, p := 993961, hp := Block77824.hp993961, r := 910956, t := 986034, hrt := by decide, hc1 := Block77824.hc1993961, hpExp := Block77824.hpExp993961, ht := by decide },
  { original := ⟨78030, by norm_num⟩, p := 993983, hp := Block77824.hp993983, r := 779461, t := 719506, hrt := by decide, hc1 := Block77824.hc1993983, hpExp := Block77824.hpExp993983, ht := by decide },
  { original := ⟨78031, by norm_num⟩, p := 993997, hp := Block77824.hp993997, r := 169231, t := 979707, hrt := by decide, hc1 := Block77824.hc1993997, hpExp := Block77824.hpExp993997, ht := by decide },
  { original := ⟨78032, by norm_num⟩, p := 993997, hp := Block77824.hp993997, r := 314295, t := 57909, hrt := by decide, hc1 := Block77824.hc1993997, hpExp := Block77824.hpExp993997, ht := by decide },
  { original := ⟨78033, by norm_num⟩, p := 993997, hp := Block77824.hp993997, r := 338388, t := 950378, hrt := by decide, hc1 := Block77824.hc1993997, hpExp := Block77824.hpExp993997, ht := by decide },
  { original := ⟨78034, by norm_num⟩, p := 994013, hp := Block77824.hp994013, r := 477693, t := 983787, hrt := by decide, hc1 := Block77824.hc1994013, hpExp := Block77824.hpExp994013, ht := by decide },
  { original := ⟨78035, by norm_num⟩, p := 994013, hp := Block77824.hp994013, r := 566846, t := 106813, hrt := by decide, hc1 := Block77824.hc1994013, hpExp := Block77824.hpExp994013, ht := by decide },
  { original := ⟨78036, by norm_num⟩, p := 994013, hp := Block77824.hp994013, r := 878353, t := 897426, hrt := by decide, hc1 := Block77824.hc1994013, hpExp := Block77824.hpExp994013, ht := by decide },
  { original := ⟨78037, by norm_num⟩, p := 994027, hp := Block77824.hp994027, r := 325139, t := 833891, hrt := by decide, hc1 := Block77824.hc1994027, hpExp := Block77824.hpExp994027, ht := by decide },
  { original := ⟨78038, by norm_num⟩, p := 994039, hp := Block77824.hp994039, r := 712308, t := 129550, hrt := by decide, hc1 := Block77824.hc1994039, hpExp := Block77824.hpExp994039, ht := by decide },
  { original := ⟨78039, by norm_num⟩, p := 994067, hp := Block77824.hp994067, r := 146369, t := 555033, hrt := by decide, hc1 := Block77824.hc1994067, hpExp := Block77824.hpExp994067, ht := by decide },
  { original := ⟨78040, by norm_num⟩, p := 994069, hp := Block77824.hp994069, r := 505144, t := 439155, hrt := by decide, hc1 := Block77824.hc1994069, hpExp := Block77824.hpExp994069, ht := by decide },
  { original := ⟨78041, by norm_num⟩, p := 994087, hp := Block77824.hp994087, r := 40340, t := 411724, hrt := by decide, hc1 := Block77824.hc1994087, hpExp := Block77824.hpExp994087, ht := by decide },
  { original := ⟨78042, by norm_num⟩, p := 994087, hp := Block77824.hp994087, r := 185190, t := 994068, hrt := by decide, hc1 := Block77824.hc1994087, hpExp := Block77824.hpExp994087, ht := by decide },
  { original := ⟨78043, by norm_num⟩, p := 994087, hp := Block77824.hp994087, r := 686188, t := 582382, hrt := by decide, hc1 := Block77824.hc1994087, hpExp := Block77824.hpExp994087, ht := by decide },
  { original := ⟨78044, by norm_num⟩, p := 994093, hp := Block77824.hp994093, r := 391892, t := 402233, hrt := by decide, hc1 := Block77824.hc1994093, hpExp := Block77824.hpExp994093, ht := by decide },
  { original := ⟨78045, by norm_num⟩, p := 994141, hp := Block77824.hp994141, r := 937643, t := 364643, hrt := by decide, hc1 := Block77824.hc1994141, hpExp := Block77824.hpExp994141, ht := by decide },
  { original := ⟨78046, by norm_num⟩, p := 994163, hp := Block77824.hp994163, r := 217727, t := 584402, hrt := by decide, hc1 := Block77824.hc1994163, hpExp := Block77824.hpExp994163, ht := by decide },
  { original := ⟨78047, by norm_num⟩, p := 994163, hp := Block77824.hp994163, r := 549266, t := 651822, hrt := by decide, hc1 := Block77824.hc1994163, hpExp := Block77824.hpExp994163, ht := by decide },
  { original := ⟨78048, by norm_num⟩, p := 994163, hp := Block77824.hp994163, r := 684956, t := 752102, hrt := by decide, hc1 := Block77824.hc1994163, hpExp := Block77824.hpExp994163, ht := by decide },
  { original := ⟨78049, by norm_num⟩, p := 994193, hp := Block77824.hp994193, r := 339620, t := 620417, hrt := by decide, hc1 := Block77824.hc1994193, hpExp := Block77824.hpExp994193, ht := by decide },
  { original := ⟨78050, by norm_num⟩, p := 994229, hp := Block77824.hp994229, r := 694609, t := 404693, hrt := by decide, hc1 := Block77824.hc1994229, hpExp := Block77824.hpExp994229, ht := by decide },
  { original := ⟨78051, by norm_num⟩, p := 994237, hp := Block77824.hp994237, r := 84361, t := 214732, hrt := by decide, hc1 := Block77824.hc1994237, hpExp := Block77824.hpExp994237, ht := by decide },
  { original := ⟨78052, by norm_num⟩, p := 994237, hp := Block77824.hp994237, r := 872244, t := 287952, hrt := by decide, hc1 := Block77824.hc1994237, hpExp := Block77824.hpExp994237, ht := by decide },
  { original := ⟨78053, by norm_num⟩, p := 994237, hp := Block77824.hp994237, r := 981208, t := 491553, hrt := by decide, hc1 := Block77824.hc1994237, hpExp := Block77824.hpExp994237, ht := by decide },
  { original := ⟨78054, by norm_num⟩, p := 994247, hp := Block77824.hp994247, r := 57428, t := 164568, hrt := by decide, hc1 := Block77824.hc1994247, hpExp := Block77824.hpExp994247, ht := by decide },
  { original := ⟨78055, by norm_num⟩, p := 994307, hp := Block77824.hp994307, r := 219530, t := 866982, hrt := by decide, hc1 := Block77824.hc1994307, hpExp := Block77824.hpExp994307, ht := by decide },
  { original := ⟨78056, by norm_num⟩, p := 994321, hp := Block77824.hp994321, r := 307214, t := 126265, hrt := by decide, hc1 := Block77824.hc1994321, hpExp := Block77824.hpExp994321, ht := by decide },
  { original := ⟨78057, by norm_num⟩, p := 994321, hp := Block77824.hp994321, r := 882277, t := 737125, hrt := by decide, hc1 := Block77824.hc1994321, hpExp := Block77824.hpExp994321, ht := by decide },
  { original := ⟨78058, by norm_num⟩, p := 994321, hp := Block77824.hp994321, r := 938550, t := 130931, hrt := by decide, hc1 := Block77824.hc1994321, hpExp := Block77824.hpExp994321, ht := by decide },
  { original := ⟨78059, by norm_num⟩, p := 994339, hp := Block77824.hp994339, r := 191115, t := 928462, hrt := by decide, hc1 := Block77824.hc1994339, hpExp := Block77824.hpExp994339, ht := by decide },
  { original := ⟨78060, by norm_num⟩, p := 994339, hp := Block77824.hp994339, r := 428624, t := 282372, hrt := by decide, hc1 := Block77824.hc1994339, hpExp := Block77824.hpExp994339, ht := by decide },
  { original := ⟨78061, by norm_num⟩, p := 994339, hp := Block77824.hp994339, r := 939426, t := 777844, hrt := by decide, hc1 := Block77824.hc1994339, hpExp := Block77824.hpExp994339, ht := by decide },
  { original := ⟨78062, by norm_num⟩, p := 994369, hp := Block77824.hp994369, r := 420089, t := 427544, hrt := by decide, hc1 := Block77824.hc1994369, hpExp := Block77824.hpExp994369, ht := by decide },
  { original := ⟨78063, by norm_num⟩, p := 994369, hp := Block77824.hp994369, r := 726420, t := 98801, hrt := by decide, hc1 := Block77824.hc1994369, hpExp := Block77824.hpExp994369, ht := by decide },
  { original := ⟨78064, by norm_num⟩, p := 994369, hp := Block77824.hp994369, r := 905241, t := 468024, hrt := by decide, hc1 := Block77824.hc1994369, hpExp := Block77824.hpExp994369, ht := by decide },
  { original := ⟨78065, by norm_num⟩, p := 994391, hp := Block77824.hp994391, r := 728737, t := 824152, hrt := by decide, hc1 := Block77824.hc1994391, hpExp := Block77824.hpExp994391, ht := by decide },
  { original := ⟨78066, by norm_num⟩, p := 994393, hp := Block77824.hp994393, r := 16355, t := 943032, hrt := by decide, hc1 := Block77824.hc1994393, hpExp := Block77824.hpExp994393, ht := by decide },
  { original := ⟨78067, by norm_num⟩, p := 994393, hp := Block77824.hp994393, r := 494882, t := 862071, hrt := by decide, hc1 := Block77824.hc1994393, hpExp := Block77824.hpExp994393, ht := by decide },
  { original := ⟨78068, by norm_num⟩, p := 994393, hp := Block77824.hp994393, r := 529634, t := 183683, hrt := by decide, hc1 := Block77824.hc1994393, hpExp := Block77824.hpExp994393, ht := by decide },
  { original := ⟨78069, by norm_num⟩, p := 994417, hp := Block77824.hp994417, r := 664837, t := 21102, hrt := by decide, hc1 := Block77824.hc1994417, hpExp := Block77824.hpExp994417, ht := by decide },
  { original := ⟨78070, by norm_num⟩, p := 994453, hp := Block77824.hp994453, r := 375293, t := 946572, hrt := by decide, hc1 := Block77824.hc1994453, hpExp := Block77824.hpExp994453, ht := by decide },
  { original := ⟨78071, by norm_num⟩, p := 994453, hp := Block77824.hp994453, r := 607798, t := 8943, hrt := by decide, hc1 := Block77824.hc1994453, hpExp := Block77824.hpExp994453, ht := by decide },
  { original := ⟨78072, by norm_num⟩, p := 994453, hp := Block77824.hp994453, r := 757286, t := 38938, hrt := by decide, hc1 := Block77824.hc1994453, hpExp := Block77824.hpExp994453, ht := by decide },
  { original := ⟨78073, by norm_num⟩, p := 994457, hp := Block77824.hp994457, r := 972392, t := 37864, hrt := by decide, hc1 := Block77824.hc1994457, hpExp := Block77824.hpExp994457, ht := by decide },
  { original := ⟨78074, by norm_num⟩, p := 994471, hp := Block77824.hp994471, r := 409352, t := 482261, hrt := by decide, hc1 := Block77824.hc1994471, hpExp := Block77824.hpExp994471, ht := by decide },
  { original := ⟨78075, by norm_num⟩, p := 994489, hp := Block77824.hp994489, r := 324804, t := 474555, hrt := by decide, hc1 := Block77824.hc1994489, hpExp := Block77824.hpExp994489, ht := by decide },
  { original := ⟨78076, by norm_num⟩, p := 994489, hp := Block77824.hp994489, r := 500665, t := 584843, hrt := by decide, hc1 := Block77824.hc1994489, hpExp := Block77824.hpExp994489, ht := by decide },
  { original := ⟨78077, by norm_num⟩, p := 994489, hp := Block77824.hp994489, r := 873515, t := 929580, hrt := by decide, hc1 := Block77824.hc1994489, hpExp := Block77824.hpExp994489, ht := by decide },
  { original := ⟨78078, by norm_num⟩, p := 994501, hp := Block77824.hp994501, r := 774788, t := 536664, hrt := by decide, hc1 := Block77824.hc1994501, hpExp := Block77824.hpExp994501, ht := by decide },
  { original := ⟨78079, by norm_num⟩, p := 994549, hp := Block77824.hp994549, r := 221392, t := 867652, hrt := by decide, hc1 := Block77824.hc1994549, hpExp := Block77824.hpExp994549, ht := by decide },
  { original := ⟨78080, by norm_num⟩, p := 994561, hp := Block77824.hp994561, r := 253989, t := 600862, hrt := by decide, hc1 := Block77824.hc1994561, hpExp := Block77824.hpExp994561, ht := by decide },
  { original := ⟨78081, by norm_num⟩, p := 994561, hp := Block77824.hp994561, r := 771710, t := 12470, hrt := by decide, hc1 := Block77824.hc1994561, hpExp := Block77824.hpExp994561, ht := by decide },
  { original := ⟨78082, by norm_num⟩, p := 994561, hp := Block77824.hp994561, r := 777972, t := 381229, hrt := by decide, hc1 := Block77824.hc1994561, hpExp := Block77824.hpExp994561, ht := by decide },
  { original := ⟨78083, by norm_num⟩, p := 994571, hp := Block77824.hp994571, r := 319382, t := 841082, hrt := by decide, hc1 := Block77824.hc1994571, hpExp := Block77824.hpExp994571, ht := by decide },
  { original := ⟨78084, by norm_num⟩, p := 994571, hp := Block77824.hp994571, r := 555965, t := 802696, hrt := by decide, hc1 := Block77824.hc1994571, hpExp := Block77824.hpExp994571, ht := by decide },
  { original := ⟨78085, by norm_num⟩, p := 994571, hp := Block77824.hp994571, r := 946673, t := 345364, hrt := by decide, hc1 := Block77824.hc1994571, hpExp := Block77824.hpExp994571, ht := by decide },
  { original := ⟨78086, by norm_num⟩, p := 994579, hp := Block77824.hp994579, r := 544601, t := 557537, hrt := by decide, hc1 := Block77824.hc1994579, hpExp := Block77824.hpExp994579, ht := by decide },
  { original := ⟨78087, by norm_num⟩, p := 994583, hp := Block77824.hp994583, r := 508070, t := 690863, hrt := by decide, hc1 := Block77824.hc1994583, hpExp := Block77824.hpExp994583, ht := by decide },
  { original := ⟨78088, by norm_num⟩, p := 994603, hp := Block77824.hp994603, r := 461034, t := 974772, hrt := by decide, hc1 := Block77824.hc1994603, hpExp := Block77824.hpExp994603, ht := by decide },
  { original := ⟨78089, by norm_num⟩, p := 994621, hp := Block77824.hp994621, r := 400303, t := 376718, hrt := by decide, hc1 := Block77824.hc1994621, hpExp := Block77824.hpExp994621, ht := by decide },
  { original := ⟨78090, by norm_num⟩, p := 994657, hp := Block77824.hp994657, r := 954348, t := 418680, hrt := by decide, hc1 := Block77824.hc1994657, hpExp := Block77824.hpExp994657, ht := by decide },
  { original := ⟨78091, by norm_num⟩, p := 994711, hp := Block77824.hp994711, r := 617858, t := 754143, hrt := by decide, hc1 := Block77824.hc1994711, hpExp := Block77824.hpExp994711, ht := by decide },
  { original := ⟨78092, by norm_num⟩, p := 994723, hp := Block77824.hp994723, r := 354470, t := 91712, hrt := by decide, hc1 := Block77824.hc1994723, hpExp := Block77824.hpExp994723, ht := by decide },
  { original := ⟨78093, by norm_num⟩, p := 994751, hp := Block77824.hp994751, r := 547602, t := 874256, hrt := by decide, hc1 := Block77824.hc1994751, hpExp := Block77824.hpExp994751, ht := by decide },
  { original := ⟨78094, by norm_num⟩, p := 994769, hp := Block77824.hp994769, r := 856436, t := 643835, hrt := by decide, hc1 := Block77824.hc1994769, hpExp := Block77824.hpExp994769, ht := by decide },
  { original := ⟨78095, by norm_num⟩, p := 994793, hp := Block77824.hp994793, r := 775694, t := 485851, hrt := by decide, hc1 := Block77824.hc1994793, hpExp := Block77824.hpExp994793, ht := by decide },
  { original := ⟨78096, by norm_num⟩, p := 994811, hp := Block77824.hp994811, r := 138594, t := 894143, hrt := by decide, hc1 := Block77824.hc1994811, hpExp := Block77824.hpExp994811, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime77824 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert77824 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert77824_original : CertSeq 77824 cert77824 := by intro i; fin_cases i <;> rfl

theorem cert77824_rawRoot (i : Fin 256) : rawEval (cert77824 i).p (cert77824 i).r = 0 := by
  exact cert_rawRoot (cert77824 i)

@[simp] theorem prime77824_absNorm (i : Fin 256) :
    (prime77824 i).asIdeal.absNorm = (cert77824 i).p := by
  simp [prime77824]

@[simp] theorem prime77824_inertiaDeg (i : Fin 256) :
    (prime77824 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime77824]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert77824_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert77824_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77824_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77824_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
