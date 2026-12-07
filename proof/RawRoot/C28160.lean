import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block28160
theorem hp326947 : Nat.Prime 326947 := by norm_num
theorem hc1326947 : (K28Cubic.c1 : ZMod 326947) ≠ 0 := by decide
theorem hpExp326947 : ¬ 326947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326951 : Nat.Prime 326951 := by norm_num
theorem hc1326951 : (K28Cubic.c1 : ZMod 326951) ≠ 0 := by decide
theorem hpExp326951 : ¬ 326951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326983 : Nat.Prime 326983 := by norm_num
theorem hc1326983 : (K28Cubic.c1 : ZMod 326983) ≠ 0 := by decide
theorem hpExp326983 : ¬ 326983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326993 : Nat.Prime 326993 := by norm_num
theorem hc1326993 : (K28Cubic.c1 : ZMod 326993) ≠ 0 := by decide
theorem hpExp326993 : ¬ 326993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326999 : Nat.Prime 326999 := by norm_num
theorem hc1326999 : (K28Cubic.c1 : ZMod 326999) ≠ 0 := by decide
theorem hpExp326999 : ¬ 326999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327001 : Nat.Prime 327001 := by norm_num
theorem hc1327001 : (K28Cubic.c1 : ZMod 327001) ≠ 0 := by decide
theorem hpExp327001 : ¬ 327001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327007 : Nat.Prime 327007 := by norm_num
theorem hc1327007 : (K28Cubic.c1 : ZMod 327007) ≠ 0 := by decide
theorem hpExp327007 : ¬ 327007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327011 : Nat.Prime 327011 := by norm_num
theorem hc1327011 : (K28Cubic.c1 : ZMod 327011) ≠ 0 := by decide
theorem hpExp327011 : ¬ 327011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327023 : Nat.Prime 327023 := by norm_num
theorem hc1327023 : (K28Cubic.c1 : ZMod 327023) ≠ 0 := by decide
theorem hpExp327023 : ¬ 327023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327059 : Nat.Prime 327059 := by norm_num
theorem hc1327059 : (K28Cubic.c1 : ZMod 327059) ≠ 0 := by decide
theorem hpExp327059 : ¬ 327059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327071 : Nat.Prime 327071 := by norm_num
theorem hc1327071 : (K28Cubic.c1 : ZMod 327071) ≠ 0 := by decide
theorem hpExp327071 : ¬ 327071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327179 : Nat.Prime 327179 := by norm_num
theorem hc1327179 : (K28Cubic.c1 : ZMod 327179) ≠ 0 := by decide
theorem hpExp327179 : ¬ 327179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327193 : Nat.Prime 327193 := by norm_num
theorem hc1327193 : (K28Cubic.c1 : ZMod 327193) ≠ 0 := by decide
theorem hpExp327193 : ¬ 327193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327203 : Nat.Prime 327203 := by norm_num
theorem hc1327203 : (K28Cubic.c1 : ZMod 327203) ≠ 0 := by decide
theorem hpExp327203 : ¬ 327203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327211 : Nat.Prime 327211 := by norm_num
theorem hc1327211 : (K28Cubic.c1 : ZMod 327211) ≠ 0 := by decide
theorem hpExp327211 : ¬ 327211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327251 : Nat.Prime 327251 := by norm_num
theorem hc1327251 : (K28Cubic.c1 : ZMod 327251) ≠ 0 := by decide
theorem hpExp327251 : ¬ 327251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327277 : Nat.Prime 327277 := by norm_num
theorem hc1327277 : (K28Cubic.c1 : ZMod 327277) ≠ 0 := by decide
theorem hpExp327277 : ¬ 327277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327289 : Nat.Prime 327289 := by norm_num
theorem hc1327289 : (K28Cubic.c1 : ZMod 327289) ≠ 0 := by decide
theorem hpExp327289 : ¬ 327289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327307 : Nat.Prime 327307 := by norm_num
theorem hc1327307 : (K28Cubic.c1 : ZMod 327307) ≠ 0 := by decide
theorem hpExp327307 : ¬ 327307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327311 : Nat.Prime 327311 := by norm_num
theorem hc1327311 : (K28Cubic.c1 : ZMod 327311) ≠ 0 := by decide
theorem hpExp327311 : ¬ 327311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327317 : Nat.Prime 327317 := by norm_num
theorem hc1327317 : (K28Cubic.c1 : ZMod 327317) ≠ 0 := by decide
theorem hpExp327317 : ¬ 327317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327319 : Nat.Prime 327319 := by norm_num
theorem hc1327319 : (K28Cubic.c1 : ZMod 327319) ≠ 0 := by decide
theorem hpExp327319 : ¬ 327319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327331 : Nat.Prime 327331 := by norm_num
theorem hc1327331 : (K28Cubic.c1 : ZMod 327331) ≠ 0 := by decide
theorem hpExp327331 : ¬ 327331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327343 : Nat.Prime 327343 := by norm_num
theorem hc1327343 : (K28Cubic.c1 : ZMod 327343) ≠ 0 := by decide
theorem hpExp327343 : ¬ 327343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327347 : Nat.Prime 327347 := by norm_num
theorem hc1327347 : (K28Cubic.c1 : ZMod 327347) ≠ 0 := by decide
theorem hpExp327347 : ¬ 327347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327407 : Nat.Prime 327407 := by norm_num
theorem hc1327407 : (K28Cubic.c1 : ZMod 327407) ≠ 0 := by decide
theorem hpExp327407 : ¬ 327407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327409 : Nat.Prime 327409 := by norm_num
theorem hc1327409 : (K28Cubic.c1 : ZMod 327409) ≠ 0 := by decide
theorem hpExp327409 : ¬ 327409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327419 : Nat.Prime 327419 := by norm_num
theorem hc1327419 : (K28Cubic.c1 : ZMod 327419) ≠ 0 := by decide
theorem hpExp327419 : ¬ 327419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327421 : Nat.Prime 327421 := by norm_num
theorem hc1327421 : (K28Cubic.c1 : ZMod 327421) ≠ 0 := by decide
theorem hpExp327421 : ¬ 327421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327433 : Nat.Prime 327433 := by norm_num
theorem hc1327433 : (K28Cubic.c1 : ZMod 327433) ≠ 0 := by decide
theorem hpExp327433 : ¬ 327433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327463 : Nat.Prime 327463 := by norm_num
theorem hc1327463 : (K28Cubic.c1 : ZMod 327463) ≠ 0 := by decide
theorem hpExp327463 : ¬ 327463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327469 : Nat.Prime 327469 := by norm_num
theorem hc1327469 : (K28Cubic.c1 : ZMod 327469) ≠ 0 := by decide
theorem hpExp327469 : ¬ 327469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327473 : Nat.Prime 327473 := by norm_num
theorem hc1327473 : (K28Cubic.c1 : ZMod 327473) ≠ 0 := by decide
theorem hpExp327473 : ¬ 327473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327493 : Nat.Prime 327493 := by norm_num
theorem hc1327493 : (K28Cubic.c1 : ZMod 327493) ≠ 0 := by decide
theorem hpExp327493 : ¬ 327493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327517 : Nat.Prime 327517 := by norm_num
theorem hc1327517 : (K28Cubic.c1 : ZMod 327517) ≠ 0 := by decide
theorem hpExp327517 : ¬ 327517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327553 : Nat.Prime 327553 := by norm_num
theorem hc1327553 : (K28Cubic.c1 : ZMod 327553) ≠ 0 := by decide
theorem hpExp327553 : ¬ 327553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327559 : Nat.Prime 327559 := by norm_num
theorem hc1327559 : (K28Cubic.c1 : ZMod 327559) ≠ 0 := by decide
theorem hpExp327559 : ¬ 327559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327581 : Nat.Prime 327581 := by norm_num
theorem hc1327581 : (K28Cubic.c1 : ZMod 327581) ≠ 0 := by decide
theorem hpExp327581 : ¬ 327581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327583 : Nat.Prime 327583 := by norm_num
theorem hc1327583 : (K28Cubic.c1 : ZMod 327583) ≠ 0 := by decide
theorem hpExp327583 : ¬ 327583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327599 : Nat.Prime 327599 := by norm_num
theorem hc1327599 : (K28Cubic.c1 : ZMod 327599) ≠ 0 := by decide
theorem hpExp327599 : ¬ 327599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327619 : Nat.Prime 327619 := by norm_num
theorem hc1327619 : (K28Cubic.c1 : ZMod 327619) ≠ 0 := by decide
theorem hpExp327619 : ¬ 327619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327661 : Nat.Prime 327661 := by norm_num
theorem hc1327661 : (K28Cubic.c1 : ZMod 327661) ≠ 0 := by decide
theorem hpExp327661 : ¬ 327661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327667 : Nat.Prime 327667 := by norm_num
theorem hc1327667 : (K28Cubic.c1 : ZMod 327667) ≠ 0 := by decide
theorem hpExp327667 : ¬ 327667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327673 : Nat.Prime 327673 := by norm_num
theorem hc1327673 : (K28Cubic.c1 : ZMod 327673) ≠ 0 := by decide
theorem hpExp327673 : ¬ 327673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327689 : Nat.Prime 327689 := by norm_num
theorem hc1327689 : (K28Cubic.c1 : ZMod 327689) ≠ 0 := by decide
theorem hpExp327689 : ¬ 327689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327721 : Nat.Prime 327721 := by norm_num
theorem hc1327721 : (K28Cubic.c1 : ZMod 327721) ≠ 0 := by decide
theorem hpExp327721 : ¬ 327721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327737 : Nat.Prime 327737 := by norm_num
theorem hc1327737 : (K28Cubic.c1 : ZMod 327737) ≠ 0 := by decide
theorem hpExp327737 : ¬ 327737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327757 : Nat.Prime 327757 := by norm_num
theorem hc1327757 : (K28Cubic.c1 : ZMod 327757) ≠ 0 := by decide
theorem hpExp327757 : ¬ 327757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327779 : Nat.Prime 327779 := by norm_num
theorem hc1327779 : (K28Cubic.c1 : ZMod 327779) ≠ 0 := by decide
theorem hpExp327779 : ¬ 327779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327809 : Nat.Prime 327809 := by norm_num
theorem hc1327809 : (K28Cubic.c1 : ZMod 327809) ≠ 0 := by decide
theorem hpExp327809 : ¬ 327809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327823 : Nat.Prime 327823 := by norm_num
theorem hc1327823 : (K28Cubic.c1 : ZMod 327823) ≠ 0 := by decide
theorem hpExp327823 : ¬ 327823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327829 : Nat.Prime 327829 := by norm_num
theorem hc1327829 : (K28Cubic.c1 : ZMod 327829) ≠ 0 := by decide
theorem hpExp327829 : ¬ 327829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327839 : Nat.Prime 327839 := by norm_num
theorem hc1327839 : (K28Cubic.c1 : ZMod 327839) ≠ 0 := by decide
theorem hpExp327839 : ¬ 327839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327851 : Nat.Prime 327851 := by norm_num
theorem hc1327851 : (K28Cubic.c1 : ZMod 327851) ≠ 0 := by decide
theorem hpExp327851 : ¬ 327851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327869 : Nat.Prime 327869 := by norm_num
theorem hc1327869 : (K28Cubic.c1 : ZMod 327869) ≠ 0 := by decide
theorem hpExp327869 : ¬ 327869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327871 : Nat.Prime 327871 := by norm_num
theorem hc1327871 : (K28Cubic.c1 : ZMod 327871) ≠ 0 := by decide
theorem hpExp327871 : ¬ 327871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327889 : Nat.Prime 327889 := by norm_num
theorem hc1327889 : (K28Cubic.c1 : ZMod 327889) ≠ 0 := by decide
theorem hpExp327889 : ¬ 327889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327923 : Nat.Prime 327923 := by norm_num
theorem hc1327923 : (K28Cubic.c1 : ZMod 327923) ≠ 0 := by decide
theorem hpExp327923 : ¬ 327923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327941 : Nat.Prime 327941 := by norm_num
theorem hc1327941 : (K28Cubic.c1 : ZMod 327941) ≠ 0 := by decide
theorem hpExp327941 : ¬ 327941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327953 : Nat.Prime 327953 := by norm_num
theorem hc1327953 : (K28Cubic.c1 : ZMod 327953) ≠ 0 := by decide
theorem hpExp327953 : ¬ 327953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327967 : Nat.Prime 327967 := by norm_num
theorem hc1327967 : (K28Cubic.c1 : ZMod 327967) ≠ 0 := by decide
theorem hpExp327967 : ¬ 327967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327979 : Nat.Prime 327979 := by norm_num
theorem hc1327979 : (K28Cubic.c1 : ZMod 327979) ≠ 0 := by decide
theorem hpExp327979 : ¬ 327979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp327983 : Nat.Prime 327983 := by norm_num
theorem hc1327983 : (K28Cubic.c1 : ZMod 327983) ≠ 0 := by decide
theorem hpExp327983 : ¬ 327983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 327983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328007 : Nat.Prime 328007 := by norm_num
theorem hc1328007 : (K28Cubic.c1 : ZMod 328007) ≠ 0 := by decide
theorem hpExp328007 : ¬ 328007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328061 : Nat.Prime 328061 := by norm_num
theorem hc1328061 : (K28Cubic.c1 : ZMod 328061) ≠ 0 := by decide
theorem hpExp328061 : ¬ 328061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328063 : Nat.Prime 328063 := by norm_num
theorem hc1328063 : (K28Cubic.c1 : ZMod 328063) ≠ 0 := by decide
theorem hpExp328063 : ¬ 328063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328067 : Nat.Prime 328067 := by norm_num
theorem hc1328067 : (K28Cubic.c1 : ZMod 328067) ≠ 0 := by decide
theorem hpExp328067 : ¬ 328067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328093 : Nat.Prime 328093 := by norm_num
theorem hc1328093 : (K28Cubic.c1 : ZMod 328093) ≠ 0 := by decide
theorem hpExp328093 : ¬ 328093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328103 : Nat.Prime 328103 := by norm_num
theorem hc1328103 : (K28Cubic.c1 : ZMod 328103) ≠ 0 := by decide
theorem hpExp328103 : ¬ 328103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328109 : Nat.Prime 328109 := by norm_num
theorem hc1328109 : (K28Cubic.c1 : ZMod 328109) ≠ 0 := by decide
theorem hpExp328109 : ¬ 328109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328121 : Nat.Prime 328121 := by norm_num
theorem hc1328121 : (K28Cubic.c1 : ZMod 328121) ≠ 0 := by decide
theorem hpExp328121 : ¬ 328121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328177 : Nat.Prime 328177 := by norm_num
theorem hc1328177 : (K28Cubic.c1 : ZMod 328177) ≠ 0 := by decide
theorem hpExp328177 : ¬ 328177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328213 : Nat.Prime 328213 := by norm_num
theorem hc1328213 : (K28Cubic.c1 : ZMod 328213) ≠ 0 := by decide
theorem hpExp328213 : ¬ 328213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328243 : Nat.Prime 328243 := by norm_num
theorem hc1328243 : (K28Cubic.c1 : ZMod 328243) ≠ 0 := by decide
theorem hpExp328243 : ¬ 328243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328271 : Nat.Prime 328271 := by norm_num
theorem hc1328271 : (K28Cubic.c1 : ZMod 328271) ≠ 0 := by decide
theorem hpExp328271 : ¬ 328271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328277 : Nat.Prime 328277 := by norm_num
theorem hc1328277 : (K28Cubic.c1 : ZMod 328277) ≠ 0 := by decide
theorem hpExp328277 : ¬ 328277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328283 : Nat.Prime 328283 := by norm_num
theorem hc1328283 : (K28Cubic.c1 : ZMod 328283) ≠ 0 := by decide
theorem hpExp328283 : ¬ 328283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328291 : Nat.Prime 328291 := by norm_num
theorem hc1328291 : (K28Cubic.c1 : ZMod 328291) ≠ 0 := by decide
theorem hpExp328291 : ¬ 328291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328303 : Nat.Prime 328303 := by norm_num
theorem hc1328303 : (K28Cubic.c1 : ZMod 328303) ≠ 0 := by decide
theorem hpExp328303 : ¬ 328303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328331 : Nat.Prime 328331 := by norm_num
theorem hc1328331 : (K28Cubic.c1 : ZMod 328331) ≠ 0 := by decide
theorem hpExp328331 : ¬ 328331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328333 : Nat.Prime 328333 := by norm_num
theorem hc1328333 : (K28Cubic.c1 : ZMod 328333) ≠ 0 := by decide
theorem hpExp328333 : ¬ 328333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328343 : Nat.Prime 328343 := by norm_num
theorem hc1328343 : (K28Cubic.c1 : ZMod 328343) ≠ 0 := by decide
theorem hpExp328343 : ¬ 328343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328357 : Nat.Prime 328357 := by norm_num
theorem hc1328357 : (K28Cubic.c1 : ZMod 328357) ≠ 0 := by decide
theorem hpExp328357 : ¬ 328357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328373 : Nat.Prime 328373 := by norm_num
theorem hc1328373 : (K28Cubic.c1 : ZMod 328373) ≠ 0 := by decide
theorem hpExp328373 : ¬ 328373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328379 : Nat.Prime 328379 := by norm_num
theorem hc1328379 : (K28Cubic.c1 : ZMod 328379) ≠ 0 := by decide
theorem hpExp328379 : ¬ 328379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328381 : Nat.Prime 328381 := by norm_num
theorem hc1328381 : (K28Cubic.c1 : ZMod 328381) ≠ 0 := by decide
theorem hpExp328381 : ¬ 328381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328421 : Nat.Prime 328421 := by norm_num
theorem hc1328421 : (K28Cubic.c1 : ZMod 328421) ≠ 0 := by decide
theorem hpExp328421 : ¬ 328421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328439 : Nat.Prime 328439 := by norm_num
theorem hc1328439 : (K28Cubic.c1 : ZMod 328439) ≠ 0 := by decide
theorem hpExp328439 : ¬ 328439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328481 : Nat.Prime 328481 := by norm_num
theorem hc1328481 : (K28Cubic.c1 : ZMod 328481) ≠ 0 := by decide
theorem hpExp328481 : ¬ 328481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328513 : Nat.Prime 328513 := by norm_num
theorem hc1328513 : (K28Cubic.c1 : ZMod 328513) ≠ 0 := by decide
theorem hpExp328513 : ¬ 328513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328543 : Nat.Prime 328543 := by norm_num
theorem hc1328543 : (K28Cubic.c1 : ZMod 328543) ≠ 0 := by decide
theorem hpExp328543 : ¬ 328543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328579 : Nat.Prime 328579 := by norm_num
theorem hc1328579 : (K28Cubic.c1 : ZMod 328579) ≠ 0 := by decide
theorem hpExp328579 : ¬ 328579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328589 : Nat.Prime 328589 := by norm_num
theorem hc1328589 : (K28Cubic.c1 : ZMod 328589) ≠ 0 := by decide
theorem hpExp328589 : ¬ 328589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328633 : Nat.Prime 328633 := by norm_num
theorem hc1328633 : (K28Cubic.c1 : ZMod 328633) ≠ 0 := by decide
theorem hpExp328633 : ¬ 328633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328637 : Nat.Prime 328637 := by norm_num
theorem hc1328637 : (K28Cubic.c1 : ZMod 328637) ≠ 0 := by decide
theorem hpExp328637 : ¬ 328637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328667 : Nat.Prime 328667 := by norm_num
theorem hc1328667 : (K28Cubic.c1 : ZMod 328667) ≠ 0 := by decide
theorem hpExp328667 : ¬ 328667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328687 : Nat.Prime 328687 := by norm_num
theorem hc1328687 : (K28Cubic.c1 : ZMod 328687) ≠ 0 := by decide
theorem hpExp328687 : ¬ 328687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328709 : Nat.Prime 328709 := by norm_num
theorem hc1328709 : (K28Cubic.c1 : ZMod 328709) ≠ 0 := by decide
theorem hpExp328709 : ¬ 328709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328721 : Nat.Prime 328721 := by norm_num
theorem hc1328721 : (K28Cubic.c1 : ZMod 328721) ≠ 0 := by decide
theorem hpExp328721 : ¬ 328721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328777 : Nat.Prime 328777 := by norm_num
theorem hc1328777 : (K28Cubic.c1 : ZMod 328777) ≠ 0 := by decide
theorem hpExp328777 : ¬ 328777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328787 : Nat.Prime 328787 := by norm_num
theorem hc1328787 : (K28Cubic.c1 : ZMod 328787) ≠ 0 := by decide
theorem hpExp328787 : ¬ 328787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328789 : Nat.Prime 328789 := by norm_num
theorem hc1328789 : (K28Cubic.c1 : ZMod 328789) ≠ 0 := by decide
theorem hpExp328789 : ¬ 328789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328813 : Nat.Prime 328813 := by norm_num
theorem hc1328813 : (K28Cubic.c1 : ZMod 328813) ≠ 0 := by decide
theorem hpExp328813 : ¬ 328813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328829 : Nat.Prime 328829 := by norm_num
theorem hc1328829 : (K28Cubic.c1 : ZMod 328829) ≠ 0 := by decide
theorem hpExp328829 : ¬ 328829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328837 : Nat.Prime 328837 := by norm_num
theorem hc1328837 : (K28Cubic.c1 : ZMod 328837) ≠ 0 := by decide
theorem hpExp328837 : ¬ 328837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328847 : Nat.Prime 328847 := by norm_num
theorem hc1328847 : (K28Cubic.c1 : ZMod 328847) ≠ 0 := by decide
theorem hpExp328847 : ¬ 328847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328891 : Nat.Prime 328891 := by norm_num
theorem hc1328891 : (K28Cubic.c1 : ZMod 328891) ≠ 0 := by decide
theorem hpExp328891 : ¬ 328891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328897 : Nat.Prime 328897 := by norm_num
theorem hc1328897 : (K28Cubic.c1 : ZMod 328897) ≠ 0 := by decide
theorem hpExp328897 : ¬ 328897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328901 : Nat.Prime 328901 := by norm_num
theorem hc1328901 : (K28Cubic.c1 : ZMod 328901) ≠ 0 := by decide
theorem hpExp328901 : ¬ 328901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328931 : Nat.Prime 328931 := by norm_num
theorem hc1328931 : (K28Cubic.c1 : ZMod 328931) ≠ 0 := by decide
theorem hpExp328931 : ¬ 328931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328961 : Nat.Prime 328961 := by norm_num
theorem hc1328961 : (K28Cubic.c1 : ZMod 328961) ≠ 0 := by decide
theorem hpExp328961 : ¬ 328961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp328981 : Nat.Prime 328981 := by norm_num
theorem hc1328981 : (K28Cubic.c1 : ZMod 328981) ≠ 0 := by decide
theorem hpExp328981 : ¬ 328981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 328981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329027 : Nat.Prime 329027 := by norm_num
theorem hc1329027 : (K28Cubic.c1 : ZMod 329027) ≠ 0 := by decide
theorem hpExp329027 : ¬ 329027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329053 : Nat.Prime 329053 := by norm_num
theorem hc1329053 : (K28Cubic.c1 : ZMod 329053) ≠ 0 := by decide
theorem hpExp329053 : ¬ 329053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329083 : Nat.Prime 329083 := by norm_num
theorem hc1329083 : (K28Cubic.c1 : ZMod 329083) ≠ 0 := by decide
theorem hpExp329083 : ¬ 329083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329089 : Nat.Prime 329089 := by norm_num
theorem hc1329089 : (K28Cubic.c1 : ZMod 329089) ≠ 0 := by decide
theorem hpExp329089 : ¬ 329089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329123 : Nat.Prime 329123 := by norm_num
theorem hc1329123 : (K28Cubic.c1 : ZMod 329123) ≠ 0 := by decide
theorem hpExp329123 : ¬ 329123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329167 : Nat.Prime 329167 := by norm_num
theorem hc1329167 : (K28Cubic.c1 : ZMod 329167) ≠ 0 := by decide
theorem hpExp329167 : ¬ 329167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329201 : Nat.Prime 329201 := by norm_num
theorem hc1329201 : (K28Cubic.c1 : ZMod 329201) ≠ 0 := by decide
theorem hpExp329201 : ¬ 329201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329209 : Nat.Prime 329209 := by norm_num
theorem hc1329209 : (K28Cubic.c1 : ZMod 329209) ≠ 0 := by decide
theorem hpExp329209 : ¬ 329209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329233 : Nat.Prime 329233 := by norm_num
theorem hc1329233 : (K28Cubic.c1 : ZMod 329233) ≠ 0 := by decide
theorem hpExp329233 : ¬ 329233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329257 : Nat.Prime 329257 := by norm_num
theorem hc1329257 : (K28Cubic.c1 : ZMod 329257) ≠ 0 := by decide
theorem hpExp329257 : ¬ 329257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329267 : Nat.Prime 329267 := by norm_num
theorem hc1329267 : (K28Cubic.c1 : ZMod 329267) ≠ 0 := by decide
theorem hpExp329267 : ¬ 329267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329269 : Nat.Prime 329269 := by norm_num
theorem hc1329269 : (K28Cubic.c1 : ZMod 329269) ≠ 0 := by decide
theorem hpExp329269 : ¬ 329269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329281 : Nat.Prime 329281 := by norm_num
theorem hc1329281 : (K28Cubic.c1 : ZMod 329281) ≠ 0 := by decide
theorem hpExp329281 : ¬ 329281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329297 : Nat.Prime 329297 := by norm_num
theorem hc1329297 : (K28Cubic.c1 : ZMod 329297) ≠ 0 := by decide
theorem hpExp329297 : ¬ 329297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329299 : Nat.Prime 329299 := by norm_num
theorem hc1329299 : (K28Cubic.c1 : ZMod 329299) ≠ 0 := by decide
theorem hpExp329299 : ¬ 329299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329333 : Nat.Prime 329333 := by norm_num
theorem hc1329333 : (K28Cubic.c1 : ZMod 329333) ≠ 0 := by decide
theorem hpExp329333 : ¬ 329333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329347 : Nat.Prime 329347 := by norm_num
theorem hc1329347 : (K28Cubic.c1 : ZMod 329347) ≠ 0 := by decide
theorem hpExp329347 : ¬ 329347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329387 : Nat.Prime 329387 := by norm_num
theorem hc1329387 : (K28Cubic.c1 : ZMod 329387) ≠ 0 := by decide
theorem hpExp329387 : ¬ 329387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329393 : Nat.Prime 329393 := by norm_num
theorem hc1329393 : (K28Cubic.c1 : ZMod 329393) ≠ 0 := by decide
theorem hpExp329393 : ¬ 329393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329401 : Nat.Prime 329401 := by norm_num
theorem hc1329401 : (K28Cubic.c1 : ZMod 329401) ≠ 0 := by decide
theorem hpExp329401 : ¬ 329401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329431 : Nat.Prime 329431 := by norm_num
theorem hc1329431 : (K28Cubic.c1 : ZMod 329431) ≠ 0 := by decide
theorem hpExp329431 : ¬ 329431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329471 : Nat.Prime 329471 := by norm_num
theorem hc1329471 : (K28Cubic.c1 : ZMod 329471) ≠ 0 := by decide
theorem hpExp329471 : ¬ 329471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329473 : Nat.Prime 329473 := by norm_num
theorem hc1329473 : (K28Cubic.c1 : ZMod 329473) ≠ 0 := by decide
theorem hpExp329473 : ¬ 329473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329503 : Nat.Prime 329503 := by norm_num
theorem hc1329503 : (K28Cubic.c1 : ZMod 329503) ≠ 0 := by decide
theorem hpExp329503 : ¬ 329503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329533 : Nat.Prime 329533 := by norm_num
theorem hc1329533 : (K28Cubic.c1 : ZMod 329533) ≠ 0 := by decide
theorem hpExp329533 : ¬ 329533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329551 : Nat.Prime 329551 := by norm_num
theorem hc1329551 : (K28Cubic.c1 : ZMod 329551) ≠ 0 := by decide
theorem hpExp329551 : ¬ 329551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329591 : Nat.Prime 329591 := by norm_num
theorem hc1329591 : (K28Cubic.c1 : ZMod 329591) ≠ 0 := by decide
theorem hpExp329591 : ¬ 329591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329597 : Nat.Prime 329597 := by norm_num
theorem hc1329597 : (K28Cubic.c1 : ZMod 329597) ≠ 0 := by decide
theorem hpExp329597 : ¬ 329597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329603 : Nat.Prime 329603 := by norm_num
theorem hc1329603 : (K28Cubic.c1 : ZMod 329603) ≠ 0 := by decide
theorem hpExp329603 : ¬ 329603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329617 : Nat.Prime 329617 := by norm_num
theorem hc1329617 : (K28Cubic.c1 : ZMod 329617) ≠ 0 := by decide
theorem hpExp329617 : ¬ 329617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329629 : Nat.Prime 329629 := by norm_num
theorem hc1329629 : (K28Cubic.c1 : ZMod 329629) ≠ 0 := by decide
theorem hpExp329629 : ¬ 329629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329639 : Nat.Prime 329639 := by norm_num
theorem hc1329639 : (K28Cubic.c1 : ZMod 329639) ≠ 0 := by decide
theorem hpExp329639 : ¬ 329639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329657 : Nat.Prime 329657 := by norm_num
theorem hc1329657 : (K28Cubic.c1 : ZMod 329657) ≠ 0 := by decide
theorem hpExp329657 : ¬ 329657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329663 : Nat.Prime 329663 := by norm_num
theorem hc1329663 : (K28Cubic.c1 : ZMod 329663) ≠ 0 := by decide
theorem hpExp329663 : ¬ 329663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329671 : Nat.Prime 329671 := by norm_num
theorem hc1329671 : (K28Cubic.c1 : ZMod 329671) ≠ 0 := by decide
theorem hpExp329671 : ¬ 329671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329687 : Nat.Prime 329687 := by norm_num
theorem hc1329687 : (K28Cubic.c1 : ZMod 329687) ≠ 0 := by decide
theorem hpExp329687 : ¬ 329687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329711 : Nat.Prime 329711 := by norm_num
theorem hc1329711 : (K28Cubic.c1 : ZMod 329711) ≠ 0 := by decide
theorem hpExp329711 : ¬ 329711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329723 : Nat.Prime 329723 := by norm_num
theorem hc1329723 : (K28Cubic.c1 : ZMod 329723) ≠ 0 := by decide
theorem hpExp329723 : ¬ 329723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329729 : Nat.Prime 329729 := by norm_num
theorem hc1329729 : (K28Cubic.c1 : ZMod 329729) ≠ 0 := by decide
theorem hpExp329729 : ¬ 329729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329773 : Nat.Prime 329773 := by norm_num
theorem hc1329773 : (K28Cubic.c1 : ZMod 329773) ≠ 0 := by decide
theorem hpExp329773 : ¬ 329773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329789 : Nat.Prime 329789 := by norm_num
theorem hc1329789 : (K28Cubic.c1 : ZMod 329789) ≠ 0 := by decide
theorem hpExp329789 : ¬ 329789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329801 : Nat.Prime 329801 := by norm_num
theorem hc1329801 : (K28Cubic.c1 : ZMod 329801) ≠ 0 := by decide
theorem hpExp329801 : ¬ 329801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329803 : Nat.Prime 329803 := by norm_num
theorem hc1329803 : (K28Cubic.c1 : ZMod 329803) ≠ 0 := by decide
theorem hpExp329803 : ¬ 329803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329867 : Nat.Prime 329867 := by norm_num
theorem hc1329867 : (K28Cubic.c1 : ZMod 329867) ≠ 0 := by decide
theorem hpExp329867 : ¬ 329867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329873 : Nat.Prime 329873 := by norm_num
theorem hc1329873 : (K28Cubic.c1 : ZMod 329873) ≠ 0 := by decide
theorem hpExp329873 : ¬ 329873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329891 : Nat.Prime 329891 := by norm_num
theorem hc1329891 : (K28Cubic.c1 : ZMod 329891) ≠ 0 := by decide
theorem hpExp329891 : ¬ 329891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329899 : Nat.Prime 329899 := by norm_num
theorem hc1329899 : (K28Cubic.c1 : ZMod 329899) ≠ 0 := by decide
theorem hpExp329899 : ¬ 329899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329947 : Nat.Prime 329947 := by norm_num
theorem hc1329947 : (K28Cubic.c1 : ZMod 329947) ≠ 0 := by decide
theorem hpExp329947 : ¬ 329947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329957 : Nat.Prime 329957 := by norm_num
theorem hc1329957 : (K28Cubic.c1 : ZMod 329957) ≠ 0 := by decide
theorem hpExp329957 : ¬ 329957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329969 : Nat.Prime 329969 := by norm_num
theorem hc1329969 : (K28Cubic.c1 : ZMod 329969) ≠ 0 := by decide
theorem hpExp329969 : ¬ 329969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329977 : Nat.Prime 329977 := by norm_num
theorem hc1329977 : (K28Cubic.c1 : ZMod 329977) ≠ 0 := by decide
theorem hpExp329977 : ¬ 329977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp329993 : Nat.Prime 329993 := by norm_num
theorem hc1329993 : (K28Cubic.c1 : ZMod 329993) ≠ 0 := by decide
theorem hpExp329993 : ¬ 329993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 329993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330017 : Nat.Prime 330017 := by norm_num
theorem hc1330017 : (K28Cubic.c1 : ZMod 330017) ≠ 0 := by decide
theorem hpExp330017 : ¬ 330017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp330041 : Nat.Prime 330041 := by norm_num
theorem hc1330041 : (K28Cubic.c1 : ZMod 330041) ≠ 0 := by decide
theorem hpExp330041 : ¬ 330041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 330041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block28160

/-- Raw-root certificates 28160 through 28415; original columns are stored explicitly. -/
def cert28160 : Fin 256 → RootCert := ![
  { original := ⟨28177, by norm_num⟩, p := 326947, hp := Block28160.hp326947, r := 104261, t := 23682, hrt := by decide, hc1 := Block28160.hc1326947, hpExp := Block28160.hpExp326947, ht := by decide },
  { original := ⟨28178, by norm_num⟩, p := 326951, hp := Block28160.hp326951, r := 10603, t := 57262, hrt := by decide, hc1 := Block28160.hc1326951, hpExp := Block28160.hpExp326951, ht := by decide },
  { original := ⟨28179, by norm_num⟩, p := 326983, hp := Block28160.hp326983, r := 239146, t := 158338, hrt := by decide, hc1 := Block28160.hc1326983, hpExp := Block28160.hpExp326983, ht := by decide },
  { original := ⟨28180, by norm_num⟩, p := 326993, hp := Block28160.hp326993, r := 127224, t := 124239, hrt := by decide, hc1 := Block28160.hc1326993, hpExp := Block28160.hpExp326993, ht := by decide },
  { original := ⟨28181, by norm_num⟩, p := 326999, hp := Block28160.hp326999, r := 188882, t := 197889, hrt := by decide, hc1 := Block28160.hc1326999, hpExp := Block28160.hpExp326999, ht := by decide },
  { original := ⟨28182, by norm_num⟩, p := 327001, hp := Block28160.hp327001, r := 59628, t := 143009, hrt := by decide, hc1 := Block28160.hc1327001, hpExp := Block28160.hpExp327001, ht := by decide },
  { original := ⟨28183, by norm_num⟩, p := 327001, hp := Block28160.hp327001, r := 173694, t := 209841, hrt := by decide, hc1 := Block28160.hc1327001, hpExp := Block28160.hpExp327001, ht := by decide },
  { original := ⟨28184, by norm_num⟩, p := 327001, hp := Block28160.hp327001, r := 315458, t := 301152, hrt := by decide, hc1 := Block28160.hc1327001, hpExp := Block28160.hpExp327001, ht := by decide },
  { original := ⟨28185, by norm_num⟩, p := 327007, hp := Block28160.hp327007, r := 205286, t := 233059, hrt := by decide, hc1 := Block28160.hc1327007, hpExp := Block28160.hpExp327007, ht := by decide },
  { original := ⟨28186, by norm_num⟩, p := 327011, hp := Block28160.hp327011, r := 217539, t := 304625, hrt := by decide, hc1 := Block28160.hc1327011, hpExp := Block28160.hpExp327011, ht := by decide },
  { original := ⟨28187, by norm_num⟩, p := 327023, hp := Block28160.hp327023, r := 156534, t := 217037, hrt := by decide, hc1 := Block28160.hc1327023, hpExp := Block28160.hpExp327023, ht := by decide },
  { original := ⟨28188, by norm_num⟩, p := 327023, hp := Block28160.hp327023, r := 163221, t := 150315, hrt := by decide, hc1 := Block28160.hc1327023, hpExp := Block28160.hpExp327023, ht := by decide },
  { original := ⟨28189, by norm_num⟩, p := 327023, hp := Block28160.hp327023, r := 264130, t := 286694, hrt := by decide, hc1 := Block28160.hc1327023, hpExp := Block28160.hpExp327023, ht := by decide },
  { original := ⟨28190, by norm_num⟩, p := 327059, hp := Block28160.hp327059, r := 270290, t := 269772, hrt := by decide, hc1 := Block28160.hc1327059, hpExp := Block28160.hpExp327059, ht := by decide },
  { original := ⟨28191, by norm_num⟩, p := 327071, hp := Block28160.hp327071, r := 83970, t := 208239, hrt := by decide, hc1 := Block28160.hc1327071, hpExp := Block28160.hpExp327071, ht := by decide },
  { original := ⟨28192, by norm_num⟩, p := 327179, hp := Block28160.hp327179, r := 61109, t := 70144, hrt := by decide, hc1 := Block28160.hc1327179, hpExp := Block28160.hpExp327179, ht := by decide },
  { original := ⟨28193, by norm_num⟩, p := 327179, hp := Block28160.hp327179, r := 147920, t := 231787, hrt := by decide, hc1 := Block28160.hc1327179, hpExp := Block28160.hpExp327179, ht := by decide },
  { original := ⟨28194, by norm_num⟩, p := 327179, hp := Block28160.hp327179, r := 165547, t := 25248, hrt := by decide, hc1 := Block28160.hc1327179, hpExp := Block28160.hpExp327179, ht := by decide },
  { original := ⟨28195, by norm_num⟩, p := 327193, hp := Block28160.hp327193, r := 175596, t := 75157, hrt := by decide, hc1 := Block28160.hc1327193, hpExp := Block28160.hpExp327193, ht := by decide },
  { original := ⟨28196, by norm_num⟩, p := 327203, hp := Block28160.hp327203, r := 259295, t := 8016, hrt := by decide, hc1 := Block28160.hc1327203, hpExp := Block28160.hpExp327203, ht := by decide },
  { original := ⟨28197, by norm_num⟩, p := 327211, hp := Block28160.hp327211, r := 180490, t := 155239, hrt := by decide, hc1 := Block28160.hc1327211, hpExp := Block28160.hpExp327211, ht := by decide },
  { original := ⟨28198, by norm_num⟩, p := 327251, hp := Block28160.hp327251, r := 97467, t := 300109, hrt := by decide, hc1 := Block28160.hc1327251, hpExp := Block28160.hpExp327251, ht := by decide },
  { original := ⟨28199, by norm_num⟩, p := 327251, hp := Block28160.hp327251, r := 98144, t := 152895, hrt := by decide, hc1 := Block28160.hc1327251, hpExp := Block28160.hpExp327251, ht := by decide },
  { original := ⟨28200, by norm_num⟩, p := 327251, hp := Block28160.hp327251, r := 312394, t := 201498, hrt := by decide, hc1 := Block28160.hc1327251, hpExp := Block28160.hpExp327251, ht := by decide },
  { original := ⟨28201, by norm_num⟩, p := 327277, hp := Block28160.hp327277, r := 105828, t := 71939, hrt := by decide, hc1 := Block28160.hc1327277, hpExp := Block28160.hpExp327277, ht := by decide },
  { original := ⟨28202, by norm_num⟩, p := 327289, hp := Block28160.hp327289, r := 76658, t := 266319, hrt := by decide, hc1 := Block28160.hc1327289, hpExp := Block28160.hpExp327289, ht := by decide },
  { original := ⟨28203, by norm_num⟩, p := 327307, hp := Block28160.hp327307, r := 57261, t := 90160, hrt := by decide, hc1 := Block28160.hc1327307, hpExp := Block28160.hpExp327307, ht := by decide },
  { original := ⟨28204, by norm_num⟩, p := 327311, hp := Block28160.hp327311, r := 170176, t := 314364, hrt := by decide, hc1 := Block28160.hc1327311, hpExp := Block28160.hpExp327311, ht := by decide },
  { original := ⟨28205, by norm_num⟩, p := 327311, hp := Block28160.hp327311, r := 224096, t := 190652, hrt := by decide, hc1 := Block28160.hc1327311, hpExp := Block28160.hpExp327311, ht := by decide },
  { original := ⟨28206, by norm_num⟩, p := 327311, hp := Block28160.hp327311, r := 303452, t := 149606, hrt := by decide, hc1 := Block28160.hc1327311, hpExp := Block28160.hpExp327311, ht := by decide },
  { original := ⟨28207, by norm_num⟩, p := 327317, hp := Block28160.hp327317, r := 182844, t := 198813, hrt := by decide, hc1 := Block28160.hc1327317, hpExp := Block28160.hpExp327317, ht := by decide },
  { original := ⟨28208, by norm_num⟩, p := 327319, hp := Block28160.hp327319, r := 49400, t := 226493, hrt := by decide, hc1 := Block28160.hc1327319, hpExp := Block28160.hpExp327319, ht := by decide },
  { original := ⟨28209, by norm_num⟩, p := 327319, hp := Block28160.hp327319, r := 101670, t := 200406, hrt := by decide, hc1 := Block28160.hc1327319, hpExp := Block28160.hpExp327319, ht := by decide },
  { original := ⟨28210, by norm_num⟩, p := 327319, hp := Block28160.hp327319, r := 292515, t := 227739, hrt := by decide, hc1 := Block28160.hc1327319, hpExp := Block28160.hpExp327319, ht := by decide },
  { original := ⟨28211, by norm_num⟩, p := 327331, hp := Block28160.hp327331, r := 42760, t := 225967, hrt := by decide, hc1 := Block28160.hc1327331, hpExp := Block28160.hpExp327331, ht := by decide },
  { original := ⟨28212, by norm_num⟩, p := 327343, hp := Block28160.hp327343, r := 114973, t := 23932, hrt := by decide, hc1 := Block28160.hc1327343, hpExp := Block28160.hpExp327343, ht := by decide },
  { original := ⟨28213, by norm_num⟩, p := 327347, hp := Block28160.hp327347, r := 199493, t := 52244, hrt := by decide, hc1 := Block28160.hc1327347, hpExp := Block28160.hpExp327347, ht := by decide },
  { original := ⟨28214, by norm_num⟩, p := 327407, hp := Block28160.hp327407, r := 168718, t := 207498, hrt := by decide, hc1 := Block28160.hc1327407, hpExp := Block28160.hpExp327407, ht := by decide },
  { original := ⟨28215, by norm_num⟩, p := 327409, hp := Block28160.hp327409, r := 146295, t := 248793, hrt := by decide, hc1 := Block28160.hc1327409, hpExp := Block28160.hpExp327409, ht := by decide },
  { original := ⟨28216, by norm_num⟩, p := 327419, hp := Block28160.hp327419, r := 118985, t := 140068, hrt := by decide, hc1 := Block28160.hc1327419, hpExp := Block28160.hpExp327419, ht := by decide },
  { original := ⟨28217, by norm_num⟩, p := 327421, hp := Block28160.hp327421, r := 194062, t := 210206, hrt := by decide, hc1 := Block28160.hc1327421, hpExp := Block28160.hpExp327421, ht := by decide },
  { original := ⟨28218, by norm_num⟩, p := 327421, hp := Block28160.hp327421, r := 244131, t := 209563, hrt := by decide, hc1 := Block28160.hc1327421, hpExp := Block28160.hpExp327421, ht := by decide },
  { original := ⟨28219, by norm_num⟩, p := 327421, hp := Block28160.hp327421, r := 304741, t := 235073, hrt := by decide, hc1 := Block28160.hc1327421, hpExp := Block28160.hpExp327421, ht := by decide },
  { original := ⟨28220, by norm_num⟩, p := 327433, hp := Block28160.hp327433, r := 56019, t := 105895, hrt := by decide, hc1 := Block28160.hc1327433, hpExp := Block28160.hpExp327433, ht := by decide },
  { original := ⟨28221, by norm_num⟩, p := 327463, hp := Block28160.hp327463, r := 237865, t := 222121, hrt := by decide, hc1 := Block28160.hc1327463, hpExp := Block28160.hpExp327463, ht := by decide },
  { original := ⟨28222, by norm_num⟩, p := 327469, hp := Block28160.hp327469, r := 235521, t := 134589, hrt := by decide, hc1 := Block28160.hc1327469, hpExp := Block28160.hpExp327469, ht := by decide },
  { original := ⟨28223, by norm_num⟩, p := 327473, hp := Block28160.hp327473, r := 242802, t := 233928, hrt := by decide, hc1 := Block28160.hc1327473, hpExp := Block28160.hpExp327473, ht := by decide },
  { original := ⟨28224, by norm_num⟩, p := 327473, hp := Block28160.hp327473, r := 290080, t := 99132, hrt := by decide, hc1 := Block28160.hc1327473, hpExp := Block28160.hpExp327473, ht := by decide },
  { original := ⟨28225, by norm_num⟩, p := 327473, hp := Block28160.hp327473, r := 322985, t := 321886, hrt := by decide, hc1 := Block28160.hc1327473, hpExp := Block28160.hpExp327473, ht := by decide },
  { original := ⟨28226, by norm_num⟩, p := 327493, hp := Block28160.hp327493, r := 161990, t := 247862, hrt := by decide, hc1 := Block28160.hc1327493, hpExp := Block28160.hpExp327493, ht := by decide },
  { original := ⟨28227, by norm_num⟩, p := 327517, hp := Block28160.hp327517, r := 231295, t := 15151, hrt := by decide, hc1 := Block28160.hc1327517, hpExp := Block28160.hpExp327517, ht := by decide },
  { original := ⟨28228, by norm_num⟩, p := 327553, hp := Block28160.hp327553, r := 220887, t := 29843, hrt := by decide, hc1 := Block28160.hc1327553, hpExp := Block28160.hpExp327553, ht := by decide },
  { original := ⟨28229, by norm_num⟩, p := 327559, hp := Block28160.hp327559, r := 181490, t := 106845, hrt := by decide, hc1 := Block28160.hc1327559, hpExp := Block28160.hpExp327559, ht := by decide },
  { original := ⟨28230, by norm_num⟩, p := 327581, hp := Block28160.hp327581, r := 178148, t := 231361, hrt := by decide, hc1 := Block28160.hc1327581, hpExp := Block28160.hpExp327581, ht := by decide },
  { original := ⟨28231, by norm_num⟩, p := 327581, hp := Block28160.hp327581, r := 201075, t := 46997, hrt := by decide, hc1 := Block28160.hc1327581, hpExp := Block28160.hpExp327581, ht := by decide },
  { original := ⟨28232, by norm_num⟩, p := 327581, hp := Block28160.hp327581, r := 282052, t := 49223, hrt := by decide, hc1 := Block28160.hc1327581, hpExp := Block28160.hpExp327581, ht := by decide },
  { original := ⟨28233, by norm_num⟩, p := 327583, hp := Block28160.hp327583, r := 286465, t := 67904, hrt := by decide, hc1 := Block28160.hc1327583, hpExp := Block28160.hpExp327583, ht := by decide },
  { original := ⟨28234, by norm_num⟩, p := 327599, hp := Block28160.hp327599, r := 120223, t := 227217, hrt := by decide, hc1 := Block28160.hc1327599, hpExp := Block28160.hpExp327599, ht := by decide },
  { original := ⟨28235, by norm_num⟩, p := 327599, hp := Block28160.hp327599, r := 157283, t := 15515, hrt := by decide, hc1 := Block28160.hc1327599, hpExp := Block28160.hpExp327599, ht := by decide },
  { original := ⟨28236, by norm_num⟩, p := 327599, hp := Block28160.hp327599, r := 219838, t := 84867, hrt := by decide, hc1 := Block28160.hc1327599, hpExp := Block28160.hpExp327599, ht := by decide },
  { original := ⟨28237, by norm_num⟩, p := 327619, hp := Block28160.hp327619, r := 126789, t := 286535, hrt := by decide, hc1 := Block28160.hc1327619, hpExp := Block28160.hpExp327619, ht := by decide },
  { original := ⟨28238, by norm_num⟩, p := 327661, hp := Block28160.hp327661, r := 72931, t := 60568, hrt := by decide, hc1 := Block28160.hc1327661, hpExp := Block28160.hpExp327661, ht := by decide },
  { original := ⟨28239, by norm_num⟩, p := 327667, hp := Block28160.hp327667, r := 245527, t := 103373, hrt := by decide, hc1 := Block28160.hc1327667, hpExp := Block28160.hpExp327667, ht := by decide },
  { original := ⟨28240, by norm_num⟩, p := 327673, hp := Block28160.hp327673, r := 236124, t := 118255, hrt := by decide, hc1 := Block28160.hc1327673, hpExp := Block28160.hpExp327673, ht := by decide },
  { original := ⟨28241, by norm_num⟩, p := 327689, hp := Block28160.hp327689, r := 266363, t := 7613, hrt := by decide, hc1 := Block28160.hc1327689, hpExp := Block28160.hpExp327689, ht := by decide },
  { original := ⟨28242, by norm_num⟩, p := 327689, hp := Block28160.hp327689, r := 290976, t := 160613, hrt := by decide, hc1 := Block28160.hc1327689, hpExp := Block28160.hpExp327689, ht := by decide },
  { original := ⟨28243, by norm_num⟩, p := 327689, hp := Block28160.hp327689, r := 300536, t := 159463, hrt := by decide, hc1 := Block28160.hc1327689, hpExp := Block28160.hpExp327689, ht := by decide },
  { original := ⟨28244, by norm_num⟩, p := 327721, hp := Block28160.hp327721, r := 143207, t := 36671, hrt := by decide, hc1 := Block28160.hc1327721, hpExp := Block28160.hpExp327721, ht := by decide },
  { original := ⟨28245, by norm_num⟩, p := 327737, hp := Block28160.hp327737, r := 235022, t := 90560, hrt := by decide, hc1 := Block28160.hc1327737, hpExp := Block28160.hpExp327737, ht := by decide },
  { original := ⟨28246, by norm_num⟩, p := 327757, hp := Block28160.hp327757, r := 238670, t := 252293, hrt := by decide, hc1 := Block28160.hc1327757, hpExp := Block28160.hpExp327757, ht := by decide },
  { original := ⟨28247, by norm_num⟩, p := 327779, hp := Block28160.hp327779, r := 206752, t := 27851, hrt := by decide, hc1 := Block28160.hc1327779, hpExp := Block28160.hpExp327779, ht := by decide },
  { original := ⟨28248, by norm_num⟩, p := 327809, hp := Block28160.hp327809, r := 250618, t := 168561, hrt := by decide, hc1 := Block28160.hc1327809, hpExp := Block28160.hpExp327809, ht := by decide },
  { original := ⟨28249, by norm_num⟩, p := 327823, hp := Block28160.hp327823, r := 146494, t := 229780, hrt := by decide, hc1 := Block28160.hc1327823, hpExp := Block28160.hpExp327823, ht := by decide },
  { original := ⟨28250, by norm_num⟩, p := 327829, hp := Block28160.hp327829, r := 318728, t := 303388, hrt := by decide, hc1 := Block28160.hc1327829, hpExp := Block28160.hpExp327829, ht := by decide },
  { original := ⟨28251, by norm_num⟩, p := 327839, hp := Block28160.hp327839, r := 53186, t := 170273, hrt := by decide, hc1 := Block28160.hc1327839, hpExp := Block28160.hpExp327839, ht := by decide },
  { original := ⟨28252, by norm_num⟩, p := 327839, hp := Block28160.hp327839, r := 136545, t := 98903, hrt := by decide, hc1 := Block28160.hc1327839, hpExp := Block28160.hpExp327839, ht := by decide },
  { original := ⟨28253, by norm_num⟩, p := 327839, hp := Block28160.hp327839, r := 219420, t := 58663, hrt := by decide, hc1 := Block28160.hc1327839, hpExp := Block28160.hpExp327839, ht := by decide },
  { original := ⟨28254, by norm_num⟩, p := 327851, hp := Block28160.hp327851, r := 223187, t := 147757, hrt := by decide, hc1 := Block28160.hc1327851, hpExp := Block28160.hpExp327851, ht := by decide },
  { original := ⟨28255, by norm_num⟩, p := 327869, hp := Block28160.hp327869, r := 33753, t := 111449, hrt := by decide, hc1 := Block28160.hc1327869, hpExp := Block28160.hpExp327869, ht := by decide },
  { original := ⟨28256, by norm_num⟩, p := 327871, hp := Block28160.hp327871, r := 77591, t := 210970, hrt := by decide, hc1 := Block28160.hc1327871, hpExp := Block28160.hpExp327871, ht := by decide },
  { original := ⟨28257, by norm_num⟩, p := 327889, hp := Block28160.hp327889, r := 311143, t := 129940, hrt := by decide, hc1 := Block28160.hc1327889, hpExp := Block28160.hpExp327889, ht := by decide },
  { original := ⟨28258, by norm_num⟩, p := 327923, hp := Block28160.hp327923, r := 64719, t := 68578, hrt := by decide, hc1 := Block28160.hc1327923, hpExp := Block28160.hpExp327923, ht := by decide },
  { original := ⟨28259, by norm_num⟩, p := 327923, hp := Block28160.hp327923, r := 91414, t := 46638, hrt := by decide, hc1 := Block28160.hc1327923, hpExp := Block28160.hpExp327923, ht := by decide },
  { original := ⟨28260, by norm_num⟩, p := 327923, hp := Block28160.hp327923, r := 278930, t := 212707, hrt := by decide, hc1 := Block28160.hc1327923, hpExp := Block28160.hpExp327923, ht := by decide },
  { original := ⟨28261, by norm_num⟩, p := 327941, hp := Block28160.hp327941, r := 259855, t := 240911, hrt := by decide, hc1 := Block28160.hc1327941, hpExp := Block28160.hpExp327941, ht := by decide },
  { original := ⟨28262, by norm_num⟩, p := 327953, hp := Block28160.hp327953, r := 250475, t := 124260, hrt := by decide, hc1 := Block28160.hc1327953, hpExp := Block28160.hpExp327953, ht := by decide },
  { original := ⟨28263, by norm_num⟩, p := 327967, hp := Block28160.hp327967, r := 188353, t := 97007, hrt := by decide, hc1 := Block28160.hc1327967, hpExp := Block28160.hpExp327967, ht := by decide },
  { original := ⟨28264, by norm_num⟩, p := 327967, hp := Block28160.hp327967, r := 297112, t := 280808, hrt := by decide, hc1 := Block28160.hc1327967, hpExp := Block28160.hpExp327967, ht := by decide },
  { original := ⟨28265, by norm_num⟩, p := 327967, hp := Block28160.hp327967, r := 300981, t := 278119, hrt := by decide, hc1 := Block28160.hc1327967, hpExp := Block28160.hpExp327967, ht := by decide },
  { original := ⟨28266, by norm_num⟩, p := 327979, hp := Block28160.hp327979, r := 155, t := 254101, hrt := by decide, hc1 := Block28160.hc1327979, hpExp := Block28160.hpExp327979, ht := by decide },
  { original := ⟨28267, by norm_num⟩, p := 327983, hp := Block28160.hp327983, r := 12147, t := 2013, hrt := by decide, hc1 := Block28160.hc1327983, hpExp := Block28160.hpExp327983, ht := by decide },
  { original := ⟨28268, by norm_num⟩, p := 327983, hp := Block28160.hp327983, r := 304492, t := 172392, hrt := by decide, hc1 := Block28160.hc1327983, hpExp := Block28160.hpExp327983, ht := by decide },
  { original := ⟨28269, by norm_num⟩, p := 327983, hp := Block28160.hp327983, r := 327100, t := 153578, hrt := by decide, hc1 := Block28160.hc1327983, hpExp := Block28160.hpExp327983, ht := by decide },
  { original := ⟨28270, by norm_num⟩, p := 328007, hp := Block28160.hp328007, r := 287099, t := 212708, hrt := by decide, hc1 := Block28160.hc1328007, hpExp := Block28160.hpExp328007, ht := by decide },
  { original := ⟨28271, by norm_num⟩, p := 328061, hp := Block28160.hp328061, r := 14658, t := 29926, hrt := by decide, hc1 := Block28160.hc1328061, hpExp := Block28160.hpExp328061, ht := by decide },
  { original := ⟨28272, by norm_num⟩, p := 328063, hp := Block28160.hp328063, r := 53443, t := 146376, hrt := by decide, hc1 := Block28160.hc1328063, hpExp := Block28160.hpExp328063, ht := by decide },
  { original := ⟨28273, by norm_num⟩, p := 328067, hp := Block28160.hp328067, r := 83569, t := 229188, hrt := by decide, hc1 := Block28160.hc1328067, hpExp := Block28160.hpExp328067, ht := by decide },
  { original := ⟨28274, by norm_num⟩, p := 328067, hp := Block28160.hp328067, r := 136675, t := 156322, hrt := by decide, hc1 := Block28160.hc1328067, hpExp := Block28160.hpExp328067, ht := by decide },
  { original := ⟨28275, by norm_num⟩, p := 328067, hp := Block28160.hp328067, r := 156176, t := 270624, hrt := by decide, hc1 := Block28160.hc1328067, hpExp := Block28160.hpExp328067, ht := by decide },
  { original := ⟨28276, by norm_num⟩, p := 328093, hp := Block28160.hp328093, r := 33106, t := 131814, hrt := by decide, hc1 := Block28160.hc1328093, hpExp := Block28160.hpExp328093, ht := by decide },
  { original := ⟨28277, by norm_num⟩, p := 328093, hp := Block28160.hp328093, r := 113783, t := 182708, hrt := by decide, hc1 := Block28160.hc1328093, hpExp := Block28160.hpExp328093, ht := by decide },
  { original := ⟨28278, by norm_num⟩, p := 328093, hp := Block28160.hp328093, r := 223625, t := 13571, hrt := by decide, hc1 := Block28160.hc1328093, hpExp := Block28160.hpExp328093, ht := by decide },
  { original := ⟨28279, by norm_num⟩, p := 328103, hp := Block28160.hp328103, r := 161511, t := 129482, hrt := by decide, hc1 := Block28160.hc1328103, hpExp := Block28160.hpExp328103, ht := by decide },
  { original := ⟨28280, by norm_num⟩, p := 328109, hp := Block28160.hp328109, r := 77433, t := 68417, hrt := by decide, hc1 := Block28160.hc1328109, hpExp := Block28160.hpExp328109, ht := by decide },
  { original := ⟨28281, by norm_num⟩, p := 328109, hp := Block28160.hp328109, r := 129337, t := 265175, hrt := by decide, hc1 := Block28160.hc1328109, hpExp := Block28160.hpExp328109, ht := by decide },
  { original := ⟨28282, by norm_num⟩, p := 328109, hp := Block28160.hp328109, r := 217779, t := 322626, hrt := by decide, hc1 := Block28160.hc1328109, hpExp := Block28160.hpExp328109, ht := by decide },
  { original := ⟨28283, by norm_num⟩, p := 328121, hp := Block28160.hp328121, r := 165793, t := 5689, hrt := by decide, hc1 := Block28160.hc1328121, hpExp := Block28160.hpExp328121, ht := by decide },
  { original := ⟨28284, by norm_num⟩, p := 328177, hp := Block28160.hp328177, r := 282840, t := 155376, hrt := by decide, hc1 := Block28160.hc1328177, hpExp := Block28160.hpExp328177, ht := by decide },
  { original := ⟨28285, by norm_num⟩, p := 328213, hp := Block28160.hp328213, r := 180876, t := 13204, hrt := by decide, hc1 := Block28160.hc1328213, hpExp := Block28160.hpExp328213, ht := by decide },
  { original := ⟨28286, by norm_num⟩, p := 328243, hp := Block28160.hp328243, r := 197323, t := 289060, hrt := by decide, hc1 := Block28160.hc1328243, hpExp := Block28160.hpExp328243, ht := by decide },
  { original := ⟨28287, by norm_num⟩, p := 328271, hp := Block28160.hp328271, r := 56594, t := 98614, hrt := by decide, hc1 := Block28160.hc1328271, hpExp := Block28160.hpExp328271, ht := by decide },
  { original := ⟨28288, by norm_num⟩, p := 328277, hp := Block28160.hp328277, r := 275214, t := 266978, hrt := by decide, hc1 := Block28160.hc1328277, hpExp := Block28160.hpExp328277, ht := by decide },
  { original := ⟨28289, by norm_num⟩, p := 328283, hp := Block28160.hp328283, r := 297593, t := 32522, hrt := by decide, hc1 := Block28160.hc1328283, hpExp := Block28160.hpExp328283, ht := by decide },
  { original := ⟨28290, by norm_num⟩, p := 328291, hp := Block28160.hp328291, r := 77405, t := 18818, hrt := by decide, hc1 := Block28160.hc1328291, hpExp := Block28160.hpExp328291, ht := by decide },
  { original := ⟨28291, by norm_num⟩, p := 328291, hp := Block28160.hp328291, r := 239596, t := 311562, hrt := by decide, hc1 := Block28160.hc1328291, hpExp := Block28160.hpExp328291, ht := by decide },
  { original := ⟨28292, by norm_num⟩, p := 328291, hp := Block28160.hp328291, r := 277555, t := 326202, hrt := by decide, hc1 := Block28160.hc1328291, hpExp := Block28160.hpExp328291, ht := by decide },
  { original := ⟨28293, by norm_num⟩, p := 328303, hp := Block28160.hp328303, r := 81419, t := 235964, hrt := by decide, hc1 := Block28160.hc1328303, hpExp := Block28160.hpExp328303, ht := by decide },
  { original := ⟨28294, by norm_num⟩, p := 328303, hp := Block28160.hp328303, r := 106301, t := 258786, hrt := by decide, hc1 := Block28160.hc1328303, hpExp := Block28160.hpExp328303, ht := by decide },
  { original := ⟨28295, by norm_num⟩, p := 328303, hp := Block28160.hp328303, r := 169132, t := 161856, hrt := by decide, hc1 := Block28160.hc1328303, hpExp := Block28160.hpExp328303, ht := by decide },
  { original := ⟨28296, by norm_num⟩, p := 328331, hp := Block28160.hp328331, r := 192011, t := 178934, hrt := by decide, hc1 := Block28160.hc1328331, hpExp := Block28160.hpExp328331, ht := by decide },
  { original := ⟨28297, by norm_num⟩, p := 328333, hp := Block28160.hp328333, r := 85019, t := 267867, hrt := by decide, hc1 := Block28160.hc1328333, hpExp := Block28160.hpExp328333, ht := by decide },
  { original := ⟨28298, by norm_num⟩, p := 328333, hp := Block28160.hp328333, r := 157992, t := 320906, hrt := by decide, hc1 := Block28160.hc1328333, hpExp := Block28160.hpExp328333, ht := by decide },
  { original := ⟨28299, by norm_num⟩, p := 328333, hp := Block28160.hp328333, r := 233237, t := 67893, hrt := by decide, hc1 := Block28160.hc1328333, hpExp := Block28160.hpExp328333, ht := by decide },
  { original := ⟨28300, by norm_num⟩, p := 328343, hp := Block28160.hp328343, r := 11219, t := 134502, hrt := by decide, hc1 := Block28160.hc1328343, hpExp := Block28160.hpExp328343, ht := by decide },
  { original := ⟨28301, by norm_num⟩, p := 328357, hp := Block28160.hp328357, r := 269317, t := 235364, hrt := by decide, hc1 := Block28160.hc1328357, hpExp := Block28160.hpExp328357, ht := by decide },
  { original := ⟨28302, by norm_num⟩, p := 328373, hp := Block28160.hp328373, r := 4253, t := 310308, hrt := by decide, hc1 := Block28160.hc1328373, hpExp := Block28160.hpExp328373, ht := by decide },
  { original := ⟨28303, by norm_num⟩, p := 328379, hp := Block28160.hp328379, r := 249728, t := 322578, hrt := by decide, hc1 := Block28160.hc1328379, hpExp := Block28160.hpExp328379, ht := by decide },
  { original := ⟨28304, by norm_num⟩, p := 328381, hp := Block28160.hp328381, r := 201985, t := 292857, hrt := by decide, hc1 := Block28160.hc1328381, hpExp := Block28160.hpExp328381, ht := by decide },
  { original := ⟨28305, by norm_num⟩, p := 328421, hp := Block28160.hp328421, r := 229414, t := 78712, hrt := by decide, hc1 := Block28160.hc1328421, hpExp := Block28160.hpExp328421, ht := by decide },
  { original := ⟨28306, by norm_num⟩, p := 328439, hp := Block28160.hp328439, r := 185839, t := 286148, hrt := by decide, hc1 := Block28160.hc1328439, hpExp := Block28160.hpExp328439, ht := by decide },
  { original := ⟨28307, by norm_num⟩, p := 328439, hp := Block28160.hp328439, r := 209561, t := 193640, hrt := by decide, hc1 := Block28160.hc1328439, hpExp := Block28160.hpExp328439, ht := by decide },
  { original := ⟨28308, by norm_num⟩, p := 328439, hp := Block28160.hp328439, r := 216134, t := 177090, hrt := by decide, hc1 := Block28160.hc1328439, hpExp := Block28160.hpExp328439, ht := by decide },
  { original := ⟨28309, by norm_num⟩, p := 328481, hp := Block28160.hp328481, r := 35456, t := 185537, hrt := by decide, hc1 := Block28160.hc1328481, hpExp := Block28160.hpExp328481, ht := by decide },
  { original := ⟨28310, by norm_num⟩, p := 328513, hp := Block28160.hp328513, r := 280715, t := 279102, hrt := by decide, hc1 := Block28160.hc1328513, hpExp := Block28160.hpExp328513, ht := by decide },
  { original := ⟨28311, by norm_num⟩, p := 328543, hp := Block28160.hp328543, r := 115141, t := 86557, hrt := by decide, hc1 := Block28160.hc1328543, hpExp := Block28160.hpExp328543, ht := by decide },
  { original := ⟨28312, by norm_num⟩, p := 328579, hp := Block28160.hp328579, r := 29669, t := 195647, hrt := by decide, hc1 := Block28160.hc1328579, hpExp := Block28160.hpExp328579, ht := by decide },
  { original := ⟨28313, by norm_num⟩, p := 328579, hp := Block28160.hp328579, r := 112969, t := 281029, hrt := by decide, hc1 := Block28160.hc1328579, hpExp := Block28160.hpExp328579, ht := by decide },
  { original := ⟨28314, by norm_num⟩, p := 328579, hp := Block28160.hp328579, r := 255549, t := 180482, hrt := by decide, hc1 := Block28160.hc1328579, hpExp := Block28160.hpExp328579, ht := by decide },
  { original := ⟨28315, by norm_num⟩, p := 328589, hp := Block28160.hp328589, r := 107997, t := 120994, hrt := by decide, hc1 := Block28160.hc1328589, hpExp := Block28160.hpExp328589, ht := by decide },
  { original := ⟨28316, by norm_num⟩, p := 328633, hp := Block28160.hp328633, r := 216951, t := 45566, hrt := by decide, hc1 := Block28160.hc1328633, hpExp := Block28160.hpExp328633, ht := by decide },
  { original := ⟨28317, by norm_num⟩, p := 328637, hp := Block28160.hp328637, r := 32553, t := 86761, hrt := by decide, hc1 := Block28160.hc1328637, hpExp := Block28160.hpExp328637, ht := by decide },
  { original := ⟨28318, by norm_num⟩, p := 328667, hp := Block28160.hp328667, r := 303633, t := 116339, hrt := by decide, hc1 := Block28160.hc1328667, hpExp := Block28160.hpExp328667, ht := by decide },
  { original := ⟨28319, by norm_num⟩, p := 328687, hp := Block28160.hp328687, r := 272300, t := 130636, hrt := by decide, hc1 := Block28160.hc1328687, hpExp := Block28160.hpExp328687, ht := by decide },
  { original := ⟨28320, by norm_num⟩, p := 328709, hp := Block28160.hp328709, r := 47663, t := 243269, hrt := by decide, hc1 := Block28160.hc1328709, hpExp := Block28160.hpExp328709, ht := by decide },
  { original := ⟨28321, by norm_num⟩, p := 328721, hp := Block28160.hp328721, r := 180782, t := 301315, hrt := by decide, hc1 := Block28160.hc1328721, hpExp := Block28160.hpExp328721, ht := by decide },
  { original := ⟨28322, by norm_num⟩, p := 328777, hp := Block28160.hp328777, r := 289520, t := 326449, hrt := by decide, hc1 := Block28160.hc1328777, hpExp := Block28160.hpExp328777, ht := by decide },
  { original := ⟨28323, by norm_num⟩, p := 328787, hp := Block28160.hp328787, r := 315265, t := 184563, hrt := by decide, hc1 := Block28160.hc1328787, hpExp := Block28160.hpExp328787, ht := by decide },
  { original := ⟨28324, by norm_num⟩, p := 328789, hp := Block28160.hp328789, r := 1846, t := 201351, hrt := by decide, hc1 := Block28160.hc1328789, hpExp := Block28160.hpExp328789, ht := by decide },
  { original := ⟨28325, by norm_num⟩, p := 328813, hp := Block28160.hp328813, r := 301963, t := 244405, hrt := by decide, hc1 := Block28160.hc1328813, hpExp := Block28160.hpExp328813, ht := by decide },
  { original := ⟨28326, by norm_num⟩, p := 328829, hp := Block28160.hp328829, r := 39233, t := 42315, hrt := by decide, hc1 := Block28160.hc1328829, hpExp := Block28160.hpExp328829, ht := by decide },
  { original := ⟨28327, by norm_num⟩, p := 328829, hp := Block28160.hp328829, r := 167157, t := 72494, hrt := by decide, hc1 := Block28160.hc1328829, hpExp := Block28160.hpExp328829, ht := by decide },
  { original := ⟨28328, by norm_num⟩, p := 328829, hp := Block28160.hp328829, r := 317834, t := 214020, hrt := by decide, hc1 := Block28160.hc1328829, hpExp := Block28160.hpExp328829, ht := by decide },
  { original := ⟨28329, by norm_num⟩, p := 328837, hp := Block28160.hp328837, r := 131820, t := 299789, hrt := by decide, hc1 := Block28160.hc1328837, hpExp := Block28160.hpExp328837, ht := by decide },
  { original := ⟨28330, by norm_num⟩, p := 328847, hp := Block28160.hp328847, r := 88073, t := 227800, hrt := by decide, hc1 := Block28160.hc1328847, hpExp := Block28160.hpExp328847, ht := by decide },
  { original := ⟨28331, by norm_num⟩, p := 328847, hp := Block28160.hp328847, r := 319582, t := 311862, hrt := by decide, hc1 := Block28160.hc1328847, hpExp := Block28160.hpExp328847, ht := by decide },
  { original := ⟨28332, by norm_num⟩, p := 328847, hp := Block28160.hp328847, r := 319806, t := 118032, hrt := by decide, hc1 := Block28160.hc1328847, hpExp := Block28160.hpExp328847, ht := by decide },
  { original := ⟨28333, by norm_num⟩, p := 328891, hp := Block28160.hp328891, r := 218307, t := 222592, hrt := by decide, hc1 := Block28160.hc1328891, hpExp := Block28160.hpExp328891, ht := by decide },
  { original := ⟨28334, by norm_num⟩, p := 328897, hp := Block28160.hp328897, r := 132975, t := 132328, hrt := by decide, hc1 := Block28160.hc1328897, hpExp := Block28160.hpExp328897, ht := by decide },
  { original := ⟨28335, by norm_num⟩, p := 328901, hp := Block28160.hp328901, r := 303079, t := 160564, hrt := by decide, hc1 := Block28160.hc1328901, hpExp := Block28160.hpExp328901, ht := by decide },
  { original := ⟨28336, by norm_num⟩, p := 328931, hp := Block28160.hp328931, r := 315797, t := 251402, hrt := by decide, hc1 := Block28160.hc1328931, hpExp := Block28160.hpExp328931, ht := by decide },
  { original := ⟨28337, by norm_num⟩, p := 328961, hp := Block28160.hp328961, r := 117839, t := 135464, hrt := by decide, hc1 := Block28160.hc1328961, hpExp := Block28160.hpExp328961, ht := by decide },
  { original := ⟨28338, by norm_num⟩, p := 328981, hp := Block28160.hp328981, r := 117890, t := 141576, hrt := by decide, hc1 := Block28160.hc1328981, hpExp := Block28160.hpExp328981, ht := by decide },
  { original := ⟨28339, by norm_num⟩, p := 329027, hp := Block28160.hp329027, r := 248800, t := 104296, hrt := by decide, hc1 := Block28160.hc1329027, hpExp := Block28160.hpExp329027, ht := by decide },
  { original := ⟨28340, by norm_num⟩, p := 329053, hp := Block28160.hp329053, r := 43783, t := 234113, hrt := by decide, hc1 := Block28160.hc1329053, hpExp := Block28160.hpExp329053, ht := by decide },
  { original := ⟨28341, by norm_num⟩, p := 329053, hp := Block28160.hp329053, r := 117532, t := 27720, hrt := by decide, hc1 := Block28160.hc1329053, hpExp := Block28160.hpExp329053, ht := by decide },
  { original := ⟨28342, by norm_num⟩, p := 329053, hp := Block28160.hp329053, r := 137150, t := 67220, hrt := by decide, hc1 := Block28160.hc1329053, hpExp := Block28160.hpExp329053, ht := by decide },
  { original := ⟨28343, by norm_num⟩, p := 329083, hp := Block28160.hp329083, r := 25194, t := 33249, hrt := by decide, hc1 := Block28160.hc1329083, hpExp := Block28160.hpExp329083, ht := by decide },
  { original := ⟨28344, by norm_num⟩, p := 329083, hp := Block28160.hp329083, r := 45131, t := 112481, hrt := by decide, hc1 := Block28160.hc1329083, hpExp := Block28160.hpExp329083, ht := by decide },
  { original := ⟨28345, by norm_num⟩, p := 329083, hp := Block28160.hp329083, r := 136297, t := 183353, hrt := by decide, hc1 := Block28160.hc1329083, hpExp := Block28160.hpExp329083, ht := by decide },
  { original := ⟨28346, by norm_num⟩, p := 329089, hp := Block28160.hp329089, r := 120726, t := 235158, hrt := by decide, hc1 := Block28160.hc1329089, hpExp := Block28160.hpExp329089, ht := by decide },
  { original := ⟨28347, by norm_num⟩, p := 329123, hp := Block28160.hp329123, r := 131849, t := 10802, hrt := by decide, hc1 := Block28160.hc1329123, hpExp := Block28160.hpExp329123, ht := by decide },
  { original := ⟨28348, by norm_num⟩, p := 329123, hp := Block28160.hp329123, r := 229135, t := 258317, hrt := by decide, hc1 := Block28160.hc1329123, hpExp := Block28160.hpExp329123, ht := by decide },
  { original := ⟨28349, by norm_num⟩, p := 329123, hp := Block28160.hp329123, r := 313447, t := 60004, hrt := by decide, hc1 := Block28160.hc1329123, hpExp := Block28160.hpExp329123, ht := by decide },
  { original := ⟨28350, by norm_num⟩, p := 329167, hp := Block28160.hp329167, r := 142396, t := 185974, hrt := by decide, hc1 := Block28160.hc1329167, hpExp := Block28160.hpExp329167, ht := by decide },
  { original := ⟨28351, by norm_num⟩, p := 329201, hp := Block28160.hp329201, r := 68016, t := 111427, hrt := by decide, hc1 := Block28160.hc1329201, hpExp := Block28160.hpExp329201, ht := by decide },
  { original := ⟨28352, by norm_num⟩, p := 329209, hp := Block28160.hp329209, r := 106550, t := 208397, hrt := by decide, hc1 := Block28160.hc1329209, hpExp := Block28160.hpExp329209, ht := by decide },
  { original := ⟨28353, by norm_num⟩, p := 329209, hp := Block28160.hp329209, r := 204064, t := 76329, hrt := by decide, hc1 := Block28160.hc1329209, hpExp := Block28160.hpExp329209, ht := by decide },
  { original := ⟨28354, by norm_num⟩, p := 329209, hp := Block28160.hp329209, r := 264191, t := 44483, hrt := by decide, hc1 := Block28160.hc1329209, hpExp := Block28160.hpExp329209, ht := by decide },
  { original := ⟨28355, by norm_num⟩, p := 329233, hp := Block28160.hp329233, r := 215924, t := 280940, hrt := by decide, hc1 := Block28160.hc1329233, hpExp := Block28160.hpExp329233, ht := by decide },
  { original := ⟨28356, by norm_num⟩, p := 329233, hp := Block28160.hp329233, r := 240133, t := 301880, hrt := by decide, hc1 := Block28160.hc1329233, hpExp := Block28160.hpExp329233, ht := by decide },
  { original := ⟨28357, by norm_num⟩, p := 329233, hp := Block28160.hp329233, r := 304072, t := 75646, hrt := by decide, hc1 := Block28160.hc1329233, hpExp := Block28160.hpExp329233, ht := by decide },
  { original := ⟨28358, by norm_num⟩, p := 329257, hp := Block28160.hp329257, r := 102215, t := 169695, hrt := by decide, hc1 := Block28160.hc1329257, hpExp := Block28160.hpExp329257, ht := by decide },
  { original := ⟨28359, by norm_num⟩, p := 329267, hp := Block28160.hp329267, r := 6358, t := 141491, hrt := by decide, hc1 := Block28160.hc1329267, hpExp := Block28160.hpExp329267, ht := by decide },
  { original := ⟨28360, by norm_num⟩, p := 329267, hp := Block28160.hp329267, r := 58832, t := 74877, hrt := by decide, hc1 := Block28160.hc1329267, hpExp := Block28160.hpExp329267, ht := by decide },
  { original := ⟨28361, by norm_num⟩, p := 329267, hp := Block28160.hp329267, r := 206964, t := 112899, hrt := by decide, hc1 := Block28160.hc1329267, hpExp := Block28160.hpExp329267, ht := by decide },
  { original := ⟨28362, by norm_num⟩, p := 329269, hp := Block28160.hp329269, r := 55435, t := 321800, hrt := by decide, hc1 := Block28160.hc1329269, hpExp := Block28160.hpExp329269, ht := by decide },
  { original := ⟨28363, by norm_num⟩, p := 329269, hp := Block28160.hp329269, r := 68121, t := 281988, hrt := by decide, hc1 := Block28160.hc1329269, hpExp := Block28160.hpExp329269, ht := by decide },
  { original := ⟨28364, by norm_num⟩, p := 329269, hp := Block28160.hp329269, r := 100434, t := 54750, hrt := by decide, hc1 := Block28160.hc1329269, hpExp := Block28160.hpExp329269, ht := by decide },
  { original := ⟨28365, by norm_num⟩, p := 329281, hp := Block28160.hp329281, r := 71702, t := 67854, hrt := by decide, hc1 := Block28160.hc1329281, hpExp := Block28160.hpExp329281, ht := by decide },
  { original := ⟨28366, by norm_num⟩, p := 329281, hp := Block28160.hp329281, r := 78474, t := 101279, hrt := by decide, hc1 := Block28160.hc1329281, hpExp := Block28160.hpExp329281, ht := by decide },
  { original := ⟨28367, by norm_num⟩, p := 329281, hp := Block28160.hp329281, r := 79535, t := 160148, hrt := by decide, hc1 := Block28160.hc1329281, hpExp := Block28160.hpExp329281, ht := by decide },
  { original := ⟨28368, by norm_num⟩, p := 329297, hp := Block28160.hp329297, r := 183832, t := 166121, hrt := by decide, hc1 := Block28160.hc1329297, hpExp := Block28160.hpExp329297, ht := by decide },
  { original := ⟨28369, by norm_num⟩, p := 329299, hp := Block28160.hp329299, r := 249451, t := 257615, hrt := by decide, hc1 := Block28160.hc1329299, hpExp := Block28160.hpExp329299, ht := by decide },
  { original := ⟨28370, by norm_num⟩, p := 329333, hp := Block28160.hp329333, r := 66041, t := 151066, hrt := by decide, hc1 := Block28160.hc1329333, hpExp := Block28160.hpExp329333, ht := by decide },
  { original := ⟨28371, by norm_num⟩, p := 329333, hp := Block28160.hp329333, r := 176107, t := 207497, hrt := by decide, hc1 := Block28160.hc1329333, hpExp := Block28160.hpExp329333, ht := by decide },
  { original := ⟨28372, by norm_num⟩, p := 329333, hp := Block28160.hp329333, r := 285391, t := 300103, hrt := by decide, hc1 := Block28160.hc1329333, hpExp := Block28160.hpExp329333, ht := by decide },
  { original := ⟨28373, by norm_num⟩, p := 329347, hp := Block28160.hp329347, r := 143726, t := 73578, hrt := by decide, hc1 := Block28160.hc1329347, hpExp := Block28160.hpExp329347, ht := by decide },
  { original := ⟨28374, by norm_num⟩, p := 329387, hp := Block28160.hp329387, r := 154847, t := 127270, hrt := by decide, hc1 := Block28160.hc1329387, hpExp := Block28160.hpExp329387, ht := by decide },
  { original := ⟨28375, by norm_num⟩, p := 329393, hp := Block28160.hp329393, r := 139703, t := 72462, hrt := by decide, hc1 := Block28160.hc1329393, hpExp := Block28160.hpExp329393, ht := by decide },
  { original := ⟨28376, by norm_num⟩, p := 329401, hp := Block28160.hp329401, r := 266897, t := 197012, hrt := by decide, hc1 := Block28160.hc1329401, hpExp := Block28160.hpExp329401, ht := by decide },
  { original := ⟨28377, by norm_num⟩, p := 329431, hp := Block28160.hp329431, r := 180554, t := 59008, hrt := by decide, hc1 := Block28160.hc1329431, hpExp := Block28160.hpExp329431, ht := by decide },
  { original := ⟨28378, by norm_num⟩, p := 329431, hp := Block28160.hp329431, r := 303735, t := 156764, hrt := by decide, hc1 := Block28160.hc1329431, hpExp := Block28160.hpExp329431, ht := by decide },
  { original := ⟨28379, by norm_num⟩, p := 329431, hp := Block28160.hp329431, r := 308659, t := 113659, hrt := by decide, hc1 := Block28160.hc1329431, hpExp := Block28160.hpExp329431, ht := by decide },
  { original := ⟨28380, by norm_num⟩, p := 329471, hp := Block28160.hp329471, r := 27703, t := 125230, hrt := by decide, hc1 := Block28160.hc1329471, hpExp := Block28160.hpExp329471, ht := by decide },
  { original := ⟨28381, by norm_num⟩, p := 329473, hp := Block28160.hp329473, r := 6545, t := 135210, hrt := by decide, hc1 := Block28160.hc1329473, hpExp := Block28160.hpExp329473, ht := by decide },
  { original := ⟨28382, by norm_num⟩, p := 329503, hp := Block28160.hp329503, r := 6465, t := 212393, hrt := by decide, hc1 := Block28160.hc1329503, hpExp := Block28160.hpExp329503, ht := by decide },
  { original := ⟨28383, by norm_num⟩, p := 329503, hp := Block28160.hp329503, r := 140288, t := 87885, hrt := by decide, hc1 := Block28160.hc1329503, hpExp := Block28160.hpExp329503, ht := by decide },
  { original := ⟨28384, by norm_num⟩, p := 329503, hp := Block28160.hp329503, r := 282751, t := 29225, hrt := by decide, hc1 := Block28160.hc1329503, hpExp := Block28160.hpExp329503, ht := by decide },
  { original := ⟨28385, by norm_num⟩, p := 329533, hp := Block28160.hp329533, r := 7515, t := 214723, hrt := by decide, hc1 := Block28160.hc1329533, hpExp := Block28160.hpExp329533, ht := by decide },
  { original := ⟨28386, by norm_num⟩, p := 329551, hp := Block28160.hp329551, r := 61539, t := 311656, hrt := by decide, hc1 := Block28160.hc1329551, hpExp := Block28160.hpExp329551, ht := by decide },
  { original := ⟨28387, by norm_num⟩, p := 329551, hp := Block28160.hp329551, r := 323064, t := 144006, hrt := by decide, hc1 := Block28160.hc1329551, hpExp := Block28160.hpExp329551, ht := by decide },
  { original := ⟨28388, by norm_num⟩, p := 329551, hp := Block28160.hp329551, r := 327063, t := 203440, hrt := by decide, hc1 := Block28160.hc1329551, hpExp := Block28160.hpExp329551, ht := by decide },
  { original := ⟨28389, by norm_num⟩, p := 329591, hp := Block28160.hp329591, r := 101785, t := 173179, hrt := by decide, hc1 := Block28160.hc1329591, hpExp := Block28160.hpExp329591, ht := by decide },
  { original := ⟨28390, by norm_num⟩, p := 329591, hp := Block28160.hp329591, r := 146581, t := 199984, hrt := by decide, hc1 := Block28160.hc1329591, hpExp := Block28160.hpExp329591, ht := by decide },
  { original := ⟨28391, by norm_num⟩, p := 329591, hp := Block28160.hp329591, r := 245727, t := 286019, hrt := by decide, hc1 := Block28160.hc1329591, hpExp := Block28160.hpExp329591, ht := by decide },
  { original := ⟨28392, by norm_num⟩, p := 329597, hp := Block28160.hp329597, r := 39957, t := 151541, hrt := by decide, hc1 := Block28160.hc1329597, hpExp := Block28160.hpExp329597, ht := by decide },
  { original := ⟨28393, by norm_num⟩, p := 329597, hp := Block28160.hp329597, r := 49990, t := 62098, hrt := by decide, hc1 := Block28160.hc1329597, hpExp := Block28160.hpExp329597, ht := by decide },
  { original := ⟨28394, by norm_num⟩, p := 329597, hp := Block28160.hp329597, r := 193316, t := 115958, hrt := by decide, hc1 := Block28160.hc1329597, hpExp := Block28160.hpExp329597, ht := by decide },
  { original := ⟨28395, by norm_num⟩, p := 329603, hp := Block28160.hp329603, r := 238495, t := 6205, hrt := by decide, hc1 := Block28160.hc1329603, hpExp := Block28160.hpExp329603, ht := by decide },
  { original := ⟨28396, by norm_num⟩, p := 329617, hp := Block28160.hp329617, r := 18403, t := 294479, hrt := by decide, hc1 := Block28160.hc1329617, hpExp := Block28160.hpExp329617, ht := by decide },
  { original := ⟨28397, by norm_num⟩, p := 329629, hp := Block28160.hp329629, r := 148655, t := 81142, hrt := by decide, hc1 := Block28160.hc1329629, hpExp := Block28160.hpExp329629, ht := by decide },
  { original := ⟨28398, by norm_num⟩, p := 329629, hp := Block28160.hp329629, r := 277863, t := 135499, hrt := by decide, hc1 := Block28160.hc1329629, hpExp := Block28160.hpExp329629, ht := by decide },
  { original := ⟨28399, by norm_num⟩, p := 329629, hp := Block28160.hp329629, r := 311344, t := 112988, hrt := by decide, hc1 := Block28160.hc1329629, hpExp := Block28160.hpExp329629, ht := by decide },
  { original := ⟨28400, by norm_num⟩, p := 329639, hp := Block28160.hp329639, r := 34187, t := 85051, hrt := by decide, hc1 := Block28160.hc1329639, hpExp := Block28160.hpExp329639, ht := by decide },
  { original := ⟨28401, by norm_num⟩, p := 329657, hp := Block28160.hp329657, r := 64931, t := 241099, hrt := by decide, hc1 := Block28160.hc1329657, hpExp := Block28160.hpExp329657, ht := by decide },
  { original := ⟨28402, by norm_num⟩, p := 329663, hp := Block28160.hp329663, r := 129697, t := 296080, hrt := by decide, hc1 := Block28160.hc1329663, hpExp := Block28160.hpExp329663, ht := by decide },
  { original := ⟨28403, by norm_num⟩, p := 329671, hp := Block28160.hp329671, r := 291878, t := 102464, hrt := by decide, hc1 := Block28160.hc1329671, hpExp := Block28160.hpExp329671, ht := by decide },
  { original := ⟨28404, by norm_num⟩, p := 329687, hp := Block28160.hp329687, r := 248853, t := 318512, hrt := by decide, hc1 := Block28160.hc1329687, hpExp := Block28160.hpExp329687, ht := by decide },
  { original := ⟨28405, by norm_num⟩, p := 329711, hp := Block28160.hp329711, r := 80786, t := 106359, hrt := by decide, hc1 := Block28160.hc1329711, hpExp := Block28160.hpExp329711, ht := by decide },
  { original := ⟨28406, by norm_num⟩, p := 329723, hp := Block28160.hp329723, r := 171971, t := 272756, hrt := by decide, hc1 := Block28160.hc1329723, hpExp := Block28160.hpExp329723, ht := by decide },
  { original := ⟨28407, by norm_num⟩, p := 329729, hp := Block28160.hp329729, r := 316645, t := 314999, hrt := by decide, hc1 := Block28160.hc1329729, hpExp := Block28160.hpExp329729, ht := by decide },
  { original := ⟨28408, by norm_num⟩, p := 329773, hp := Block28160.hp329773, r := 17119, t := 125389, hrt := by decide, hc1 := Block28160.hc1329773, hpExp := Block28160.hpExp329773, ht := by decide },
  { original := ⟨28409, by norm_num⟩, p := 329773, hp := Block28160.hp329773, r := 258615, t := 299605, hrt := by decide, hc1 := Block28160.hc1329773, hpExp := Block28160.hpExp329773, ht := by decide },
  { original := ⟨28410, by norm_num⟩, p := 329773, hp := Block28160.hp329773, r := 279348, t := 234552, hrt := by decide, hc1 := Block28160.hc1329773, hpExp := Block28160.hpExp329773, ht := by decide },
  { original := ⟨28411, by norm_num⟩, p := 329789, hp := Block28160.hp329789, r := 64982, t := 254912, hrt := by decide, hc1 := Block28160.hc1329789, hpExp := Block28160.hpExp329789, ht := by decide },
  { original := ⟨28412, by norm_num⟩, p := 329789, hp := Block28160.hp329789, r := 66359, t := 83764, hrt := by decide, hc1 := Block28160.hc1329789, hpExp := Block28160.hpExp329789, ht := by decide },
  { original := ⟨28413, by norm_num⟩, p := 329789, hp := Block28160.hp329789, r := 198615, t := 320902, hrt := by decide, hc1 := Block28160.hc1329789, hpExp := Block28160.hpExp329789, ht := by decide },
  { original := ⟨28414, by norm_num⟩, p := 329801, hp := Block28160.hp329801, r := 270259, t := 600, hrt := by decide, hc1 := Block28160.hc1329801, hpExp := Block28160.hpExp329801, ht := by decide },
  { original := ⟨28415, by norm_num⟩, p := 329803, hp := Block28160.hp329803, r := 103859, t := 115950, hrt := by decide, hc1 := Block28160.hc1329803, hpExp := Block28160.hpExp329803, ht := by decide },
  { original := ⟨28416, by norm_num⟩, p := 329867, hp := Block28160.hp329867, r := 231926, t := 311291, hrt := by decide, hc1 := Block28160.hc1329867, hpExp := Block28160.hpExp329867, ht := by decide },
  { original := ⟨28417, by norm_num⟩, p := 329873, hp := Block28160.hp329873, r := 41524, t := 97536, hrt := by decide, hc1 := Block28160.hc1329873, hpExp := Block28160.hpExp329873, ht := by decide },
  { original := ⟨28418, by norm_num⟩, p := 329873, hp := Block28160.hp329873, r := 134811, t := 15437, hrt := by decide, hc1 := Block28160.hc1329873, hpExp := Block28160.hpExp329873, ht := by decide },
  { original := ⟨28419, by norm_num⟩, p := 329873, hp := Block28160.hp329873, r := 172845, t := 216900, hrt := by decide, hc1 := Block28160.hc1329873, hpExp := Block28160.hpExp329873, ht := by decide },
  { original := ⟨28420, by norm_num⟩, p := 329891, hp := Block28160.hp329891, r := 30033, t := 41481, hrt := by decide, hc1 := Block28160.hc1329891, hpExp := Block28160.hpExp329891, ht := by decide },
  { original := ⟨28421, by norm_num⟩, p := 329899, hp := Block28160.hp329899, r := 16966, t := 219947, hrt := by decide, hc1 := Block28160.hc1329899, hpExp := Block28160.hpExp329899, ht := by decide },
  { original := ⟨28422, by norm_num⟩, p := 329947, hp := Block28160.hp329947, r := 30336, t := 169006, hrt := by decide, hc1 := Block28160.hc1329947, hpExp := Block28160.hpExp329947, ht := by decide },
  { original := ⟨28423, by norm_num⟩, p := 329957, hp := Block28160.hp329957, r := 14049, t := 254155, hrt := by decide, hc1 := Block28160.hc1329957, hpExp := Block28160.hpExp329957, ht := by decide },
  { original := ⟨28424, by norm_num⟩, p := 329969, hp := Block28160.hp329969, r := 108238, t := 131018, hrt := by decide, hc1 := Block28160.hc1329969, hpExp := Block28160.hpExp329969, ht := by decide },
  { original := ⟨28425, by norm_num⟩, p := 329969, hp := Block28160.hp329969, r := 163084, t := 272544, hrt := by decide, hc1 := Block28160.hc1329969, hpExp := Block28160.hpExp329969, ht := by decide },
  { original := ⟨28426, by norm_num⟩, p := 329969, hp := Block28160.hp329969, r := 215190, t := 256376, hrt := by decide, hc1 := Block28160.hc1329969, hpExp := Block28160.hpExp329969, ht := by decide },
  { original := ⟨28427, by norm_num⟩, p := 329977, hp := Block28160.hp329977, r := 112159, t := 13272, hrt := by decide, hc1 := Block28160.hc1329977, hpExp := Block28160.hpExp329977, ht := by decide },
  { original := ⟨28428, by norm_num⟩, p := 329993, hp := Block28160.hp329993, r := 304289, t := 139147, hrt := by decide, hc1 := Block28160.hc1329993, hpExp := Block28160.hpExp329993, ht := by decide },
  { original := ⟨28429, by norm_num⟩, p := 330017, hp := Block28160.hp330017, r := 23003, t := 199292, hrt := by decide, hc1 := Block28160.hc1330017, hpExp := Block28160.hpExp330017, ht := by decide },
  { original := ⟨28430, by norm_num⟩, p := 330017, hp := Block28160.hp330017, r := 240751, t := 6577, hrt := by decide, hc1 := Block28160.hc1330017, hpExp := Block28160.hpExp330017, ht := by decide },
  { original := ⟨28431, by norm_num⟩, p := 330017, hp := Block28160.hp330017, r := 309403, t := 124148, hrt := by decide, hc1 := Block28160.hc1330017, hpExp := Block28160.hpExp330017, ht := by decide },
  { original := ⟨28432, by norm_num⟩, p := 330041, hp := Block28160.hp330041, r := 61475, t := 293895, hrt := by decide, hc1 := Block28160.hc1330041, hpExp := Block28160.hpExp330041, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime28160 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert28160 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert28160_original : CertSeq 28160 cert28160 := by intro i; fin_cases i <;> rfl

theorem cert28160_rawRoot (i : Fin 256) : rawEval (cert28160 i).p (cert28160 i).r = 0 := by
  exact cert_rawRoot (cert28160 i)

@[simp] theorem prime28160_absNorm (i : Fin 256) :
    (prime28160 i).asIdeal.absNorm = (cert28160 i).p := by
  simp [prime28160]

@[simp] theorem prime28160_inertiaDeg (i : Fin 256) :
    (prime28160 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime28160]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert28160_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert28160_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28160_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28160_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
