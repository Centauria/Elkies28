import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block51200
theorem hp630023 : Nat.Prime 630023 := by norm_num
theorem hc1630023 : (K28Cubic.c1 : ZMod 630023) ≠ 0 := by decide
theorem hpExp630023 : ¬ 630023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630029 : Nat.Prime 630029 := by norm_num
theorem hc1630029 : (K28Cubic.c1 : ZMod 630029) ≠ 0 := by decide
theorem hpExp630029 : ¬ 630029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630043 : Nat.Prime 630043 := by norm_num
theorem hc1630043 : (K28Cubic.c1 : ZMod 630043) ≠ 0 := by decide
theorem hpExp630043 : ¬ 630043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630067 : Nat.Prime 630067 := by norm_num
theorem hc1630067 : (K28Cubic.c1 : ZMod 630067) ≠ 0 := by decide
theorem hpExp630067 : ¬ 630067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630101 : Nat.Prime 630101 := by norm_num
theorem hc1630101 : (K28Cubic.c1 : ZMod 630101) ≠ 0 := by decide
theorem hpExp630101 : ¬ 630101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630107 : Nat.Prime 630107 := by norm_num
theorem hc1630107 : (K28Cubic.c1 : ZMod 630107) ≠ 0 := by decide
theorem hpExp630107 : ¬ 630107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630127 : Nat.Prime 630127 := by norm_num
theorem hc1630127 : (K28Cubic.c1 : ZMod 630127) ≠ 0 := by decide
theorem hpExp630127 : ¬ 630127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630163 : Nat.Prime 630163 := by norm_num
theorem hc1630163 : (K28Cubic.c1 : ZMod 630163) ≠ 0 := by decide
theorem hpExp630163 : ¬ 630163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630167 : Nat.Prime 630167 := by norm_num
theorem hc1630167 : (K28Cubic.c1 : ZMod 630167) ≠ 0 := by decide
theorem hpExp630167 : ¬ 630167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630181 : Nat.Prime 630181 := by norm_num
theorem hc1630181 : (K28Cubic.c1 : ZMod 630181) ≠ 0 := by decide
theorem hpExp630181 : ¬ 630181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630193 : Nat.Prime 630193 := by norm_num
theorem hc1630193 : (K28Cubic.c1 : ZMod 630193) ≠ 0 := by decide
theorem hpExp630193 : ¬ 630193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630197 : Nat.Prime 630197 := by norm_num
theorem hc1630197 : (K28Cubic.c1 : ZMod 630197) ≠ 0 := by decide
theorem hpExp630197 : ¬ 630197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630263 : Nat.Prime 630263 := by norm_num
theorem hc1630263 : (K28Cubic.c1 : ZMod 630263) ≠ 0 := by decide
theorem hpExp630263 : ¬ 630263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630281 : Nat.Prime 630281 := by norm_num
theorem hc1630281 : (K28Cubic.c1 : ZMod 630281) ≠ 0 := by decide
theorem hpExp630281 : ¬ 630281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630299 : Nat.Prime 630299 := by norm_num
theorem hc1630299 : (K28Cubic.c1 : ZMod 630299) ≠ 0 := by decide
theorem hpExp630299 : ¬ 630299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630319 : Nat.Prime 630319 := by norm_num
theorem hc1630319 : (K28Cubic.c1 : ZMod 630319) ≠ 0 := by decide
theorem hpExp630319 : ¬ 630319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630349 : Nat.Prime 630349 := by norm_num
theorem hc1630349 : (K28Cubic.c1 : ZMod 630349) ≠ 0 := by decide
theorem hpExp630349 : ¬ 630349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630353 : Nat.Prime 630353 := by norm_num
theorem hc1630353 : (K28Cubic.c1 : ZMod 630353) ≠ 0 := by decide
theorem hpExp630353 : ¬ 630353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630391 : Nat.Prime 630391 := by norm_num
theorem hc1630391 : (K28Cubic.c1 : ZMod 630391) ≠ 0 := by decide
theorem hpExp630391 : ¬ 630391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630467 : Nat.Prime 630467 := by norm_num
theorem hc1630467 : (K28Cubic.c1 : ZMod 630467) ≠ 0 := by decide
theorem hpExp630467 : ¬ 630467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630493 : Nat.Prime 630493 := by norm_num
theorem hc1630493 : (K28Cubic.c1 : ZMod 630493) ≠ 0 := by decide
theorem hpExp630493 : ¬ 630493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630523 : Nat.Prime 630523 := by norm_num
theorem hc1630523 : (K28Cubic.c1 : ZMod 630523) ≠ 0 := by decide
theorem hpExp630523 : ¬ 630523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630529 : Nat.Prime 630529 := by norm_num
theorem hc1630529 : (K28Cubic.c1 : ZMod 630529) ≠ 0 := by decide
theorem hpExp630529 : ¬ 630529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630577 : Nat.Prime 630577 := by norm_num
theorem hc1630577 : (K28Cubic.c1 : ZMod 630577) ≠ 0 := by decide
theorem hpExp630577 : ¬ 630577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630593 : Nat.Prime 630593 := by norm_num
theorem hc1630593 : (K28Cubic.c1 : ZMod 630593) ≠ 0 := by decide
theorem hpExp630593 : ¬ 630593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630607 : Nat.Prime 630607 := by norm_num
theorem hc1630607 : (K28Cubic.c1 : ZMod 630607) ≠ 0 := by decide
theorem hpExp630607 : ¬ 630607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630677 : Nat.Prime 630677 := by norm_num
theorem hc1630677 : (K28Cubic.c1 : ZMod 630677) ≠ 0 := by decide
theorem hpExp630677 : ¬ 630677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630701 : Nat.Prime 630701 := by norm_num
theorem hc1630701 : (K28Cubic.c1 : ZMod 630701) ≠ 0 := by decide
theorem hpExp630701 : ¬ 630701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630709 : Nat.Prime 630709 := by norm_num
theorem hc1630709 : (K28Cubic.c1 : ZMod 630709) ≠ 0 := by decide
theorem hpExp630709 : ¬ 630709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630719 : Nat.Prime 630719 := by norm_num
theorem hc1630719 : (K28Cubic.c1 : ZMod 630719) ≠ 0 := by decide
theorem hpExp630719 : ¬ 630719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630737 : Nat.Prime 630737 := by norm_num
theorem hc1630737 : (K28Cubic.c1 : ZMod 630737) ≠ 0 := by decide
theorem hpExp630737 : ¬ 630737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630797 : Nat.Prime 630797 := by norm_num
theorem hc1630797 : (K28Cubic.c1 : ZMod 630797) ≠ 0 := by decide
theorem hpExp630797 : ¬ 630797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630803 : Nat.Prime 630803 := by norm_num
theorem hc1630803 : (K28Cubic.c1 : ZMod 630803) ≠ 0 := by decide
theorem hpExp630803 : ¬ 630803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630823 : Nat.Prime 630823 := by norm_num
theorem hc1630823 : (K28Cubic.c1 : ZMod 630823) ≠ 0 := by decide
theorem hpExp630823 : ¬ 630823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630863 : Nat.Prime 630863 := by norm_num
theorem hc1630863 : (K28Cubic.c1 : ZMod 630863) ≠ 0 := by decide
theorem hpExp630863 : ¬ 630863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630871 : Nat.Prime 630871 := by norm_num
theorem hc1630871 : (K28Cubic.c1 : ZMod 630871) ≠ 0 := by decide
theorem hpExp630871 : ¬ 630871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630899 : Nat.Prime 630899 := by norm_num
theorem hc1630899 : (K28Cubic.c1 : ZMod 630899) ≠ 0 := by decide
theorem hpExp630899 : ¬ 630899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630907 : Nat.Prime 630907 := by norm_num
theorem hc1630907 : (K28Cubic.c1 : ZMod 630907) ≠ 0 := by decide
theorem hpExp630907 : ¬ 630907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630919 : Nat.Prime 630919 := by norm_num
theorem hc1630919 : (K28Cubic.c1 : ZMod 630919) ≠ 0 := by decide
theorem hpExp630919 : ¬ 630919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630997 : Nat.Prime 630997 := by norm_num
theorem hc1630997 : (K28Cubic.c1 : ZMod 630997) ≠ 0 := by decide
theorem hpExp630997 : ¬ 630997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631003 : Nat.Prime 631003 := by norm_num
theorem hc1631003 : (K28Cubic.c1 : ZMod 631003) ≠ 0 := by decide
theorem hpExp631003 : ¬ 631003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631013 : Nat.Prime 631013 := by norm_num
theorem hc1631013 : (K28Cubic.c1 : ZMod 631013) ≠ 0 := by decide
theorem hpExp631013 : ¬ 631013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631039 : Nat.Prime 631039 := by norm_num
theorem hc1631039 : (K28Cubic.c1 : ZMod 631039) ≠ 0 := by decide
theorem hpExp631039 : ¬ 631039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631061 : Nat.Prime 631061 := by norm_num
theorem hc1631061 : (K28Cubic.c1 : ZMod 631061) ≠ 0 := by decide
theorem hpExp631061 : ¬ 631061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631121 : Nat.Prime 631121 := by norm_num
theorem hc1631121 : (K28Cubic.c1 : ZMod 631121) ≠ 0 := by decide
theorem hpExp631121 : ¬ 631121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631133 : Nat.Prime 631133 := by norm_num
theorem hc1631133 : (K28Cubic.c1 : ZMod 631133) ≠ 0 := by decide
theorem hpExp631133 : ¬ 631133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631139 : Nat.Prime 631139 := by norm_num
theorem hc1631139 : (K28Cubic.c1 : ZMod 631139) ≠ 0 := by decide
theorem hpExp631139 : ¬ 631139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631151 : Nat.Prime 631151 := by norm_num
theorem hc1631151 : (K28Cubic.c1 : ZMod 631151) ≠ 0 := by decide
theorem hpExp631151 : ¬ 631151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631153 : Nat.Prime 631153 := by norm_num
theorem hc1631153 : (K28Cubic.c1 : ZMod 631153) ≠ 0 := by decide
theorem hpExp631153 : ¬ 631153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631157 : Nat.Prime 631157 := by norm_num
theorem hc1631157 : (K28Cubic.c1 : ZMod 631157) ≠ 0 := by decide
theorem hpExp631157 : ¬ 631157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631171 : Nat.Prime 631171 := by norm_num
theorem hc1631171 : (K28Cubic.c1 : ZMod 631171) ≠ 0 := by decide
theorem hpExp631171 : ¬ 631171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631187 : Nat.Prime 631187 := by norm_num
theorem hc1631187 : (K28Cubic.c1 : ZMod 631187) ≠ 0 := by decide
theorem hpExp631187 : ¬ 631187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631247 : Nat.Prime 631247 := by norm_num
theorem hc1631247 : (K28Cubic.c1 : ZMod 631247) ≠ 0 := by decide
theorem hpExp631247 : ¬ 631247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631249 : Nat.Prime 631249 := by norm_num
theorem hc1631249 : (K28Cubic.c1 : ZMod 631249) ≠ 0 := by decide
theorem hpExp631249 : ¬ 631249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631259 : Nat.Prime 631259 := by norm_num
theorem hc1631259 : (K28Cubic.c1 : ZMod 631259) ≠ 0 := by decide
theorem hpExp631259 : ¬ 631259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631271 : Nat.Prime 631271 := by norm_num
theorem hc1631271 : (K28Cubic.c1 : ZMod 631271) ≠ 0 := by decide
theorem hpExp631271 : ¬ 631271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631307 : Nat.Prime 631307 := by norm_num
theorem hc1631307 : (K28Cubic.c1 : ZMod 631307) ≠ 0 := by decide
theorem hpExp631307 : ¬ 631307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631339 : Nat.Prime 631339 := by norm_num
theorem hc1631339 : (K28Cubic.c1 : ZMod 631339) ≠ 0 := by decide
theorem hpExp631339 : ¬ 631339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631357 : Nat.Prime 631357 := by norm_num
theorem hc1631357 : (K28Cubic.c1 : ZMod 631357) ≠ 0 := by decide
theorem hpExp631357 : ¬ 631357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631361 : Nat.Prime 631361 := by norm_num
theorem hc1631361 : (K28Cubic.c1 : ZMod 631361) ≠ 0 := by decide
theorem hpExp631361 : ¬ 631361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631387 : Nat.Prime 631387 := by norm_num
theorem hc1631387 : (K28Cubic.c1 : ZMod 631387) ≠ 0 := by decide
theorem hpExp631387 : ¬ 631387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631409 : Nat.Prime 631409 := by norm_num
theorem hc1631409 : (K28Cubic.c1 : ZMod 631409) ≠ 0 := by decide
theorem hpExp631409 : ¬ 631409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631429 : Nat.Prime 631429 := by norm_num
theorem hc1631429 : (K28Cubic.c1 : ZMod 631429) ≠ 0 := by decide
theorem hpExp631429 : ¬ 631429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631453 : Nat.Prime 631453 := by norm_num
theorem hc1631453 : (K28Cubic.c1 : ZMod 631453) ≠ 0 := by decide
theorem hpExp631453 : ¬ 631453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631457 : Nat.Prime 631457 := by norm_num
theorem hc1631457 : (K28Cubic.c1 : ZMod 631457) ≠ 0 := by decide
theorem hpExp631457 : ¬ 631457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631469 : Nat.Prime 631469 := by norm_num
theorem hc1631469 : (K28Cubic.c1 : ZMod 631469) ≠ 0 := by decide
theorem hpExp631469 : ¬ 631469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631483 : Nat.Prime 631483 := by norm_num
theorem hc1631483 : (K28Cubic.c1 : ZMod 631483) ≠ 0 := by decide
theorem hpExp631483 : ¬ 631483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631487 : Nat.Prime 631487 := by norm_num
theorem hc1631487 : (K28Cubic.c1 : ZMod 631487) ≠ 0 := by decide
theorem hpExp631487 : ¬ 631487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631507 : Nat.Prime 631507 := by norm_num
theorem hc1631507 : (K28Cubic.c1 : ZMod 631507) ≠ 0 := by decide
theorem hpExp631507 : ¬ 631507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631513 : Nat.Prime 631513 := by norm_num
theorem hc1631513 : (K28Cubic.c1 : ZMod 631513) ≠ 0 := by decide
theorem hpExp631513 : ¬ 631513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631529 : Nat.Prime 631529 := by norm_num
theorem hc1631529 : (K28Cubic.c1 : ZMod 631529) ≠ 0 := by decide
theorem hpExp631529 : ¬ 631529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631531 : Nat.Prime 631531 := by norm_num
theorem hc1631531 : (K28Cubic.c1 : ZMod 631531) ≠ 0 := by decide
theorem hpExp631531 : ¬ 631531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631573 : Nat.Prime 631573 := by norm_num
theorem hc1631573 : (K28Cubic.c1 : ZMod 631573) ≠ 0 := by decide
theorem hpExp631573 : ¬ 631573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631583 : Nat.Prime 631583 := by norm_num
theorem hc1631583 : (K28Cubic.c1 : ZMod 631583) ≠ 0 := by decide
theorem hpExp631583 : ¬ 631583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631597 : Nat.Prime 631597 := by norm_num
theorem hc1631597 : (K28Cubic.c1 : ZMod 631597) ≠ 0 := by decide
theorem hpExp631597 : ¬ 631597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631619 : Nat.Prime 631619 := by norm_num
theorem hc1631619 : (K28Cubic.c1 : ZMod 631619) ≠ 0 := by decide
theorem hpExp631619 : ¬ 631619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631643 : Nat.Prime 631643 := by norm_num
theorem hc1631643 : (K28Cubic.c1 : ZMod 631643) ≠ 0 := by decide
theorem hpExp631643 : ¬ 631643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631679 : Nat.Prime 631679 := by norm_num
theorem hc1631679 : (K28Cubic.c1 : ZMod 631679) ≠ 0 := by decide
theorem hpExp631679 : ¬ 631679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631681 : Nat.Prime 631681 := by norm_num
theorem hc1631681 : (K28Cubic.c1 : ZMod 631681) ≠ 0 := by decide
theorem hpExp631681 : ¬ 631681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631711 : Nat.Prime 631711 := by norm_num
theorem hc1631711 : (K28Cubic.c1 : ZMod 631711) ≠ 0 := by decide
theorem hpExp631711 : ¬ 631711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631723 : Nat.Prime 631723 := by norm_num
theorem hc1631723 : (K28Cubic.c1 : ZMod 631723) ≠ 0 := by decide
theorem hpExp631723 : ¬ 631723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631733 : Nat.Prime 631733 := by norm_num
theorem hc1631733 : (K28Cubic.c1 : ZMod 631733) ≠ 0 := by decide
theorem hpExp631733 : ¬ 631733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631739 : Nat.Prime 631739 := by norm_num
theorem hc1631739 : (K28Cubic.c1 : ZMod 631739) ≠ 0 := by decide
theorem hpExp631739 : ¬ 631739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631751 : Nat.Prime 631751 := by norm_num
theorem hc1631751 : (K28Cubic.c1 : ZMod 631751) ≠ 0 := by decide
theorem hpExp631751 : ¬ 631751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631789 : Nat.Prime 631789 := by norm_num
theorem hc1631789 : (K28Cubic.c1 : ZMod 631789) ≠ 0 := by decide
theorem hpExp631789 : ¬ 631789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631817 : Nat.Prime 631817 := by norm_num
theorem hc1631817 : (K28Cubic.c1 : ZMod 631817) ≠ 0 := by decide
theorem hpExp631817 : ¬ 631817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631819 : Nat.Prime 631819 := by norm_num
theorem hc1631819 : (K28Cubic.c1 : ZMod 631819) ≠ 0 := by decide
theorem hpExp631819 : ¬ 631819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631843 : Nat.Prime 631843 := by norm_num
theorem hc1631843 : (K28Cubic.c1 : ZMod 631843) ≠ 0 := by decide
theorem hpExp631843 : ¬ 631843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631853 : Nat.Prime 631853 := by norm_num
theorem hc1631853 : (K28Cubic.c1 : ZMod 631853) ≠ 0 := by decide
theorem hpExp631853 : ¬ 631853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631859 : Nat.Prime 631859 := by norm_num
theorem hc1631859 : (K28Cubic.c1 : ZMod 631859) ≠ 0 := by decide
theorem hpExp631859 : ¬ 631859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631861 : Nat.Prime 631861 := by norm_num
theorem hc1631861 : (K28Cubic.c1 : ZMod 631861) ≠ 0 := by decide
theorem hpExp631861 : ¬ 631861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631867 : Nat.Prime 631867 := by norm_num
theorem hc1631867 : (K28Cubic.c1 : ZMod 631867) ≠ 0 := by decide
theorem hpExp631867 : ¬ 631867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631889 : Nat.Prime 631889 := by norm_num
theorem hc1631889 : (K28Cubic.c1 : ZMod 631889) ≠ 0 := by decide
theorem hpExp631889 : ¬ 631889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631931 : Nat.Prime 631931 := by norm_num
theorem hc1631931 : (K28Cubic.c1 : ZMod 631931) ≠ 0 := by decide
theorem hpExp631931 : ¬ 631931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631937 : Nat.Prime 631937 := by norm_num
theorem hc1631937 : (K28Cubic.c1 : ZMod 631937) ≠ 0 := by decide
theorem hpExp631937 : ¬ 631937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631979 : Nat.Prime 631979 := by norm_num
theorem hc1631979 : (K28Cubic.c1 : ZMod 631979) ≠ 0 := by decide
theorem hpExp631979 : ¬ 631979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631987 : Nat.Prime 631987 := by norm_num
theorem hc1631987 : (K28Cubic.c1 : ZMod 631987) ≠ 0 := by decide
theorem hpExp631987 : ¬ 631987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631991 : Nat.Prime 631991 := by norm_num
theorem hc1631991 : (K28Cubic.c1 : ZMod 631991) ≠ 0 := by decide
theorem hpExp631991 : ¬ 631991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp631993 : Nat.Prime 631993 := by norm_num
theorem hc1631993 : (K28Cubic.c1 : ZMod 631993) ≠ 0 := by decide
theorem hpExp631993 : ¬ 631993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 631993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632029 : Nat.Prime 632029 := by norm_num
theorem hc1632029 : (K28Cubic.c1 : ZMod 632029) ≠ 0 := by decide
theorem hpExp632029 : ¬ 632029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632041 : Nat.Prime 632041 := by norm_num
theorem hc1632041 : (K28Cubic.c1 : ZMod 632041) ≠ 0 := by decide
theorem hpExp632041 : ¬ 632041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632089 : Nat.Prime 632089 := by norm_num
theorem hc1632089 : (K28Cubic.c1 : ZMod 632089) ≠ 0 := by decide
theorem hpExp632089 : ¬ 632089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632123 : Nat.Prime 632123 := by norm_num
theorem hc1632123 : (K28Cubic.c1 : ZMod 632123) ≠ 0 := by decide
theorem hpExp632123 : ¬ 632123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632141 : Nat.Prime 632141 := by norm_num
theorem hc1632141 : (K28Cubic.c1 : ZMod 632141) ≠ 0 := by decide
theorem hpExp632141 : ¬ 632141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632147 : Nat.Prime 632147 := by norm_num
theorem hc1632147 : (K28Cubic.c1 : ZMod 632147) ≠ 0 := by decide
theorem hpExp632147 : ¬ 632147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632189 : Nat.Prime 632189 := by norm_num
theorem hc1632189 : (K28Cubic.c1 : ZMod 632189) ≠ 0 := by decide
theorem hpExp632189 : ¬ 632189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632209 : Nat.Prime 632209 := by norm_num
theorem hc1632209 : (K28Cubic.c1 : ZMod 632209) ≠ 0 := by decide
theorem hpExp632209 : ¬ 632209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632221 : Nat.Prime 632221 := by norm_num
theorem hc1632221 : (K28Cubic.c1 : ZMod 632221) ≠ 0 := by decide
theorem hpExp632221 : ¬ 632221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632227 : Nat.Prime 632227 := by norm_num
theorem hc1632227 : (K28Cubic.c1 : ZMod 632227) ≠ 0 := by decide
theorem hpExp632227 : ¬ 632227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632231 : Nat.Prime 632231 := by norm_num
theorem hc1632231 : (K28Cubic.c1 : ZMod 632231) ≠ 0 := by decide
theorem hpExp632231 : ¬ 632231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632251 : Nat.Prime 632251 := by norm_num
theorem hc1632251 : (K28Cubic.c1 : ZMod 632251) ≠ 0 := by decide
theorem hpExp632251 : ¬ 632251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632323 : Nat.Prime 632323 := by norm_num
theorem hc1632323 : (K28Cubic.c1 : ZMod 632323) ≠ 0 := by decide
theorem hpExp632323 : ¬ 632323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632327 : Nat.Prime 632327 := by norm_num
theorem hc1632327 : (K28Cubic.c1 : ZMod 632327) ≠ 0 := by decide
theorem hpExp632327 : ¬ 632327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632329 : Nat.Prime 632329 := by norm_num
theorem hc1632329 : (K28Cubic.c1 : ZMod 632329) ≠ 0 := by decide
theorem hpExp632329 : ¬ 632329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632351 : Nat.Prime 632351 := by norm_num
theorem hc1632351 : (K28Cubic.c1 : ZMod 632351) ≠ 0 := by decide
theorem hpExp632351 : ¬ 632351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632353 : Nat.Prime 632353 := by norm_num
theorem hc1632353 : (K28Cubic.c1 : ZMod 632353) ≠ 0 := by decide
theorem hpExp632353 : ¬ 632353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632381 : Nat.Prime 632381 := by norm_num
theorem hc1632381 : (K28Cubic.c1 : ZMod 632381) ≠ 0 := by decide
theorem hpExp632381 : ¬ 632381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632389 : Nat.Prime 632389 := by norm_num
theorem hc1632389 : (K28Cubic.c1 : ZMod 632389) ≠ 0 := by decide
theorem hpExp632389 : ¬ 632389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632393 : Nat.Prime 632393 := by norm_num
theorem hc1632393 : (K28Cubic.c1 : ZMod 632393) ≠ 0 := by decide
theorem hpExp632393 : ¬ 632393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632447 : Nat.Prime 632447 := by norm_num
theorem hc1632447 : (K28Cubic.c1 : ZMod 632447) ≠ 0 := by decide
theorem hpExp632447 : ¬ 632447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632459 : Nat.Prime 632459 := by norm_num
theorem hc1632459 : (K28Cubic.c1 : ZMod 632459) ≠ 0 := by decide
theorem hpExp632459 : ¬ 632459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632483 : Nat.Prime 632483 := by norm_num
theorem hc1632483 : (K28Cubic.c1 : ZMod 632483) ≠ 0 := by decide
theorem hpExp632483 : ¬ 632483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632501 : Nat.Prime 632501 := by norm_num
theorem hc1632501 : (K28Cubic.c1 : ZMod 632501) ≠ 0 := by decide
theorem hpExp632501 : ¬ 632501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632521 : Nat.Prime 632521 := by norm_num
theorem hc1632521 : (K28Cubic.c1 : ZMod 632521) ≠ 0 := by decide
theorem hpExp632521 : ¬ 632521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632561 : Nat.Prime 632561 := by norm_num
theorem hc1632561 : (K28Cubic.c1 : ZMod 632561) ≠ 0 := by decide
theorem hpExp632561 : ¬ 632561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632591 : Nat.Prime 632591 := by norm_num
theorem hc1632591 : (K28Cubic.c1 : ZMod 632591) ≠ 0 := by decide
theorem hpExp632591 : ¬ 632591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632627 : Nat.Prime 632627 := by norm_num
theorem hc1632627 : (K28Cubic.c1 : ZMod 632627) ≠ 0 := by decide
theorem hpExp632627 : ¬ 632627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632629 : Nat.Prime 632629 := by norm_num
theorem hc1632629 : (K28Cubic.c1 : ZMod 632629) ≠ 0 := by decide
theorem hpExp632629 : ¬ 632629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632647 : Nat.Prime 632647 := by norm_num
theorem hc1632647 : (K28Cubic.c1 : ZMod 632647) ≠ 0 := by decide
theorem hpExp632647 : ¬ 632647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632669 : Nat.Prime 632669 := by norm_num
theorem hc1632669 : (K28Cubic.c1 : ZMod 632669) ≠ 0 := by decide
theorem hpExp632669 : ¬ 632669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632699 : Nat.Prime 632699 := by norm_num
theorem hc1632699 : (K28Cubic.c1 : ZMod 632699) ≠ 0 := by decide
theorem hpExp632699 : ¬ 632699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632713 : Nat.Prime 632713 := by norm_num
theorem hc1632713 : (K28Cubic.c1 : ZMod 632713) ≠ 0 := by decide
theorem hpExp632713 : ¬ 632713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632717 : Nat.Prime 632717 := by norm_num
theorem hc1632717 : (K28Cubic.c1 : ZMod 632717) ≠ 0 := by decide
theorem hpExp632717 : ¬ 632717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632743 : Nat.Prime 632743 := by norm_num
theorem hc1632743 : (K28Cubic.c1 : ZMod 632743) ≠ 0 := by decide
theorem hpExp632743 : ¬ 632743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632777 : Nat.Prime 632777 := by norm_num
theorem hc1632777 : (K28Cubic.c1 : ZMod 632777) ≠ 0 := by decide
theorem hpExp632777 : ¬ 632777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632843 : Nat.Prime 632843 := by norm_num
theorem hc1632843 : (K28Cubic.c1 : ZMod 632843) ≠ 0 := by decide
theorem hpExp632843 : ¬ 632843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632851 : Nat.Prime 632851 := by norm_num
theorem hc1632851 : (K28Cubic.c1 : ZMod 632851) ≠ 0 := by decide
theorem hpExp632851 : ¬ 632851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632881 : Nat.Prime 632881 := by norm_num
theorem hc1632881 : (K28Cubic.c1 : ZMod 632881) ≠ 0 := by decide
theorem hpExp632881 : ¬ 632881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632897 : Nat.Prime 632897 := by norm_num
theorem hc1632897 : (K28Cubic.c1 : ZMod 632897) ≠ 0 := by decide
theorem hpExp632897 : ¬ 632897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632911 : Nat.Prime 632911 := by norm_num
theorem hc1632911 : (K28Cubic.c1 : ZMod 632911) ≠ 0 := by decide
theorem hpExp632911 : ¬ 632911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632939 : Nat.Prime 632939 := by norm_num
theorem hc1632939 : (K28Cubic.c1 : ZMod 632939) ≠ 0 := by decide
theorem hpExp632939 : ¬ 632939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632941 : Nat.Prime 632941 := by norm_num
theorem hc1632941 : (K28Cubic.c1 : ZMod 632941) ≠ 0 := by decide
theorem hpExp632941 : ¬ 632941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632971 : Nat.Prime 632971 := by norm_num
theorem hc1632971 : (K28Cubic.c1 : ZMod 632971) ≠ 0 := by decide
theorem hpExp632971 : ¬ 632971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp632987 : Nat.Prime 632987 := by norm_num
theorem hc1632987 : (K28Cubic.c1 : ZMod 632987) ≠ 0 := by decide
theorem hpExp632987 : ¬ 632987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 632987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633037 : Nat.Prime 633037 := by norm_num
theorem hc1633037 : (K28Cubic.c1 : ZMod 633037) ≠ 0 := by decide
theorem hpExp633037 : ¬ 633037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633053 : Nat.Prime 633053 := by norm_num
theorem hc1633053 : (K28Cubic.c1 : ZMod 633053) ≠ 0 := by decide
theorem hpExp633053 : ¬ 633053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633079 : Nat.Prime 633079 := by norm_num
theorem hc1633079 : (K28Cubic.c1 : ZMod 633079) ≠ 0 := by decide
theorem hpExp633079 : ¬ 633079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633151 : Nat.Prime 633151 := by norm_num
theorem hc1633151 : (K28Cubic.c1 : ZMod 633151) ≠ 0 := by decide
theorem hpExp633151 : ¬ 633151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633161 : Nat.Prime 633161 := by norm_num
theorem hc1633161 : (K28Cubic.c1 : ZMod 633161) ≠ 0 := by decide
theorem hpExp633161 : ¬ 633161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633197 : Nat.Prime 633197 := by norm_num
theorem hc1633197 : (K28Cubic.c1 : ZMod 633197) ≠ 0 := by decide
theorem hpExp633197 : ¬ 633197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633209 : Nat.Prime 633209 := by norm_num
theorem hc1633209 : (K28Cubic.c1 : ZMod 633209) ≠ 0 := by decide
theorem hpExp633209 : ¬ 633209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633253 : Nat.Prime 633253 := by norm_num
theorem hc1633253 : (K28Cubic.c1 : ZMod 633253) ≠ 0 := by decide
theorem hpExp633253 : ¬ 633253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633263 : Nat.Prime 633263 := by norm_num
theorem hc1633263 : (K28Cubic.c1 : ZMod 633263) ≠ 0 := by decide
theorem hpExp633263 : ¬ 633263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633271 : Nat.Prime 633271 := by norm_num
theorem hc1633271 : (K28Cubic.c1 : ZMod 633271) ≠ 0 := by decide
theorem hpExp633271 : ¬ 633271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633317 : Nat.Prime 633317 := by norm_num
theorem hc1633317 : (K28Cubic.c1 : ZMod 633317) ≠ 0 := by decide
theorem hpExp633317 : ¬ 633317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633337 : Nat.Prime 633337 := by norm_num
theorem hc1633337 : (K28Cubic.c1 : ZMod 633337) ≠ 0 := by decide
theorem hpExp633337 : ¬ 633337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633359 : Nat.Prime 633359 := by norm_num
theorem hc1633359 : (K28Cubic.c1 : ZMod 633359) ≠ 0 := by decide
theorem hpExp633359 : ¬ 633359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633379 : Nat.Prime 633379 := by norm_num
theorem hc1633379 : (K28Cubic.c1 : ZMod 633379) ≠ 0 := by decide
theorem hpExp633379 : ¬ 633379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633383 : Nat.Prime 633383 := by norm_num
theorem hc1633383 : (K28Cubic.c1 : ZMod 633383) ≠ 0 := by decide
theorem hpExp633383 : ¬ 633383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633401 : Nat.Prime 633401 := by norm_num
theorem hc1633401 : (K28Cubic.c1 : ZMod 633401) ≠ 0 := by decide
theorem hpExp633401 : ¬ 633401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633407 : Nat.Prime 633407 := by norm_num
theorem hc1633407 : (K28Cubic.c1 : ZMod 633407) ≠ 0 := by decide
theorem hpExp633407 : ¬ 633407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633449 : Nat.Prime 633449 := by norm_num
theorem hc1633449 : (K28Cubic.c1 : ZMod 633449) ≠ 0 := by decide
theorem hpExp633449 : ¬ 633449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633463 : Nat.Prime 633463 := by norm_num
theorem hc1633463 : (K28Cubic.c1 : ZMod 633463) ≠ 0 := by decide
theorem hpExp633463 : ¬ 633463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633467 : Nat.Prime 633467 := by norm_num
theorem hc1633467 : (K28Cubic.c1 : ZMod 633467) ≠ 0 := by decide
theorem hpExp633467 : ¬ 633467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633497 : Nat.Prime 633497 := by norm_num
theorem hc1633497 : (K28Cubic.c1 : ZMod 633497) ≠ 0 := by decide
theorem hpExp633497 : ¬ 633497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp633569 : Nat.Prime 633569 := by norm_num
theorem hc1633569 : (K28Cubic.c1 : ZMod 633569) ≠ 0 := by decide
theorem hpExp633569 : ¬ 633569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 633569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block51200

/-- Raw-root certificates 51200 through 51455; original columns are stored explicitly. -/
def cert51200 : Fin 256 → RootCert := ![
  { original := ⟨51217, by norm_num⟩, p := 630023, hp := Block51200.hp630023, r := 368213, t := 390121, hrt := by decide, hc1 := Block51200.hc1630023, hpExp := Block51200.hpExp630023, ht := by decide },
  { original := ⟨51218, by norm_num⟩, p := 630029, hp := Block51200.hp630029, r := 600197, t := 581949, hrt := by decide, hc1 := Block51200.hc1630029, hpExp := Block51200.hpExp630029, ht := by decide },
  { original := ⟨51219, by norm_num⟩, p := 630043, hp := Block51200.hp630043, r := 72004, t := 62921, hrt := by decide, hc1 := Block51200.hc1630043, hpExp := Block51200.hpExp630043, ht := by decide },
  { original := ⟨51220, by norm_num⟩, p := 630067, hp := Block51200.hp630067, r := 476735, t := 355071, hrt := by decide, hc1 := Block51200.hc1630067, hpExp := Block51200.hpExp630067, ht := by decide },
  { original := ⟨51221, by norm_num⟩, p := 630101, hp := Block51200.hp630101, r := 92207, t := 519629, hrt := by decide, hc1 := Block51200.hc1630101, hpExp := Block51200.hpExp630101, ht := by decide },
  { original := ⟨51222, by norm_num⟩, p := 630101, hp := Block51200.hp630101, r := 127291, t := 276572, hrt := by decide, hc1 := Block51200.hc1630101, hpExp := Block51200.hpExp630101, ht := by decide },
  { original := ⟨51223, by norm_num⟩, p := 630101, hp := Block51200.hp630101, r := 340928, t := 464001, hrt := by decide, hc1 := Block51200.hc1630101, hpExp := Block51200.hpExp630101, ht := by decide },
  { original := ⟨51224, by norm_num⟩, p := 630107, hp := Block51200.hp630107, r := 544046, t := 553568, hrt := by decide, hc1 := Block51200.hc1630107, hpExp := Block51200.hpExp630107, ht := by decide },
  { original := ⟨51225, by norm_num⟩, p := 630127, hp := Block51200.hp630127, r := 221997, t := 136316, hrt := by decide, hc1 := Block51200.hc1630127, hpExp := Block51200.hpExp630127, ht := by decide },
  { original := ⟨51226, by norm_num⟩, p := 630163, hp := Block51200.hp630163, r := 142001, t := 400860, hrt := by decide, hc1 := Block51200.hc1630163, hpExp := Block51200.hpExp630163, ht := by decide },
  { original := ⟨51227, by norm_num⟩, p := 630167, hp := Block51200.hp630167, r := 495510, t := 104697, hrt := by decide, hc1 := Block51200.hc1630167, hpExp := Block51200.hpExp630167, ht := by decide },
  { original := ⟨51228, by norm_num⟩, p := 630181, hp := Block51200.hp630181, r := 69568, t := 392240, hrt := by decide, hc1 := Block51200.hc1630181, hpExp := Block51200.hpExp630181, ht := by decide },
  { original := ⟨51229, by norm_num⟩, p := 630193, hp := Block51200.hp630193, r := 358048, t := 453834, hrt := by decide, hc1 := Block51200.hc1630193, hpExp := Block51200.hpExp630193, ht := by decide },
  { original := ⟨51230, by norm_num⟩, p := 630197, hp := Block51200.hp630197, r := 60348, t := 158555, hrt := by decide, hc1 := Block51200.hc1630197, hpExp := Block51200.hpExp630197, ht := by decide },
  { original := ⟨51231, by norm_num⟩, p := 630263, hp := Block51200.hp630263, r := 177969, t := 294476, hrt := by decide, hc1 := Block51200.hc1630263, hpExp := Block51200.hpExp630263, ht := by decide },
  { original := ⟨51232, by norm_num⟩, p := 630281, hp := Block51200.hp630281, r := 36350, t := 203647, hrt := by decide, hc1 := Block51200.hc1630281, hpExp := Block51200.hpExp630281, ht := by decide },
  { original := ⟨51233, by norm_num⟩, p := 630299, hp := Block51200.hp630299, r := 420971, t := 304112, hrt := by decide, hc1 := Block51200.hc1630299, hpExp := Block51200.hpExp630299, ht := by decide },
  { original := ⟨51234, by norm_num⟩, p := 630319, hp := Block51200.hp630319, r := 555693, t := 349364, hrt := by decide, hc1 := Block51200.hc1630319, hpExp := Block51200.hpExp630319, ht := by decide },
  { original := ⟨51235, by norm_num⟩, p := 630349, hp := Block51200.hp630349, r := 90969, t := 202468, hrt := by decide, hc1 := Block51200.hc1630349, hpExp := Block51200.hpExp630349, ht := by decide },
  { original := ⟨51236, by norm_num⟩, p := 630353, hp := Block51200.hp630353, r := 259222, t := 463261, hrt := by decide, hc1 := Block51200.hc1630353, hpExp := Block51200.hpExp630353, ht := by decide },
  { original := ⟨51237, by norm_num⟩, p := 630391, hp := Block51200.hp630391, r := 536882, t := 418047, hrt := by decide, hc1 := Block51200.hc1630391, hpExp := Block51200.hpExp630391, ht := by decide },
  { original := ⟨51238, by norm_num⟩, p := 630467, hp := Block51200.hp630467, r := 76447, t := 600778, hrt := by decide, hc1 := Block51200.hc1630467, hpExp := Block51200.hpExp630467, ht := by decide },
  { original := ⟨51239, by norm_num⟩, p := 630467, hp := Block51200.hp630467, r := 279038, t := 43822, hrt := by decide, hc1 := Block51200.hc1630467, hpExp := Block51200.hpExp630467, ht := by decide },
  { original := ⟨51240, by norm_num⟩, p := 630467, hp := Block51200.hp630467, r := 574473, t := 616334, hrt := by decide, hc1 := Block51200.hc1630467, hpExp := Block51200.hpExp630467, ht := by decide },
  { original := ⟨51241, by norm_num⟩, p := 630493, hp := Block51200.hp630493, r := 35623, t := 570458, hrt := by decide, hc1 := Block51200.hc1630493, hpExp := Block51200.hpExp630493, ht := by decide },
  { original := ⟨51242, by norm_num⟩, p := 630493, hp := Block51200.hp630493, r := 160790, t := 7500, hrt := by decide, hc1 := Block51200.hc1630493, hpExp := Block51200.hpExp630493, ht := by decide },
  { original := ⟨51243, by norm_num⟩, p := 630493, hp := Block51200.hp630493, r := 548930, t := 52535, hrt := by decide, hc1 := Block51200.hc1630493, hpExp := Block51200.hpExp630493, ht := by decide },
  { original := ⟨51244, by norm_num⟩, p := 630523, hp := Block51200.hp630523, r := 140340, t := 601249, hrt := by decide, hc1 := Block51200.hc1630523, hpExp := Block51200.hpExp630523, ht := by decide },
  { original := ⟨51245, by norm_num⟩, p := 630523, hp := Block51200.hp630523, r := 317883, t := 278010, hrt := by decide, hc1 := Block51200.hc1630523, hpExp := Block51200.hpExp630523, ht := by decide },
  { original := ⟨51246, by norm_num⟩, p := 630523, hp := Block51200.hp630523, r := 629522, t := 381787, hrt := by decide, hc1 := Block51200.hc1630523, hpExp := Block51200.hpExp630523, ht := by decide },
  { original := ⟨51247, by norm_num⟩, p := 630529, hp := Block51200.hp630529, r := 37785, t := 5915, hrt := by decide, hc1 := Block51200.hc1630529, hpExp := Block51200.hpExp630529, ht := by decide },
  { original := ⟨51248, by norm_num⟩, p := 630577, hp := Block51200.hp630577, r := 325993, t := 340368, hrt := by decide, hc1 := Block51200.hc1630577, hpExp := Block51200.hpExp630577, ht := by decide },
  { original := ⟨51249, by norm_num⟩, p := 630593, hp := Block51200.hp630593, r := 525018, t := 376940, hrt := by decide, hc1 := Block51200.hc1630593, hpExp := Block51200.hpExp630593, ht := by decide },
  { original := ⟨51250, by norm_num⟩, p := 630607, hp := Block51200.hp630607, r := 455897, t := 131690, hrt := by decide, hc1 := Block51200.hc1630607, hpExp := Block51200.hpExp630607, ht := by decide },
  { original := ⟨51251, by norm_num⟩, p := 630677, hp := Block51200.hp630677, r := 66932, t := 103368, hrt := by decide, hc1 := Block51200.hc1630677, hpExp := Block51200.hpExp630677, ht := by decide },
  { original := ⟨51252, by norm_num⟩, p := 630677, hp := Block51200.hp630677, r := 578577, t := 489313, hrt := by decide, hc1 := Block51200.hc1630677, hpExp := Block51200.hpExp630677, ht := by decide },
  { original := ⟨51253, by norm_num⟩, p := 630677, hp := Block51200.hp630677, r := 622025, t := 37996, hrt := by decide, hc1 := Block51200.hc1630677, hpExp := Block51200.hpExp630677, ht := by decide },
  { original := ⟨51254, by norm_num⟩, p := 630701, hp := Block51200.hp630701, r := 134757, t := 295797, hrt := by decide, hc1 := Block51200.hc1630701, hpExp := Block51200.hpExp630701, ht := by decide },
  { original := ⟨51255, by norm_num⟩, p := 630701, hp := Block51200.hp630701, r := 426326, t := 283273, hrt := by decide, hc1 := Block51200.hc1630701, hpExp := Block51200.hpExp630701, ht := by decide },
  { original := ⟨51256, by norm_num⟩, p := 630701, hp := Block51200.hp630701, r := 593348, t := 51631, hrt := by decide, hc1 := Block51200.hc1630701, hpExp := Block51200.hpExp630701, ht := by decide },
  { original := ⟨51257, by norm_num⟩, p := 630709, hp := Block51200.hp630709, r := 223360, t := 73466, hrt := by decide, hc1 := Block51200.hc1630709, hpExp := Block51200.hpExp630709, ht := by decide },
  { original := ⟨51258, by norm_num⟩, p := 630719, hp := Block51200.hp630719, r := 117186, t := 344583, hrt := by decide, hc1 := Block51200.hc1630719, hpExp := Block51200.hpExp630719, ht := by decide },
  { original := ⟨51259, by norm_num⟩, p := 630737, hp := Block51200.hp630737, r := 33553, t := 147274, hrt := by decide, hc1 := Block51200.hc1630737, hpExp := Block51200.hpExp630737, ht := by decide },
  { original := ⟨51260, by norm_num⟩, p := 630797, hp := Block51200.hp630797, r := 598392, t := 200035, hrt := by decide, hc1 := Block51200.hc1630797, hpExp := Block51200.hpExp630797, ht := by decide },
  { original := ⟨51261, by norm_num⟩, p := 630803, hp := Block51200.hp630803, r := 240164, t := 490454, hrt := by decide, hc1 := Block51200.hc1630803, hpExp := Block51200.hpExp630803, ht := by decide },
  { original := ⟨51262, by norm_num⟩, p := 630823, hp := Block51200.hp630823, r := 338538, t := 268216, hrt := by decide, hc1 := Block51200.hc1630823, hpExp := Block51200.hpExp630823, ht := by decide },
  { original := ⟨51263, by norm_num⟩, p := 630823, hp := Block51200.hp630823, r := 447018, t := 139449, hrt := by decide, hc1 := Block51200.hc1630823, hpExp := Block51200.hpExp630823, ht := by decide },
  { original := ⟨51264, by norm_num⟩, p := 630823, hp := Block51200.hp630823, r := 581626, t := 223158, hrt := by decide, hc1 := Block51200.hc1630823, hpExp := Block51200.hpExp630823, ht := by decide },
  { original := ⟨51265, by norm_num⟩, p := 630863, hp := Block51200.hp630863, r := 256769, t := 279450, hrt := by decide, hc1 := Block51200.hc1630863, hpExp := Block51200.hpExp630863, ht := by decide },
  { original := ⟨51266, by norm_num⟩, p := 630871, hp := Block51200.hp630871, r := 298459, t := 533125, hrt := by decide, hc1 := Block51200.hc1630871, hpExp := Block51200.hpExp630871, ht := by decide },
  { original := ⟨51267, by norm_num⟩, p := 630871, hp := Block51200.hp630871, r := 332701, t := 404583, hrt := by decide, hc1 := Block51200.hc1630871, hpExp := Block51200.hpExp630871, ht := by decide },
  { original := ⟨51268, by norm_num⟩, p := 630871, hp := Block51200.hp630871, r := 614748, t := 324034, hrt := by decide, hc1 := Block51200.hc1630871, hpExp := Block51200.hpExp630871, ht := by decide },
  { original := ⟨51269, by norm_num⟩, p := 630899, hp := Block51200.hp630899, r := 164795, t := 489224, hrt := by decide, hc1 := Block51200.hc1630899, hpExp := Block51200.hpExp630899, ht := by decide },
  { original := ⟨51270, by norm_num⟩, p := 630907, hp := Block51200.hp630907, r := 212535, t := 275982, hrt := by decide, hc1 := Block51200.hc1630907, hpExp := Block51200.hpExp630907, ht := by decide },
  { original := ⟨51271, by norm_num⟩, p := 630907, hp := Block51200.hp630907, r := 350732, t := 272908, hrt := by decide, hc1 := Block51200.hc1630907, hpExp := Block51200.hpExp630907, ht := by decide },
  { original := ⟨51272, by norm_num⟩, p := 630907, hp := Block51200.hp630907, r := 573358, t := 82017, hrt := by decide, hc1 := Block51200.hc1630907, hpExp := Block51200.hpExp630907, ht := by decide },
  { original := ⟨51273, by norm_num⟩, p := 630919, hp := Block51200.hp630919, r := 93684, t := 612134, hrt := by decide, hc1 := Block51200.hc1630919, hpExp := Block51200.hpExp630919, ht := by decide },
  { original := ⟨51274, by norm_num⟩, p := 630919, hp := Block51200.hp630919, r := 164517, t := 271587, hrt := by decide, hc1 := Block51200.hc1630919, hpExp := Block51200.hpExp630919, ht := by decide },
  { original := ⟨51275, by norm_num⟩, p := 630919, hp := Block51200.hp630919, r := 495221, t := 378117, hrt := by decide, hc1 := Block51200.hc1630919, hpExp := Block51200.hpExp630919, ht := by decide },
  { original := ⟨51276, by norm_num⟩, p := 630997, hp := Block51200.hp630997, r := 280956, t := 370284, hrt := by decide, hc1 := Block51200.hc1630997, hpExp := Block51200.hpExp630997, ht := by decide },
  { original := ⟨51277, by norm_num⟩, p := 631003, hp := Block51200.hp631003, r := 557496, t := 473780, hrt := by decide, hc1 := Block51200.hc1631003, hpExp := Block51200.hpExp631003, ht := by decide },
  { original := ⟨51278, by norm_num⟩, p := 631013, hp := Block51200.hp631013, r := 62018, t := 249956, hrt := by decide, hc1 := Block51200.hc1631013, hpExp := Block51200.hpExp631013, ht := by decide },
  { original := ⟨51279, by norm_num⟩, p := 631013, hp := Block51200.hp631013, r := 140366, t := 352349, hrt := by decide, hc1 := Block51200.hc1631013, hpExp := Block51200.hpExp631013, ht := by decide },
  { original := ⟨51280, by norm_num⟩, p := 631013, hp := Block51200.hp631013, r := 330484, t := 28708, hrt := by decide, hc1 := Block51200.hc1631013, hpExp := Block51200.hpExp631013, ht := by decide },
  { original := ⟨51281, by norm_num⟩, p := 631039, hp := Block51200.hp631039, r := 347237, t := 394075, hrt := by decide, hc1 := Block51200.hc1631039, hpExp := Block51200.hpExp631039, ht := by decide },
  { original := ⟨51282, by norm_num⟩, p := 631039, hp := Block51200.hp631039, r := 513461, t := 472717, hrt := by decide, hc1 := Block51200.hc1631039, hpExp := Block51200.hpExp631039, ht := by decide },
  { original := ⟨51283, by norm_num⟩, p := 631039, hp := Block51200.hp631039, r := 533615, t := 395286, hrt := by decide, hc1 := Block51200.hc1631039, hpExp := Block51200.hpExp631039, ht := by decide },
  { original := ⟨51284, by norm_num⟩, p := 631061, hp := Block51200.hp631061, r := 609125, t := 183602, hrt := by decide, hc1 := Block51200.hc1631061, hpExp := Block51200.hpExp631061, ht := by decide },
  { original := ⟨51285, by norm_num⟩, p := 631121, hp := Block51200.hp631121, r := 79560, t := 50595, hrt := by decide, hc1 := Block51200.hc1631121, hpExp := Block51200.hpExp631121, ht := by decide },
  { original := ⟨51286, by norm_num⟩, p := 631133, hp := Block51200.hp631133, r := 576443, t := 91416, hrt := by decide, hc1 := Block51200.hc1631133, hpExp := Block51200.hpExp631133, ht := by decide },
  { original := ⟨51287, by norm_num⟩, p := 631139, hp := Block51200.hp631139, r := 14145, t := 470131, hrt := by decide, hc1 := Block51200.hc1631139, hpExp := Block51200.hpExp631139, ht := by decide },
  { original := ⟨51288, by norm_num⟩, p := 631151, hp := Block51200.hp631151, r := 101380, t := 245275, hrt := by decide, hc1 := Block51200.hc1631151, hpExp := Block51200.hpExp631151, ht := by decide },
  { original := ⟨51289, by norm_num⟩, p := 631153, hp := Block51200.hp631153, r := 214005, t := 625151, hrt := by decide, hc1 := Block51200.hc1631153, hpExp := Block51200.hpExp631153, ht := by decide },
  { original := ⟨51290, by norm_num⟩, p := 631157, hp := Block51200.hp631157, r := 292239, t := 582796, hrt := by decide, hc1 := Block51200.hc1631157, hpExp := Block51200.hpExp631157, ht := by decide },
  { original := ⟨51291, by norm_num⟩, p := 631171, hp := Block51200.hp631171, r := 181670, t := 368888, hrt := by decide, hc1 := Block51200.hc1631171, hpExp := Block51200.hpExp631171, ht := by decide },
  { original := ⟨51292, by norm_num⟩, p := 631187, hp := Block51200.hp631187, r := 268264, t := 384383, hrt := by decide, hc1 := Block51200.hc1631187, hpExp := Block51200.hpExp631187, ht := by decide },
  { original := ⟨51293, by norm_num⟩, p := 631247, hp := Block51200.hp631247, r := 17046, t := 477043, hrt := by decide, hc1 := Block51200.hc1631247, hpExp := Block51200.hpExp631247, ht := by decide },
  { original := ⟨51294, by norm_num⟩, p := 631249, hp := Block51200.hp631249, r := 310080, t := 420687, hrt := by decide, hc1 := Block51200.hc1631249, hpExp := Block51200.hpExp631249, ht := by decide },
  { original := ⟨51295, by norm_num⟩, p := 631249, hp := Block51200.hp631249, r := 317846, t := 333747, hrt := by decide, hc1 := Block51200.hc1631249, hpExp := Block51200.hpExp631249, ht := by decide },
  { original := ⟨51296, by norm_num⟩, p := 631249, hp := Block51200.hp631249, r := 587172, t := 508064, hrt := by decide, hc1 := Block51200.hc1631249, hpExp := Block51200.hpExp631249, ht := by decide },
  { original := ⟨51297, by norm_num⟩, p := 631259, hp := Block51200.hp631259, r := 36963, t := 328055, hrt := by decide, hc1 := Block51200.hc1631259, hpExp := Block51200.hpExp631259, ht := by decide },
  { original := ⟨51298, by norm_num⟩, p := 631271, hp := Block51200.hp631271, r := 299259, t := 343562, hrt := by decide, hc1 := Block51200.hc1631271, hpExp := Block51200.hpExp631271, ht := by decide },
  { original := ⟨51299, by norm_num⟩, p := 631307, hp := Block51200.hp631307, r := 258967, t := 241609, hrt := by decide, hc1 := Block51200.hc1631307, hpExp := Block51200.hpExp631307, ht := by decide },
  { original := ⟨51300, by norm_num⟩, p := 631307, hp := Block51200.hp631307, r := 428499, t := 533831, hrt := by decide, hc1 := Block51200.hc1631307, hpExp := Block51200.hpExp631307, ht := by decide },
  { original := ⟨51301, by norm_num⟩, p := 631307, hp := Block51200.hp631307, r := 554640, t := 487174, hrt := by decide, hc1 := Block51200.hc1631307, hpExp := Block51200.hpExp631307, ht := by decide },
  { original := ⟨51302, by norm_num⟩, p := 631339, hp := Block51200.hp631339, r := 41289, t := 199200, hrt := by decide, hc1 := Block51200.hc1631339, hpExp := Block51200.hpExp631339, ht := by decide },
  { original := ⟨51303, by norm_num⟩, p := 631339, hp := Block51200.hp631339, r := 445651, t := 312754, hrt := by decide, hc1 := Block51200.hc1631339, hpExp := Block51200.hpExp631339, ht := by decide },
  { original := ⟨51304, by norm_num⟩, p := 631339, hp := Block51200.hp631339, r := 520733, t := 119385, hrt := by decide, hc1 := Block51200.hc1631339, hpExp := Block51200.hpExp631339, ht := by decide },
  { original := ⟨51305, by norm_num⟩, p := 631357, hp := Block51200.hp631357, r := 134899, t := 624997, hrt := by decide, hc1 := Block51200.hc1631357, hpExp := Block51200.hpExp631357, ht := by decide },
  { original := ⟨51306, by norm_num⟩, p := 631361, hp := Block51200.hp631361, r := 470645, t := 452479, hrt := by decide, hc1 := Block51200.hc1631361, hpExp := Block51200.hpExp631361, ht := by decide },
  { original := ⟨51307, by norm_num⟩, p := 631387, hp := Block51200.hp631387, r := 60003, t := 134335, hrt := by decide, hc1 := Block51200.hc1631387, hpExp := Block51200.hpExp631387, ht := by decide },
  { original := ⟨51308, by norm_num⟩, p := 631409, hp := Block51200.hp631409, r := 4423, t := 543745, hrt := by decide, hc1 := Block51200.hc1631409, hpExp := Block51200.hpExp631409, ht := by decide },
  { original := ⟨51309, by norm_num⟩, p := 631409, hp := Block51200.hp631409, r := 159531, t := 285013, hrt := by decide, hc1 := Block51200.hc1631409, hpExp := Block51200.hpExp631409, ht := by decide },
  { original := ⟨51310, by norm_num⟩, p := 631409, hp := Block51200.hp631409, r := 390300, t := 434060, hrt := by decide, hc1 := Block51200.hc1631409, hpExp := Block51200.hpExp631409, ht := by decide },
  { original := ⟨51311, by norm_num⟩, p := 631429, hp := Block51200.hp631429, r := 324067, t := 350906, hrt := by decide, hc1 := Block51200.hc1631429, hpExp := Block51200.hpExp631429, ht := by decide },
  { original := ⟨51312, by norm_num⟩, p := 631453, hp := Block51200.hp631453, r := 382984, t := 338428, hrt := by decide, hc1 := Block51200.hc1631453, hpExp := Block51200.hpExp631453, ht := by decide },
  { original := ⟨51313, by norm_num⟩, p := 631457, hp := Block51200.hp631457, r := 279916, t := 47394, hrt := by decide, hc1 := Block51200.hc1631457, hpExp := Block51200.hpExp631457, ht := by decide },
  { original := ⟨51314, by norm_num⟩, p := 631469, hp := Block51200.hp631469, r := 363835, t := 461460, hrt := by decide, hc1 := Block51200.hc1631469, hpExp := Block51200.hpExp631469, ht := by decide },
  { original := ⟨51315, by norm_num⟩, p := 631483, hp := Block51200.hp631483, r := 248354, t := 454223, hrt := by decide, hc1 := Block51200.hc1631483, hpExp := Block51200.hpExp631483, ht := by decide },
  { original := ⟨51316, by norm_num⟩, p := 631483, hp := Block51200.hp631483, r := 279122, t := 7391, hrt := by decide, hc1 := Block51200.hc1631483, hpExp := Block51200.hpExp631483, ht := by decide },
  { original := ⟨51317, by norm_num⟩, p := 631483, hp := Block51200.hp631483, r := 597955, t := 169869, hrt := by decide, hc1 := Block51200.hc1631483, hpExp := Block51200.hpExp631483, ht := by decide },
  { original := ⟨51318, by norm_num⟩, p := 631487, hp := Block51200.hp631487, r := 589070, t := 569052, hrt := by decide, hc1 := Block51200.hc1631487, hpExp := Block51200.hpExp631487, ht := by decide },
  { original := ⟨51319, by norm_num⟩, p := 631507, hp := Block51200.hp631507, r := 31628, t := 619919, hrt := by decide, hc1 := Block51200.hc1631507, hpExp := Block51200.hpExp631507, ht := by decide },
  { original := ⟨51320, by norm_num⟩, p := 631507, hp := Block51200.hp631507, r := 221299, t := 120264, hrt := by decide, hc1 := Block51200.hc1631507, hpExp := Block51200.hpExp631507, ht := by decide },
  { original := ⟨51321, by norm_num⟩, p := 631507, hp := Block51200.hp631507, r := 512380, t := 522831, hrt := by decide, hc1 := Block51200.hc1631507, hpExp := Block51200.hpExp631507, ht := by decide },
  { original := ⟨51322, by norm_num⟩, p := 631513, hp := Block51200.hp631513, r := 394049, t := 135756, hrt := by decide, hc1 := Block51200.hc1631513, hpExp := Block51200.hpExp631513, ht := by decide },
  { original := ⟨51323, by norm_num⟩, p := 631529, hp := Block51200.hp631529, r := 496172, t := 233246, hrt := by decide, hc1 := Block51200.hc1631529, hpExp := Block51200.hpExp631529, ht := by decide },
  { original := ⟨51324, by norm_num⟩, p := 631531, hp := Block51200.hp631531, r := 219833, t := 66718, hrt := by decide, hc1 := Block51200.hc1631531, hpExp := Block51200.hpExp631531, ht := by decide },
  { original := ⟨51325, by norm_num⟩, p := 631573, hp := Block51200.hp631573, r := 86373, t := 191210, hrt := by decide, hc1 := Block51200.hc1631573, hpExp := Block51200.hpExp631573, ht := by decide },
  { original := ⟨51326, by norm_num⟩, p := 631583, hp := Block51200.hp631583, r := 379217, t := 566739, hrt := by decide, hc1 := Block51200.hc1631583, hpExp := Block51200.hpExp631583, ht := by decide },
  { original := ⟨51327, by norm_num⟩, p := 631597, hp := Block51200.hp631597, r := 31740, t := 456618, hrt := by decide, hc1 := Block51200.hc1631597, hpExp := Block51200.hpExp631597, ht := by decide },
  { original := ⟨51328, by norm_num⟩, p := 631597, hp := Block51200.hp631597, r := 337839, t := 540121, hrt := by decide, hc1 := Block51200.hc1631597, hpExp := Block51200.hpExp631597, ht := by decide },
  { original := ⟨51329, by norm_num⟩, p := 631597, hp := Block51200.hp631597, r := 400011, t := 266455, hrt := by decide, hc1 := Block51200.hc1631597, hpExp := Block51200.hpExp631597, ht := by decide },
  { original := ⟨51330, by norm_num⟩, p := 631619, hp := Block51200.hp631619, r := 433639, t := 498857, hrt := by decide, hc1 := Block51200.hc1631619, hpExp := Block51200.hpExp631619, ht := by decide },
  { original := ⟨51331, by norm_num⟩, p := 631643, hp := Block51200.hp631643, r := 303242, t := 318134, hrt := by decide, hc1 := Block51200.hc1631643, hpExp := Block51200.hpExp631643, ht := by decide },
  { original := ⟨51332, by norm_num⟩, p := 631643, hp := Block51200.hp631643, r := 426897, t := 214006, hrt := by decide, hc1 := Block51200.hc1631643, hpExp := Block51200.hpExp631643, ht := by decide },
  { original := ⟨51333, by norm_num⟩, p := 631643, hp := Block51200.hp631643, r := 579354, t := 99503, hrt := by decide, hc1 := Block51200.hc1631643, hpExp := Block51200.hpExp631643, ht := by decide },
  { original := ⟨51334, by norm_num⟩, p := 631679, hp := Block51200.hp631679, r := 309688, t := 519287, hrt := by decide, hc1 := Block51200.hc1631679, hpExp := Block51200.hpExp631679, ht := by decide },
  { original := ⟨51335, by norm_num⟩, p := 631681, hp := Block51200.hp631681, r := 54821, t := 10080, hrt := by decide, hc1 := Block51200.hc1631681, hpExp := Block51200.hpExp631681, ht := by decide },
  { original := ⟨51336, by norm_num⟩, p := 631681, hp := Block51200.hp631681, r := 106379, t := 319009, hrt := by decide, hc1 := Block51200.hc1631681, hpExp := Block51200.hpExp631681, ht := by decide },
  { original := ⟨51337, by norm_num⟩, p := 631681, hp := Block51200.hp631681, r := 211389, t := 302592, hrt := by decide, hc1 := Block51200.hc1631681, hpExp := Block51200.hpExp631681, ht := by decide },
  { original := ⟨51338, by norm_num⟩, p := 631711, hp := Block51200.hp631711, r := 249071, t := 60437, hrt := by decide, hc1 := Block51200.hc1631711, hpExp := Block51200.hpExp631711, ht := by decide },
  { original := ⟨51339, by norm_num⟩, p := 631711, hp := Block51200.hp631711, r := 433045, t := 583001, hrt := by decide, hc1 := Block51200.hc1631711, hpExp := Block51200.hpExp631711, ht := by decide },
  { original := ⟨51340, by norm_num⟩, p := 631711, hp := Block51200.hp631711, r := 513508, t := 619984, hrt := by decide, hc1 := Block51200.hc1631711, hpExp := Block51200.hpExp631711, ht := by decide },
  { original := ⟨51341, by norm_num⟩, p := 631723, hp := Block51200.hp631723, r := 260586, t := 539922, hrt := by decide, hc1 := Block51200.hc1631723, hpExp := Block51200.hpExp631723, ht := by decide },
  { original := ⟨51342, by norm_num⟩, p := 631723, hp := Block51200.hp631723, r := 394820, t := 351879, hrt := by decide, hc1 := Block51200.hc1631723, hpExp := Block51200.hpExp631723, ht := by decide },
  { original := ⟨51343, by norm_num⟩, p := 631723, hp := Block51200.hp631723, r := 573271, t := 371645, hrt := by decide, hc1 := Block51200.hc1631723, hpExp := Block51200.hpExp631723, ht := by decide },
  { original := ⟨51344, by norm_num⟩, p := 631733, hp := Block51200.hp631733, r := 210675, t := 307649, hrt := by decide, hc1 := Block51200.hc1631733, hpExp := Block51200.hpExp631733, ht := by decide },
  { original := ⟨51345, by norm_num⟩, p := 631739, hp := Block51200.hp631739, r := 1795, t := 614402, hrt := by decide, hc1 := Block51200.hc1631739, hpExp := Block51200.hpExp631739, ht := by decide },
  { original := ⟨51346, by norm_num⟩, p := 631739, hp := Block51200.hp631739, r := 224967, t := 261495, hrt := by decide, hc1 := Block51200.hc1631739, hpExp := Block51200.hpExp631739, ht := by decide },
  { original := ⟨51347, by norm_num⟩, p := 631739, hp := Block51200.hp631739, r := 246477, t := 387581, hrt := by decide, hc1 := Block51200.hc1631739, hpExp := Block51200.hpExp631739, ht := by decide },
  { original := ⟨51348, by norm_num⟩, p := 631751, hp := Block51200.hp631751, r := 563237, t := 103990, hrt := by decide, hc1 := Block51200.hc1631751, hpExp := Block51200.hpExp631751, ht := by decide },
  { original := ⟨51349, by norm_num⟩, p := 631789, hp := Block51200.hp631789, r := 550060, t := 3599, hrt := by decide, hc1 := Block51200.hc1631789, hpExp := Block51200.hpExp631789, ht := by decide },
  { original := ⟨51350, by norm_num⟩, p := 631817, hp := Block51200.hp631817, r := 78737, t := 348757, hrt := by decide, hc1 := Block51200.hc1631817, hpExp := Block51200.hpExp631817, ht := by decide },
  { original := ⟨51351, by norm_num⟩, p := 631819, hp := Block51200.hp631819, r := 66563, t := 395339, hrt := by decide, hc1 := Block51200.hc1631819, hpExp := Block51200.hpExp631819, ht := by decide },
  { original := ⟨51352, by norm_num⟩, p := 631843, hp := Block51200.hp631843, r := 591976, t := 26090, hrt := by decide, hc1 := Block51200.hc1631843, hpExp := Block51200.hpExp631843, ht := by decide },
  { original := ⟨51353, by norm_num⟩, p := 631853, hp := Block51200.hp631853, r := 96434, t := 3383, hrt := by decide, hc1 := Block51200.hc1631853, hpExp := Block51200.hpExp631853, ht := by decide },
  { original := ⟨51354, by norm_num⟩, p := 631853, hp := Block51200.hp631853, r := 149207, t := 128254, hrt := by decide, hc1 := Block51200.hc1631853, hpExp := Block51200.hpExp631853, ht := by decide },
  { original := ⟨51355, by norm_num⟩, p := 631853, hp := Block51200.hp631853, r := 439161, t := 500216, hrt := by decide, hc1 := Block51200.hc1631853, hpExp := Block51200.hpExp631853, ht := by decide },
  { original := ⟨51356, by norm_num⟩, p := 631859, hp := Block51200.hp631859, r := 199336, t := 20722, hrt := by decide, hc1 := Block51200.hc1631859, hpExp := Block51200.hpExp631859, ht := by decide },
  { original := ⟨51357, by norm_num⟩, p := 631861, hp := Block51200.hp631861, r := 460101, t := 483121, hrt := by decide, hc1 := Block51200.hc1631861, hpExp := Block51200.hpExp631861, ht := by decide },
  { original := ⟨51358, by norm_num⟩, p := 631867, hp := Block51200.hp631867, r := 503806, t := 178249, hrt := by decide, hc1 := Block51200.hc1631867, hpExp := Block51200.hpExp631867, ht := by decide },
  { original := ⟨51359, by norm_num⟩, p := 631889, hp := Block51200.hp631889, r := 586130, t := 204368, hrt := by decide, hc1 := Block51200.hc1631889, hpExp := Block51200.hpExp631889, ht := by decide },
  { original := ⟨51360, by norm_num⟩, p := 631931, hp := Block51200.hp631931, r := 489602, t := 48735, hrt := by decide, hc1 := Block51200.hc1631931, hpExp := Block51200.hpExp631931, ht := by decide },
  { original := ⟨51361, by norm_num⟩, p := 631931, hp := Block51200.hp631931, r := 515179, t := 103399, hrt := by decide, hc1 := Block51200.hc1631931, hpExp := Block51200.hpExp631931, ht := by decide },
  { original := ⟨51362, by norm_num⟩, p := 631931, hp := Block51200.hp631931, r := 558836, t := 479797, hrt := by decide, hc1 := Block51200.hc1631931, hpExp := Block51200.hpExp631931, ht := by decide },
  { original := ⟨51363, by norm_num⟩, p := 631937, hp := Block51200.hp631937, r := 268905, t := 305777, hrt := by decide, hc1 := Block51200.hc1631937, hpExp := Block51200.hpExp631937, ht := by decide },
  { original := ⟨51364, by norm_num⟩, p := 631979, hp := Block51200.hp631979, r := 209208, t := 196641, hrt := by decide, hc1 := Block51200.hc1631979, hpExp := Block51200.hpExp631979, ht := by decide },
  { original := ⟨51365, by norm_num⟩, p := 631979, hp := Block51200.hp631979, r := 252341, t := 5775, hrt := by decide, hc1 := Block51200.hc1631979, hpExp := Block51200.hpExp631979, ht := by decide },
  { original := ⟨51366, by norm_num⟩, p := 631979, hp := Block51200.hp631979, r := 475259, t := 429563, hrt := by decide, hc1 := Block51200.hc1631979, hpExp := Block51200.hpExp631979, ht := by decide },
  { original := ⟨51367, by norm_num⟩, p := 631987, hp := Block51200.hp631987, r := 53298, t := 280360, hrt := by decide, hc1 := Block51200.hc1631987, hpExp := Block51200.hpExp631987, ht := by decide },
  { original := ⟨51368, by norm_num⟩, p := 631991, hp := Block51200.hp631991, r := 201378, t := 323851, hrt := by decide, hc1 := Block51200.hc1631991, hpExp := Block51200.hpExp631991, ht := by decide },
  { original := ⟨51369, by norm_num⟩, p := 631993, hp := Block51200.hp631993, r := 452442, t := 49479, hrt := by decide, hc1 := Block51200.hc1631993, hpExp := Block51200.hpExp631993, ht := by decide },
  { original := ⟨51370, by norm_num⟩, p := 632029, hp := Block51200.hp632029, r := 131712, t := 522191, hrt := by decide, hc1 := Block51200.hc1632029, hpExp := Block51200.hpExp632029, ht := by decide },
  { original := ⟨51371, by norm_num⟩, p := 632029, hp := Block51200.hp632029, r := 140615, t := 60810, hrt := by decide, hc1 := Block51200.hc1632029, hpExp := Block51200.hpExp632029, ht := by decide },
  { original := ⟨51372, by norm_num⟩, p := 632029, hp := Block51200.hp632029, r := 305252, t := 49028, hrt := by decide, hc1 := Block51200.hc1632029, hpExp := Block51200.hpExp632029, ht := by decide },
  { original := ⟨51373, by norm_num⟩, p := 632041, hp := Block51200.hp632041, r := 229273, t := 289117, hrt := by decide, hc1 := Block51200.hc1632041, hpExp := Block51200.hpExp632041, ht := by decide },
  { original := ⟨51374, by norm_num⟩, p := 632041, hp := Block51200.hp632041, r := 264279, t := 358256, hrt := by decide, hc1 := Block51200.hc1632041, hpExp := Block51200.hpExp632041, ht := by decide },
  { original := ⟨51375, by norm_num⟩, p := 632041, hp := Block51200.hp632041, r := 372786, t := 616709, hrt := by decide, hc1 := Block51200.hc1632041, hpExp := Block51200.hpExp632041, ht := by decide },
  { original := ⟨51376, by norm_num⟩, p := 632089, hp := Block51200.hp632089, r := 315829, t := 404193, hrt := by decide, hc1 := Block51200.hc1632089, hpExp := Block51200.hpExp632089, ht := by decide },
  { original := ⟨51377, by norm_num⟩, p := 632123, hp := Block51200.hp632123, r := 591934, t := 289843, hrt := by decide, hc1 := Block51200.hc1632123, hpExp := Block51200.hpExp632123, ht := by decide },
  { original := ⟨51378, by norm_num⟩, p := 632141, hp := Block51200.hp632141, r := 55535, t := 106759, hrt := by decide, hc1 := Block51200.hc1632141, hpExp := Block51200.hpExp632141, ht := by decide },
  { original := ⟨51379, by norm_num⟩, p := 632141, hp := Block51200.hp632141, r := 449033, t := 276271, hrt := by decide, hc1 := Block51200.hc1632141, hpExp := Block51200.hpExp632141, ht := by decide },
  { original := ⟨51380, by norm_num⟩, p := 632141, hp := Block51200.hp632141, r := 531960, t := 249111, hrt := by decide, hc1 := Block51200.hc1632141, hpExp := Block51200.hpExp632141, ht := by decide },
  { original := ⟨51381, by norm_num⟩, p := 632147, hp := Block51200.hp632147, r := 290646, t := 82501, hrt := by decide, hc1 := Block51200.hc1632147, hpExp := Block51200.hpExp632147, ht := by decide },
  { original := ⟨51382, by norm_num⟩, p := 632189, hp := Block51200.hp632189, r := 106593, t := 115590, hrt := by decide, hc1 := Block51200.hc1632189, hpExp := Block51200.hpExp632189, ht := by decide },
  { original := ⟨51383, by norm_num⟩, p := 632209, hp := Block51200.hp632209, r := 62496, t := 626177, hrt := by decide, hc1 := Block51200.hc1632209, hpExp := Block51200.hpExp632209, ht := by decide },
  { original := ⟨51384, by norm_num⟩, p := 632221, hp := Block51200.hp632221, r := 215553, t := 514513, hrt := by decide, hc1 := Block51200.hc1632221, hpExp := Block51200.hpExp632221, ht := by decide },
  { original := ⟨51385, by norm_num⟩, p := 632227, hp := Block51200.hp632227, r := 285439, t := 455225, hrt := by decide, hc1 := Block51200.hc1632227, hpExp := Block51200.hpExp632227, ht := by decide },
  { original := ⟨51386, by norm_num⟩, p := 632231, hp := Block51200.hp632231, r := 447604, t := 463101, hrt := by decide, hc1 := Block51200.hc1632231, hpExp := Block51200.hpExp632231, ht := by decide },
  { original := ⟨51387, by norm_num⟩, p := 632251, hp := Block51200.hp632251, r := 49603, t := 94336, hrt := by decide, hc1 := Block51200.hc1632251, hpExp := Block51200.hpExp632251, ht := by decide },
  { original := ⟨51388, by norm_num⟩, p := 632251, hp := Block51200.hp632251, r := 98988, t := 380884, hrt := by decide, hc1 := Block51200.hc1632251, hpExp := Block51200.hpExp632251, ht := by decide },
  { original := ⟨51389, by norm_num⟩, p := 632251, hp := Block51200.hp632251, r := 274969, t := 157031, hrt := by decide, hc1 := Block51200.hc1632251, hpExp := Block51200.hpExp632251, ht := by decide },
  { original := ⟨51390, by norm_num⟩, p := 632323, hp := Block51200.hp632323, r := 62273, t := 84143, hrt := by decide, hc1 := Block51200.hc1632323, hpExp := Block51200.hpExp632323, ht := by decide },
  { original := ⟨51391, by norm_num⟩, p := 632323, hp := Block51200.hp632323, r := 479978, t := 583923, hrt := by decide, hc1 := Block51200.hc1632323, hpExp := Block51200.hpExp632323, ht := by decide },
  { original := ⟨51392, by norm_num⟩, p := 632323, hp := Block51200.hp632323, r := 619993, t := 596580, hrt := by decide, hc1 := Block51200.hc1632323, hpExp := Block51200.hpExp632323, ht := by decide },
  { original := ⟨51393, by norm_num⟩, p := 632327, hp := Block51200.hp632327, r := 387053, t := 133888, hrt := by decide, hc1 := Block51200.hc1632327, hpExp := Block51200.hpExp632327, ht := by decide },
  { original := ⟨51394, by norm_num⟩, p := 632329, hp := Block51200.hp632329, r := 57730, t := 355455, hrt := by decide, hc1 := Block51200.hc1632329, hpExp := Block51200.hpExp632329, ht := by decide },
  { original := ⟨51395, by norm_num⟩, p := 632329, hp := Block51200.hp632329, r := 374672, t := 235279, hrt := by decide, hc1 := Block51200.hc1632329, hpExp := Block51200.hpExp632329, ht := by decide },
  { original := ⟨51396, by norm_num⟩, p := 632329, hp := Block51200.hp632329, r := 382418, t := 41595, hrt := by decide, hc1 := Block51200.hc1632329, hpExp := Block51200.hpExp632329, ht := by decide },
  { original := ⟨51397, by norm_num⟩, p := 632351, hp := Block51200.hp632351, r := 565229, t := 284452, hrt := by decide, hc1 := Block51200.hc1632351, hpExp := Block51200.hpExp632351, ht := by decide },
  { original := ⟨51398, by norm_num⟩, p := 632353, hp := Block51200.hp632353, r := 471846, t := 215363, hrt := by decide, hc1 := Block51200.hc1632353, hpExp := Block51200.hpExp632353, ht := by decide },
  { original := ⟨51399, by norm_num⟩, p := 632381, hp := Block51200.hp632381, r := 105474, t := 220520, hrt := by decide, hc1 := Block51200.hc1632381, hpExp := Block51200.hpExp632381, ht := by decide },
  { original := ⟨51400, by norm_num⟩, p := 632389, hp := Block51200.hp632389, r := 53473, t := 172898, hrt := by decide, hc1 := Block51200.hc1632389, hpExp := Block51200.hpExp632389, ht := by decide },
  { original := ⟨51401, by norm_num⟩, p := 632393, hp := Block51200.hp632393, r := 23516, t := 269486, hrt := by decide, hc1 := Block51200.hc1632393, hpExp := Block51200.hpExp632393, ht := by decide },
  { original := ⟨51402, by norm_num⟩, p := 632393, hp := Block51200.hp632393, r := 78918, t := 560355, hrt := by decide, hc1 := Block51200.hc1632393, hpExp := Block51200.hpExp632393, ht := by decide },
  { original := ⟨51403, by norm_num⟩, p := 632393, hp := Block51200.hp632393, r := 529896, t := 434945, hrt := by decide, hc1 := Block51200.hc1632393, hpExp := Block51200.hpExp632393, ht := by decide },
  { original := ⟨51404, by norm_num⟩, p := 632447, hp := Block51200.hp632447, r := 209982, t := 145175, hrt := by decide, hc1 := Block51200.hc1632447, hpExp := Block51200.hpExp632447, ht := by decide },
  { original := ⟨51405, by norm_num⟩, p := 632459, hp := Block51200.hp632459, r := 355143, t := 617882, hrt := by decide, hc1 := Block51200.hc1632459, hpExp := Block51200.hpExp632459, ht := by decide },
  { original := ⟨51406, by norm_num⟩, p := 632483, hp := Block51200.hp632483, r := 52310, t := 408747, hrt := by decide, hc1 := Block51200.hc1632483, hpExp := Block51200.hpExp632483, ht := by decide },
  { original := ⟨51407, by norm_num⟩, p := 632501, hp := Block51200.hp632501, r := 393647, t := 511084, hrt := by decide, hc1 := Block51200.hc1632501, hpExp := Block51200.hpExp632501, ht := by decide },
  { original := ⟨51408, by norm_num⟩, p := 632521, hp := Block51200.hp632521, r := 213121, t := 334658, hrt := by decide, hc1 := Block51200.hc1632521, hpExp := Block51200.hpExp632521, ht := by decide },
  { original := ⟨51409, by norm_num⟩, p := 632561, hp := Block51200.hp632561, r := 607906, t := 64409, hrt := by decide, hc1 := Block51200.hc1632561, hpExp := Block51200.hpExp632561, ht := by decide },
  { original := ⟨51410, by norm_num⟩, p := 632591, hp := Block51200.hp632591, r := 45503, t := 621057, hrt := by decide, hc1 := Block51200.hc1632591, hpExp := Block51200.hpExp632591, ht := by decide },
  { original := ⟨51411, by norm_num⟩, p := 632591, hp := Block51200.hp632591, r := 139268, t := 140246, hrt := by decide, hc1 := Block51200.hc1632591, hpExp := Block51200.hpExp632591, ht := by decide },
  { original := ⟨51412, by norm_num⟩, p := 632591, hp := Block51200.hp632591, r := 557150, t := 503879, hrt := by decide, hc1 := Block51200.hc1632591, hpExp := Block51200.hpExp632591, ht := by decide },
  { original := ⟨51413, by norm_num⟩, p := 632627, hp := Block51200.hp632627, r := 382218, t := 127910, hrt := by decide, hc1 := Block51200.hc1632627, hpExp := Block51200.hpExp632627, ht := by decide },
  { original := ⟨51414, by norm_num⟩, p := 632629, hp := Block51200.hp632629, r := 25781, t := 66957, hrt := by decide, hc1 := Block51200.hc1632629, hpExp := Block51200.hpExp632629, ht := by decide },
  { original := ⟨51415, by norm_num⟩, p := 632647, hp := Block51200.hp632647, r := 583004, t := 446047, hrt := by decide, hc1 := Block51200.hc1632647, hpExp := Block51200.hpExp632647, ht := by decide },
  { original := ⟨51416, by norm_num⟩, p := 632669, hp := Block51200.hp632669, r := 116738, t := 630676, hrt := by decide, hc1 := Block51200.hc1632669, hpExp := Block51200.hpExp632669, ht := by decide },
  { original := ⟨51417, by norm_num⟩, p := 632669, hp := Block51200.hp632669, r := 252541, t := 492813, hrt := by decide, hc1 := Block51200.hc1632669, hpExp := Block51200.hpExp632669, ht := by decide },
  { original := ⟨51418, by norm_num⟩, p := 632669, hp := Block51200.hp632669, r := 405596, t := 141849, hrt := by decide, hc1 := Block51200.hc1632669, hpExp := Block51200.hpExp632669, ht := by decide },
  { original := ⟨51419, by norm_num⟩, p := 632699, hp := Block51200.hp632699, r := 75010, t := 214078, hrt := by decide, hc1 := Block51200.hc1632699, hpExp := Block51200.hpExp632699, ht := by decide },
  { original := ⟨51420, by norm_num⟩, p := 632699, hp := Block51200.hp632699, r := 193407, t := 499817, hrt := by decide, hc1 := Block51200.hc1632699, hpExp := Block51200.hpExp632699, ht := by decide },
  { original := ⟨51421, by norm_num⟩, p := 632699, hp := Block51200.hp632699, r := 476980, t := 551503, hrt := by decide, hc1 := Block51200.hc1632699, hpExp := Block51200.hpExp632699, ht := by decide },
  { original := ⟨51422, by norm_num⟩, p := 632713, hp := Block51200.hp632713, r := 83652, t := 302567, hrt := by decide, hc1 := Block51200.hc1632713, hpExp := Block51200.hpExp632713, ht := by decide },
  { original := ⟨51423, by norm_num⟩, p := 632717, hp := Block51200.hp632717, r := 234618, t := 525466, hrt := by decide, hc1 := Block51200.hc1632717, hpExp := Block51200.hpExp632717, ht := by decide },
  { original := ⟨51424, by norm_num⟩, p := 632717, hp := Block51200.hp632717, r := 247419, t := 604554, hrt := by decide, hc1 := Block51200.hc1632717, hpExp := Block51200.hpExp632717, ht := by decide },
  { original := ⟨51425, by norm_num⟩, p := 632717, hp := Block51200.hp632717, r := 410498, t := 135414, hrt := by decide, hc1 := Block51200.hc1632717, hpExp := Block51200.hpExp632717, ht := by decide },
  { original := ⟨51426, by norm_num⟩, p := 632743, hp := Block51200.hp632743, r := 175972, t := 470871, hrt := by decide, hc1 := Block51200.hc1632743, hpExp := Block51200.hpExp632743, ht := by decide },
  { original := ⟨51427, by norm_num⟩, p := 632743, hp := Block51200.hp632743, r := 268683, t := 368055, hrt := by decide, hc1 := Block51200.hc1632743, hpExp := Block51200.hpExp632743, ht := by decide },
  { original := ⟨51428, by norm_num⟩, p := 632743, hp := Block51200.hp632743, r := 559630, t := 426560, hrt := by decide, hc1 := Block51200.hc1632743, hpExp := Block51200.hpExp632743, ht := by decide },
  { original := ⟨51429, by norm_num⟩, p := 632777, hp := Block51200.hp632777, r := 476481, t := 509107, hrt := by decide, hc1 := Block51200.hc1632777, hpExp := Block51200.hpExp632777, ht := by decide },
  { original := ⟨51430, by norm_num⟩, p := 632843, hp := Block51200.hp632843, r := 376849, t := 490274, hrt := by decide, hc1 := Block51200.hc1632843, hpExp := Block51200.hpExp632843, ht := by decide },
  { original := ⟨51431, by norm_num⟩, p := 632843, hp := Block51200.hp632843, r := 382153, t := 483164, hrt := by decide, hc1 := Block51200.hc1632843, hpExp := Block51200.hpExp632843, ht := by decide },
  { original := ⟨51432, by norm_num⟩, p := 632843, hp := Block51200.hp632843, r := 456217, t := 292248, hrt := by decide, hc1 := Block51200.hc1632843, hpExp := Block51200.hpExp632843, ht := by decide },
  { original := ⟨51433, by norm_num⟩, p := 632851, hp := Block51200.hp632851, r := 228335, t := 153261, hrt := by decide, hc1 := Block51200.hc1632851, hpExp := Block51200.hpExp632851, ht := by decide },
  { original := ⟨51434, by norm_num⟩, p := 632881, hp := Block51200.hp632881, r := 360017, t := 304853, hrt := by decide, hc1 := Block51200.hc1632881, hpExp := Block51200.hpExp632881, ht := by decide },
  { original := ⟨51435, by norm_num⟩, p := 632897, hp := Block51200.hp632897, r := 176337, t := 111179, hrt := by decide, hc1 := Block51200.hc1632897, hpExp := Block51200.hpExp632897, ht := by decide },
  { original := ⟨51436, by norm_num⟩, p := 632911, hp := Block51200.hp632911, r := 173298, t := 3818, hrt := by decide, hc1 := Block51200.hc1632911, hpExp := Block51200.hpExp632911, ht := by decide },
  { original := ⟨51437, by norm_num⟩, p := 632939, hp := Block51200.hp632939, r := 272428, t := 86857, hrt := by decide, hc1 := Block51200.hc1632939, hpExp := Block51200.hpExp632939, ht := by decide },
  { original := ⟨51438, by norm_num⟩, p := 632941, hp := Block51200.hp632941, r := 580866, t := 462810, hrt := by decide, hc1 := Block51200.hc1632941, hpExp := Block51200.hpExp632941, ht := by decide },
  { original := ⟨51439, by norm_num⟩, p := 632971, hp := Block51200.hp632971, r := 325815, t := 524235, hrt := by decide, hc1 := Block51200.hc1632971, hpExp := Block51200.hpExp632971, ht := by decide },
  { original := ⟨51440, by norm_num⟩, p := 632987, hp := Block51200.hp632987, r := 19405, t := 126701, hrt := by decide, hc1 := Block51200.hc1632987, hpExp := Block51200.hpExp632987, ht := by decide },
  { original := ⟨51441, by norm_num⟩, p := 633037, hp := Block51200.hp633037, r := 238949, t := 112913, hrt := by decide, hc1 := Block51200.hc1633037, hpExp := Block51200.hpExp633037, ht := by decide },
  { original := ⟨51442, by norm_num⟩, p := 633037, hp := Block51200.hp633037, r := 465541, t := 4241, hrt := by decide, hc1 := Block51200.hc1633037, hpExp := Block51200.hpExp633037, ht := by decide },
  { original := ⟨51443, by norm_num⟩, p := 633037, hp := Block51200.hp633037, r := 541389, t := 515883, hrt := by decide, hc1 := Block51200.hc1633037, hpExp := Block51200.hpExp633037, ht := by decide },
  { original := ⟨51444, by norm_num⟩, p := 633053, hp := Block51200.hp633053, r := 497753, t := 317272, hrt := by decide, hc1 := Block51200.hc1633053, hpExp := Block51200.hpExp633053, ht := by decide },
  { original := ⟨51445, by norm_num⟩, p := 633079, hp := Block51200.hp633079, r := 220217, t := 511618, hrt := by decide, hc1 := Block51200.hc1633079, hpExp := Block51200.hpExp633079, ht := by decide },
  { original := ⟨51446, by norm_num⟩, p := 633151, hp := Block51200.hp633151, r := 210632, t := 313116, hrt := by decide, hc1 := Block51200.hc1633151, hpExp := Block51200.hpExp633151, ht := by decide },
  { original := ⟨51447, by norm_num⟩, p := 633161, hp := Block51200.hp633161, r := 341354, t := 315804, hrt := by decide, hc1 := Block51200.hc1633161, hpExp := Block51200.hpExp633161, ht := by decide },
  { original := ⟨51448, by norm_num⟩, p := 633197, hp := Block51200.hp633197, r := 156212, t := 134399, hrt := by decide, hc1 := Block51200.hc1633197, hpExp := Block51200.hpExp633197, ht := by decide },
  { original := ⟨51449, by norm_num⟩, p := 633209, hp := Block51200.hp633209, r := 77088, t := 97659, hrt := by decide, hc1 := Block51200.hc1633209, hpExp := Block51200.hpExp633209, ht := by decide },
  { original := ⟨51450, by norm_num⟩, p := 633209, hp := Block51200.hp633209, r := 270959, t := 589964, hrt := by decide, hc1 := Block51200.hc1633209, hpExp := Block51200.hpExp633209, ht := by decide },
  { original := ⟨51451, by norm_num⟩, p := 633209, hp := Block51200.hp633209, r := 320988, t := 578795, hrt := by decide, hc1 := Block51200.hc1633209, hpExp := Block51200.hpExp633209, ht := by decide },
  { original := ⟨51452, by norm_num⟩, p := 633253, hp := Block51200.hp633253, r := 45708, t := 578126, hrt := by decide, hc1 := Block51200.hc1633253, hpExp := Block51200.hpExp633253, ht := by decide },
  { original := ⟨51453, by norm_num⟩, p := 633263, hp := Block51200.hp633263, r := 181630, t := 458085, hrt := by decide, hc1 := Block51200.hc1633263, hpExp := Block51200.hpExp633263, ht := by decide },
  { original := ⟨51454, by norm_num⟩, p := 633263, hp := Block51200.hp633263, r := 370409, t := 304555, hrt := by decide, hc1 := Block51200.hc1633263, hpExp := Block51200.hpExp633263, ht := by decide },
  { original := ⟨51455, by norm_num⟩, p := 633263, hp := Block51200.hp633263, r := 501456, t := 503886, hrt := by decide, hc1 := Block51200.hc1633263, hpExp := Block51200.hpExp633263, ht := by decide },
  { original := ⟨51456, by norm_num⟩, p := 633271, hp := Block51200.hp633271, r := 519307, t := 231444, hrt := by decide, hc1 := Block51200.hc1633271, hpExp := Block51200.hpExp633271, ht := by decide },
  { original := ⟨51457, by norm_num⟩, p := 633271, hp := Block51200.hp633271, r := 593365, t := 577381, hrt := by decide, hc1 := Block51200.hc1633271, hpExp := Block51200.hpExp633271, ht := by decide },
  { original := ⟨51458, by norm_num⟩, p := 633271, hp := Block51200.hp633271, r := 602904, t := 457717, hrt := by decide, hc1 := Block51200.hc1633271, hpExp := Block51200.hpExp633271, ht := by decide },
  { original := ⟨51459, by norm_num⟩, p := 633317, hp := Block51200.hp633317, r := 326757, t := 138105, hrt := by decide, hc1 := Block51200.hc1633317, hpExp := Block51200.hpExp633317, ht := by decide },
  { original := ⟨51460, by norm_num⟩, p := 633337, hp := Block51200.hp633337, r := 241981, t := 568792, hrt := by decide, hc1 := Block51200.hc1633337, hpExp := Block51200.hpExp633337, ht := by decide },
  { original := ⟨51461, by norm_num⟩, p := 633359, hp := Block51200.hp633359, r := 248215, t := 75824, hrt := by decide, hc1 := Block51200.hc1633359, hpExp := Block51200.hpExp633359, ht := by decide },
  { original := ⟨51462, by norm_num⟩, p := 633379, hp := Block51200.hp633379, r := 17216, t := 294886, hrt := by decide, hc1 := Block51200.hc1633379, hpExp := Block51200.hpExp633379, ht := by decide },
  { original := ⟨51463, by norm_num⟩, p := 633383, hp := Block51200.hp633383, r := 557869, t := 53551, hrt := by decide, hc1 := Block51200.hc1633383, hpExp := Block51200.hpExp633383, ht := by decide },
  { original := ⟨51464, by norm_num⟩, p := 633401, hp := Block51200.hp633401, r := 266070, t := 44747, hrt := by decide, hc1 := Block51200.hc1633401, hpExp := Block51200.hpExp633401, ht := by decide },
  { original := ⟨51465, by norm_num⟩, p := 633407, hp := Block51200.hp633407, r := 226416, t := 166050, hrt := by decide, hc1 := Block51200.hc1633407, hpExp := Block51200.hpExp633407, ht := by decide },
  { original := ⟨51466, by norm_num⟩, p := 633449, hp := Block51200.hp633449, r := 4146, t := 58385, hrt := by decide, hc1 := Block51200.hc1633449, hpExp := Block51200.hpExp633449, ht := by decide },
  { original := ⟨51467, by norm_num⟩, p := 633463, hp := Block51200.hp633463, r := 188269, t := 459625, hrt := by decide, hc1 := Block51200.hc1633463, hpExp := Block51200.hpExp633463, ht := by decide },
  { original := ⟨51468, by norm_num⟩, p := 633467, hp := Block51200.hp633467, r := 372993, t := 346751, hrt := by decide, hc1 := Block51200.hc1633467, hpExp := Block51200.hpExp633467, ht := by decide },
  { original := ⟨51469, by norm_num⟩, p := 633497, hp := Block51200.hp633497, r := 2799, t := 457392, hrt := by decide, hc1 := Block51200.hc1633497, hpExp := Block51200.hpExp633497, ht := by decide },
  { original := ⟨51470, by norm_num⟩, p := 633497, hp := Block51200.hp633497, r := 115726, t := 249783, hrt := by decide, hc1 := Block51200.hc1633497, hpExp := Block51200.hpExp633497, ht := by decide },
  { original := ⟨51471, by norm_num⟩, p := 633497, hp := Block51200.hp633497, r := 244135, t := 559819, hrt := by decide, hc1 := Block51200.hc1633497, hpExp := Block51200.hpExp633497, ht := by decide },
  { original := ⟨51472, by norm_num⟩, p := 633569, hp := Block51200.hp633569, r := 250529, t := 167987, hrt := by decide, hc1 := Block51200.hc1633569, hpExp := Block51200.hpExp633569, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime51200 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert51200 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert51200_original : CertSeq 51200 cert51200 := by intro i; fin_cases i <;> rfl

theorem cert51200_rawRoot (i : Fin 256) : rawEval (cert51200 i).p (cert51200 i).r = 0 := by
  exact cert_rawRoot (cert51200 i)

@[simp] theorem prime51200_absNorm (i : Fin 256) :
    (prime51200 i).asIdeal.absNorm = (cert51200 i).p := by
  simp [prime51200]

@[simp] theorem prime51200_inertiaDeg (i : Fin 256) :
    (prime51200 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime51200]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert51200_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert51200_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51200_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51200_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
