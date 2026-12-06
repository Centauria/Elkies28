import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block90624
theorem hp1170193 : Nat.Prime 1170193 := by norm_num
theorem hc11170193 : (K28Cubic.c1 : ZMod 1170193) ≠ 0 := by decide
theorem hpExp1170193 : ¬ 1170193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170203 : Nat.Prime 1170203 := by norm_num
theorem hc11170203 : (K28Cubic.c1 : ZMod 1170203) ≠ 0 := by decide
theorem hpExp1170203 : ¬ 1170203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170209 : Nat.Prime 1170209 := by norm_num
theorem hc11170209 : (K28Cubic.c1 : ZMod 1170209) ≠ 0 := by decide
theorem hpExp1170209 : ¬ 1170209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170251 : Nat.Prime 1170251 := by norm_num
theorem hc11170251 : (K28Cubic.c1 : ZMod 1170251) ≠ 0 := by decide
theorem hpExp1170251 : ¬ 1170251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170271 : Nat.Prime 1170271 := by norm_num
theorem hc11170271 : (K28Cubic.c1 : ZMod 1170271) ≠ 0 := by decide
theorem hpExp1170271 : ¬ 1170271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170277 : Nat.Prime 1170277 := by norm_num
theorem hc11170277 : (K28Cubic.c1 : ZMod 1170277) ≠ 0 := by decide
theorem hpExp1170277 : ¬ 1170277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170311 : Nat.Prime 1170311 := by norm_num
theorem hc11170311 : (K28Cubic.c1 : ZMod 1170311) ≠ 0 := by decide
theorem hpExp1170311 : ¬ 1170311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170317 : Nat.Prime 1170317 := by norm_num
theorem hc11170317 : (K28Cubic.c1 : ZMod 1170317) ≠ 0 := by decide
theorem hpExp1170317 : ¬ 1170317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170329 : Nat.Prime 1170329 := by norm_num
theorem hc11170329 : (K28Cubic.c1 : ZMod 1170329) ≠ 0 := by decide
theorem hpExp1170329 : ¬ 1170329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170437 : Nat.Prime 1170437 := by norm_num
theorem hc11170437 : (K28Cubic.c1 : ZMod 1170437) ≠ 0 := by decide
theorem hpExp1170437 : ¬ 1170437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170443 : Nat.Prime 1170443 := by norm_num
theorem hc11170443 : (K28Cubic.c1 : ZMod 1170443) ≠ 0 := by decide
theorem hpExp1170443 : ¬ 1170443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170451 : Nat.Prime 1170451 := by norm_num
theorem hc11170451 : (K28Cubic.c1 : ZMod 1170451) ≠ 0 := by decide
theorem hpExp1170451 : ¬ 1170451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170461 : Nat.Prime 1170461 := by norm_num
theorem hc11170461 : (K28Cubic.c1 : ZMod 1170461) ≠ 0 := by decide
theorem hpExp1170461 : ¬ 1170461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170497 : Nat.Prime 1170497 := by norm_num
theorem hc11170497 : (K28Cubic.c1 : ZMod 1170497) ≠ 0 := by decide
theorem hpExp1170497 : ¬ 1170497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170517 : Nat.Prime 1170517 := by norm_num
theorem hc11170517 : (K28Cubic.c1 : ZMod 1170517) ≠ 0 := by decide
theorem hpExp1170517 : ¬ 1170517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170563 : Nat.Prime 1170563 := by norm_num
theorem hc11170563 : (K28Cubic.c1 : ZMod 1170563) ≠ 0 := by decide
theorem hpExp1170563 : ¬ 1170563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170581 : Nat.Prime 1170581 := by norm_num
theorem hc11170581 : (K28Cubic.c1 : ZMod 1170581) ≠ 0 := by decide
theorem hpExp1170581 : ¬ 1170581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170593 : Nat.Prime 1170593 := by norm_num
theorem hc11170593 : (K28Cubic.c1 : ZMod 1170593) ≠ 0 := by decide
theorem hpExp1170593 : ¬ 1170593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170599 : Nat.Prime 1170599 := by norm_num
theorem hc11170599 : (K28Cubic.c1 : ZMod 1170599) ≠ 0 := by decide
theorem hpExp1170599 : ¬ 1170599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170607 : Nat.Prime 1170607 := by norm_num
theorem hc11170607 : (K28Cubic.c1 : ZMod 1170607) ≠ 0 := by decide
theorem hpExp1170607 : ¬ 1170607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170641 : Nat.Prime 1170641 := by norm_num
theorem hc11170641 : (K28Cubic.c1 : ZMod 1170641) ≠ 0 := by decide
theorem hpExp1170641 : ¬ 1170641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170649 : Nat.Prime 1170649 := by norm_num
theorem hc11170649 : (K28Cubic.c1 : ZMod 1170649) ≠ 0 := by decide
theorem hpExp1170649 : ¬ 1170649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170667 : Nat.Prime 1170667 := by norm_num
theorem hc11170667 : (K28Cubic.c1 : ZMod 1170667) ≠ 0 := by decide
theorem hpExp1170667 : ¬ 1170667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170683 : Nat.Prime 1170683 := by norm_num
theorem hc11170683 : (K28Cubic.c1 : ZMod 1170683) ≠ 0 := by decide
theorem hpExp1170683 : ¬ 1170683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170707 : Nat.Prime 1170707 := by norm_num
theorem hc11170707 : (K28Cubic.c1 : ZMod 1170707) ≠ 0 := by decide
theorem hpExp1170707 : ¬ 1170707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170713 : Nat.Prime 1170713 := by norm_num
theorem hc11170713 : (K28Cubic.c1 : ZMod 1170713) ≠ 0 := by decide
theorem hpExp1170713 : ¬ 1170713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170721 : Nat.Prime 1170721 := by norm_num
theorem hc11170721 : (K28Cubic.c1 : ZMod 1170721) ≠ 0 := by decide
theorem hpExp1170721 : ¬ 1170721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170727 : Nat.Prime 1170727 := by norm_num
theorem hc11170727 : (K28Cubic.c1 : ZMod 1170727) ≠ 0 := by decide
theorem hpExp1170727 : ¬ 1170727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170751 : Nat.Prime 1170751 := by norm_num
theorem hc11170751 : (K28Cubic.c1 : ZMod 1170751) ≠ 0 := by decide
theorem hpExp1170751 : ¬ 1170751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170779 : Nat.Prime 1170779 := by norm_num
theorem hc11170779 : (K28Cubic.c1 : ZMod 1170779) ≠ 0 := by decide
theorem hpExp1170779 : ¬ 1170779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170787 : Nat.Prime 1170787 := by norm_num
theorem hc11170787 : (K28Cubic.c1 : ZMod 1170787) ≠ 0 := by decide
theorem hpExp1170787 : ¬ 1170787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170803 : Nat.Prime 1170803 := by norm_num
theorem hc11170803 : (K28Cubic.c1 : ZMod 1170803) ≠ 0 := by decide
theorem hpExp1170803 : ¬ 1170803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170833 : Nat.Prime 1170833 := by norm_num
theorem hc11170833 : (K28Cubic.c1 : ZMod 1170833) ≠ 0 := by decide
theorem hpExp1170833 : ¬ 1170833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170863 : Nat.Prime 1170863 := by norm_num
theorem hc11170863 : (K28Cubic.c1 : ZMod 1170863) ≠ 0 := by decide
theorem hpExp1170863 : ¬ 1170863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170899 : Nat.Prime 1170899 := by norm_num
theorem hc11170899 : (K28Cubic.c1 : ZMod 1170899) ≠ 0 := by decide
theorem hpExp1170899 : ¬ 1170899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170941 : Nat.Prime 1170941 := by norm_num
theorem hc11170941 : (K28Cubic.c1 : ZMod 1170941) ≠ 0 := by decide
theorem hpExp1170941 : ¬ 1170941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170947 : Nat.Prime 1170947 := by norm_num
theorem hc11170947 : (K28Cubic.c1 : ZMod 1170947) ≠ 0 := by decide
theorem hpExp1170947 : ¬ 1170947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170971 : Nat.Prime 1170971 := by norm_num
theorem hc11170971 : (K28Cubic.c1 : ZMod 1170971) ≠ 0 := by decide
theorem hpExp1170971 : ¬ 1170971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170979 : Nat.Prime 1170979 := by norm_num
theorem hc11170979 : (K28Cubic.c1 : ZMod 1170979) ≠ 0 := by decide
theorem hpExp1170979 : ¬ 1170979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171031 : Nat.Prime 1171031 := by norm_num
theorem hc11171031 : (K28Cubic.c1 : ZMod 1171031) ≠ 0 := by decide
theorem hpExp1171031 : ¬ 1171031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171039 : Nat.Prime 1171039 := by norm_num
theorem hc11171039 : (K28Cubic.c1 : ZMod 1171039) ≠ 0 := by decide
theorem hpExp1171039 : ¬ 1171039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171057 : Nat.Prime 1171057 := by norm_num
theorem hc11171057 : (K28Cubic.c1 : ZMod 1171057) ≠ 0 := by decide
theorem hpExp1171057 : ¬ 1171057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171061 : Nat.Prime 1171061 := by norm_num
theorem hc11171061 : (K28Cubic.c1 : ZMod 1171061) ≠ 0 := by decide
theorem hpExp1171061 : ¬ 1171061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171069 : Nat.Prime 1171069 := by norm_num
theorem hc11171069 : (K28Cubic.c1 : ZMod 1171069) ≠ 0 := by decide
theorem hpExp1171069 : ¬ 1171069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171073 : Nat.Prime 1171073 := by norm_num
theorem hc11171073 : (K28Cubic.c1 : ZMod 1171073) ≠ 0 := by decide
theorem hpExp1171073 : ¬ 1171073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171111 : Nat.Prime 1171111 := by norm_num
theorem hc11171111 : (K28Cubic.c1 : ZMod 1171111) ≠ 0 := by decide
theorem hpExp1171111 : ¬ 1171111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171117 : Nat.Prime 1171117 := by norm_num
theorem hc11171117 : (K28Cubic.c1 : ZMod 1171117) ≠ 0 := by decide
theorem hpExp1171117 : ¬ 1171117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171123 : Nat.Prime 1171123 := by norm_num
theorem hc11171123 : (K28Cubic.c1 : ZMod 1171123) ≠ 0 := by decide
theorem hpExp1171123 : ¬ 1171123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171189 : Nat.Prime 1171189 := by norm_num
theorem hc11171189 : (K28Cubic.c1 : ZMod 1171189) ≠ 0 := by decide
theorem hpExp1171189 : ¬ 1171189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171199 : Nat.Prime 1171199 := by norm_num
theorem hc11171199 : (K28Cubic.c1 : ZMod 1171199) ≠ 0 := by decide
theorem hpExp1171199 : ¬ 1171199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171207 : Nat.Prime 1171207 := by norm_num
theorem hc11171207 : (K28Cubic.c1 : ZMod 1171207) ≠ 0 := by decide
theorem hpExp1171207 : ¬ 1171207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171231 : Nat.Prime 1171231 := by norm_num
theorem hc11171231 : (K28Cubic.c1 : ZMod 1171231) ≠ 0 := by decide
theorem hpExp1171231 : ¬ 1171231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171243 : Nat.Prime 1171243 := by norm_num
theorem hc11171243 : (K28Cubic.c1 : ZMod 1171243) ≠ 0 := by decide
theorem hpExp1171243 : ¬ 1171243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171253 : Nat.Prime 1171253 := by norm_num
theorem hc11171253 : (K28Cubic.c1 : ZMod 1171253) ≠ 0 := by decide
theorem hpExp1171253 : ¬ 1171253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171259 : Nat.Prime 1171259 := by norm_num
theorem hc11171259 : (K28Cubic.c1 : ZMod 1171259) ≠ 0 := by decide
theorem hpExp1171259 : ¬ 1171259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171267 : Nat.Prime 1171267 := by norm_num
theorem hc11171267 : (K28Cubic.c1 : ZMod 1171267) ≠ 0 := by decide
theorem hpExp1171267 : ¬ 1171267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171301 : Nat.Prime 1171301 := by norm_num
theorem hc11171301 : (K28Cubic.c1 : ZMod 1171301) ≠ 0 := by decide
theorem hpExp1171301 : ¬ 1171301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171343 : Nat.Prime 1171343 := by norm_num
theorem hc11171343 : (K28Cubic.c1 : ZMod 1171343) ≠ 0 := by decide
theorem hpExp1171343 : ¬ 1171343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171393 : Nat.Prime 1171393 := by norm_num
theorem hc11171393 : (K28Cubic.c1 : ZMod 1171393) ≠ 0 := by decide
theorem hpExp1171393 : ¬ 1171393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171399 : Nat.Prime 1171399 := by norm_num
theorem hc11171399 : (K28Cubic.c1 : ZMod 1171399) ≠ 0 := by decide
theorem hpExp1171399 : ¬ 1171399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171427 : Nat.Prime 1171427 := by norm_num
theorem hc11171427 : (K28Cubic.c1 : ZMod 1171427) ≠ 0 := by decide
theorem hpExp1171427 : ¬ 1171427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171447 : Nat.Prime 1171447 := by norm_num
theorem hc11171447 : (K28Cubic.c1 : ZMod 1171447) ≠ 0 := by decide
theorem hpExp1171447 : ¬ 1171447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171517 : Nat.Prime 1171517 := by norm_num
theorem hc11171517 : (K28Cubic.c1 : ZMod 1171517) ≠ 0 := by decide
theorem hpExp1171517 : ¬ 1171517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171529 : Nat.Prime 1171529 := by norm_num
theorem hc11171529 : (K28Cubic.c1 : ZMod 1171529) ≠ 0 := by decide
theorem hpExp1171529 : ¬ 1171529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171549 : Nat.Prime 1171549 := by norm_num
theorem hc11171549 : (K28Cubic.c1 : ZMod 1171549) ≠ 0 := by decide
theorem hpExp1171549 : ¬ 1171549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171553 : Nat.Prime 1171553 := by norm_num
theorem hc11171553 : (K28Cubic.c1 : ZMod 1171553) ≠ 0 := by decide
theorem hpExp1171553 : ¬ 1171553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171579 : Nat.Prime 1171579 := by norm_num
theorem hc11171579 : (K28Cubic.c1 : ZMod 1171579) ≠ 0 := by decide
theorem hpExp1171579 : ¬ 1171579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171591 : Nat.Prime 1171591 := by norm_num
theorem hc11171591 : (K28Cubic.c1 : ZMod 1171591) ≠ 0 := by decide
theorem hpExp1171591 : ¬ 1171591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171619 : Nat.Prime 1171619 := by norm_num
theorem hc11171619 : (K28Cubic.c1 : ZMod 1171619) ≠ 0 := by decide
theorem hpExp1171619 : ¬ 1171619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171661 : Nat.Prime 1171661 := by norm_num
theorem hc11171661 : (K28Cubic.c1 : ZMod 1171661) ≠ 0 := by decide
theorem hpExp1171661 : ¬ 1171661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171669 : Nat.Prime 1171669 := by norm_num
theorem hc11171669 : (K28Cubic.c1 : ZMod 1171669) ≠ 0 := by decide
theorem hpExp1171669 : ¬ 1171669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171721 : Nat.Prime 1171721 := by norm_num
theorem hc11171721 : (K28Cubic.c1 : ZMod 1171721) ≠ 0 := by decide
theorem hpExp1171721 : ¬ 1171721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171747 : Nat.Prime 1171747 := by norm_num
theorem hc11171747 : (K28Cubic.c1 : ZMod 1171747) ≠ 0 := by decide
theorem hpExp1171747 : ¬ 1171747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171783 : Nat.Prime 1171783 := by norm_num
theorem hc11171783 : (K28Cubic.c1 : ZMod 1171783) ≠ 0 := by decide
theorem hpExp1171783 : ¬ 1171783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171789 : Nat.Prime 1171789 := by norm_num
theorem hc11171789 : (K28Cubic.c1 : ZMod 1171789) ≠ 0 := by decide
theorem hpExp1171789 : ¬ 1171789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171801 : Nat.Prime 1171801 := by norm_num
theorem hc11171801 : (K28Cubic.c1 : ZMod 1171801) ≠ 0 := by decide
theorem hpExp1171801 : ¬ 1171801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171811 : Nat.Prime 1171811 := by norm_num
theorem hc11171811 : (K28Cubic.c1 : ZMod 1171811) ≠ 0 := by decide
theorem hpExp1171811 : ¬ 1171811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171823 : Nat.Prime 1171823 := by norm_num
theorem hc11171823 : (K28Cubic.c1 : ZMod 1171823) ≠ 0 := by decide
theorem hpExp1171823 : ¬ 1171823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171847 : Nat.Prime 1171847 := by norm_num
theorem hc11171847 : (K28Cubic.c1 : ZMod 1171847) ≠ 0 := by decide
theorem hpExp1171847 : ¬ 1171847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171867 : Nat.Prime 1171867 := by norm_num
theorem hc11171867 : (K28Cubic.c1 : ZMod 1171867) ≠ 0 := by decide
theorem hpExp1171867 : ¬ 1171867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171921 : Nat.Prime 1171921 := by norm_num
theorem hc11171921 : (K28Cubic.c1 : ZMod 1171921) ≠ 0 := by decide
theorem hpExp1171921 : ¬ 1171921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171927 : Nat.Prime 1171927 := by norm_num
theorem hc11171927 : (K28Cubic.c1 : ZMod 1171927) ≠ 0 := by decide
theorem hpExp1171927 : ¬ 1171927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171931 : Nat.Prime 1171931 := by norm_num
theorem hc11171931 : (K28Cubic.c1 : ZMod 1171931) ≠ 0 := by decide
theorem hpExp1171931 : ¬ 1171931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171957 : Nat.Prime 1171957 := by norm_num
theorem hc11171957 : (K28Cubic.c1 : ZMod 1171957) ≠ 0 := by decide
theorem hpExp1171957 : ¬ 1171957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171967 : Nat.Prime 1171967 := by norm_num
theorem hc11171967 : (K28Cubic.c1 : ZMod 1171967) ≠ 0 := by decide
theorem hpExp1171967 : ¬ 1171967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171981 : Nat.Prime 1171981 := by norm_num
theorem hc11171981 : (K28Cubic.c1 : ZMod 1171981) ≠ 0 := by decide
theorem hpExp1171981 : ¬ 1171981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1171999 : Nat.Prime 1171999 := by norm_num
theorem hc11171999 : (K28Cubic.c1 : ZMod 1171999) ≠ 0 := by decide
theorem hpExp1171999 : ¬ 1171999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172023 : Nat.Prime 1172023 := by norm_num
theorem hc11172023 : (K28Cubic.c1 : ZMod 1172023) ≠ 0 := by decide
theorem hpExp1172023 : ¬ 1172023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172029 : Nat.Prime 1172029 := by norm_num
theorem hc11172029 : (K28Cubic.c1 : ZMod 1172029) ≠ 0 := by decide
theorem hpExp1172029 : ¬ 1172029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172063 : Nat.Prime 1172063 := by norm_num
theorem hc11172063 : (K28Cubic.c1 : ZMod 1172063) ≠ 0 := by decide
theorem hpExp1172063 : ¬ 1172063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172069 : Nat.Prime 1172069 := by norm_num
theorem hc11172069 : (K28Cubic.c1 : ZMod 1172069) ≠ 0 := by decide
theorem hpExp1172069 : ¬ 1172069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172081 : Nat.Prime 1172081 := by norm_num
theorem hc11172081 : (K28Cubic.c1 : ZMod 1172081) ≠ 0 := by decide
theorem hpExp1172081 : ¬ 1172081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172111 : Nat.Prime 1172111 := by norm_num
theorem hc11172111 : (K28Cubic.c1 : ZMod 1172111) ≠ 0 := by decide
theorem hpExp1172111 : ¬ 1172111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172147 : Nat.Prime 1172147 := by norm_num
theorem hc11172147 : (K28Cubic.c1 : ZMod 1172147) ≠ 0 := by decide
theorem hpExp1172147 : ¬ 1172147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172179 : Nat.Prime 1172179 := by norm_num
theorem hc11172179 : (K28Cubic.c1 : ZMod 1172179) ≠ 0 := by decide
theorem hpExp1172179 : ¬ 1172179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172207 : Nat.Prime 1172207 := by norm_num
theorem hc11172207 : (K28Cubic.c1 : ZMod 1172207) ≠ 0 := by decide
theorem hpExp1172207 : ¬ 1172207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172233 : Nat.Prime 1172233 := by norm_num
theorem hc11172233 : (K28Cubic.c1 : ZMod 1172233) ≠ 0 := by decide
theorem hpExp1172233 : ¬ 1172233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172257 : Nat.Prime 1172257 := by norm_num
theorem hc11172257 : (K28Cubic.c1 : ZMod 1172257) ≠ 0 := by decide
theorem hpExp1172257 : ¬ 1172257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172261 : Nat.Prime 1172261 := by norm_num
theorem hc11172261 : (K28Cubic.c1 : ZMod 1172261) ≠ 0 := by decide
theorem hpExp1172261 : ¬ 1172261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172279 : Nat.Prime 1172279 := by norm_num
theorem hc11172279 : (K28Cubic.c1 : ZMod 1172279) ≠ 0 := by decide
theorem hpExp1172279 : ¬ 1172279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172317 : Nat.Prime 1172317 := by norm_num
theorem hc11172317 : (K28Cubic.c1 : ZMod 1172317) ≠ 0 := by decide
theorem hpExp1172317 : ¬ 1172317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172351 : Nat.Prime 1172351 := by norm_num
theorem hc11172351 : (K28Cubic.c1 : ZMod 1172351) ≠ 0 := by decide
theorem hpExp1172351 : ¬ 1172351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172377 : Nat.Prime 1172377 := by norm_num
theorem hc11172377 : (K28Cubic.c1 : ZMod 1172377) ≠ 0 := by decide
theorem hpExp1172377 : ¬ 1172377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172407 : Nat.Prime 1172407 := by norm_num
theorem hc11172407 : (K28Cubic.c1 : ZMod 1172407) ≠ 0 := by decide
theorem hpExp1172407 : ¬ 1172407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172411 : Nat.Prime 1172411 := by norm_num
theorem hc11172411 : (K28Cubic.c1 : ZMod 1172411) ≠ 0 := by decide
theorem hpExp1172411 : ¬ 1172411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172417 : Nat.Prime 1172417 := by norm_num
theorem hc11172417 : (K28Cubic.c1 : ZMod 1172417) ≠ 0 := by decide
theorem hpExp1172417 : ¬ 1172417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172443 : Nat.Prime 1172443 := by norm_num
theorem hc11172443 : (K28Cubic.c1 : ZMod 1172443) ≠ 0 := by decide
theorem hpExp1172443 : ¬ 1172443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172461 : Nat.Prime 1172461 := by norm_num
theorem hc11172461 : (K28Cubic.c1 : ZMod 1172461) ≠ 0 := by decide
theorem hpExp1172461 : ¬ 1172461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172467 : Nat.Prime 1172467 := by norm_num
theorem hc11172467 : (K28Cubic.c1 : ZMod 1172467) ≠ 0 := by decide
theorem hpExp1172467 : ¬ 1172467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172497 : Nat.Prime 1172497 := by norm_num
theorem hc11172497 : (K28Cubic.c1 : ZMod 1172497) ≠ 0 := by decide
theorem hpExp1172497 : ¬ 1172497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172531 : Nat.Prime 1172531 := by norm_num
theorem hc11172531 : (K28Cubic.c1 : ZMod 1172531) ≠ 0 := by decide
theorem hpExp1172531 : ¬ 1172531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172533 : Nat.Prime 1172533 := by norm_num
theorem hc11172533 : (K28Cubic.c1 : ZMod 1172533) ≠ 0 := by decide
theorem hpExp1172533 : ¬ 1172533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172537 : Nat.Prime 1172537 := by norm_num
theorem hc11172537 : (K28Cubic.c1 : ZMod 1172537) ≠ 0 := by decide
theorem hpExp1172537 : ¬ 1172537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172539 : Nat.Prime 1172539 := by norm_num
theorem hc11172539 : (K28Cubic.c1 : ZMod 1172539) ≠ 0 := by decide
theorem hpExp1172539 : ¬ 1172539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172573 : Nat.Prime 1172573 := by norm_num
theorem hc11172573 : (K28Cubic.c1 : ZMod 1172573) ≠ 0 := by decide
theorem hpExp1172573 : ¬ 1172573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172671 : Nat.Prime 1172671 := by norm_num
theorem hc11172671 : (K28Cubic.c1 : ZMod 1172671) ≠ 0 := by decide
theorem hpExp1172671 : ¬ 1172671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172681 : Nat.Prime 1172681 := by norm_num
theorem hc11172681 : (K28Cubic.c1 : ZMod 1172681) ≠ 0 := by decide
theorem hpExp1172681 : ¬ 1172681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172687 : Nat.Prime 1172687 := by norm_num
theorem hc11172687 : (K28Cubic.c1 : ZMod 1172687) ≠ 0 := by decide
theorem hpExp1172687 : ¬ 1172687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172797 : Nat.Prime 1172797 := by norm_num
theorem hc11172797 : (K28Cubic.c1 : ZMod 1172797) ≠ 0 := by decide
theorem hpExp1172797 : ¬ 1172797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172819 : Nat.Prime 1172819 := by norm_num
theorem hc11172819 : (K28Cubic.c1 : ZMod 1172819) ≠ 0 := by decide
theorem hpExp1172819 : ¬ 1172819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172833 : Nat.Prime 1172833 := by norm_num
theorem hc11172833 : (K28Cubic.c1 : ZMod 1172833) ≠ 0 := by decide
theorem hpExp1172833 : ¬ 1172833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172867 : Nat.Prime 1172867 := by norm_num
theorem hc11172867 : (K28Cubic.c1 : ZMod 1172867) ≠ 0 := by decide
theorem hpExp1172867 : ¬ 1172867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172893 : Nat.Prime 1172893 := by norm_num
theorem hc11172893 : (K28Cubic.c1 : ZMod 1172893) ≠ 0 := by decide
theorem hpExp1172893 : ¬ 1172893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172903 : Nat.Prime 1172903 := by norm_num
theorem hc11172903 : (K28Cubic.c1 : ZMod 1172903) ≠ 0 := by decide
theorem hpExp1172903 : ¬ 1172903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172921 : Nat.Prime 1172921 := by norm_num
theorem hc11172921 : (K28Cubic.c1 : ZMod 1172921) ≠ 0 := by decide
theorem hpExp1172921 : ¬ 1172921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172929 : Nat.Prime 1172929 := by norm_num
theorem hc11172929 : (K28Cubic.c1 : ZMod 1172929) ≠ 0 := by decide
theorem hpExp1172929 : ¬ 1172929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172939 : Nat.Prime 1172939 := by norm_num
theorem hc11172939 : (K28Cubic.c1 : ZMod 1172939) ≠ 0 := by decide
theorem hpExp1172939 : ¬ 1172939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172959 : Nat.Prime 1172959 := by norm_num
theorem hc11172959 : (K28Cubic.c1 : ZMod 1172959) ≠ 0 := by decide
theorem hpExp1172959 : ¬ 1172959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172981 : Nat.Prime 1172981 := by norm_num
theorem hc11172981 : (K28Cubic.c1 : ZMod 1172981) ≠ 0 := by decide
theorem hpExp1172981 : ¬ 1172981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1172993 : Nat.Prime 1172993 := by norm_num
theorem hc11172993 : (K28Cubic.c1 : ZMod 1172993) ≠ 0 := by decide
theorem hpExp1172993 : ¬ 1172993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1172993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173001 : Nat.Prime 1173001 := by norm_num
theorem hc11173001 : (K28Cubic.c1 : ZMod 1173001) ≠ 0 := by decide
theorem hpExp1173001 : ¬ 1173001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173013 : Nat.Prime 1173013 := by norm_num
theorem hc11173013 : (K28Cubic.c1 : ZMod 1173013) ≠ 0 := by decide
theorem hpExp1173013 : ¬ 1173013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173043 : Nat.Prime 1173043 := by norm_num
theorem hc11173043 : (K28Cubic.c1 : ZMod 1173043) ≠ 0 := by decide
theorem hpExp1173043 : ¬ 1173043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173101 : Nat.Prime 1173101 := by norm_num
theorem hc11173101 : (K28Cubic.c1 : ZMod 1173101) ≠ 0 := by decide
theorem hpExp1173101 : ¬ 1173101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173121 : Nat.Prime 1173121 := by norm_num
theorem hc11173121 : (K28Cubic.c1 : ZMod 1173121) ≠ 0 := by decide
theorem hpExp1173121 : ¬ 1173121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173127 : Nat.Prime 1173127 := by norm_num
theorem hc11173127 : (K28Cubic.c1 : ZMod 1173127) ≠ 0 := by decide
theorem hpExp1173127 : ¬ 1173127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173163 : Nat.Prime 1173163 := by norm_num
theorem hc11173163 : (K28Cubic.c1 : ZMod 1173163) ≠ 0 := by decide
theorem hpExp1173163 : ¬ 1173163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173173 : Nat.Prime 1173173 := by norm_num
theorem hc11173173 : (K28Cubic.c1 : ZMod 1173173) ≠ 0 := by decide
theorem hpExp1173173 : ¬ 1173173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173181 : Nat.Prime 1173181 := by norm_num
theorem hc11173181 : (K28Cubic.c1 : ZMod 1173181) ≠ 0 := by decide
theorem hpExp1173181 : ¬ 1173181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173191 : Nat.Prime 1173191 := by norm_num
theorem hc11173191 : (K28Cubic.c1 : ZMod 1173191) ≠ 0 := by decide
theorem hpExp1173191 : ¬ 1173191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173199 : Nat.Prime 1173199 := by norm_num
theorem hc11173199 : (K28Cubic.c1 : ZMod 1173199) ≠ 0 := by decide
theorem hpExp1173199 : ¬ 1173199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173239 : Nat.Prime 1173239 := by norm_num
theorem hc11173239 : (K28Cubic.c1 : ZMod 1173239) ≠ 0 := by decide
theorem hpExp1173239 : ¬ 1173239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173259 : Nat.Prime 1173259 := by norm_num
theorem hc11173259 : (K28Cubic.c1 : ZMod 1173259) ≠ 0 := by decide
theorem hpExp1173259 : ¬ 1173259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173281 : Nat.Prime 1173281 := by norm_num
theorem hc11173281 : (K28Cubic.c1 : ZMod 1173281) ≠ 0 := by decide
theorem hpExp1173281 : ¬ 1173281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173343 : Nat.Prime 1173343 := by norm_num
theorem hc11173343 : (K28Cubic.c1 : ZMod 1173343) ≠ 0 := by decide
theorem hpExp1173343 : ¬ 1173343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173349 : Nat.Prime 1173349 := by norm_num
theorem hc11173349 : (K28Cubic.c1 : ZMod 1173349) ≠ 0 := by decide
theorem hpExp1173349 : ¬ 1173349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173373 : Nat.Prime 1173373 := by norm_num
theorem hc11173373 : (K28Cubic.c1 : ZMod 1173373) ≠ 0 := by decide
theorem hpExp1173373 : ¬ 1173373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173397 : Nat.Prime 1173397 := by norm_num
theorem hc11173397 : (K28Cubic.c1 : ZMod 1173397) ≠ 0 := by decide
theorem hpExp1173397 : ¬ 1173397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173401 : Nat.Prime 1173401 := by norm_num
theorem hc11173401 : (K28Cubic.c1 : ZMod 1173401) ≠ 0 := by decide
theorem hpExp1173401 : ¬ 1173401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173407 : Nat.Prime 1173407 := by norm_num
theorem hc11173407 : (K28Cubic.c1 : ZMod 1173407) ≠ 0 := by decide
theorem hpExp1173407 : ¬ 1173407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173433 : Nat.Prime 1173433 := by norm_num
theorem hc11173433 : (K28Cubic.c1 : ZMod 1173433) ≠ 0 := by decide
theorem hpExp1173433 : ¬ 1173433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173511 : Nat.Prime 1173511 := by norm_num
theorem hc11173511 : (K28Cubic.c1 : ZMod 1173511) ≠ 0 := by decide
theorem hpExp1173511 : ¬ 1173511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173521 : Nat.Prime 1173521 := by norm_num
theorem hc11173521 : (K28Cubic.c1 : ZMod 1173521) ≠ 0 := by decide
theorem hpExp1173521 : ¬ 1173521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173539 : Nat.Prime 1173539 := by norm_num
theorem hc11173539 : (K28Cubic.c1 : ZMod 1173539) ≠ 0 := by decide
theorem hpExp1173539 : ¬ 1173539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173541 : Nat.Prime 1173541 := by norm_num
theorem hc11173541 : (K28Cubic.c1 : ZMod 1173541) ≠ 0 := by decide
theorem hpExp1173541 : ¬ 1173541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173551 : Nat.Prime 1173551 := by norm_num
theorem hc11173551 : (K28Cubic.c1 : ZMod 1173551) ≠ 0 := by decide
theorem hpExp1173551 : ¬ 1173551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173553 : Nat.Prime 1173553 := by norm_num
theorem hc11173553 : (K28Cubic.c1 : ZMod 1173553) ≠ 0 := by decide
theorem hpExp1173553 : ¬ 1173553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173583 : Nat.Prime 1173583 := by norm_num
theorem hc11173583 : (K28Cubic.c1 : ZMod 1173583) ≠ 0 := by decide
theorem hpExp1173583 : ¬ 1173583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173587 : Nat.Prime 1173587 := by norm_num
theorem hc11173587 : (K28Cubic.c1 : ZMod 1173587) ≠ 0 := by decide
theorem hpExp1173587 : ¬ 1173587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173589 : Nat.Prime 1173589 := by norm_num
theorem hc11173589 : (K28Cubic.c1 : ZMod 1173589) ≠ 0 := by decide
theorem hpExp1173589 : ¬ 1173589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173593 : Nat.Prime 1173593 := by norm_num
theorem hc11173593 : (K28Cubic.c1 : ZMod 1173593) ≠ 0 := by decide
theorem hpExp1173593 : ¬ 1173593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173617 : Nat.Prime 1173617 := by norm_num
theorem hc11173617 : (K28Cubic.c1 : ZMod 1173617) ≠ 0 := by decide
theorem hpExp1173617 : ¬ 1173617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173709 : Nat.Prime 1173709 := by norm_num
theorem hc11173709 : (K28Cubic.c1 : ZMod 1173709) ≠ 0 := by decide
theorem hpExp1173709 : ¬ 1173709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173749 : Nat.Prime 1173749 := by norm_num
theorem hc11173749 : (K28Cubic.c1 : ZMod 1173749) ≠ 0 := by decide
theorem hpExp1173749 : ¬ 1173749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173787 : Nat.Prime 1173787 := by norm_num
theorem hc11173787 : (K28Cubic.c1 : ZMod 1173787) ≠ 0 := by decide
theorem hpExp1173787 : ¬ 1173787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173803 : Nat.Prime 1173803 := by norm_num
theorem hc11173803 : (K28Cubic.c1 : ZMod 1173803) ≠ 0 := by decide
theorem hpExp1173803 : ¬ 1173803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173811 : Nat.Prime 1173811 := by norm_num
theorem hc11173811 : (K28Cubic.c1 : ZMod 1173811) ≠ 0 := by decide
theorem hpExp1173811 : ¬ 1173811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173827 : Nat.Prime 1173827 := by norm_num
theorem hc11173827 : (K28Cubic.c1 : ZMod 1173827) ≠ 0 := by decide
theorem hpExp1173827 : ¬ 1173827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173841 : Nat.Prime 1173841 := by norm_num
theorem hc11173841 : (K28Cubic.c1 : ZMod 1173841) ≠ 0 := by decide
theorem hpExp1173841 : ¬ 1173841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173853 : Nat.Prime 1173853 := by norm_num
theorem hc11173853 : (K28Cubic.c1 : ZMod 1173853) ≠ 0 := by decide
theorem hpExp1173853 : ¬ 1173853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173881 : Nat.Prime 1173881 := by norm_num
theorem hc11173881 : (K28Cubic.c1 : ZMod 1173881) ≠ 0 := by decide
theorem hpExp1173881 : ¬ 1173881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173883 : Nat.Prime 1173883 := by norm_num
theorem hc11173883 : (K28Cubic.c1 : ZMod 1173883) ≠ 0 := by decide
theorem hpExp1173883 : ¬ 1173883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173917 : Nat.Prime 1173917 := by norm_num
theorem hc11173917 : (K28Cubic.c1 : ZMod 1173917) ≠ 0 := by decide
theorem hpExp1173917 : ¬ 1173917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173941 : Nat.Prime 1173941 := by norm_num
theorem hc11173941 : (K28Cubic.c1 : ZMod 1173941) ≠ 0 := by decide
theorem hpExp1173941 : ¬ 1173941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173947 : Nat.Prime 1173947 := by norm_num
theorem hc11173947 : (K28Cubic.c1 : ZMod 1173947) ≠ 0 := by decide
theorem hpExp1173947 : ¬ 1173947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1173983 : Nat.Prime 1173983 := by norm_num
theorem hc11173983 : (K28Cubic.c1 : ZMod 1173983) ≠ 0 := by decide
theorem hpExp1173983 : ¬ 1173983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1173983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block90624

/-- Raw-root certificates 90624 through 90879; original columns are stored explicitly. -/
def cert90624 : Fin 256 → RootCert := ![
  { original := ⟨90641, by norm_num⟩, p := 1170193, hp := Block90624.hp1170193, r := 155267, t := 348023, hrt := by decide, hc1 := Block90624.hc11170193, hpExp := Block90624.hpExp1170193, ht := by decide },
  { original := ⟨90642, by norm_num⟩, p := 1170193, hp := Block90624.hp1170193, r := 686417, t := 315091, hrt := by decide, hc1 := Block90624.hc11170193, hpExp := Block90624.hpExp1170193, ht := by decide },
  { original := ⟨90643, by norm_num⟩, p := 1170193, hp := Block90624.hp1170193, r := 893107, t := 507079, hrt := by decide, hc1 := Block90624.hc11170193, hpExp := Block90624.hpExp1170193, ht := by decide },
  { original := ⟨90644, by norm_num⟩, p := 1170203, hp := Block90624.hp1170203, r := 526890, t := 241056, hrt := by decide, hc1 := Block90624.hc11170203, hpExp := Block90624.hpExp1170203, ht := by decide },
  { original := ⟨90645, by norm_num⟩, p := 1170209, hp := Block90624.hp1170209, r := 502130, t := 201372, hrt := by decide, hc1 := Block90624.hc11170209, hpExp := Block90624.hpExp1170209, ht := by decide },
  { original := ⟨90646, by norm_num⟩, p := 1170209, hp := Block90624.hp1170209, r := 857459, t := 980842, hrt := by decide, hc1 := Block90624.hc11170209, hpExp := Block90624.hpExp1170209, ht := by decide },
  { original := ⟨90647, by norm_num⟩, p := 1170209, hp := Block90624.hp1170209, r := 1114079, t := 1158204, hrt := by decide, hc1 := Block90624.hc11170209, hpExp := Block90624.hpExp1170209, ht := by decide },
  { original := ⟨90648, by norm_num⟩, p := 1170251, hp := Block90624.hp1170251, r := 484785, t := 364070, hrt := by decide, hc1 := Block90624.hc11170251, hpExp := Block90624.hpExp1170251, ht := by decide },
  { original := ⟨90649, by norm_num⟩, p := 1170251, hp := Block90624.hp1170251, r := 1125873, t := 357738, hrt := by decide, hc1 := Block90624.hc11170251, hpExp := Block90624.hpExp1170251, ht := by decide },
  { original := ⟨90650, by norm_num⟩, p := 1170251, hp := Block90624.hp1170251, r := 1158752, t := 448443, hrt := by decide, hc1 := Block90624.hc11170251, hpExp := Block90624.hpExp1170251, ht := by decide },
  { original := ⟨90651, by norm_num⟩, p := 1170271, hp := Block90624.hp1170271, r := 320128, t := 1130353, hrt := by decide, hc1 := Block90624.hc11170271, hpExp := Block90624.hpExp1170271, ht := by decide },
  { original := ⟨90652, by norm_num⟩, p := 1170277, hp := Block90624.hp1170277, r := 331567, t := 507192, hrt := by decide, hc1 := Block90624.hc11170277, hpExp := Block90624.hpExp1170277, ht := by decide },
  { original := ⟨90653, by norm_num⟩, p := 1170311, hp := Block90624.hp1170311, r := 969454, t := 1070917, hrt := by decide, hc1 := Block90624.hc11170311, hpExp := Block90624.hpExp1170311, ht := by decide },
  { original := ⟨90654, by norm_num⟩, p := 1170317, hp := Block90624.hp1170317, r := 626087, t := 428617, hrt := by decide, hc1 := Block90624.hc11170317, hpExp := Block90624.hpExp1170317, ht := by decide },
  { original := ⟨90655, by norm_num⟩, p := 1170317, hp := Block90624.hp1170317, r := 839741, t := 649444, hrt := by decide, hc1 := Block90624.hc11170317, hpExp := Block90624.hpExp1170317, ht := by decide },
  { original := ⟨90656, by norm_num⟩, p := 1170317, hp := Block90624.hp1170317, r := 1140347, t := 92256, hrt := by decide, hc1 := Block90624.hc11170317, hpExp := Block90624.hpExp1170317, ht := by decide },
  { original := ⟨90657, by norm_num⟩, p := 1170329, hp := Block90624.hp1170329, r := 233093, t := 1133403, hrt := by decide, hc1 := Block90624.hc11170329, hpExp := Block90624.hpExp1170329, ht := by decide },
  { original := ⟨90658, by norm_num⟩, p := 1170437, hp := Block90624.hp1170437, r := 944456, t := 131104, hrt := by decide, hc1 := Block90624.hc11170437, hpExp := Block90624.hpExp1170437, ht := by decide },
  { original := ⟨90659, by norm_num⟩, p := 1170443, hp := Block90624.hp1170443, r := 576709, t := 175064, hrt := by decide, hc1 := Block90624.hc11170443, hpExp := Block90624.hpExp1170443, ht := by decide },
  { original := ⟨90660, by norm_num⟩, p := 1170443, hp := Block90624.hp1170443, r := 578393, t := 372025, hrt := by decide, hc1 := Block90624.hc11170443, hpExp := Block90624.hpExp1170443, ht := by decide },
  { original := ⟨90661, by norm_num⟩, p := 1170443, hp := Block90624.hp1170443, r := 1091580, t := 623354, hrt := by decide, hc1 := Block90624.hc11170443, hpExp := Block90624.hpExp1170443, ht := by decide },
  { original := ⟨90662, by norm_num⟩, p := 1170451, hp := Block90624.hp1170451, r := 896395, t := 491004, hrt := by decide, hc1 := Block90624.hc11170451, hpExp := Block90624.hpExp1170451, ht := by decide },
  { original := ⟨90663, by norm_num⟩, p := 1170461, hp := Block90624.hp1170461, r := 321321, t := 836510, hrt := by decide, hc1 := Block90624.hc11170461, hpExp := Block90624.hpExp1170461, ht := by decide },
  { original := ⟨90664, by norm_num⟩, p := 1170461, hp := Block90624.hp1170461, r := 702427, t := 899182, hrt := by decide, hc1 := Block90624.hc11170461, hpExp := Block90624.hpExp1170461, ht := by decide },
  { original := ⟨90665, by norm_num⟩, p := 1170461, hp := Block90624.hp1170461, r := 1063401, t := 605230, hrt := by decide, hc1 := Block90624.hc11170461, hpExp := Block90624.hpExp1170461, ht := by decide },
  { original := ⟨90666, by norm_num⟩, p := 1170497, hp := Block90624.hp1170497, r := 342218, t := 1127167, hrt := by decide, hc1 := Block90624.hc11170497, hpExp := Block90624.hpExp1170497, ht := by decide },
  { original := ⟨90667, by norm_num⟩, p := 1170517, hp := Block90624.hp1170517, r := 128396, t := 1134176, hrt := by decide, hc1 := Block90624.hc11170517, hpExp := Block90624.hpExp1170517, ht := by decide },
  { original := ⟨90668, by norm_num⟩, p := 1170517, hp := Block90624.hp1170517, r := 1100758, t := 42220, hrt := by decide, hc1 := Block90624.hc11170517, hpExp := Block90624.hpExp1170517, ht := by decide },
  { original := ⟨90669, by norm_num⟩, p := 1170517, hp := Block90624.hp1170517, r := 1140191, t := 1164638, hrt := by decide, hc1 := Block90624.hc11170517, hpExp := Block90624.hpExp1170517, ht := by decide },
  { original := ⟨90670, by norm_num⟩, p := 1170563, hp := Block90624.hp1170563, r := 129650, t := 353202, hrt := by decide, hc1 := Block90624.hc11170563, hpExp := Block90624.hpExp1170563, ht := by decide },
  { original := ⟨90671, by norm_num⟩, p := 1170581, hp := Block90624.hp1170581, r := 132257, t := 595601, hrt := by decide, hc1 := Block90624.hc11170581, hpExp := Block90624.hpExp1170581, ht := by decide },
  { original := ⟨90672, by norm_num⟩, p := 1170593, hp := Block90624.hp1170593, r := 89389, t := 502233, hrt := by decide, hc1 := Block90624.hc11170593, hpExp := Block90624.hpExp1170593, ht := by decide },
  { original := ⟨90673, by norm_num⟩, p := 1170593, hp := Block90624.hp1170593, r := 977376, t := 216896, hrt := by decide, hc1 := Block90624.hc11170593, hpExp := Block90624.hpExp1170593, ht := by decide },
  { original := ⟨90674, by norm_num⟩, p := 1170593, hp := Block90624.hp1170593, r := 1067646, t := 451464, hrt := by decide, hc1 := Block90624.hc11170593, hpExp := Block90624.hpExp1170593, ht := by decide },
  { original := ⟨90675, by norm_num⟩, p := 1170599, hp := Block90624.hp1170599, r := 816290, t := 640307, hrt := by decide, hc1 := Block90624.hc11170599, hpExp := Block90624.hpExp1170599, ht := by decide },
  { original := ⟨90676, by norm_num⟩, p := 1170607, hp := Block90624.hp1170607, r := 47148, t := 1154845, hrt := by decide, hc1 := Block90624.hc11170607, hpExp := Block90624.hpExp1170607, ht := by decide },
  { original := ⟨90677, by norm_num⟩, p := 1170641, hp := Block90624.hp1170641, r := 536198, t := 258864, hrt := by decide, hc1 := Block90624.hc11170641, hpExp := Block90624.hpExp1170641, ht := by decide },
  { original := ⟨90678, by norm_num⟩, p := 1170649, hp := Block90624.hp1170649, r := 186989, t := 1153571, hrt := by decide, hc1 := Block90624.hc11170649, hpExp := Block90624.hpExp1170649, ht := by decide },
  { original := ⟨90679, by norm_num⟩, p := 1170649, hp := Block90624.hp1170649, r := 419678, t := 123059, hrt := by decide, hc1 := Block90624.hc11170649, hpExp := Block90624.hpExp1170649, ht := by decide },
  { original := ⟨90680, by norm_num⟩, p := 1170649, hp := Block90624.hp1170649, r := 833239, t := 1064668, hrt := by decide, hc1 := Block90624.hc11170649, hpExp := Block90624.hpExp1170649, ht := by decide },
  { original := ⟨90681, by norm_num⟩, p := 1170667, hp := Block90624.hp1170667, r := 893858, t := 708704, hrt := by decide, hc1 := Block90624.hc11170667, hpExp := Block90624.hpExp1170667, ht := by decide },
  { original := ⟨90682, by norm_num⟩, p := 1170683, hp := Block90624.hp1170683, r := 275564, t := 669836, hrt := by decide, hc1 := Block90624.hc11170683, hpExp := Block90624.hpExp1170683, ht := by decide },
  { original := ⟨90683, by norm_num⟩, p := 1170707, hp := Block90624.hp1170707, r := 177027, t := 654467, hrt := by decide, hc1 := Block90624.hc11170707, hpExp := Block90624.hpExp1170707, ht := by decide },
  { original := ⟨90684, by norm_num⟩, p := 1170713, hp := Block90624.hp1170713, r := 997316, t := 54946, hrt := by decide, hc1 := Block90624.hc11170713, hpExp := Block90624.hpExp1170713, ht := by decide },
  { original := ⟨90685, by norm_num⟩, p := 1170721, hp := Block90624.hp1170721, r := 502556, t := 216667, hrt := by decide, hc1 := Block90624.hc11170721, hpExp := Block90624.hpExp1170721, ht := by decide },
  { original := ⟨90686, by norm_num⟩, p := 1170727, hp := Block90624.hp1170727, r := 796668, t := 280075, hrt := by decide, hc1 := Block90624.hc11170727, hpExp := Block90624.hpExp1170727, ht := by decide },
  { original := ⟨90687, by norm_num⟩, p := 1170751, hp := Block90624.hp1170751, r := 1158468, t := 264254, hrt := by decide, hc1 := Block90624.hc11170751, hpExp := Block90624.hpExp1170751, ht := by decide },
  { original := ⟨90688, by norm_num⟩, p := 1170779, hp := Block90624.hp1170779, r := 414318, t := 409814, hrt := by decide, hc1 := Block90624.hc11170779, hpExp := Block90624.hpExp1170779, ht := by decide },
  { original := ⟨90689, by norm_num⟩, p := 1170787, hp := Block90624.hp1170787, r := 770888, t := 196464, hrt := by decide, hc1 := Block90624.hc11170787, hpExp := Block90624.hpExp1170787, ht := by decide },
  { original := ⟨90690, by norm_num⟩, p := 1170803, hp := Block90624.hp1170803, r := 1106905, t := 301203, hrt := by decide, hc1 := Block90624.hc11170803, hpExp := Block90624.hpExp1170803, ht := by decide },
  { original := ⟨90691, by norm_num⟩, p := 1170833, hp := Block90624.hp1170833, r := 748826, t := 265573, hrt := by decide, hc1 := Block90624.hc11170833, hpExp := Block90624.hpExp1170833, ht := by decide },
  { original := ⟨90692, by norm_num⟩, p := 1170863, hp := Block90624.hp1170863, r := 269298, t := 869456, hrt := by decide, hc1 := Block90624.hc11170863, hpExp := Block90624.hpExp1170863, ht := by decide },
  { original := ⟨90693, by norm_num⟩, p := 1170899, hp := Block90624.hp1170899, r := 41222, t := 970632, hrt := by decide, hc1 := Block90624.hc11170899, hpExp := Block90624.hpExp1170899, ht := by decide },
  { original := ⟨90694, by norm_num⟩, p := 1170941, hp := Block90624.hp1170941, r := 444660, t := 202972, hrt := by decide, hc1 := Block90624.hc11170941, hpExp := Block90624.hpExp1170941, ht := by decide },
  { original := ⟨90695, by norm_num⟩, p := 1170941, hp := Block90624.hp1170941, r := 782601, t := 1070382, hrt := by decide, hc1 := Block90624.hc11170941, hpExp := Block90624.hpExp1170941, ht := by decide },
  { original := ⟨90696, by norm_num⟩, p := 1170941, hp := Block90624.hp1170941, r := 1120716, t := 1068528, hrt := by decide, hc1 := Block90624.hc11170941, hpExp := Block90624.hpExp1170941, ht := by decide },
  { original := ⟨90697, by norm_num⟩, p := 1170947, hp := Block90624.hp1170947, r := 804903, t := 1089980, hrt := by decide, hc1 := Block90624.hc11170947, hpExp := Block90624.hpExp1170947, ht := by decide },
  { original := ⟨90698, by norm_num⟩, p := 1170971, hp := Block90624.hp1170971, r := 365616, t := 28802, hrt := by decide, hc1 := Block90624.hc11170971, hpExp := Block90624.hpExp1170971, ht := by decide },
  { original := ⟨90699, by norm_num⟩, p := 1170979, hp := Block90624.hp1170979, r := 981318, t := 866428, hrt := by decide, hc1 := Block90624.hc11170979, hpExp := Block90624.hpExp1170979, ht := by decide },
  { original := ⟨90700, by norm_num⟩, p := 1171031, hp := Block90624.hp1171031, r := 836956, t := 58389, hrt := by decide, hc1 := Block90624.hc11171031, hpExp := Block90624.hpExp1171031, ht := by decide },
  { original := ⟨90701, by norm_num⟩, p := 1171031, hp := Block90624.hp1171031, r := 1009937, t := 1037510, hrt := by decide, hc1 := Block90624.hc11171031, hpExp := Block90624.hpExp1171031, ht := by decide },
  { original := ⟨90702, by norm_num⟩, p := 1171031, hp := Block90624.hp1171031, r := 1143152, t := 75132, hrt := by decide, hc1 := Block90624.hc11171031, hpExp := Block90624.hpExp1171031, ht := by decide },
  { original := ⟨90703, by norm_num⟩, p := 1171039, hp := Block90624.hp1171039, r := 932530, t := 134278, hrt := by decide, hc1 := Block90624.hc11171039, hpExp := Block90624.hpExp1171039, ht := by decide },
  { original := ⟨90704, by norm_num⟩, p := 1171057, hp := Block90624.hp1171057, r := 299870, t := 113591, hrt := by decide, hc1 := Block90624.hc11171057, hpExp := Block90624.hpExp1171057, ht := by decide },
  { original := ⟨90705, by norm_num⟩, p := 1171061, hp := Block90624.hp1171061, r := 724758, t := 844154, hrt := by decide, hc1 := Block90624.hc11171061, hpExp := Block90624.hpExp1171061, ht := by decide },
  { original := ⟨90706, by norm_num⟩, p := 1171069, hp := Block90624.hp1171069, r := 845147, t := 557979, hrt := by decide, hc1 := Block90624.hc11171069, hpExp := Block90624.hpExp1171069, ht := by decide },
  { original := ⟨90707, by norm_num⟩, p := 1171073, hp := Block90624.hp1171073, r := 211652, t := 1168885, hrt := by decide, hc1 := Block90624.hc11171073, hpExp := Block90624.hpExp1171073, ht := by decide },
  { original := ⟨90708, by norm_num⟩, p := 1171111, hp := Block90624.hp1171111, r := 418579, t := 849319, hrt := by decide, hc1 := Block90624.hc11171111, hpExp := Block90624.hpExp1171111, ht := by decide },
  { original := ⟨90709, by norm_num⟩, p := 1171117, hp := Block90624.hp1171117, r := 976051, t := 817561, hrt := by decide, hc1 := Block90624.hc11171117, hpExp := Block90624.hpExp1171117, ht := by decide },
  { original := ⟨90710, by norm_num⟩, p := 1171117, hp := Block90624.hp1171117, r := 992891, t := 789837, hrt := by decide, hc1 := Block90624.hc11171117, hpExp := Block90624.hpExp1171117, ht := by decide },
  { original := ⟨90711, by norm_num⟩, p := 1171117, hp := Block90624.hp1171117, r := 1144915, t := 734836, hrt := by decide, hc1 := Block90624.hc11171117, hpExp := Block90624.hpExp1171117, ht := by decide },
  { original := ⟨90712, by norm_num⟩, p := 1171123, hp := Block90624.hp1171123, r := 1046025, t := 878995, hrt := by decide, hc1 := Block90624.hc11171123, hpExp := Block90624.hpExp1171123, ht := by decide },
  { original := ⟨90713, by norm_num⟩, p := 1171189, hp := Block90624.hp1171189, r := 932350, t := 547629, hrt := by decide, hc1 := Block90624.hc11171189, hpExp := Block90624.hpExp1171189, ht := by decide },
  { original := ⟨90714, by norm_num⟩, p := 1171199, hp := Block90624.hp1171199, r := 1126226, t := 923646, hrt := by decide, hc1 := Block90624.hc11171199, hpExp := Block90624.hpExp1171199, ht := by decide },
  { original := ⟨90715, by norm_num⟩, p := 1171207, hp := Block90624.hp1171207, r := 415050, t := 543335, hrt := by decide, hc1 := Block90624.hc11171207, hpExp := Block90624.hpExp1171207, ht := by decide },
  { original := ⟨90716, by norm_num⟩, p := 1171231, hp := Block90624.hp1171231, r := 216641, t := 38720, hrt := by decide, hc1 := Block90624.hc11171231, hpExp := Block90624.hpExp1171231, ht := by decide },
  { original := ⟨90717, by norm_num⟩, p := 1171243, hp := Block90624.hp1171243, r := 664929, t := 244941, hrt := by decide, hc1 := Block90624.hc11171243, hpExp := Block90624.hpExp1171243, ht := by decide },
  { original := ⟨90718, by norm_num⟩, p := 1171253, hp := Block90624.hp1171253, r := 309690, t := 942038, hrt := by decide, hc1 := Block90624.hc11171253, hpExp := Block90624.hpExp1171253, ht := by decide },
  { original := ⟨90719, by norm_num⟩, p := 1171259, hp := Block90624.hp1171259, r := 484112, t := 122466, hrt := by decide, hc1 := Block90624.hc11171259, hpExp := Block90624.hpExp1171259, ht := by decide },
  { original := ⟨90720, by norm_num⟩, p := 1171267, hp := Block90624.hp1171267, r := 1059328, t := 517721, hrt := by decide, hc1 := Block90624.hc11171267, hpExp := Block90624.hpExp1171267, ht := by decide },
  { original := ⟨90721, by norm_num⟩, p := 1171301, hp := Block90624.hp1171301, r := 518155, t := 490133, hrt := by decide, hc1 := Block90624.hc11171301, hpExp := Block90624.hpExp1171301, ht := by decide },
  { original := ⟨90722, by norm_num⟩, p := 1171343, hp := Block90624.hp1171343, r := 456968, t := 1154286, hrt := by decide, hc1 := Block90624.hc11171343, hpExp := Block90624.hpExp1171343, ht := by decide },
  { original := ⟨90723, by norm_num⟩, p := 1171393, hp := Block90624.hp1171393, r := 1150014, t := 862002, hrt := by decide, hc1 := Block90624.hc11171393, hpExp := Block90624.hpExp1171393, ht := by decide },
  { original := ⟨90724, by norm_num⟩, p := 1171399, hp := Block90624.hp1171399, r := 12225, t := 771094, hrt := by decide, hc1 := Block90624.hc11171399, hpExp := Block90624.hpExp1171399, ht := by decide },
  { original := ⟨90725, by norm_num⟩, p := 1171427, hp := Block90624.hp1171427, r := 955646, t := 1102535, hrt := by decide, hc1 := Block90624.hc11171427, hpExp := Block90624.hpExp1171427, ht := by decide },
  { original := ⟨90726, by norm_num⟩, p := 1171447, hp := Block90624.hp1171447, r := 91451, t := 463227, hrt := by decide, hc1 := Block90624.hc11171447, hpExp := Block90624.hpExp1171447, ht := by decide },
  { original := ⟨90727, by norm_num⟩, p := 1171517, hp := Block90624.hp1171517, r := 134431, t := 395831, hrt := by decide, hc1 := Block90624.hc11171517, hpExp := Block90624.hpExp1171517, ht := by decide },
  { original := ⟨90728, by norm_num⟩, p := 1171529, hp := Block90624.hp1171529, r := 242628, t := 914638, hrt := by decide, hc1 := Block90624.hc11171529, hpExp := Block90624.hpExp1171529, ht := by decide },
  { original := ⟨90729, by norm_num⟩, p := 1171529, hp := Block90624.hp1171529, r := 486709, t := 181737, hrt := by decide, hc1 := Block90624.hc11171529, hpExp := Block90624.hpExp1171529, ht := by decide },
  { original := ⟨90730, by norm_num⟩, p := 1171529, hp := Block90624.hp1171529, r := 1120889, t := 75154, hrt := by decide, hc1 := Block90624.hc11171529, hpExp := Block90624.hpExp1171529, ht := by decide },
  { original := ⟨90731, by norm_num⟩, p := 1171549, hp := Block90624.hp1171549, r := 19405, t := 845093, hrt := by decide, hc1 := Block90624.hc11171549, hpExp := Block90624.hpExp1171549, ht := by decide },
  { original := ⟨90732, by norm_num⟩, p := 1171553, hp := Block90624.hp1171553, r := 694708, t := 1149127, hrt := by decide, hc1 := Block90624.hc11171553, hpExp := Block90624.hpExp1171553, ht := by decide },
  { original := ⟨90733, by norm_num⟩, p := 1171579, hp := Block90624.hp1171579, r := 583545, t := 821342, hrt := by decide, hc1 := Block90624.hc11171579, hpExp := Block90624.hpExp1171579, ht := by decide },
  { original := ⟨90734, by norm_num⟩, p := 1171591, hp := Block90624.hp1171591, r := 148132, t := 451476, hrt := by decide, hc1 := Block90624.hc11171591, hpExp := Block90624.hpExp1171591, ht := by decide },
  { original := ⟨90735, by norm_num⟩, p := 1171619, hp := Block90624.hp1171619, r := 646626, t := 1051102, hrt := by decide, hc1 := Block90624.hc11171619, hpExp := Block90624.hpExp1171619, ht := by decide },
  { original := ⟨90736, by norm_num⟩, p := 1171661, hp := Block90624.hp1171661, r := 269228, t := 419656, hrt := by decide, hc1 := Block90624.hc11171661, hpExp := Block90624.hpExp1171661, ht := by decide },
  { original := ⟨90737, by norm_num⟩, p := 1171669, hp := Block90624.hp1171669, r := 607277, t := 171326, hrt := by decide, hc1 := Block90624.hc11171669, hpExp := Block90624.hpExp1171669, ht := by decide },
  { original := ⟨90738, by norm_num⟩, p := 1171721, hp := Block90624.hp1171721, r := 221534, t := 36582, hrt := by decide, hc1 := Block90624.hc11171721, hpExp := Block90624.hpExp1171721, ht := by decide },
  { original := ⟨90739, by norm_num⟩, p := 1171747, hp := Block90624.hp1171747, r := 213279, t := 568188, hrt := by decide, hc1 := Block90624.hc11171747, hpExp := Block90624.hpExp1171747, ht := by decide },
  { original := ⟨90740, by norm_num⟩, p := 1171747, hp := Block90624.hp1171747, r := 693374, t := 123, hrt := by decide, hc1 := Block90624.hc11171747, hpExp := Block90624.hpExp1171747, ht := by decide },
  { original := ⟨90741, by norm_num⟩, p := 1171747, hp := Block90624.hp1171747, r := 742749, t := 603436, hrt := by decide, hc1 := Block90624.hc11171747, hpExp := Block90624.hpExp1171747, ht := by decide },
  { original := ⟨90742, by norm_num⟩, p := 1171783, hp := Block90624.hp1171783, r := 1055436, t := 731472, hrt := by decide, hc1 := Block90624.hc11171783, hpExp := Block90624.hpExp1171783, ht := by decide },
  { original := ⟨90743, by norm_num⟩, p := 1171789, hp := Block90624.hp1171789, r := 737722, t := 348008, hrt := by decide, hc1 := Block90624.hc11171789, hpExp := Block90624.hpExp1171789, ht := by decide },
  { original := ⟨90744, by norm_num⟩, p := 1171801, hp := Block90624.hp1171801, r := 1105956, t := 799538, hrt := by decide, hc1 := Block90624.hc11171801, hpExp := Block90624.hpExp1171801, ht := by decide },
  { original := ⟨90745, by norm_num⟩, p := 1171811, hp := Block90624.hp1171811, r := 584346, t := 98949, hrt := by decide, hc1 := Block90624.hc11171811, hpExp := Block90624.hpExp1171811, ht := by decide },
  { original := ⟨90746, by norm_num⟩, p := 1171823, hp := Block90624.hp1171823, r := 42391, t := 250416, hrt := by decide, hc1 := Block90624.hc11171823, hpExp := Block90624.hpExp1171823, ht := by decide },
  { original := ⟨90747, by norm_num⟩, p := 1171823, hp := Block90624.hp1171823, r := 93099, t := 867790, hrt := by decide, hc1 := Block90624.hc11171823, hpExp := Block90624.hpExp1171823, ht := by decide },
  { original := ⟨90748, by norm_num⟩, p := 1171823, hp := Block90624.hp1171823, r := 708164, t := 53617, hrt := by decide, hc1 := Block90624.hc11171823, hpExp := Block90624.hpExp1171823, ht := by decide },
  { original := ⟨90749, by norm_num⟩, p := 1171847, hp := Block90624.hp1171847, r := 1011403, t := 362793, hrt := by decide, hc1 := Block90624.hc11171847, hpExp := Block90624.hpExp1171847, ht := by decide },
  { original := ⟨90750, by norm_num⟩, p := 1171867, hp := Block90624.hp1171867, r := 856960, t := 818462, hrt := by decide, hc1 := Block90624.hc11171867, hpExp := Block90624.hpExp1171867, ht := by decide },
  { original := ⟨90751, by norm_num⟩, p := 1171921, hp := Block90624.hp1171921, r := 117975, t := 36674, hrt := by decide, hc1 := Block90624.hc11171921, hpExp := Block90624.hpExp1171921, ht := by decide },
  { original := ⟨90752, by norm_num⟩, p := 1171921, hp := Block90624.hp1171921, r := 565517, t := 1048858, hrt := by decide, hc1 := Block90624.hc11171921, hpExp := Block90624.hpExp1171921, ht := by decide },
  { original := ⟨90753, by norm_num⟩, p := 1171921, hp := Block90624.hp1171921, r := 954611, t := 86389, hrt := by decide, hc1 := Block90624.hc11171921, hpExp := Block90624.hpExp1171921, ht := by decide },
  { original := ⟨90754, by norm_num⟩, p := 1171927, hp := Block90624.hp1171927, r := 830002, t := 451109, hrt := by decide, hc1 := Block90624.hc11171927, hpExp := Block90624.hpExp1171927, ht := by decide },
  { original := ⟨90755, by norm_num⟩, p := 1171931, hp := Block90624.hp1171931, r := 448595, t := 1159735, hrt := by decide, hc1 := Block90624.hc11171931, hpExp := Block90624.hpExp1171931, ht := by decide },
  { original := ⟨90756, by norm_num⟩, p := 1171957, hp := Block90624.hp1171957, r := 141566, t := 678100, hrt := by decide, hc1 := Block90624.hc11171957, hpExp := Block90624.hpExp1171957, ht := by decide },
  { original := ⟨90757, by norm_num⟩, p := 1171967, hp := Block90624.hp1171967, r := 129949, t := 1064851, hrt := by decide, hc1 := Block90624.hc11171967, hpExp := Block90624.hpExp1171967, ht := by decide },
  { original := ⟨90758, by norm_num⟩, p := 1171981, hp := Block90624.hp1171981, r := 1077428, t := 527029, hrt := by decide, hc1 := Block90624.hc11171981, hpExp := Block90624.hpExp1171981, ht := by decide },
  { original := ⟨90759, by norm_num⟩, p := 1171999, hp := Block90624.hp1171999, r := 107483, t := 606304, hrt := by decide, hc1 := Block90624.hc11171999, hpExp := Block90624.hpExp1171999, ht := by decide },
  { original := ⟨90760, by norm_num⟩, p := 1171999, hp := Block90624.hp1171999, r := 426610, t := 278126, hrt := by decide, hc1 := Block90624.hc11171999, hpExp := Block90624.hpExp1171999, ht := by decide },
  { original := ⟨90761, by norm_num⟩, p := 1171999, hp := Block90624.hp1171999, r := 676538, t := 287569, hrt := by decide, hc1 := Block90624.hc11171999, hpExp := Block90624.hpExp1171999, ht := by decide },
  { original := ⟨90762, by norm_num⟩, p := 1172023, hp := Block90624.hp1172023, r := 874786, t := 653071, hrt := by decide, hc1 := Block90624.hc11172023, hpExp := Block90624.hpExp1172023, ht := by decide },
  { original := ⟨90763, by norm_num⟩, p := 1172029, hp := Block90624.hp1172029, r := 680711, t := 958986, hrt := by decide, hc1 := Block90624.hc11172029, hpExp := Block90624.hpExp1172029, ht := by decide },
  { original := ⟨90764, by norm_num⟩, p := 1172063, hp := Block90624.hp1172063, r := 993930, t := 1137915, hrt := by decide, hc1 := Block90624.hc11172063, hpExp := Block90624.hpExp1172063, ht := by decide },
  { original := ⟨90765, by norm_num⟩, p := 1172069, hp := Block90624.hp1172069, r := 649871, t := 864800, hrt := by decide, hc1 := Block90624.hc11172069, hpExp := Block90624.hpExp1172069, ht := by decide },
  { original := ⟨90766, by norm_num⟩, p := 1172081, hp := Block90624.hp1172081, r := 218806, t := 388204, hrt := by decide, hc1 := Block90624.hc11172081, hpExp := Block90624.hpExp1172081, ht := by decide },
  { original := ⟨90767, by norm_num⟩, p := 1172111, hp := Block90624.hp1172111, r := 450270, t := 835517, hrt := by decide, hc1 := Block90624.hc11172111, hpExp := Block90624.hpExp1172111, ht := by decide },
  { original := ⟨90768, by norm_num⟩, p := 1172111, hp := Block90624.hp1172111, r := 523662, t := 918505, hrt := by decide, hc1 := Block90624.hc11172111, hpExp := Block90624.hpExp1172111, ht := by decide },
  { original := ⟨90769, by norm_num⟩, p := 1172111, hp := Block90624.hp1172111, r := 1036967, t := 590200, hrt := by decide, hc1 := Block90624.hc11172111, hpExp := Block90624.hpExp1172111, ht := by decide },
  { original := ⟨90770, by norm_num⟩, p := 1172147, hp := Block90624.hp1172147, r := 361109, t := 76021, hrt := by decide, hc1 := Block90624.hc11172147, hpExp := Block90624.hpExp1172147, ht := by decide },
  { original := ⟨90771, by norm_num⟩, p := 1172179, hp := Block90624.hp1172179, r := 771643, t := 193344, hrt := by decide, hc1 := Block90624.hc11172179, hpExp := Block90624.hpExp1172179, ht := by decide },
  { original := ⟨90772, by norm_num⟩, p := 1172207, hp := Block90624.hp1172207, r := 627027, t := 817512, hrt := by decide, hc1 := Block90624.hc11172207, hpExp := Block90624.hpExp1172207, ht := by decide },
  { original := ⟨90773, by norm_num⟩, p := 1172233, hp := Block90624.hp1172233, r := 643115, t := 1102854, hrt := by decide, hc1 := Block90624.hc11172233, hpExp := Block90624.hpExp1172233, ht := by decide },
  { original := ⟨90774, by norm_num⟩, p := 1172233, hp := Block90624.hp1172233, r := 652560, t := 243797, hrt := by decide, hc1 := Block90624.hc11172233, hpExp := Block90624.hpExp1172233, ht := by decide },
  { original := ⟨90775, by norm_num⟩, p := 1172233, hp := Block90624.hp1172233, r := 937396, t := 997815, hrt := by decide, hc1 := Block90624.hc11172233, hpExp := Block90624.hpExp1172233, ht := by decide },
  { original := ⟨90776, by norm_num⟩, p := 1172257, hp := Block90624.hp1172257, r := 464786, t := 361633, hrt := by decide, hc1 := Block90624.hc11172257, hpExp := Block90624.hpExp1172257, ht := by decide },
  { original := ⟨90777, by norm_num⟩, p := 1172261, hp := Block90624.hp1172261, r := 707856, t := 492870, hrt := by decide, hc1 := Block90624.hc11172261, hpExp := Block90624.hpExp1172261, ht := by decide },
  { original := ⟨90778, by norm_num⟩, p := 1172279, hp := Block90624.hp1172279, r := 662496, t := 1056854, hrt := by decide, hc1 := Block90624.hc11172279, hpExp := Block90624.hpExp1172279, ht := by decide },
  { original := ⟨90779, by norm_num⟩, p := 1172317, hp := Block90624.hp1172317, r := 346544, t := 141317, hrt := by decide, hc1 := Block90624.hc11172317, hpExp := Block90624.hpExp1172317, ht := by decide },
  { original := ⟨90780, by norm_num⟩, p := 1172351, hp := Block90624.hp1172351, r := 431188, t := 352354, hrt := by decide, hc1 := Block90624.hc11172351, hpExp := Block90624.hpExp1172351, ht := by decide },
  { original := ⟨90781, by norm_num⟩, p := 1172377, hp := Block90624.hp1172377, r := 238548, t := 988440, hrt := by decide, hc1 := Block90624.hc11172377, hpExp := Block90624.hpExp1172377, ht := by decide },
  { original := ⟨90782, by norm_num⟩, p := 1172407, hp := Block90624.hp1172407, r := 720054, t := 967618, hrt := by decide, hc1 := Block90624.hc11172407, hpExp := Block90624.hpExp1172407, ht := by decide },
  { original := ⟨90783, by norm_num⟩, p := 1172411, hp := Block90624.hp1172411, r := 214402, t := 1144452, hrt := by decide, hc1 := Block90624.hc11172411, hpExp := Block90624.hpExp1172411, ht := by decide },
  { original := ⟨90784, by norm_num⟩, p := 1172417, hp := Block90624.hp1172417, r := 738748, t := 671231, hrt := by decide, hc1 := Block90624.hc11172417, hpExp := Block90624.hpExp1172417, ht := by decide },
  { original := ⟨90785, by norm_num⟩, p := 1172443, hp := Block90624.hp1172443, r := 10103, t := 943588, hrt := by decide, hc1 := Block90624.hc11172443, hpExp := Block90624.hpExp1172443, ht := by decide },
  { original := ⟨90786, by norm_num⟩, p := 1172443, hp := Block90624.hp1172443, r := 605029, t := 660679, hrt := by decide, hc1 := Block90624.hc11172443, hpExp := Block90624.hpExp1172443, ht := by decide },
  { original := ⟨90787, by norm_num⟩, p := 1172443, hp := Block90624.hp1172443, r := 896566, t := 740619, hrt := by decide, hc1 := Block90624.hc11172443, hpExp := Block90624.hpExp1172443, ht := by decide },
  { original := ⟨90788, by norm_num⟩, p := 1172461, hp := Block90624.hp1172461, r := 692801, t := 1122683, hrt := by decide, hc1 := Block90624.hc11172461, hpExp := Block90624.hpExp1172461, ht := by decide },
  { original := ⟨90789, by norm_num⟩, p := 1172467, hp := Block90624.hp1172467, r := 53783, t := 97018, hrt := by decide, hc1 := Block90624.hc11172467, hpExp := Block90624.hpExp1172467, ht := by decide },
  { original := ⟨90790, by norm_num⟩, p := 1172497, hp := Block90624.hp1172497, r := 426233, t := 25575, hrt := by decide, hc1 := Block90624.hc11172497, hpExp := Block90624.hpExp1172497, ht := by decide },
  { original := ⟨90791, by norm_num⟩, p := 1172531, hp := Block90624.hp1172531, r := 310494, t := 817348, hrt := by decide, hc1 := Block90624.hc11172531, hpExp := Block90624.hpExp1172531, ht := by decide },
  { original := ⟨90792, by norm_num⟩, p := 1172531, hp := Block90624.hp1172531, r := 779658, t := 848037, hrt := by decide, hc1 := Block90624.hc11172531, hpExp := Block90624.hpExp1172531, ht := by decide },
  { original := ⟨90793, by norm_num⟩, p := 1172531, hp := Block90624.hp1172531, r := 1079056, t := 679677, hrt := by decide, hc1 := Block90624.hc11172531, hpExp := Block90624.hpExp1172531, ht := by decide },
  { original := ⟨90794, by norm_num⟩, p := 1172533, hp := Block90624.hp1172533, r := 354820, t := 165099, hrt := by decide, hc1 := Block90624.hc11172533, hpExp := Block90624.hpExp1172533, ht := by decide },
  { original := ⟨90795, by norm_num⟩, p := 1172537, hp := Block90624.hp1172537, r := 932126, t := 107925, hrt := by decide, hc1 := Block90624.hc11172537, hpExp := Block90624.hpExp1172537, ht := by decide },
  { original := ⟨90796, by norm_num⟩, p := 1172539, hp := Block90624.hp1172539, r := 31497, t := 130262, hrt := by decide, hc1 := Block90624.hc11172539, hpExp := Block90624.hpExp1172539, ht := by decide },
  { original := ⟨90797, by norm_num⟩, p := 1172573, hp := Block90624.hp1172573, r := 1147092, t := 980924, hrt := by decide, hc1 := Block90624.hc11172573, hpExp := Block90624.hpExp1172573, ht := by decide },
  { original := ⟨90798, by norm_num⟩, p := 1172671, hp := Block90624.hp1172671, r := 944116, t := 682996, hrt := by decide, hc1 := Block90624.hc11172671, hpExp := Block90624.hpExp1172671, ht := by decide },
  { original := ⟨90799, by norm_num⟩, p := 1172681, hp := Block90624.hp1172681, r := 198545, t := 850712, hrt := by decide, hc1 := Block90624.hc11172681, hpExp := Block90624.hpExp1172681, ht := by decide },
  { original := ⟨90800, by norm_num⟩, p := 1172687, hp := Block90624.hp1172687, r := 212660, t := 1165990, hrt := by decide, hc1 := Block90624.hc11172687, hpExp := Block90624.hpExp1172687, ht := by decide },
  { original := ⟨90801, by norm_num⟩, p := 1172797, hp := Block90624.hp1172797, r := 420248, t := 463459, hrt := by decide, hc1 := Block90624.hc11172797, hpExp := Block90624.hpExp1172797, ht := by decide },
  { original := ⟨90802, by norm_num⟩, p := 1172819, hp := Block90624.hp1172819, r := 138129, t := 124928, hrt := by decide, hc1 := Block90624.hc11172819, hpExp := Block90624.hpExp1172819, ht := by decide },
  { original := ⟨90803, by norm_num⟩, p := 1172833, hp := Block90624.hp1172833, r := 1166224, t := 1119157, hrt := by decide, hc1 := Block90624.hc11172833, hpExp := Block90624.hpExp1172833, ht := by decide },
  { original := ⟨90804, by norm_num⟩, p := 1172867, hp := Block90624.hp1172867, r := 143900, t := 946951, hrt := by decide, hc1 := Block90624.hc11172867, hpExp := Block90624.hpExp1172867, ht := by decide },
  { original := ⟨90805, by norm_num⟩, p := 1172867, hp := Block90624.hp1172867, r := 482815, t := 403602, hrt := by decide, hc1 := Block90624.hc11172867, hpExp := Block90624.hpExp1172867, ht := by decide },
  { original := ⟨90806, by norm_num⟩, p := 1172867, hp := Block90624.hp1172867, r := 782694, t := 995181, hrt := by decide, hc1 := Block90624.hc11172867, hpExp := Block90624.hpExp1172867, ht := by decide },
  { original := ⟨90807, by norm_num⟩, p := 1172893, hp := Block90624.hp1172893, r := 225156, t := 971431, hrt := by decide, hc1 := Block90624.hc11172893, hpExp := Block90624.hpExp1172893, ht := by decide },
  { original := ⟨90808, by norm_num⟩, p := 1172903, hp := Block90624.hp1172903, r := 71206, t := 336496, hrt := by decide, hc1 := Block90624.hc11172903, hpExp := Block90624.hpExp1172903, ht := by decide },
  { original := ⟨90809, by norm_num⟩, p := 1172921, hp := Block90624.hp1172921, r := 757211, t := 961716, hrt := by decide, hc1 := Block90624.hc11172921, hpExp := Block90624.hpExp1172921, ht := by decide },
  { original := ⟨90810, by norm_num⟩, p := 1172921, hp := Block90624.hp1172921, r := 831995, t := 1004758, hrt := by decide, hc1 := Block90624.hc11172921, hpExp := Block90624.hpExp1172921, ht := by decide },
  { original := ⟨90811, by norm_num⟩, p := 1172921, hp := Block90624.hp1172921, r := 838369, t := 379368, hrt := by decide, hc1 := Block90624.hc11172921, hpExp := Block90624.hpExp1172921, ht := by decide },
  { original := ⟨90812, by norm_num⟩, p := 1172929, hp := Block90624.hp1172929, r := 359356, t := 190533, hrt := by decide, hc1 := Block90624.hc11172929, hpExp := Block90624.hpExp1172929, ht := by decide },
  { original := ⟨90813, by norm_num⟩, p := 1172939, hp := Block90624.hp1172939, r := 26886, t := 600475, hrt := by decide, hc1 := Block90624.hc11172939, hpExp := Block90624.hpExp1172939, ht := by decide },
  { original := ⟨90814, by norm_num⟩, p := 1172939, hp := Block90624.hp1172939, r := 526167, t := 791630, hrt := by decide, hc1 := Block90624.hc11172939, hpExp := Block90624.hpExp1172939, ht := by decide },
  { original := ⟨90815, by norm_num⟩, p := 1172939, hp := Block90624.hp1172939, r := 816721, t := 953773, hrt := by decide, hc1 := Block90624.hc11172939, hpExp := Block90624.hpExp1172939, ht := by decide },
  { original := ⟨90816, by norm_num⟩, p := 1172959, hp := Block90624.hp1172959, r := 941467, t := 393052, hrt := by decide, hc1 := Block90624.hc11172959, hpExp := Block90624.hpExp1172959, ht := by decide },
  { original := ⟨90817, by norm_num⟩, p := 1172981, hp := Block90624.hp1172981, r := 69241, t := 876657, hrt := by decide, hc1 := Block90624.hc11172981, hpExp := Block90624.hpExp1172981, ht := by decide },
  { original := ⟨90818, by norm_num⟩, p := 1172993, hp := Block90624.hp1172993, r := 58544, t := 611355, hrt := by decide, hc1 := Block90624.hc11172993, hpExp := Block90624.hpExp1172993, ht := by decide },
  { original := ⟨90819, by norm_num⟩, p := 1173001, hp := Block90624.hp1173001, r := 57203, t := 675929, hrt := by decide, hc1 := Block90624.hc11173001, hpExp := Block90624.hpExp1173001, ht := by decide },
  { original := ⟨90820, by norm_num⟩, p := 1173001, hp := Block90624.hp1173001, r := 129820, t := 398271, hrt := by decide, hc1 := Block90624.hc11173001, hpExp := Block90624.hpExp1173001, ht := by decide },
  { original := ⟨90821, by norm_num⟩, p := 1173001, hp := Block90624.hp1173001, r := 996482, t := 98801, hrt := by decide, hc1 := Block90624.hc11173001, hpExp := Block90624.hpExp1173001, ht := by decide },
  { original := ⟨90822, by norm_num⟩, p := 1173013, hp := Block90624.hp1173013, r := 596158, t := 1156185, hrt := by decide, hc1 := Block90624.hc11173013, hpExp := Block90624.hpExp1173013, ht := by decide },
  { original := ⟨90823, by norm_num⟩, p := 1173043, hp := Block90624.hp1173043, r := 426245, t := 252768, hrt := by decide, hc1 := Block90624.hc11173043, hpExp := Block90624.hpExp1173043, ht := by decide },
  { original := ⟨90824, by norm_num⟩, p := 1173101, hp := Block90624.hp1173101, r := 881442, t := 338251, hrt := by decide, hc1 := Block90624.hc11173101, hpExp := Block90624.hpExp1173101, ht := by decide },
  { original := ⟨90825, by norm_num⟩, p := 1173101, hp := Block90624.hp1173101, r := 1091545, t := 325501, hrt := by decide, hc1 := Block90624.hc11173101, hpExp := Block90624.hpExp1173101, ht := by decide },
  { original := ⟨90826, by norm_num⟩, p := 1173101, hp := Block90624.hp1173101, r := 1162090, t := 509349, hrt := by decide, hc1 := Block90624.hc11173101, hpExp := Block90624.hpExp1173101, ht := by decide },
  { original := ⟨90827, by norm_num⟩, p := 1173121, hp := Block90624.hp1173121, r := 429677, t := 1137326, hrt := by decide, hc1 := Block90624.hc11173121, hpExp := Block90624.hpExp1173121, ht := by decide },
  { original := ⟨90828, by norm_num⟩, p := 1173121, hp := Block90624.hp1173121, r := 606666, t := 394761, hrt := by decide, hc1 := Block90624.hc11173121, hpExp := Block90624.hpExp1173121, ht := by decide },
  { original := ⟨90829, by norm_num⟩, p := 1173121, hp := Block90624.hp1173121, r := 1144417, t := 814155, hrt := by decide, hc1 := Block90624.hc11173121, hpExp := Block90624.hpExp1173121, ht := by decide },
  { original := ⟨90830, by norm_num⟩, p := 1173127, hp := Block90624.hp1173127, r := 946809, t := 890600, hrt := by decide, hc1 := Block90624.hc11173127, hpExp := Block90624.hpExp1173127, ht := by decide },
  { original := ⟨90831, by norm_num⟩, p := 1173163, hp := Block90624.hp1173163, r := 217010, t := 151100, hrt := by decide, hc1 := Block90624.hc11173163, hpExp := Block90624.hpExp1173163, ht := by decide },
  { original := ⟨90832, by norm_num⟩, p := 1173173, hp := Block90624.hp1173173, r := 313134, t := 163037, hrt := by decide, hc1 := Block90624.hc11173173, hpExp := Block90624.hpExp1173173, ht := by decide },
  { original := ⟨90833, by norm_num⟩, p := 1173181, hp := Block90624.hp1173181, r := 807503, t := 518388, hrt := by decide, hc1 := Block90624.hc11173181, hpExp := Block90624.hpExp1173181, ht := by decide },
  { original := ⟨90834, by norm_num⟩, p := 1173191, hp := Block90624.hp1173191, r := 1052891, t := 412462, hrt := by decide, hc1 := Block90624.hc11173191, hpExp := Block90624.hpExp1173191, ht := by decide },
  { original := ⟨90835, by norm_num⟩, p := 1173199, hp := Block90624.hp1173199, r := 725501, t := 1072184, hrt := by decide, hc1 := Block90624.hc11173199, hpExp := Block90624.hpExp1173199, ht := by decide },
  { original := ⟨90836, by norm_num⟩, p := 1173239, hp := Block90624.hp1173239, r := 1062177, t := 230436, hrt := by decide, hc1 := Block90624.hc11173239, hpExp := Block90624.hpExp1173239, ht := by decide },
  { original := ⟨90837, by norm_num⟩, p := 1173259, hp := Block90624.hp1173259, r := 248904, t := 511669, hrt := by decide, hc1 := Block90624.hc11173259, hpExp := Block90624.hpExp1173259, ht := by decide },
  { original := ⟨90838, by norm_num⟩, p := 1173259, hp := Block90624.hp1173259, r := 717342, t := 915725, hrt := by decide, hc1 := Block90624.hc11173259, hpExp := Block90624.hpExp1173259, ht := by decide },
  { original := ⟨90839, by norm_num⟩, p := 1173259, hp := Block90624.hp1173259, r := 1151989, t := 919124, hrt := by decide, hc1 := Block90624.hc11173259, hpExp := Block90624.hpExp1173259, ht := by decide },
  { original := ⟨90840, by norm_num⟩, p := 1173281, hp := Block90624.hp1173281, r := 607946, t := 768940, hrt := by decide, hc1 := Block90624.hc11173281, hpExp := Block90624.hpExp1173281, ht := by decide },
  { original := ⟨90841, by norm_num⟩, p := 1173343, hp := Block90624.hp1173343, r := 316828, t := 364142, hrt := by decide, hc1 := Block90624.hc11173343, hpExp := Block90624.hpExp1173343, ht := by decide },
  { original := ⟨90842, by norm_num⟩, p := 1173343, hp := Block90624.hp1173343, r := 809277, t := 1124116, hrt := by decide, hc1 := Block90624.hc11173343, hpExp := Block90624.hpExp1173343, ht := by decide },
  { original := ⟨90843, by norm_num⟩, p := 1173343, hp := Block90624.hp1173343, r := 1137598, t := 858428, hrt := by decide, hc1 := Block90624.hc11173343, hpExp := Block90624.hpExp1173343, ht := by decide },
  { original := ⟨90844, by norm_num⟩, p := 1173349, hp := Block90624.hp1173349, r := 583977, t := 939021, hrt := by decide, hc1 := Block90624.hc11173349, hpExp := Block90624.hpExp1173349, ht := by decide },
  { original := ⟨90845, by norm_num⟩, p := 1173373, hp := Block90624.hp1173373, r := 594270, t := 581478, hrt := by decide, hc1 := Block90624.hc11173373, hpExp := Block90624.hpExp1173373, ht := by decide },
  { original := ⟨90846, by norm_num⟩, p := 1173397, hp := Block90624.hp1173397, r := 658128, t := 726564, hrt := by decide, hc1 := Block90624.hc11173397, hpExp := Block90624.hpExp1173397, ht := by decide },
  { original := ⟨90847, by norm_num⟩, p := 1173401, hp := Block90624.hp1173401, r := 93356, t := 1152444, hrt := by decide, hc1 := Block90624.hc11173401, hpExp := Block90624.hpExp1173401, ht := by decide },
  { original := ⟨90848, by norm_num⟩, p := 1173407, hp := Block90624.hp1173407, r := 817555, t := 786217, hrt := by decide, hc1 := Block90624.hc11173407, hpExp := Block90624.hpExp1173407, ht := by decide },
  { original := ⟨90849, by norm_num⟩, p := 1173407, hp := Block90624.hp1173407, r := 1067180, t := 1020260, hrt := by decide, hc1 := Block90624.hc11173407, hpExp := Block90624.hpExp1173407, ht := by decide },
  { original := ⟨90850, by norm_num⟩, p := 1173407, hp := Block90624.hp1173407, r := 1138361, t := 540337, hrt := by decide, hc1 := Block90624.hc11173407, hpExp := Block90624.hpExp1173407, ht := by decide },
  { original := ⟨90851, by norm_num⟩, p := 1173433, hp := Block90624.hp1173433, r := 171377, t := 170135, hrt := by decide, hc1 := Block90624.hc11173433, hpExp := Block90624.hpExp1173433, ht := by decide },
  { original := ⟨90852, by norm_num⟩, p := 1173433, hp := Block90624.hp1173433, r := 523970, t := 418931, hrt := by decide, hc1 := Block90624.hc11173433, hpExp := Block90624.hpExp1173433, ht := by decide },
  { original := ⟨90853, by norm_num⟩, p := 1173433, hp := Block90624.hp1173433, r := 836360, t := 584367, hrt := by decide, hc1 := Block90624.hc11173433, hpExp := Block90624.hpExp1173433, ht := by decide },
  { original := ⟨90854, by norm_num⟩, p := 1173511, hp := Block90624.hp1173511, r := 587353, t := 926077, hrt := by decide, hc1 := Block90624.hc11173511, hpExp := Block90624.hpExp1173511, ht := by decide },
  { original := ⟨90855, by norm_num⟩, p := 1173521, hp := Block90624.hp1173521, r := 699255, t := 256400, hrt := by decide, hc1 := Block90624.hc11173521, hpExp := Block90624.hpExp1173521, ht := by decide },
  { original := ⟨90856, by norm_num⟩, p := 1173539, hp := Block90624.hp1173539, r := 419070, t := 183144, hrt := by decide, hc1 := Block90624.hc11173539, hpExp := Block90624.hpExp1173539, ht := by decide },
  { original := ⟨90857, by norm_num⟩, p := 1173539, hp := Block90624.hp1173539, r := 514673, t := 759846, hrt := by decide, hc1 := Block90624.hc11173539, hpExp := Block90624.hpExp1173539, ht := by decide },
  { original := ⟨90858, by norm_num⟩, p := 1173539, hp := Block90624.hp1173539, r := 967591, t := 230549, hrt := by decide, hc1 := Block90624.hc11173539, hpExp := Block90624.hpExp1173539, ht := by decide },
  { original := ⟨90859, by norm_num⟩, p := 1173541, hp := Block90624.hp1173541, r := 53217, t := 955686, hrt := by decide, hc1 := Block90624.hc11173541, hpExp := Block90624.hpExp1173541, ht := by decide },
  { original := ⟨90860, by norm_num⟩, p := 1173551, hp := Block90624.hp1173551, r := 288442, t := 20217, hrt := by decide, hc1 := Block90624.hc11173551, hpExp := Block90624.hpExp1173551, ht := by decide },
  { original := ⟨90861, by norm_num⟩, p := 1173551, hp := Block90624.hp1173551, r := 391791, t := 125475, hrt := by decide, hc1 := Block90624.hc11173551, hpExp := Block90624.hpExp1173551, ht := by decide },
  { original := ⟨90862, by norm_num⟩, p := 1173551, hp := Block90624.hp1173551, r := 670307, t := 1027859, hrt := by decide, hc1 := Block90624.hc11173551, hpExp := Block90624.hpExp1173551, ht := by decide },
  { original := ⟨90863, by norm_num⟩, p := 1173553, hp := Block90624.hp1173553, r := 119742, t := 983706, hrt := by decide, hc1 := Block90624.hc11173553, hpExp := Block90624.hpExp1173553, ht := by decide },
  { original := ⟨90864, by norm_num⟩, p := 1173583, hp := Block90624.hp1173583, r := 369001, t := 717819, hrt := by decide, hc1 := Block90624.hc11173583, hpExp := Block90624.hpExp1173583, ht := by decide },
  { original := ⟨90865, by norm_num⟩, p := 1173587, hp := Block90624.hp1173587, r := 145312, t := 322545, hrt := by decide, hc1 := Block90624.hc11173587, hpExp := Block90624.hpExp1173587, ht := by decide },
  { original := ⟨90866, by norm_num⟩, p := 1173587, hp := Block90624.hp1173587, r := 353147, t := 173282, hrt := by decide, hc1 := Block90624.hc11173587, hpExp := Block90624.hpExp1173587, ht := by decide },
  { original := ⟨90867, by norm_num⟩, p := 1173587, hp := Block90624.hp1173587, r := 964138, t := 677760, hrt := by decide, hc1 := Block90624.hc11173587, hpExp := Block90624.hpExp1173587, ht := by decide },
  { original := ⟨90868, by norm_num⟩, p := 1173589, hp := Block90624.hp1173589, r := 975661, t := 502693, hrt := by decide, hc1 := Block90624.hc11173589, hpExp := Block90624.hpExp1173589, ht := by decide },
  { original := ⟨90869, by norm_num⟩, p := 1173589, hp := Block90624.hp1173589, r := 1000382, t := 652494, hrt := by decide, hc1 := Block90624.hc11173589, hpExp := Block90624.hpExp1173589, ht := by decide },
  { original := ⟨90870, by norm_num⟩, p := 1173589, hp := Block90624.hp1173589, r := 1159671, t := 18402, hrt := by decide, hc1 := Block90624.hc11173589, hpExp := Block90624.hpExp1173589, ht := by decide },
  { original := ⟨90871, by norm_num⟩, p := 1173593, hp := Block90624.hp1173593, r := 491759, t := 1164913, hrt := by decide, hc1 := Block90624.hc11173593, hpExp := Block90624.hpExp1173593, ht := by decide },
  { original := ⟨90872, by norm_num⟩, p := 1173617, hp := Block90624.hp1173617, r := 153422, t := 1113615, hrt := by decide, hc1 := Block90624.hc11173617, hpExp := Block90624.hpExp1173617, ht := by decide },
  { original := ⟨90873, by norm_num⟩, p := 1173617, hp := Block90624.hp1173617, r := 526429, t := 4201, hrt := by decide, hc1 := Block90624.hc11173617, hpExp := Block90624.hpExp1173617, ht := by decide },
  { original := ⟨90874, by norm_num⟩, p := 1173617, hp := Block90624.hp1173617, r := 745656, t := 55801, hrt := by decide, hc1 := Block90624.hc11173617, hpExp := Block90624.hpExp1173617, ht := by decide },
  { original := ⟨90875, by norm_num⟩, p := 1173709, hp := Block90624.hp1173709, r := 401253, t := 995224, hrt := by decide, hc1 := Block90624.hc11173709, hpExp := Block90624.hpExp1173709, ht := by decide },
  { original := ⟨90876, by norm_num⟩, p := 1173749, hp := Block90624.hp1173749, r := 103009, t := 62364, hrt := by decide, hc1 := Block90624.hc11173749, hpExp := Block90624.hpExp1173749, ht := by decide },
  { original := ⟨90877, by norm_num⟩, p := 1173749, hp := Block90624.hp1173749, r := 570312, t := 977076, hrt := by decide, hc1 := Block90624.hc11173749, hpExp := Block90624.hpExp1173749, ht := by decide },
  { original := ⟨90878, by norm_num⟩, p := 1173749, hp := Block90624.hp1173749, r := 655592, t := 134309, hrt := by decide, hc1 := Block90624.hc11173749, hpExp := Block90624.hpExp1173749, ht := by decide },
  { original := ⟨90879, by norm_num⟩, p := 1173787, hp := Block90624.hp1173787, r := 356041, t := 908200, hrt := by decide, hc1 := Block90624.hc11173787, hpExp := Block90624.hpExp1173787, ht := by decide },
  { original := ⟨90880, by norm_num⟩, p := 1173787, hp := Block90624.hp1173787, r := 523313, t := 40959, hrt := by decide, hc1 := Block90624.hc11173787, hpExp := Block90624.hpExp1173787, ht := by decide },
  { original := ⟨90881, by norm_num⟩, p := 1173787, hp := Block90624.hp1173787, r := 866283, t := 224628, hrt := by decide, hc1 := Block90624.hc11173787, hpExp := Block90624.hpExp1173787, ht := by decide },
  { original := ⟨90882, by norm_num⟩, p := 1173803, hp := Block90624.hp1173803, r := 593410, t := 1018926, hrt := by decide, hc1 := Block90624.hc11173803, hpExp := Block90624.hpExp1173803, ht := by decide },
  { original := ⟨90883, by norm_num⟩, p := 1173811, hp := Block90624.hp1173811, r := 617844, t := 426056, hrt := by decide, hc1 := Block90624.hc11173811, hpExp := Block90624.hpExp1173811, ht := by decide },
  { original := ⟨90884, by norm_num⟩, p := 1173827, hp := Block90624.hp1173827, r := 531575, t := 663458, hrt := by decide, hc1 := Block90624.hc11173827, hpExp := Block90624.hpExp1173827, ht := by decide },
  { original := ⟨90885, by norm_num⟩, p := 1173841, hp := Block90624.hp1173841, r := 678945, t := 470523, hrt := by decide, hc1 := Block90624.hc11173841, hpExp := Block90624.hpExp1173841, ht := by decide },
  { original := ⟨90886, by norm_num⟩, p := 1173841, hp := Block90624.hp1173841, r := 834209, t := 58756, hrt := by decide, hc1 := Block90624.hc11173841, hpExp := Block90624.hpExp1173841, ht := by decide },
  { original := ⟨90887, by norm_num⟩, p := 1173841, hp := Block90624.hp1173841, r := 1055345, t := 644562, hrt := by decide, hc1 := Block90624.hc11173841, hpExp := Block90624.hpExp1173841, ht := by decide },
  { original := ⟨90888, by norm_num⟩, p := 1173853, hp := Block90624.hp1173853, r := 780886, t := 757525, hrt := by decide, hc1 := Block90624.hc11173853, hpExp := Block90624.hpExp1173853, ht := by decide },
  { original := ⟨90889, by norm_num⟩, p := 1173881, hp := Block90624.hp1173881, r := 784431, t := 130435, hrt := by decide, hc1 := Block90624.hc11173881, hpExp := Block90624.hpExp1173881, ht := by decide },
  { original := ⟨90890, by norm_num⟩, p := 1173881, hp := Block90624.hp1173881, r := 904880, t := 170937, hrt := by decide, hc1 := Block90624.hc11173881, hpExp := Block90624.hpExp1173881, ht := by decide },
  { original := ⟨90891, by norm_num⟩, p := 1173881, hp := Block90624.hp1173881, r := 986397, t := 872509, hrt := by decide, hc1 := Block90624.hc11173881, hpExp := Block90624.hpExp1173881, ht := by decide },
  { original := ⟨90892, by norm_num⟩, p := 1173883, hp := Block90624.hp1173883, r := 607251, t := 841437, hrt := by decide, hc1 := Block90624.hc11173883, hpExp := Block90624.hpExp1173883, ht := by decide },
  { original := ⟨90893, by norm_num⟩, p := 1173917, hp := Block90624.hp1173917, r := 1119476, t := 294578, hrt := by decide, hc1 := Block90624.hc11173917, hpExp := Block90624.hpExp1173917, ht := by decide },
  { original := ⟨90894, by norm_num⟩, p := 1173941, hp := Block90624.hp1173941, r := 927268, t := 208497, hrt := by decide, hc1 := Block90624.hc11173941, hpExp := Block90624.hpExp1173941, ht := by decide },
  { original := ⟨90895, by norm_num⟩, p := 1173947, hp := Block90624.hp1173947, r := 781983, t := 779861, hrt := by decide, hc1 := Block90624.hc11173947, hpExp := Block90624.hpExp1173947, ht := by decide },
  { original := ⟨90896, by norm_num⟩, p := 1173983, hp := Block90624.hp1173983, r := 179302, t := 1037718, hrt := by decide, hc1 := Block90624.hc11173983, hpExp := Block90624.hpExp1173983, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime90624 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert90624 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert90624_original : CertSeq 90624 cert90624 := by intro i; fin_cases i <;> rfl

theorem cert90624_rawRoot (i : Fin 256) : rawEval (cert90624 i).p (cert90624 i).r = 0 := by
  exact cert_rawRoot (cert90624 i)

@[simp] theorem prime90624_absNorm (i : Fin 256) :
    (prime90624 i).asIdeal.absNorm = (cert90624 i).p := by
  simp [prime90624]

@[simp] theorem prime90624_inertiaDeg (i : Fin 256) :
    (prime90624 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime90624]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert90624_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert90624_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90624_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90624_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
