import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block32512
theorem hp383837 : Nat.Prime 383837 := by norm_num
theorem hc1383837 : (K28Cubic.c1 : ZMod 383837) ≠ 0 := by decide
theorem hpExp383837 : ¬ 383837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383917 : Nat.Prime 383917 := by norm_num
theorem hc1383917 : (K28Cubic.c1 : ZMod 383917) ≠ 0 := by decide
theorem hpExp383917 : ¬ 383917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383941 : Nat.Prime 383941 := by norm_num
theorem hc1383941 : (K28Cubic.c1 : ZMod 383941) ≠ 0 := by decide
theorem hpExp383941 : ¬ 383941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383951 : Nat.Prime 383951 := by norm_num
theorem hc1383951 : (K28Cubic.c1 : ZMod 383951) ≠ 0 := by decide
theorem hpExp383951 : ¬ 383951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383983 : Nat.Prime 383983 := by norm_num
theorem hc1383983 : (K28Cubic.c1 : ZMod 383983) ≠ 0 := by decide
theorem hpExp383983 : ¬ 383983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383987 : Nat.Prime 383987 := by norm_num
theorem hc1383987 : (K28Cubic.c1 : ZMod 383987) ≠ 0 := by decide
theorem hpExp383987 : ¬ 383987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384001 : Nat.Prime 384001 := by norm_num
theorem hc1384001 : (K28Cubic.c1 : ZMod 384001) ≠ 0 := by decide
theorem hpExp384001 : ¬ 384001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384017 : Nat.Prime 384017 := by norm_num
theorem hc1384017 : (K28Cubic.c1 : ZMod 384017) ≠ 0 := by decide
theorem hpExp384017 : ¬ 384017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384029 : Nat.Prime 384029 := by norm_num
theorem hc1384029 : (K28Cubic.c1 : ZMod 384029) ≠ 0 := by decide
theorem hpExp384029 : ¬ 384029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384049 : Nat.Prime 384049 := by norm_num
theorem hc1384049 : (K28Cubic.c1 : ZMod 384049) ≠ 0 := by decide
theorem hpExp384049 : ¬ 384049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384061 : Nat.Prime 384061 := by norm_num
theorem hc1384061 : (K28Cubic.c1 : ZMod 384061) ≠ 0 := by decide
theorem hpExp384061 : ¬ 384061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384067 : Nat.Prime 384067 := by norm_num
theorem hc1384067 : (K28Cubic.c1 : ZMod 384067) ≠ 0 := by decide
theorem hpExp384067 : ¬ 384067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384079 : Nat.Prime 384079 := by norm_num
theorem hc1384079 : (K28Cubic.c1 : ZMod 384079) ≠ 0 := by decide
theorem hpExp384079 : ¬ 384079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384089 : Nat.Prime 384089 := by norm_num
theorem hc1384089 : (K28Cubic.c1 : ZMod 384089) ≠ 0 := by decide
theorem hpExp384089 : ¬ 384089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384133 : Nat.Prime 384133 := by norm_num
theorem hc1384133 : (K28Cubic.c1 : ZMod 384133) ≠ 0 := by decide
theorem hpExp384133 : ¬ 384133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384143 : Nat.Prime 384143 := by norm_num
theorem hc1384143 : (K28Cubic.c1 : ZMod 384143) ≠ 0 := by decide
theorem hpExp384143 : ¬ 384143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384151 : Nat.Prime 384151 := by norm_num
theorem hc1384151 : (K28Cubic.c1 : ZMod 384151) ≠ 0 := by decide
theorem hpExp384151 : ¬ 384151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384157 : Nat.Prime 384157 := by norm_num
theorem hc1384157 : (K28Cubic.c1 : ZMod 384157) ≠ 0 := by decide
theorem hpExp384157 : ¬ 384157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384173 : Nat.Prime 384173 := by norm_num
theorem hc1384173 : (K28Cubic.c1 : ZMod 384173) ≠ 0 := by decide
theorem hpExp384173 : ¬ 384173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384187 : Nat.Prime 384187 := by norm_num
theorem hc1384187 : (K28Cubic.c1 : ZMod 384187) ≠ 0 := by decide
theorem hpExp384187 : ¬ 384187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384203 : Nat.Prime 384203 := by norm_num
theorem hc1384203 : (K28Cubic.c1 : ZMod 384203) ≠ 0 := by decide
theorem hpExp384203 : ¬ 384203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384227 : Nat.Prime 384227 := by norm_num
theorem hc1384227 : (K28Cubic.c1 : ZMod 384227) ≠ 0 := by decide
theorem hpExp384227 : ¬ 384227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384253 : Nat.Prime 384253 := by norm_num
theorem hc1384253 : (K28Cubic.c1 : ZMod 384253) ≠ 0 := by decide
theorem hpExp384253 : ¬ 384253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384257 : Nat.Prime 384257 := by norm_num
theorem hc1384257 : (K28Cubic.c1 : ZMod 384257) ≠ 0 := by decide
theorem hpExp384257 : ¬ 384257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384259 : Nat.Prime 384259 := by norm_num
theorem hc1384259 : (K28Cubic.c1 : ZMod 384259) ≠ 0 := by decide
theorem hpExp384259 : ¬ 384259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384277 : Nat.Prime 384277 := by norm_num
theorem hc1384277 : (K28Cubic.c1 : ZMod 384277) ≠ 0 := by decide
theorem hpExp384277 : ¬ 384277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384287 : Nat.Prime 384287 := by norm_num
theorem hc1384287 : (K28Cubic.c1 : ZMod 384287) ≠ 0 := by decide
theorem hpExp384287 : ¬ 384287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384289 : Nat.Prime 384289 := by norm_num
theorem hc1384289 : (K28Cubic.c1 : ZMod 384289) ≠ 0 := by decide
theorem hpExp384289 : ¬ 384289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384299 : Nat.Prime 384299 := by norm_num
theorem hc1384299 : (K28Cubic.c1 : ZMod 384299) ≠ 0 := by decide
theorem hpExp384299 : ¬ 384299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384301 : Nat.Prime 384301 := by norm_num
theorem hc1384301 : (K28Cubic.c1 : ZMod 384301) ≠ 0 := by decide
theorem hpExp384301 : ¬ 384301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384317 : Nat.Prime 384317 := by norm_num
theorem hc1384317 : (K28Cubic.c1 : ZMod 384317) ≠ 0 := by decide
theorem hpExp384317 : ¬ 384317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384331 : Nat.Prime 384331 := by norm_num
theorem hc1384331 : (K28Cubic.c1 : ZMod 384331) ≠ 0 := by decide
theorem hpExp384331 : ¬ 384331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384343 : Nat.Prime 384343 := by norm_num
theorem hc1384343 : (K28Cubic.c1 : ZMod 384343) ≠ 0 := by decide
theorem hpExp384343 : ¬ 384343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384359 : Nat.Prime 384359 := by norm_num
theorem hc1384359 : (K28Cubic.c1 : ZMod 384359) ≠ 0 := by decide
theorem hpExp384359 : ¬ 384359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384367 : Nat.Prime 384367 := by norm_num
theorem hc1384367 : (K28Cubic.c1 : ZMod 384367) ≠ 0 := by decide
theorem hpExp384367 : ¬ 384367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384383 : Nat.Prime 384383 := by norm_num
theorem hc1384383 : (K28Cubic.c1 : ZMod 384383) ≠ 0 := by decide
theorem hpExp384383 : ¬ 384383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384403 : Nat.Prime 384403 := by norm_num
theorem hc1384403 : (K28Cubic.c1 : ZMod 384403) ≠ 0 := by decide
theorem hpExp384403 : ¬ 384403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384407 : Nat.Prime 384407 := by norm_num
theorem hc1384407 : (K28Cubic.c1 : ZMod 384407) ≠ 0 := by decide
theorem hpExp384407 : ¬ 384407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384437 : Nat.Prime 384437 := by norm_num
theorem hc1384437 : (K28Cubic.c1 : ZMod 384437) ≠ 0 := by decide
theorem hpExp384437 : ¬ 384437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384473 : Nat.Prime 384473 := by norm_num
theorem hc1384473 : (K28Cubic.c1 : ZMod 384473) ≠ 0 := by decide
theorem hpExp384473 : ¬ 384473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384479 : Nat.Prime 384479 := by norm_num
theorem hc1384479 : (K28Cubic.c1 : ZMod 384479) ≠ 0 := by decide
theorem hpExp384479 : ¬ 384479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384487 : Nat.Prime 384487 := by norm_num
theorem hc1384487 : (K28Cubic.c1 : ZMod 384487) ≠ 0 := by decide
theorem hpExp384487 : ¬ 384487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384509 : Nat.Prime 384509 := by norm_num
theorem hc1384509 : (K28Cubic.c1 : ZMod 384509) ≠ 0 := by decide
theorem hpExp384509 : ¬ 384509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384533 : Nat.Prime 384533 := by norm_num
theorem hc1384533 : (K28Cubic.c1 : ZMod 384533) ≠ 0 := by decide
theorem hpExp384533 : ¬ 384533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384547 : Nat.Prime 384547 := by norm_num
theorem hc1384547 : (K28Cubic.c1 : ZMod 384547) ≠ 0 := by decide
theorem hpExp384547 : ¬ 384547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384581 : Nat.Prime 384581 := by norm_num
theorem hc1384581 : (K28Cubic.c1 : ZMod 384581) ≠ 0 := by decide
theorem hpExp384581 : ¬ 384581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384599 : Nat.Prime 384599 := by norm_num
theorem hc1384599 : (K28Cubic.c1 : ZMod 384599) ≠ 0 := by decide
theorem hpExp384599 : ¬ 384599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384611 : Nat.Prime 384611 := by norm_num
theorem hc1384611 : (K28Cubic.c1 : ZMod 384611) ≠ 0 := by decide
theorem hpExp384611 : ¬ 384611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384641 : Nat.Prime 384641 := by norm_num
theorem hc1384641 : (K28Cubic.c1 : ZMod 384641) ≠ 0 := by decide
theorem hpExp384641 : ¬ 384641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384673 : Nat.Prime 384673 := by norm_num
theorem hc1384673 : (K28Cubic.c1 : ZMod 384673) ≠ 0 := by decide
theorem hpExp384673 : ¬ 384673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384691 : Nat.Prime 384691 := by norm_num
theorem hc1384691 : (K28Cubic.c1 : ZMod 384691) ≠ 0 := by decide
theorem hpExp384691 : ¬ 384691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384701 : Nat.Prime 384701 := by norm_num
theorem hc1384701 : (K28Cubic.c1 : ZMod 384701) ≠ 0 := by decide
theorem hpExp384701 : ¬ 384701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384719 : Nat.Prime 384719 := by norm_num
theorem hc1384719 : (K28Cubic.c1 : ZMod 384719) ≠ 0 := by decide
theorem hpExp384719 : ¬ 384719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384733 : Nat.Prime 384733 := by norm_num
theorem hc1384733 : (K28Cubic.c1 : ZMod 384733) ≠ 0 := by decide
theorem hpExp384733 : ¬ 384733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384751 : Nat.Prime 384751 := by norm_num
theorem hc1384751 : (K28Cubic.c1 : ZMod 384751) ≠ 0 := by decide
theorem hpExp384751 : ¬ 384751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384779 : Nat.Prime 384779 := by norm_num
theorem hc1384779 : (K28Cubic.c1 : ZMod 384779) ≠ 0 := by decide
theorem hpExp384779 : ¬ 384779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384821 : Nat.Prime 384821 := by norm_num
theorem hc1384821 : (K28Cubic.c1 : ZMod 384821) ≠ 0 := by decide
theorem hpExp384821 : ¬ 384821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384827 : Nat.Prime 384827 := by norm_num
theorem hc1384827 : (K28Cubic.c1 : ZMod 384827) ≠ 0 := by decide
theorem hpExp384827 : ¬ 384827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384847 : Nat.Prime 384847 := by norm_num
theorem hc1384847 : (K28Cubic.c1 : ZMod 384847) ≠ 0 := by decide
theorem hpExp384847 : ¬ 384847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384851 : Nat.Prime 384851 := by norm_num
theorem hc1384851 : (K28Cubic.c1 : ZMod 384851) ≠ 0 := by decide
theorem hpExp384851 : ¬ 384851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384889 : Nat.Prime 384889 := by norm_num
theorem hc1384889 : (K28Cubic.c1 : ZMod 384889) ≠ 0 := by decide
theorem hpExp384889 : ¬ 384889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384907 : Nat.Prime 384907 := by norm_num
theorem hc1384907 : (K28Cubic.c1 : ZMod 384907) ≠ 0 := by decide
theorem hpExp384907 : ¬ 384907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp384913 : Nat.Prime 384913 := by norm_num
theorem hc1384913 : (K28Cubic.c1 : ZMod 384913) ≠ 0 := by decide
theorem hpExp384913 : ¬ 384913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 384913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385001 : Nat.Prime 385001 := by norm_num
theorem hc1385001 : (K28Cubic.c1 : ZMod 385001) ≠ 0 := by decide
theorem hpExp385001 : ¬ 385001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385013 : Nat.Prime 385013 := by norm_num
theorem hc1385013 : (K28Cubic.c1 : ZMod 385013) ≠ 0 := by decide
theorem hpExp385013 : ¬ 385013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385039 : Nat.Prime 385039 := by norm_num
theorem hc1385039 : (K28Cubic.c1 : ZMod 385039) ≠ 0 := by decide
theorem hpExp385039 : ¬ 385039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385057 : Nat.Prime 385057 := by norm_num
theorem hc1385057 : (K28Cubic.c1 : ZMod 385057) ≠ 0 := by decide
theorem hpExp385057 : ¬ 385057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385069 : Nat.Prime 385069 := by norm_num
theorem hc1385069 : (K28Cubic.c1 : ZMod 385069) ≠ 0 := by decide
theorem hpExp385069 : ¬ 385069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385079 : Nat.Prime 385079 := by norm_num
theorem hc1385079 : (K28Cubic.c1 : ZMod 385079) ≠ 0 := by decide
theorem hpExp385079 : ¬ 385079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385109 : Nat.Prime 385109 := by norm_num
theorem hc1385109 : (K28Cubic.c1 : ZMod 385109) ≠ 0 := by decide
theorem hpExp385109 : ¬ 385109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385129 : Nat.Prime 385129 := by norm_num
theorem hc1385129 : (K28Cubic.c1 : ZMod 385129) ≠ 0 := by decide
theorem hpExp385129 : ¬ 385129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385141 : Nat.Prime 385141 := by norm_num
theorem hc1385141 : (K28Cubic.c1 : ZMod 385141) ≠ 0 := by decide
theorem hpExp385141 : ¬ 385141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385153 : Nat.Prime 385153 := by norm_num
theorem hc1385153 : (K28Cubic.c1 : ZMod 385153) ≠ 0 := by decide
theorem hpExp385153 : ¬ 385153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385159 : Nat.Prime 385159 := by norm_num
theorem hc1385159 : (K28Cubic.c1 : ZMod 385159) ≠ 0 := by decide
theorem hpExp385159 : ¬ 385159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385199 : Nat.Prime 385199 := by norm_num
theorem hc1385199 : (K28Cubic.c1 : ZMod 385199) ≠ 0 := by decide
theorem hpExp385199 : ¬ 385199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385223 : Nat.Prime 385223 := by norm_num
theorem hc1385223 : (K28Cubic.c1 : ZMod 385223) ≠ 0 := by decide
theorem hpExp385223 : ¬ 385223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385267 : Nat.Prime 385267 := by norm_num
theorem hc1385267 : (K28Cubic.c1 : ZMod 385267) ≠ 0 := by decide
theorem hpExp385267 : ¬ 385267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385279 : Nat.Prime 385279 := by norm_num
theorem hc1385279 : (K28Cubic.c1 : ZMod 385279) ≠ 0 := by decide
theorem hpExp385279 : ¬ 385279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385321 : Nat.Prime 385321 := by norm_num
theorem hc1385321 : (K28Cubic.c1 : ZMod 385321) ≠ 0 := by decide
theorem hpExp385321 : ¬ 385321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385351 : Nat.Prime 385351 := by norm_num
theorem hc1385351 : (K28Cubic.c1 : ZMod 385351) ≠ 0 := by decide
theorem hpExp385351 : ¬ 385351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385379 : Nat.Prime 385379 := by norm_num
theorem hc1385379 : (K28Cubic.c1 : ZMod 385379) ≠ 0 := by decide
theorem hpExp385379 : ¬ 385379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385391 : Nat.Prime 385391 := by norm_num
theorem hc1385391 : (K28Cubic.c1 : ZMod 385391) ≠ 0 := by decide
theorem hpExp385391 : ¬ 385391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385393 : Nat.Prime 385393 := by norm_num
theorem hc1385393 : (K28Cubic.c1 : ZMod 385393) ≠ 0 := by decide
theorem hpExp385393 : ¬ 385393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385397 : Nat.Prime 385397 := by norm_num
theorem hc1385397 : (K28Cubic.c1 : ZMod 385397) ≠ 0 := by decide
theorem hpExp385397 : ¬ 385397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385417 : Nat.Prime 385417 := by norm_num
theorem hc1385417 : (K28Cubic.c1 : ZMod 385417) ≠ 0 := by decide
theorem hpExp385417 : ¬ 385417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385433 : Nat.Prime 385433 := by norm_num
theorem hc1385433 : (K28Cubic.c1 : ZMod 385433) ≠ 0 := by decide
theorem hpExp385433 : ¬ 385433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385481 : Nat.Prime 385481 := by norm_num
theorem hc1385481 : (K28Cubic.c1 : ZMod 385481) ≠ 0 := by decide
theorem hpExp385481 : ¬ 385481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385501 : Nat.Prime 385501 := by norm_num
theorem hc1385501 : (K28Cubic.c1 : ZMod 385501) ≠ 0 := by decide
theorem hpExp385501 : ¬ 385501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385537 : Nat.Prime 385537 := by norm_num
theorem hc1385537 : (K28Cubic.c1 : ZMod 385537) ≠ 0 := by decide
theorem hpExp385537 : ¬ 385537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385573 : Nat.Prime 385573 := by norm_num
theorem hc1385573 : (K28Cubic.c1 : ZMod 385573) ≠ 0 := by decide
theorem hpExp385573 : ¬ 385573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385579 : Nat.Prime 385579 := by norm_num
theorem hc1385579 : (K28Cubic.c1 : ZMod 385579) ≠ 0 := by decide
theorem hpExp385579 : ¬ 385579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385589 : Nat.Prime 385589 := by norm_num
theorem hc1385589 : (K28Cubic.c1 : ZMod 385589) ≠ 0 := by decide
theorem hpExp385589 : ¬ 385589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385591 : Nat.Prime 385591 := by norm_num
theorem hc1385591 : (K28Cubic.c1 : ZMod 385591) ≠ 0 := by decide
theorem hpExp385591 : ¬ 385591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385597 : Nat.Prime 385597 := by norm_num
theorem hc1385597 : (K28Cubic.c1 : ZMod 385597) ≠ 0 := by decide
theorem hpExp385597 : ¬ 385597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385621 : Nat.Prime 385621 := by norm_num
theorem hc1385621 : (K28Cubic.c1 : ZMod 385621) ≠ 0 := by decide
theorem hpExp385621 : ¬ 385621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385639 : Nat.Prime 385639 := by norm_num
theorem hc1385639 : (K28Cubic.c1 : ZMod 385639) ≠ 0 := by decide
theorem hpExp385639 : ¬ 385639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385657 : Nat.Prime 385657 := by norm_num
theorem hc1385657 : (K28Cubic.c1 : ZMod 385657) ≠ 0 := by decide
theorem hpExp385657 : ¬ 385657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385661 : Nat.Prime 385661 := by norm_num
theorem hc1385661 : (K28Cubic.c1 : ZMod 385661) ≠ 0 := by decide
theorem hpExp385661 : ¬ 385661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385663 : Nat.Prime 385663 := by norm_num
theorem hc1385663 : (K28Cubic.c1 : ZMod 385663) ≠ 0 := by decide
theorem hpExp385663 : ¬ 385663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385709 : Nat.Prime 385709 := by norm_num
theorem hc1385709 : (K28Cubic.c1 : ZMod 385709) ≠ 0 := by decide
theorem hpExp385709 : ¬ 385709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385771 : Nat.Prime 385771 := by norm_num
theorem hc1385771 : (K28Cubic.c1 : ZMod 385771) ≠ 0 := by decide
theorem hpExp385771 : ¬ 385771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385783 : Nat.Prime 385783 := by norm_num
theorem hc1385783 : (K28Cubic.c1 : ZMod 385783) ≠ 0 := by decide
theorem hpExp385783 : ¬ 385783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385793 : Nat.Prime 385793 := by norm_num
theorem hc1385793 : (K28Cubic.c1 : ZMod 385793) ≠ 0 := by decide
theorem hpExp385793 : ¬ 385793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385811 : Nat.Prime 385811 := by norm_num
theorem hc1385811 : (K28Cubic.c1 : ZMod 385811) ≠ 0 := by decide
theorem hpExp385811 : ¬ 385811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385817 : Nat.Prime 385817 := by norm_num
theorem hc1385817 : (K28Cubic.c1 : ZMod 385817) ≠ 0 := by decide
theorem hpExp385817 : ¬ 385817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385831 : Nat.Prime 385831 := by norm_num
theorem hc1385831 : (K28Cubic.c1 : ZMod 385831) ≠ 0 := by decide
theorem hpExp385831 : ¬ 385831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385837 : Nat.Prime 385837 := by norm_num
theorem hc1385837 : (K28Cubic.c1 : ZMod 385837) ≠ 0 := by decide
theorem hpExp385837 : ¬ 385837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385843 : Nat.Prime 385843 := by norm_num
theorem hc1385843 : (K28Cubic.c1 : ZMod 385843) ≠ 0 := by decide
theorem hpExp385843 : ¬ 385843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385859 : Nat.Prime 385859 := by norm_num
theorem hc1385859 : (K28Cubic.c1 : ZMod 385859) ≠ 0 := by decide
theorem hpExp385859 : ¬ 385859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385901 : Nat.Prime 385901 := by norm_num
theorem hc1385901 : (K28Cubic.c1 : ZMod 385901) ≠ 0 := by decide
theorem hpExp385901 : ¬ 385901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385907 : Nat.Prime 385907 := by norm_num
theorem hc1385907 : (K28Cubic.c1 : ZMod 385907) ≠ 0 := by decide
theorem hpExp385907 : ¬ 385907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385939 : Nat.Prime 385939 := by norm_num
theorem hc1385939 : (K28Cubic.c1 : ZMod 385939) ≠ 0 := by decide
theorem hpExp385939 : ¬ 385939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385943 : Nat.Prime 385943 := by norm_num
theorem hc1385943 : (K28Cubic.c1 : ZMod 385943) ≠ 0 := by decide
theorem hpExp385943 : ¬ 385943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385967 : Nat.Prime 385967 := by norm_num
theorem hc1385967 : (K28Cubic.c1 : ZMod 385967) ≠ 0 := by decide
theorem hpExp385967 : ¬ 385967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp385991 : Nat.Prime 385991 := by norm_num
theorem hc1385991 : (K28Cubic.c1 : ZMod 385991) ≠ 0 := by decide
theorem hpExp385991 : ¬ 385991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 385991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386039 : Nat.Prime 386039 := by norm_num
theorem hc1386039 : (K28Cubic.c1 : ZMod 386039) ≠ 0 := by decide
theorem hpExp386039 : ¬ 386039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386041 : Nat.Prime 386041 := by norm_num
theorem hc1386041 : (K28Cubic.c1 : ZMod 386041) ≠ 0 := by decide
theorem hpExp386041 : ¬ 386041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386047 : Nat.Prime 386047 := by norm_num
theorem hc1386047 : (K28Cubic.c1 : ZMod 386047) ≠ 0 := by decide
theorem hpExp386047 : ¬ 386047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386051 : Nat.Prime 386051 := by norm_num
theorem hc1386051 : (K28Cubic.c1 : ZMod 386051) ≠ 0 := by decide
theorem hpExp386051 : ¬ 386051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386083 : Nat.Prime 386083 := by norm_num
theorem hc1386083 : (K28Cubic.c1 : ZMod 386083) ≠ 0 := by decide
theorem hpExp386083 : ¬ 386083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386117 : Nat.Prime 386117 := by norm_num
theorem hc1386117 : (K28Cubic.c1 : ZMod 386117) ≠ 0 := by decide
theorem hpExp386117 : ¬ 386117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386119 : Nat.Prime 386119 := by norm_num
theorem hc1386119 : (K28Cubic.c1 : ZMod 386119) ≠ 0 := by decide
theorem hpExp386119 : ¬ 386119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386149 : Nat.Prime 386149 := by norm_num
theorem hc1386149 : (K28Cubic.c1 : ZMod 386149) ≠ 0 := by decide
theorem hpExp386149 : ¬ 386149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386153 : Nat.Prime 386153 := by norm_num
theorem hc1386153 : (K28Cubic.c1 : ZMod 386153) ≠ 0 := by decide
theorem hpExp386153 : ¬ 386153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386159 : Nat.Prime 386159 := by norm_num
theorem hc1386159 : (K28Cubic.c1 : ZMod 386159) ≠ 0 := by decide
theorem hpExp386159 : ¬ 386159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386161 : Nat.Prime 386161 := by norm_num
theorem hc1386161 : (K28Cubic.c1 : ZMod 386161) ≠ 0 := by decide
theorem hpExp386161 : ¬ 386161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386173 : Nat.Prime 386173 := by norm_num
theorem hc1386173 : (K28Cubic.c1 : ZMod 386173) ≠ 0 := by decide
theorem hpExp386173 : ¬ 386173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386237 : Nat.Prime 386237 := by norm_num
theorem hc1386237 : (K28Cubic.c1 : ZMod 386237) ≠ 0 := by decide
theorem hpExp386237 : ¬ 386237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386249 : Nat.Prime 386249 := by norm_num
theorem hc1386249 : (K28Cubic.c1 : ZMod 386249) ≠ 0 := by decide
theorem hpExp386249 : ¬ 386249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386263 : Nat.Prime 386263 := by norm_num
theorem hc1386263 : (K28Cubic.c1 : ZMod 386263) ≠ 0 := by decide
theorem hpExp386263 : ¬ 386263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386297 : Nat.Prime 386297 := by norm_num
theorem hc1386297 : (K28Cubic.c1 : ZMod 386297) ≠ 0 := by decide
theorem hpExp386297 : ¬ 386297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386299 : Nat.Prime 386299 := by norm_num
theorem hc1386299 : (K28Cubic.c1 : ZMod 386299) ≠ 0 := by decide
theorem hpExp386299 : ¬ 386299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386333 : Nat.Prime 386333 := by norm_num
theorem hc1386333 : (K28Cubic.c1 : ZMod 386333) ≠ 0 := by decide
theorem hpExp386333 : ¬ 386333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386339 : Nat.Prime 386339 := by norm_num
theorem hc1386339 : (K28Cubic.c1 : ZMod 386339) ≠ 0 := by decide
theorem hpExp386339 : ¬ 386339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386363 : Nat.Prime 386363 := by norm_num
theorem hc1386363 : (K28Cubic.c1 : ZMod 386363) ≠ 0 := by decide
theorem hpExp386363 : ¬ 386363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386381 : Nat.Prime 386381 := by norm_num
theorem hc1386381 : (K28Cubic.c1 : ZMod 386381) ≠ 0 := by decide
theorem hpExp386381 : ¬ 386381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386383 : Nat.Prime 386383 := by norm_num
theorem hc1386383 : (K28Cubic.c1 : ZMod 386383) ≠ 0 := by decide
theorem hpExp386383 : ¬ 386383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386401 : Nat.Prime 386401 := by norm_num
theorem hc1386401 : (K28Cubic.c1 : ZMod 386401) ≠ 0 := by decide
theorem hpExp386401 : ¬ 386401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386411 : Nat.Prime 386411 := by norm_num
theorem hc1386411 : (K28Cubic.c1 : ZMod 386411) ≠ 0 := by decide
theorem hpExp386411 : ¬ 386411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386429 : Nat.Prime 386429 := by norm_num
theorem hc1386429 : (K28Cubic.c1 : ZMod 386429) ≠ 0 := by decide
theorem hpExp386429 : ¬ 386429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386431 : Nat.Prime 386431 := by norm_num
theorem hc1386431 : (K28Cubic.c1 : ZMod 386431) ≠ 0 := by decide
theorem hpExp386431 : ¬ 386431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386437 : Nat.Prime 386437 := by norm_num
theorem hc1386437 : (K28Cubic.c1 : ZMod 386437) ≠ 0 := by decide
theorem hpExp386437 : ¬ 386437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386489 : Nat.Prime 386489 := by norm_num
theorem hc1386489 : (K28Cubic.c1 : ZMod 386489) ≠ 0 := by decide
theorem hpExp386489 : ¬ 386489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386501 : Nat.Prime 386501 := by norm_num
theorem hc1386501 : (K28Cubic.c1 : ZMod 386501) ≠ 0 := by decide
theorem hpExp386501 : ¬ 386501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386521 : Nat.Prime 386521 := by norm_num
theorem hc1386521 : (K28Cubic.c1 : ZMod 386521) ≠ 0 := by decide
theorem hpExp386521 : ¬ 386521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386543 : Nat.Prime 386543 := by norm_num
theorem hc1386543 : (K28Cubic.c1 : ZMod 386543) ≠ 0 := by decide
theorem hpExp386543 : ¬ 386543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386569 : Nat.Prime 386569 := by norm_num
theorem hc1386569 : (K28Cubic.c1 : ZMod 386569) ≠ 0 := by decide
theorem hpExp386569 : ¬ 386569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386587 : Nat.Prime 386587 := by norm_num
theorem hc1386587 : (K28Cubic.c1 : ZMod 386587) ≠ 0 := by decide
theorem hpExp386587 : ¬ 386587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386621 : Nat.Prime 386621 := by norm_num
theorem hc1386621 : (K28Cubic.c1 : ZMod 386621) ≠ 0 := by decide
theorem hpExp386621 : ¬ 386621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386629 : Nat.Prime 386629 := by norm_num
theorem hc1386629 : (K28Cubic.c1 : ZMod 386629) ≠ 0 := by decide
theorem hpExp386629 : ¬ 386629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386641 : Nat.Prime 386641 := by norm_num
theorem hc1386641 : (K28Cubic.c1 : ZMod 386641) ≠ 0 := by decide
theorem hpExp386641 : ¬ 386641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386647 : Nat.Prime 386647 := by norm_num
theorem hc1386647 : (K28Cubic.c1 : ZMod 386647) ≠ 0 := by decide
theorem hpExp386647 : ¬ 386647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386651 : Nat.Prime 386651 := by norm_num
theorem hc1386651 : (K28Cubic.c1 : ZMod 386651) ≠ 0 := by decide
theorem hpExp386651 : ¬ 386651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386693 : Nat.Prime 386693 := by norm_num
theorem hc1386693 : (K28Cubic.c1 : ZMod 386693) ≠ 0 := by decide
theorem hpExp386693 : ¬ 386693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386713 : Nat.Prime 386713 := by norm_num
theorem hc1386713 : (K28Cubic.c1 : ZMod 386713) ≠ 0 := by decide
theorem hpExp386713 : ¬ 386713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386719 : Nat.Prime 386719 := by norm_num
theorem hc1386719 : (K28Cubic.c1 : ZMod 386719) ≠ 0 := by decide
theorem hpExp386719 : ¬ 386719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386731 : Nat.Prime 386731 := by norm_num
theorem hc1386731 : (K28Cubic.c1 : ZMod 386731) ≠ 0 := by decide
theorem hpExp386731 : ¬ 386731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386747 : Nat.Prime 386747 := by norm_num
theorem hc1386747 : (K28Cubic.c1 : ZMod 386747) ≠ 0 := by decide
theorem hpExp386747 : ¬ 386747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386777 : Nat.Prime 386777 := by norm_num
theorem hc1386777 : (K28Cubic.c1 : ZMod 386777) ≠ 0 := by decide
theorem hpExp386777 : ¬ 386777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386851 : Nat.Prime 386851 := by norm_num
theorem hc1386851 : (K28Cubic.c1 : ZMod 386851) ≠ 0 := by decide
theorem hpExp386851 : ¬ 386851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386891 : Nat.Prime 386891 := by norm_num
theorem hc1386891 : (K28Cubic.c1 : ZMod 386891) ≠ 0 := by decide
theorem hpExp386891 : ¬ 386891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386921 : Nat.Prime 386921 := by norm_num
theorem hc1386921 : (K28Cubic.c1 : ZMod 386921) ≠ 0 := by decide
theorem hpExp386921 : ¬ 386921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386987 : Nat.Prime 386987 := by norm_num
theorem hc1386987 : (K28Cubic.c1 : ZMod 386987) ≠ 0 := by decide
theorem hpExp386987 : ¬ 386987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp386993 : Nat.Prime 386993 := by norm_num
theorem hc1386993 : (K28Cubic.c1 : ZMod 386993) ≠ 0 := by decide
theorem hpExp386993 : ¬ 386993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 386993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387007 : Nat.Prime 387007 := by norm_num
theorem hc1387007 : (K28Cubic.c1 : ZMod 387007) ≠ 0 := by decide
theorem hpExp387007 : ¬ 387007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387017 : Nat.Prime 387017 := by norm_num
theorem hc1387017 : (K28Cubic.c1 : ZMod 387017) ≠ 0 := by decide
theorem hpExp387017 : ¬ 387017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387031 : Nat.Prime 387031 := by norm_num
theorem hc1387031 : (K28Cubic.c1 : ZMod 387031) ≠ 0 := by decide
theorem hpExp387031 : ¬ 387031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387047 : Nat.Prime 387047 := by norm_num
theorem hc1387047 : (K28Cubic.c1 : ZMod 387047) ≠ 0 := by decide
theorem hpExp387047 : ¬ 387047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387071 : Nat.Prime 387071 := by norm_num
theorem hc1387071 : (K28Cubic.c1 : ZMod 387071) ≠ 0 := by decide
theorem hpExp387071 : ¬ 387071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387077 : Nat.Prime 387077 := by norm_num
theorem hc1387077 : (K28Cubic.c1 : ZMod 387077) ≠ 0 := by decide
theorem hpExp387077 : ¬ 387077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387089 : Nat.Prime 387089 := by norm_num
theorem hc1387089 : (K28Cubic.c1 : ZMod 387089) ≠ 0 := by decide
theorem hpExp387089 : ¬ 387089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387137 : Nat.Prime 387137 := by norm_num
theorem hc1387137 : (K28Cubic.c1 : ZMod 387137) ≠ 0 := by decide
theorem hpExp387137 : ¬ 387137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387161 : Nat.Prime 387161 := by norm_num
theorem hc1387161 : (K28Cubic.c1 : ZMod 387161) ≠ 0 := by decide
theorem hpExp387161 : ¬ 387161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387169 : Nat.Prime 387169 := by norm_num
theorem hc1387169 : (K28Cubic.c1 : ZMod 387169) ≠ 0 := by decide
theorem hpExp387169 : ¬ 387169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block32512

/-- Raw-root certificates 32512 through 32767; original columns are stored explicitly. -/
def cert32512 : Fin 256 → RootCert := ![
  { original := ⟨32529, by norm_num⟩, p := 383837, hp := Block32512.hp383837, r := 227010, t := 308698, hrt := by decide, hc1 := Block32512.hc1383837, hpExp := Block32512.hpExp383837, ht := by decide },
  { original := ⟨32530, by norm_num⟩, p := 383917, hp := Block32512.hp383917, r := 33373, t := 232506, hrt := by decide, hc1 := Block32512.hc1383917, hpExp := Block32512.hpExp383917, ht := by decide },
  { original := ⟨32531, by norm_num⟩, p := 383917, hp := Block32512.hp383917, r := 165363, t := 122659, hrt := by decide, hc1 := Block32512.hc1383917, hpExp := Block32512.hpExp383917, ht := by decide },
  { original := ⟨32532, by norm_num⟩, p := 383917, hp := Block32512.hp383917, r := 312776, t := 28752, hrt := by decide, hc1 := Block32512.hc1383917, hpExp := Block32512.hpExp383917, ht := by decide },
  { original := ⟨32533, by norm_num⟩, p := 383941, hp := Block32512.hp383941, r := 35127, t := 121449, hrt := by decide, hc1 := Block32512.hc1383941, hpExp := Block32512.hpExp383941, ht := by decide },
  { original := ⟨32534, by norm_num⟩, p := 383951, hp := Block32512.hp383951, r := 264836, t := 169632, hrt := by decide, hc1 := Block32512.hc1383951, hpExp := Block32512.hpExp383951, ht := by decide },
  { original := ⟨32535, by norm_num⟩, p := 383983, hp := Block32512.hp383983, r := 319069, t := 297053, hrt := by decide, hc1 := Block32512.hc1383983, hpExp := Block32512.hpExp383983, ht := by decide },
  { original := ⟨32536, by norm_num⟩, p := 383987, hp := Block32512.hp383987, r := 182239, t := 64646, hrt := by decide, hc1 := Block32512.hc1383987, hpExp := Block32512.hpExp383987, ht := by decide },
  { original := ⟨32537, by norm_num⟩, p := 384001, hp := Block32512.hp384001, r := 291918, t := 367784, hrt := by decide, hc1 := Block32512.hc1384001, hpExp := Block32512.hpExp384001, ht := by decide },
  { original := ⟨32538, by norm_num⟩, p := 384017, hp := Block32512.hp384017, r := 311470, t := 12866, hrt := by decide, hc1 := Block32512.hc1384017, hpExp := Block32512.hpExp384017, ht := by decide },
  { original := ⟨32539, by norm_num⟩, p := 384029, hp := Block32512.hp384029, r := 332489, t := 358376, hrt := by decide, hc1 := Block32512.hc1384029, hpExp := Block32512.hpExp384029, ht := by decide },
  { original := ⟨32540, by norm_num⟩, p := 384049, hp := Block32512.hp384049, r := 157390, t := 230671, hrt := by decide, hc1 := Block32512.hc1384049, hpExp := Block32512.hpExp384049, ht := by decide },
  { original := ⟨32541, by norm_num⟩, p := 384061, hp := Block32512.hp384061, r := 175905, t := 255353, hrt := by decide, hc1 := Block32512.hc1384061, hpExp := Block32512.hpExp384061, ht := by decide },
  { original := ⟨32542, by norm_num⟩, p := 384067, hp := Block32512.hp384067, r := 84305, t := 121676, hrt := by decide, hc1 := Block32512.hc1384067, hpExp := Block32512.hpExp384067, ht := by decide },
  { original := ⟨32543, by norm_num⟩, p := 384079, hp := Block32512.hp384079, r := 67849, t := 105745, hrt := by decide, hc1 := Block32512.hc1384079, hpExp := Block32512.hpExp384079, ht := by decide },
  { original := ⟨32544, by norm_num⟩, p := 384079, hp := Block32512.hp384079, r := 160593, t := 342803, hrt := by decide, hc1 := Block32512.hc1384079, hpExp := Block32512.hpExp384079, ht := by decide },
  { original := ⟨32545, by norm_num⟩, p := 384079, hp := Block32512.hp384079, r := 260140, t := 319610, hrt := by decide, hc1 := Block32512.hc1384079, hpExp := Block32512.hpExp384079, ht := by decide },
  { original := ⟨32546, by norm_num⟩, p := 384089, hp := Block32512.hp384089, r := 73697, t := 74906, hrt := by decide, hc1 := Block32512.hc1384089, hpExp := Block32512.hpExp384089, ht := by decide },
  { original := ⟨32547, by norm_num⟩, p := 384089, hp := Block32512.hp384089, r := 149270, t := 126030, hrt := by decide, hc1 := Block32512.hc1384089, hpExp := Block32512.hpExp384089, ht := by decide },
  { original := ⟨32548, by norm_num⟩, p := 384089, hp := Block32512.hp384089, r := 236393, t := 183153, hrt := by decide, hc1 := Block32512.hc1384089, hpExp := Block32512.hpExp384089, ht := by decide },
  { original := ⟨32549, by norm_num⟩, p := 384133, hp := Block32512.hp384133, r := 22273, t := 364569, hrt := by decide, hc1 := Block32512.hc1384133, hpExp := Block32512.hpExp384133, ht := by decide },
  { original := ⟨32550, by norm_num⟩, p := 384133, hp := Block32512.hp384133, r := 198752, t := 230925, hrt := by decide, hc1 := Block32512.hc1384133, hpExp := Block32512.hpExp384133, ht := by decide },
  { original := ⟨32551, by norm_num⟩, p := 384133, hp := Block32512.hp384133, r := 268660, t := 172772, hrt := by decide, hc1 := Block32512.hc1384133, hpExp := Block32512.hpExp384133, ht := by decide },
  { original := ⟨32552, by norm_num⟩, p := 384143, hp := Block32512.hp384143, r := 116772, t := 292732, hrt := by decide, hc1 := Block32512.hc1384143, hpExp := Block32512.hpExp384143, ht := by decide },
  { original := ⟨32553, by norm_num⟩, p := 384143, hp := Block32512.hp384143, r := 147828, t := 26466, hrt := by decide, hc1 := Block32512.hc1384143, hpExp := Block32512.hpExp384143, ht := by decide },
  { original := ⟨32554, by norm_num⟩, p := 384143, hp := Block32512.hp384143, r := 188462, t := 64945, hrt := by decide, hc1 := Block32512.hc1384143, hpExp := Block32512.hpExp384143, ht := by decide },
  { original := ⟨32555, by norm_num⟩, p := 384151, hp := Block32512.hp384151, r := 6788, t := 270577, hrt := by decide, hc1 := Block32512.hc1384151, hpExp := Block32512.hpExp384151, ht := by decide },
  { original := ⟨32556, by norm_num⟩, p := 384157, hp := Block32512.hp384157, r := 120434, t := 190055, hrt := by decide, hc1 := Block32512.hc1384157, hpExp := Block32512.hpExp384157, ht := by decide },
  { original := ⟨32557, by norm_num⟩, p := 384173, hp := Block32512.hp384173, r := 17069, t := 314432, hrt := by decide, hc1 := Block32512.hc1384173, hpExp := Block32512.hpExp384173, ht := by decide },
  { original := ⟨32558, by norm_num⟩, p := 384187, hp := Block32512.hp384187, r := 109494, t := 181266, hrt := by decide, hc1 := Block32512.hc1384187, hpExp := Block32512.hpExp384187, ht := by decide },
  { original := ⟨32559, by norm_num⟩, p := 384187, hp := Block32512.hp384187, r := 247268, t := 280356, hrt := by decide, hc1 := Block32512.hc1384187, hpExp := Block32512.hpExp384187, ht := by decide },
  { original := ⟨32560, by norm_num⟩, p := 384187, hp := Block32512.hp384187, r := 311799, t := 306752, hrt := by decide, hc1 := Block32512.hc1384187, hpExp := Block32512.hpExp384187, ht := by decide },
  { original := ⟨32561, by norm_num⟩, p := 384203, hp := Block32512.hp384203, r := 156285, t := 251424, hrt := by decide, hc1 := Block32512.hc1384203, hpExp := Block32512.hpExp384203, ht := by decide },
  { original := ⟨32562, by norm_num⟩, p := 384203, hp := Block32512.hp384203, r := 339919, t := 101743, hrt := by decide, hc1 := Block32512.hc1384203, hpExp := Block32512.hpExp384203, ht := by decide },
  { original := ⟨32563, by norm_num⟩, p := 384203, hp := Block32512.hp384203, r := 367102, t := 31036, hrt := by decide, hc1 := Block32512.hc1384203, hpExp := Block32512.hpExp384203, ht := by decide },
  { original := ⟨32564, by norm_num⟩, p := 384227, hp := Block32512.hp384227, r := 295344, t := 345111, hrt := by decide, hc1 := Block32512.hc1384227, hpExp := Block32512.hpExp384227, ht := by decide },
  { original := ⟨32565, by norm_num⟩, p := 384253, hp := Block32512.hp384253, r := 202138, t := 62830, hrt := by decide, hc1 := Block32512.hc1384253, hpExp := Block32512.hpExp384253, ht := by decide },
  { original := ⟨32566, by norm_num⟩, p := 384257, hp := Block32512.hp384257, r := 212781, t := 271566, hrt := by decide, hc1 := Block32512.hc1384257, hpExp := Block32512.hpExp384257, ht := by decide },
  { original := ⟨32567, by norm_num⟩, p := 384259, hp := Block32512.hp384259, r := 192242, t := 222880, hrt := by decide, hc1 := Block32512.hc1384259, hpExp := Block32512.hpExp384259, ht := by decide },
  { original := ⟨32568, by norm_num⟩, p := 384277, hp := Block32512.hp384277, r := 222741, t := 292556, hrt := by decide, hc1 := Block32512.hc1384277, hpExp := Block32512.hpExp384277, ht := by decide },
  { original := ⟨32569, by norm_num⟩, p := 384287, hp := Block32512.hp384287, r := 340153, t := 283583, hrt := by decide, hc1 := Block32512.hc1384287, hpExp := Block32512.hpExp384287, ht := by decide },
  { original := ⟨32570, by norm_num⟩, p := 384289, hp := Block32512.hp384289, r := 168928, t := 363060, hrt := by decide, hc1 := Block32512.hc1384289, hpExp := Block32512.hpExp384289, ht := by decide },
  { original := ⟨32571, by norm_num⟩, p := 384289, hp := Block32512.hp384289, r := 211308, t := 384186, hrt := by decide, hc1 := Block32512.hc1384289, hpExp := Block32512.hpExp384289, ht := by decide },
  { original := ⟨32572, by norm_num⟩, p := 384289, hp := Block32512.hp384289, r := 292835, t := 21332, hrt := by decide, hc1 := Block32512.hc1384289, hpExp := Block32512.hpExp384289, ht := by decide },
  { original := ⟨32573, by norm_num⟩, p := 384299, hp := Block32512.hp384299, r := 146851, t := 212898, hrt := by decide, hc1 := Block32512.hc1384299, hpExp := Block32512.hpExp384299, ht := by decide },
  { original := ⟨32574, by norm_num⟩, p := 384301, hp := Block32512.hp384301, r := 244774, t := 283953, hrt := by decide, hc1 := Block32512.hc1384301, hpExp := Block32512.hpExp384301, ht := by decide },
  { original := ⟨32575, by norm_num⟩, p := 384317, hp := Block32512.hp384317, r := 11172, t := 346247, hrt := by decide, hc1 := Block32512.hc1384317, hpExp := Block32512.hpExp384317, ht := by decide },
  { original := ⟨32576, by norm_num⟩, p := 384331, hp := Block32512.hp384331, r := 139962, t := 44141, hrt := by decide, hc1 := Block32512.hc1384331, hpExp := Block32512.hpExp384331, ht := by decide },
  { original := ⟨32577, by norm_num⟩, p := 384343, hp := Block32512.hp384343, r := 33597, t := 354742, hrt := by decide, hc1 := Block32512.hc1384343, hpExp := Block32512.hpExp384343, ht := by decide },
  { original := ⟨32578, by norm_num⟩, p := 384359, hp := Block32512.hp384359, r := 221420, t := 14758, hrt := by decide, hc1 := Block32512.hc1384359, hpExp := Block32512.hpExp384359, ht := by decide },
  { original := ⟨32579, by norm_num⟩, p := 384367, hp := Block32512.hp384367, r := 232968, t := 205472, hrt := by decide, hc1 := Block32512.hc1384367, hpExp := Block32512.hpExp384367, ht := by decide },
  { original := ⟨32580, by norm_num⟩, p := 384383, hp := Block32512.hp384383, r := 57313, t := 22343, hrt := by decide, hc1 := Block32512.hc1384383, hpExp := Block32512.hpExp384383, ht := by decide },
  { original := ⟨32581, by norm_num⟩, p := 384383, hp := Block32512.hp384383, r := 145473, t := 290429, hrt := by decide, hc1 := Block32512.hc1384383, hpExp := Block32512.hpExp384383, ht := by decide },
  { original := ⟨32582, by norm_num⟩, p := 384383, hp := Block32512.hp384383, r := 348725, t := 71611, hrt := by decide, hc1 := Block32512.hc1384383, hpExp := Block32512.hpExp384383, ht := by decide },
  { original := ⟨32583, by norm_num⟩, p := 384403, hp := Block32512.hp384403, r := 145499, t := 232700, hrt := by decide, hc1 := Block32512.hc1384403, hpExp := Block32512.hpExp384403, ht := by decide },
  { original := ⟨32584, by norm_num⟩, p := 384407, hp := Block32512.hp384407, r := 146158, t := 99251, hrt := by decide, hc1 := Block32512.hc1384407, hpExp := Block32512.hpExp384407, ht := by decide },
  { original := ⟨32585, by norm_num⟩, p := 384437, hp := Block32512.hp384437, r := 360658, t := 8803, hrt := by decide, hc1 := Block32512.hc1384437, hpExp := Block32512.hpExp384437, ht := by decide },
  { original := ⟨32586, by norm_num⟩, p := 384473, hp := Block32512.hp384473, r := 67733, t := 329216, hrt := by decide, hc1 := Block32512.hc1384473, hpExp := Block32512.hpExp384473, ht := by decide },
  { original := ⟨32587, by norm_num⟩, p := 384479, hp := Block32512.hp384479, r := 98715, t := 150486, hrt := by decide, hc1 := Block32512.hc1384479, hpExp := Block32512.hpExp384479, ht := by decide },
  { original := ⟨32588, by norm_num⟩, p := 384487, hp := Block32512.hp384487, r := 249362, t := 177291, hrt := by decide, hc1 := Block32512.hc1384487, hpExp := Block32512.hpExp384487, ht := by decide },
  { original := ⟨32589, by norm_num⟩, p := 384509, hp := Block32512.hp384509, r := 211581, t := 29268, hrt := by decide, hc1 := Block32512.hc1384509, hpExp := Block32512.hpExp384509, ht := by decide },
  { original := ⟨32590, by norm_num⟩, p := 384533, hp := Block32512.hp384533, r := 147394, t := 141595, hrt := by decide, hc1 := Block32512.hc1384533, hpExp := Block32512.hpExp384533, ht := by decide },
  { original := ⟨32591, by norm_num⟩, p := 384547, hp := Block32512.hp384547, r := 19363, t := 34657, hrt := by decide, hc1 := Block32512.hc1384547, hpExp := Block32512.hpExp384547, ht := by decide },
  { original := ⟨32592, by norm_num⟩, p := 384547, hp := Block32512.hp384547, r := 93580, t := 136146, hrt := by decide, hc1 := Block32512.hc1384547, hpExp := Block32512.hpExp384547, ht := by decide },
  { original := ⟨32593, by norm_num⟩, p := 384547, hp := Block32512.hp384547, r := 219802, t := 213744, hrt := by decide, hc1 := Block32512.hc1384547, hpExp := Block32512.hpExp384547, ht := by decide },
  { original := ⟨32594, by norm_num⟩, p := 384581, hp := Block32512.hp384581, r := 126803, t := 328553, hrt := by decide, hc1 := Block32512.hc1384581, hpExp := Block32512.hpExp384581, ht := by decide },
  { original := ⟨32595, by norm_num⟩, p := 384599, hp := Block32512.hp384599, r := 17902, t := 21387, hrt := by decide, hc1 := Block32512.hc1384599, hpExp := Block32512.hpExp384599, ht := by decide },
  { original := ⟨32596, by norm_num⟩, p := 384611, hp := Block32512.hp384611, r := 292060, t := 339228, hrt := by decide, hc1 := Block32512.hc1384611, hpExp := Block32512.hpExp384611, ht := by decide },
  { original := ⟨32597, by norm_num⟩, p := 384641, hp := Block32512.hp384641, r := 287195, t := 35954, hrt := by decide, hc1 := Block32512.hc1384641, hpExp := Block32512.hpExp384641, ht := by decide },
  { original := ⟨32598, by norm_num⟩, p := 384673, hp := Block32512.hp384673, r := 24632, t := 128162, hrt := by decide, hc1 := Block32512.hc1384673, hpExp := Block32512.hpExp384673, ht := by decide },
  { original := ⟨32599, by norm_num⟩, p := 384673, hp := Block32512.hp384673, r := 224998, t := 380411, hrt := by decide, hc1 := Block32512.hc1384673, hpExp := Block32512.hpExp384673, ht := by decide },
  { original := ⟨32600, by norm_num⟩, p := 384673, hp := Block32512.hp384673, r := 345655, t := 260773, hrt := by decide, hc1 := Block32512.hc1384673, hpExp := Block32512.hpExp384673, ht := by decide },
  { original := ⟨32601, by norm_num⟩, p := 384691, hp := Block32512.hp384691, r := 18666, t := 67551, hrt := by decide, hc1 := Block32512.hc1384691, hpExp := Block32512.hpExp384691, ht := by decide },
  { original := ⟨32602, by norm_num⟩, p := 384701, hp := Block32512.hp384701, r := 63318, t := 60374, hrt := by decide, hc1 := Block32512.hc1384701, hpExp := Block32512.hpExp384701, ht := by decide },
  { original := ⟨32603, by norm_num⟩, p := 384701, hp := Block32512.hp384701, r := 70272, t := 329278, hrt := by decide, hc1 := Block32512.hc1384701, hpExp := Block32512.hpExp384701, ht := by decide },
  { original := ⟨32604, by norm_num⟩, p := 384701, hp := Block32512.hp384701, r := 254663, t := 379750, hrt := by decide, hc1 := Block32512.hc1384701, hpExp := Block32512.hpExp384701, ht := by decide },
  { original := ⟨32605, by norm_num⟩, p := 384719, hp := Block32512.hp384719, r := 292656, t := 68598, hrt := by decide, hc1 := Block32512.hc1384719, hpExp := Block32512.hpExp384719, ht := by decide },
  { original := ⟨32606, by norm_num⟩, p := 384733, hp := Block32512.hp384733, r := 373691, t := 204087, hrt := by decide, hc1 := Block32512.hc1384733, hpExp := Block32512.hpExp384733, ht := by decide },
  { original := ⟨32607, by norm_num⟩, p := 384751, hp := Block32512.hp384751, r := 241502, t := 306494, hrt := by decide, hc1 := Block32512.hc1384751, hpExp := Block32512.hpExp384751, ht := by decide },
  { original := ⟨32608, by norm_num⟩, p := 384779, hp := Block32512.hp384779, r := 249998, t := 381565, hrt := by decide, hc1 := Block32512.hc1384779, hpExp := Block32512.hpExp384779, ht := by decide },
  { original := ⟨32609, by norm_num⟩, p := 384821, hp := Block32512.hp384821, r := 178076, t := 321719, hrt := by decide, hc1 := Block32512.hc1384821, hpExp := Block32512.hpExp384821, ht := by decide },
  { original := ⟨32610, by norm_num⟩, p := 384827, hp := Block32512.hp384827, r := 187437, t := 324942, hrt := by decide, hc1 := Block32512.hc1384827, hpExp := Block32512.hpExp384827, ht := by decide },
  { original := ⟨32611, by norm_num⟩, p := 384847, hp := Block32512.hp384847, r := 73717, t := 326004, hrt := by decide, hc1 := Block32512.hc1384847, hpExp := Block32512.hpExp384847, ht := by decide },
  { original := ⟨32612, by norm_num⟩, p := 384851, hp := Block32512.hp384851, r := 270345, t := 61743, hrt := by decide, hc1 := Block32512.hc1384851, hpExp := Block32512.hpExp384851, ht := by decide },
  { original := ⟨32613, by norm_num⟩, p := 384889, hp := Block32512.hp384889, r := 304521, t := 176337, hrt := by decide, hc1 := Block32512.hc1384889, hpExp := Block32512.hpExp384889, ht := by decide },
  { original := ⟨32614, by norm_num⟩, p := 384907, hp := Block32512.hp384907, r := 115173, t := 29322, hrt := by decide, hc1 := Block32512.hc1384907, hpExp := Block32512.hpExp384907, ht := by decide },
  { original := ⟨32615, by norm_num⟩, p := 384913, hp := Block32512.hp384913, r := 150227, t := 366975, hrt := by decide, hc1 := Block32512.hc1384913, hpExp := Block32512.hpExp384913, ht := by decide },
  { original := ⟨32616, by norm_num⟩, p := 384913, hp := Block32512.hp384913, r := 181556, t := 178970, hrt := by decide, hc1 := Block32512.hc1384913, hpExp := Block32512.hpExp384913, ht := by decide },
  { original := ⟨32617, by norm_num⟩, p := 384913, hp := Block32512.hp384913, r := 202301, t := 223881, hrt := by decide, hc1 := Block32512.hc1384913, hpExp := Block32512.hpExp384913, ht := by decide },
  { original := ⟨32618, by norm_num⟩, p := 385001, hp := Block32512.hp385001, r := 27494, t := 297617, hrt := by decide, hc1 := Block32512.hc1385001, hpExp := Block32512.hpExp385001, ht := by decide },
  { original := ⟨32619, by norm_num⟩, p := 385013, hp := Block32512.hp385013, r := 250122, t := 156960, hrt := by decide, hc1 := Block32512.hc1385013, hpExp := Block32512.hpExp385013, ht := by decide },
  { original := ⟨32620, by norm_num⟩, p := 385039, hp := Block32512.hp385039, r := 14072, t := 43438, hrt := by decide, hc1 := Block32512.hc1385039, hpExp := Block32512.hpExp385039, ht := by decide },
  { original := ⟨32621, by norm_num⟩, p := 385039, hp := Block32512.hp385039, r := 22194, t := 275740, hrt := by decide, hc1 := Block32512.hc1385039, hpExp := Block32512.hpExp385039, ht := by decide },
  { original := ⟨32622, by norm_num⟩, p := 385039, hp := Block32512.hp385039, r := 300936, t := 65861, hrt := by decide, hc1 := Block32512.hc1385039, hpExp := Block32512.hpExp385039, ht := by decide },
  { original := ⟨32623, by norm_num⟩, p := 385057, hp := Block32512.hp385057, r := 131085, t := 228988, hrt := by decide, hc1 := Block32512.hc1385057, hpExp := Block32512.hpExp385057, ht := by decide },
  { original := ⟨32624, by norm_num⟩, p := 385069, hp := Block32512.hp385069, r := 29245, t := 16109, hrt := by decide, hc1 := Block32512.hc1385069, hpExp := Block32512.hpExp385069, ht := by decide },
  { original := ⟨32625, by norm_num⟩, p := 385069, hp := Block32512.hp385069, r := 192429, t := 185431, hrt := by decide, hc1 := Block32512.hc1385069, hpExp := Block32512.hpExp385069, ht := by decide },
  { original := ⟨32626, by norm_num⟩, p := 385069, hp := Block32512.hp385069, r := 373190, t := 183529, hrt := by decide, hc1 := Block32512.hc1385069, hpExp := Block32512.hpExp385069, ht := by decide },
  { original := ⟨32627, by norm_num⟩, p := 385079, hp := Block32512.hp385079, r := 250057, t := 186338, hrt := by decide, hc1 := Block32512.hc1385079, hpExp := Block32512.hpExp385079, ht := by decide },
  { original := ⟨32628, by norm_num⟩, p := 385079, hp := Block32512.hp385079, r := 341289, t := 48137, hrt := by decide, hc1 := Block32512.hc1385079, hpExp := Block32512.hpExp385079, ht := by decide },
  { original := ⟨32629, by norm_num⟩, p := 385079, hp := Block32512.hp385079, r := 377539, t := 150604, hrt := by decide, hc1 := Block32512.hc1385079, hpExp := Block32512.hpExp385079, ht := by decide },
  { original := ⟨32630, by norm_num⟩, p := 385109, hp := Block32512.hp385109, r := 333187, t := 14403, hrt := by decide, hc1 := Block32512.hc1385109, hpExp := Block32512.hpExp385109, ht := by decide },
  { original := ⟨32631, by norm_num⟩, p := 385129, hp := Block32512.hp385129, r := 97682, t := 380360, hrt := by decide, hc1 := Block32512.hc1385129, hpExp := Block32512.hpExp385129, ht := by decide },
  { original := ⟨32632, by norm_num⟩, p := 385141, hp := Block32512.hp385141, r := 147640, t := 377435, hrt := by decide, hc1 := Block32512.hc1385141, hpExp := Block32512.hpExp385141, ht := by decide },
  { original := ⟨32633, by norm_num⟩, p := 385153, hp := Block32512.hp385153, r := 188257, t := 350803, hrt := by decide, hc1 := Block32512.hc1385153, hpExp := Block32512.hpExp385153, ht := by decide },
  { original := ⟨32634, by norm_num⟩, p := 385153, hp := Block32512.hp385153, r := 198968, t := 199736, hrt := by decide, hc1 := Block32512.hc1385153, hpExp := Block32512.hpExp385153, ht := by decide },
  { original := ⟨32635, by norm_num⟩, p := 385153, hp := Block32512.hp385153, r := 304583, t := 219767, hrt := by decide, hc1 := Block32512.hc1385153, hpExp := Block32512.hpExp385153, ht := by decide },
  { original := ⟨32636, by norm_num⟩, p := 385159, hp := Block32512.hp385159, r := 261169, t := 55706, hrt := by decide, hc1 := Block32512.hc1385159, hpExp := Block32512.hpExp385159, ht := by decide },
  { original := ⟨32637, by norm_num⟩, p := 385159, hp := Block32512.hp385159, r := 302110, t := 270673, hrt := by decide, hc1 := Block32512.hc1385159, hpExp := Block32512.hpExp385159, ht := by decide },
  { original := ⟨32638, by norm_num⟩, p := 385159, hp := Block32512.hp385159, r := 322687, t := 58780, hrt := by decide, hc1 := Block32512.hc1385159, hpExp := Block32512.hpExp385159, ht := by decide },
  { original := ⟨32639, by norm_num⟩, p := 385199, hp := Block32512.hp385199, r := 110328, t := 112163, hrt := by decide, hc1 := Block32512.hc1385199, hpExp := Block32512.hpExp385199, ht := by decide },
  { original := ⟨32640, by norm_num⟩, p := 385223, hp := Block32512.hp385223, r := 248594, t := 45683, hrt := by decide, hc1 := Block32512.hc1385223, hpExp := Block32512.hpExp385223, ht := by decide },
  { original := ⟨32641, by norm_num⟩, p := 385267, hp := Block32512.hp385267, r := 233327, t := 325261, hrt := by decide, hc1 := Block32512.hc1385267, hpExp := Block32512.hpExp385267, ht := by decide },
  { original := ⟨32642, by norm_num⟩, p := 385279, hp := Block32512.hp385279, r := 20407, t := 249846, hrt := by decide, hc1 := Block32512.hc1385279, hpExp := Block32512.hpExp385279, ht := by decide },
  { original := ⟨32643, by norm_num⟩, p := 385279, hp := Block32512.hp385279, r := 52181, t := 83354, hrt := by decide, hc1 := Block32512.hc1385279, hpExp := Block32512.hpExp385279, ht := by decide },
  { original := ⟨32644, by norm_num⟩, p := 385279, hp := Block32512.hp385279, r := 193057, t := 52079, hrt := by decide, hc1 := Block32512.hc1385279, hpExp := Block32512.hpExp385279, ht := by decide },
  { original := ⟨32645, by norm_num⟩, p := 385321, hp := Block32512.hp385321, r := 345230, t := 32392, hrt := by decide, hc1 := Block32512.hc1385321, hpExp := Block32512.hpExp385321, ht := by decide },
  { original := ⟨32646, by norm_num⟩, p := 385351, hp := Block32512.hp385351, r := 194097, t := 285166, hrt := by decide, hc1 := Block32512.hc1385351, hpExp := Block32512.hpExp385351, ht := by decide },
  { original := ⟨32647, by norm_num⟩, p := 385379, hp := Block32512.hp385379, r := 140809, t := 165868, hrt := by decide, hc1 := Block32512.hc1385379, hpExp := Block32512.hpExp385379, ht := by decide },
  { original := ⟨32648, by norm_num⟩, p := 385391, hp := Block32512.hp385391, r := 10485, t := 349178, hrt := by decide, hc1 := Block32512.hc1385391, hpExp := Block32512.hpExp385391, ht := by decide },
  { original := ⟨32649, by norm_num⟩, p := 385393, hp := Block32512.hp385393, r := 221893, t := 189300, hrt := by decide, hc1 := Block32512.hc1385393, hpExp := Block32512.hpExp385393, ht := by decide },
  { original := ⟨32650, by norm_num⟩, p := 385397, hp := Block32512.hp385397, r := 263573, t := 336509, hrt := by decide, hc1 := Block32512.hc1385397, hpExp := Block32512.hpExp385397, ht := by decide },
  { original := ⟨32651, by norm_num⟩, p := 385417, hp := Block32512.hp385417, r := 28092, t := 323821, hrt := by decide, hc1 := Block32512.hc1385417, hpExp := Block32512.hpExp385417, ht := by decide },
  { original := ⟨32652, by norm_num⟩, p := 385433, hp := Block32512.hp385433, r := 45085, t := 213329, hrt := by decide, hc1 := Block32512.hc1385433, hpExp := Block32512.hpExp385433, ht := by decide },
  { original := ⟨32653, by norm_num⟩, p := 385433, hp := Block32512.hp385433, r := 67758, t := 379659, hrt := by decide, hc1 := Block32512.hc1385433, hpExp := Block32512.hpExp385433, ht := by decide },
  { original := ⟨32654, by norm_num⟩, p := 385433, hp := Block32512.hp385433, r := 180149, t := 177878, hrt := by decide, hc1 := Block32512.hc1385433, hpExp := Block32512.hpExp385433, ht := by decide },
  { original := ⟨32655, by norm_num⟩, p := 385481, hp := Block32512.hp385481, r := 237676, t := 296762, hrt := by decide, hc1 := Block32512.hc1385481, hpExp := Block32512.hpExp385481, ht := by decide },
  { original := ⟨32656, by norm_num⟩, p := 385501, hp := Block32512.hp385501, r := 164357, t := 300521, hrt := by decide, hc1 := Block32512.hc1385501, hpExp := Block32512.hpExp385501, ht := by decide },
  { original := ⟨32657, by norm_num⟩, p := 385537, hp := Block32512.hp385537, r := 215125, t := 83660, hrt := by decide, hc1 := Block32512.hc1385537, hpExp := Block32512.hpExp385537, ht := by decide },
  { original := ⟨32658, by norm_num⟩, p := 385573, hp := Block32512.hp385573, r := 260069, t := 301784, hrt := by decide, hc1 := Block32512.hc1385573, hpExp := Block32512.hpExp385573, ht := by decide },
  { original := ⟨32659, by norm_num⟩, p := 385579, hp := Block32512.hp385579, r := 202174, t := 50525, hrt := by decide, hc1 := Block32512.hc1385579, hpExp := Block32512.hpExp385579, ht := by decide },
  { original := ⟨32660, by norm_num⟩, p := 385589, hp := Block32512.hp385589, r := 193588, t := 270751, hrt := by decide, hc1 := Block32512.hc1385589, hpExp := Block32512.hpExp385589, ht := by decide },
  { original := ⟨32661, by norm_num⟩, p := 385591, hp := Block32512.hp385591, r := 96928, t := 354081, hrt := by decide, hc1 := Block32512.hc1385591, hpExp := Block32512.hpExp385591, ht := by decide },
  { original := ⟨32662, by norm_num⟩, p := 385597, hp := Block32512.hp385597, r := 13785, t := 319512, hrt := by decide, hc1 := Block32512.hc1385597, hpExp := Block32512.hpExp385597, ht := by decide },
  { original := ⟨32663, by norm_num⟩, p := 385621, hp := Block32512.hp385621, r := 49138, t := 100054, hrt := by decide, hc1 := Block32512.hc1385621, hpExp := Block32512.hpExp385621, ht := by decide },
  { original := ⟨32664, by norm_num⟩, p := 385621, hp := Block32512.hp385621, r := 200911, t := 125824, hrt := by decide, hc1 := Block32512.hc1385621, hpExp := Block32512.hpExp385621, ht := by decide },
  { original := ⟨32665, by norm_num⟩, p := 385621, hp := Block32512.hp385621, r := 271883, t := 159743, hrt := by decide, hc1 := Block32512.hc1385621, hpExp := Block32512.hpExp385621, ht := by decide },
  { original := ⟨32666, by norm_num⟩, p := 385639, hp := Block32512.hp385639, r := 328502, t := 57546, hrt := by decide, hc1 := Block32512.hc1385639, hpExp := Block32512.hpExp385639, ht := by decide },
  { original := ⟨32667, by norm_num⟩, p := 385657, hp := Block32512.hp385657, r := 196263, t := 186378, hrt := by decide, hc1 := Block32512.hc1385657, hpExp := Block32512.hpExp385657, ht := by decide },
  { original := ⟨32668, by norm_num⟩, p := 385657, hp := Block32512.hp385657, r := 217959, t := 336271, hrt := by decide, hc1 := Block32512.hc1385657, hpExp := Block32512.hpExp385657, ht := by decide },
  { original := ⟨32669, by norm_num⟩, p := 385657, hp := Block32512.hp385657, r := 360462, t := 248665, hrt := by decide, hc1 := Block32512.hc1385657, hpExp := Block32512.hpExp385657, ht := by decide },
  { original := ⟨32670, by norm_num⟩, p := 385661, hp := Block32512.hp385661, r := 81859, t := 28439, hrt := by decide, hc1 := Block32512.hc1385661, hpExp := Block32512.hpExp385661, ht := by decide },
  { original := ⟨32671, by norm_num⟩, p := 385661, hp := Block32512.hp385661, r := 105325, t := 234912, hrt := by decide, hc1 := Block32512.hc1385661, hpExp := Block32512.hpExp385661, ht := by decide },
  { original := ⟨32672, by norm_num⟩, p := 385661, hp := Block32512.hp385661, r := 281741, t := 122310, hrt := by decide, hc1 := Block32512.hc1385661, hpExp := Block32512.hpExp385661, ht := by decide },
  { original := ⟨32673, by norm_num⟩, p := 385663, hp := Block32512.hp385663, r := 277286, t := 49416, hrt := by decide, hc1 := Block32512.hc1385663, hpExp := Block32512.hpExp385663, ht := by decide },
  { original := ⟨32674, by norm_num⟩, p := 385709, hp := Block32512.hp385709, r := 251217, t := 343655, hrt := by decide, hc1 := Block32512.hc1385709, hpExp := Block32512.hpExp385709, ht := by decide },
  { original := ⟨32675, by norm_num⟩, p := 385771, hp := Block32512.hp385771, r := 197846, t := 256565, hrt := by decide, hc1 := Block32512.hc1385771, hpExp := Block32512.hpExp385771, ht := by decide },
  { original := ⟨32676, by norm_num⟩, p := 385783, hp := Block32512.hp385783, r := 59112, t := 379615, hrt := by decide, hc1 := Block32512.hc1385783, hpExp := Block32512.hpExp385783, ht := by decide },
  { original := ⟨32677, by norm_num⟩, p := 385793, hp := Block32512.hp385793, r := 262445, t := 191325, hrt := by decide, hc1 := Block32512.hc1385793, hpExp := Block32512.hpExp385793, ht := by decide },
  { original := ⟨32678, by norm_num⟩, p := 385811, hp := Block32512.hp385811, r := 133575, t := 126648, hrt := by decide, hc1 := Block32512.hc1385811, hpExp := Block32512.hpExp385811, ht := by decide },
  { original := ⟨32679, by norm_num⟩, p := 385817, hp := Block32512.hp385817, r := 17864, t := 308579, hrt := by decide, hc1 := Block32512.hc1385817, hpExp := Block32512.hpExp385817, ht := by decide },
  { original := ⟨32680, by norm_num⟩, p := 385831, hp := Block32512.hp385831, r := 349851, t := 32300, hrt := by decide, hc1 := Block32512.hc1385831, hpExp := Block32512.hpExp385831, ht := by decide },
  { original := ⟨32681, by norm_num⟩, p := 385837, hp := Block32512.hp385837, r := 62601, t := 151045, hrt := by decide, hc1 := Block32512.hc1385837, hpExp := Block32512.hpExp385837, ht := by decide },
  { original := ⟨32682, by norm_num⟩, p := 385837, hp := Block32512.hp385837, r := 158394, t := 176965, hrt := by decide, hc1 := Block32512.hc1385837, hpExp := Block32512.hpExp385837, ht := by decide },
  { original := ⟨32683, by norm_num⟩, p := 385837, hp := Block32512.hp385837, r := 226023, t := 57827, hrt := by decide, hc1 := Block32512.hc1385837, hpExp := Block32512.hpExp385837, ht := by decide },
  { original := ⟨32684, by norm_num⟩, p := 385843, hp := Block32512.hp385843, r := 164941, t := 227526, hrt := by decide, hc1 := Block32512.hc1385843, hpExp := Block32512.hpExp385843, ht := by decide },
  { original := ⟨32685, by norm_num⟩, p := 385859, hp := Block32512.hp385859, r := 41350, t := 370363, hrt := by decide, hc1 := Block32512.hc1385859, hpExp := Block32512.hpExp385859, ht := by decide },
  { original := ⟨32686, by norm_num⟩, p := 385859, hp := Block32512.hp385859, r := 114391, t := 311446, hrt := by decide, hc1 := Block32512.hc1385859, hpExp := Block32512.hpExp385859, ht := by decide },
  { original := ⟨32687, by norm_num⟩, p := 385859, hp := Block32512.hp385859, r := 275493, t := 89909, hrt := by decide, hc1 := Block32512.hc1385859, hpExp := Block32512.hpExp385859, ht := by decide },
  { original := ⟨32688, by norm_num⟩, p := 385901, hp := Block32512.hp385901, r := 173613, t := 247073, hrt := by decide, hc1 := Block32512.hc1385901, hpExp := Block32512.hpExp385901, ht := by decide },
  { original := ⟨32689, by norm_num⟩, p := 385907, hp := Block32512.hp385907, r := 47235, t := 127826, hrt := by decide, hc1 := Block32512.hc1385907, hpExp := Block32512.hpExp385907, ht := by decide },
  { original := ⟨32690, by norm_num⟩, p := 385939, hp := Block32512.hp385939, r := 113006, t := 316752, hrt := by decide, hc1 := Block32512.hc1385939, hpExp := Block32512.hpExp385939, ht := by decide },
  { original := ⟨32691, by norm_num⟩, p := 385943, hp := Block32512.hp385943, r := 295901, t := 245311, hrt := by decide, hc1 := Block32512.hc1385943, hpExp := Block32512.hpExp385943, ht := by decide },
  { original := ⟨32692, by norm_num⟩, p := 385967, hp := Block32512.hp385967, r := 188467, t := 296967, hrt := by decide, hc1 := Block32512.hc1385967, hpExp := Block32512.hpExp385967, ht := by decide },
  { original := ⟨32693, by norm_num⟩, p := 385991, hp := Block32512.hp385991, r := 100276, t := 245867, hrt := by decide, hc1 := Block32512.hc1385991, hpExp := Block32512.hpExp385991, ht := by decide },
  { original := ⟨32694, by norm_num⟩, p := 385991, hp := Block32512.hp385991, r := 273979, t := 109229, hrt := by decide, hc1 := Block32512.hc1385991, hpExp := Block32512.hpExp385991, ht := by decide },
  { original := ⟨32695, by norm_num⟩, p := 385991, hp := Block32512.hp385991, r := 324629, t := 30895, hrt := by decide, hc1 := Block32512.hc1385991, hpExp := Block32512.hpExp385991, ht := by decide },
  { original := ⟨32696, by norm_num⟩, p := 386039, hp := Block32512.hp386039, r := 83656, t := 321913, hrt := by decide, hc1 := Block32512.hc1386039, hpExp := Block32512.hpExp386039, ht := by decide },
  { original := ⟨32697, by norm_num⟩, p := 386039, hp := Block32512.hp386039, r := 123925, t := 370293, hrt := by decide, hc1 := Block32512.hc1386039, hpExp := Block32512.hpExp386039, ht := by decide },
  { original := ⟨32698, by norm_num⟩, p := 386039, hp := Block32512.hp386039, r := 240712, t := 79872, hrt := by decide, hc1 := Block32512.hc1386039, hpExp := Block32512.hpExp386039, ht := by decide },
  { original := ⟨32699, by norm_num⟩, p := 386041, hp := Block32512.hp386041, r := 9, t := 14569, hrt := by decide, hc1 := Block32512.hc1386041, hpExp := Block32512.hpExp386041, ht := by decide },
  { original := ⟨32700, by norm_num⟩, p := 386041, hp := Block32512.hp386041, r := 80605, t := 110872, hrt := by decide, hc1 := Block32512.hc1386041, hpExp := Block32512.hpExp386041, ht := by decide },
  { original := ⟨32701, by norm_num⟩, p := 386041, hp := Block32512.hp386041, r := 288153, t := 260600, hrt := by decide, hc1 := Block32512.hc1386041, hpExp := Block32512.hpExp386041, ht := by decide },
  { original := ⟨32702, by norm_num⟩, p := 386047, hp := Block32512.hp386047, r := 142884, t := 10398, hrt := by decide, hc1 := Block32512.hc1386047, hpExp := Block32512.hpExp386047, ht := by decide },
  { original := ⟨32703, by norm_num⟩, p := 386051, hp := Block32512.hp386051, r := 174851, t := 54190, hrt := by decide, hc1 := Block32512.hc1386051, hpExp := Block32512.hpExp386051, ht := by decide },
  { original := ⟨32704, by norm_num⟩, p := 386083, hp := Block32512.hp386083, r := 170116, t := 231469, hrt := by decide, hc1 := Block32512.hc1386083, hpExp := Block32512.hpExp386083, ht := by decide },
  { original := ⟨32705, by norm_num⟩, p := 386117, hp := Block32512.hp386117, r := 228969, t := 242953, hrt := by decide, hc1 := Block32512.hc1386117, hpExp := Block32512.hpExp386117, ht := by decide },
  { original := ⟨32706, by norm_num⟩, p := 386119, hp := Block32512.hp386119, r := 14990, t := 351040, hrt := by decide, hc1 := Block32512.hc1386119, hpExp := Block32512.hpExp386119, ht := by decide },
  { original := ⟨32707, by norm_num⟩, p := 386119, hp := Block32512.hp386119, r := 59667, t := 70669, hrt := by decide, hc1 := Block32512.hc1386119, hpExp := Block32512.hpExp386119, ht := by decide },
  { original := ⟨32708, by norm_num⟩, p := 386119, hp := Block32512.hp386119, r := 101679, t := 350529, hrt := by decide, hc1 := Block32512.hc1386119, hpExp := Block32512.hpExp386119, ht := by decide },
  { original := ⟨32709, by norm_num⟩, p := 386149, hp := Block32512.hp386149, r := 49671, t := 239842, hrt := by decide, hc1 := Block32512.hc1386149, hpExp := Block32512.hpExp386149, ht := by decide },
  { original := ⟨32710, by norm_num⟩, p := 386153, hp := Block32512.hp386153, r := 293891, t := 102896, hrt := by decide, hc1 := Block32512.hc1386153, hpExp := Block32512.hpExp386153, ht := by decide },
  { original := ⟨32711, by norm_num⟩, p := 386159, hp := Block32512.hp386159, r := 30875, t := 257905, hrt := by decide, hc1 := Block32512.hc1386159, hpExp := Block32512.hpExp386159, ht := by decide },
  { original := ⟨32712, by norm_num⟩, p := 386161, hp := Block32512.hp386161, r := 327936, t := 190467, hrt := by decide, hc1 := Block32512.hc1386161, hpExp := Block32512.hpExp386161, ht := by decide },
  { original := ⟨32713, by norm_num⟩, p := 386173, hp := Block32512.hp386173, r := 302899, t := 72751, hrt := by decide, hc1 := Block32512.hc1386173, hpExp := Block32512.hpExp386173, ht := by decide },
  { original := ⟨32714, by norm_num⟩, p := 386237, hp := Block32512.hp386237, r := 103136, t := 255170, hrt := by decide, hc1 := Block32512.hc1386237, hpExp := Block32512.hpExp386237, ht := by decide },
  { original := ⟨32715, by norm_num⟩, p := 386237, hp := Block32512.hp386237, r := 123880, t := 246851, hrt := by decide, hc1 := Block32512.hc1386237, hpExp := Block32512.hpExp386237, ht := by decide },
  { original := ⟨32716, by norm_num⟩, p := 386237, hp := Block32512.hp386237, r := 342668, t := 270453, hrt := by decide, hc1 := Block32512.hc1386237, hpExp := Block32512.hpExp386237, ht := by decide },
  { original := ⟨32717, by norm_num⟩, p := 386249, hp := Block32512.hp386249, r := 228100, t := 204788, hrt := by decide, hc1 := Block32512.hc1386249, hpExp := Block32512.hpExp386249, ht := by decide },
  { original := ⟨32718, by norm_num⟩, p := 386263, hp := Block32512.hp386263, r := 344866, t := 278796, hrt := by decide, hc1 := Block32512.hc1386263, hpExp := Block32512.hpExp386263, ht := by decide },
  { original := ⟨32719, by norm_num⟩, p := 386297, hp := Block32512.hp386297, r := 42538, t := 280573, hrt := by decide, hc1 := Block32512.hc1386297, hpExp := Block32512.hpExp386297, ht := by decide },
  { original := ⟨32720, by norm_num⟩, p := 386299, hp := Block32512.hp386299, r := 18480, t := 262226, hrt := by decide, hc1 := Block32512.hc1386299, hpExp := Block32512.hpExp386299, ht := by decide },
  { original := ⟨32721, by norm_num⟩, p := 386299, hp := Block32512.hp386299, r := 216164, t := 324783, hrt := by decide, hc1 := Block32512.hc1386299, hpExp := Block32512.hpExp386299, ht := by decide },
  { original := ⟨32722, by norm_num⟩, p := 386299, hp := Block32512.hp386299, r := 327799, t := 185589, hrt := by decide, hc1 := Block32512.hc1386299, hpExp := Block32512.hpExp386299, ht := by decide },
  { original := ⟨32723, by norm_num⟩, p := 386333, hp := Block32512.hp386333, r := 180912, t := 255590, hrt := by decide, hc1 := Block32512.hc1386333, hpExp := Block32512.hpExp386333, ht := by decide },
  { original := ⟨32724, by norm_num⟩, p := 386333, hp := Block32512.hp386333, r := 320891, t := 40580, hrt := by decide, hc1 := Block32512.hc1386333, hpExp := Block32512.hpExp386333, ht := by decide },
  { original := ⟨32725, by norm_num⟩, p := 386333, hp := Block32512.hp386333, r := 385583, t := 90163, hrt := by decide, hc1 := Block32512.hc1386333, hpExp := Block32512.hpExp386333, ht := by decide },
  { original := ⟨32726, by norm_num⟩, p := 386339, hp := Block32512.hp386339, r := 245223, t := 184145, hrt := by decide, hc1 := Block32512.hc1386339, hpExp := Block32512.hpExp386339, ht := by decide },
  { original := ⟨32727, by norm_num⟩, p := 386339, hp := Block32512.hp386339, r := 247384, t := 177087, hrt := by decide, hc1 := Block32512.hc1386339, hpExp := Block32512.hpExp386339, ht := by decide },
  { original := ⟨32728, by norm_num⟩, p := 386339, hp := Block32512.hp386339, r := 380293, t := 25107, hrt := by decide, hc1 := Block32512.hc1386339, hpExp := Block32512.hpExp386339, ht := by decide },
  { original := ⟨32729, by norm_num⟩, p := 386363, hp := Block32512.hp386363, r := 130503, t := 261947, hrt := by decide, hc1 := Block32512.hc1386363, hpExp := Block32512.hpExp386363, ht := by decide },
  { original := ⟨32730, by norm_num⟩, p := 386381, hp := Block32512.hp386381, r := 168666, t := 306913, hrt := by decide, hc1 := Block32512.hc1386381, hpExp := Block32512.hpExp386381, ht := by decide },
  { original := ⟨32731, by norm_num⟩, p := 386383, hp := Block32512.hp386383, r := 183984, t := 59718, hrt := by decide, hc1 := Block32512.hc1386383, hpExp := Block32512.hpExp386383, ht := by decide },
  { original := ⟨32732, by norm_num⟩, p := 386383, hp := Block32512.hp386383, r := 311548, t := 9474, hrt := by decide, hc1 := Block32512.hc1386383, hpExp := Block32512.hpExp386383, ht := by decide },
  { original := ⟨32733, by norm_num⟩, p := 386383, hp := Block32512.hp386383, r := 324033, t := 317191, hrt := by decide, hc1 := Block32512.hc1386383, hpExp := Block32512.hpExp386383, ht := by decide },
  { original := ⟨32734, by norm_num⟩, p := 386401, hp := Block32512.hp386401, r := 62068, t := 318370, hrt := by decide, hc1 := Block32512.hc1386401, hpExp := Block32512.hpExp386401, ht := by decide },
  { original := ⟨32735, by norm_num⟩, p := 386411, hp := Block32512.hp386411, r := 244966, t := 2282, hrt := by decide, hc1 := Block32512.hc1386411, hpExp := Block32512.hpExp386411, ht := by decide },
  { original := ⟨32736, by norm_num⟩, p := 386429, hp := Block32512.hp386429, r := 312582, t := 148955, hrt := by decide, hc1 := Block32512.hc1386429, hpExp := Block32512.hpExp386429, ht := by decide },
  { original := ⟨32737, by norm_num⟩, p := 386431, hp := Block32512.hp386431, r := 53136, t := 3460, hrt := by decide, hc1 := Block32512.hc1386431, hpExp := Block32512.hpExp386431, ht := by decide },
  { original := ⟨32738, by norm_num⟩, p := 386431, hp := Block32512.hp386431, r := 237365, t := 276422, hrt := by decide, hc1 := Block32512.hc1386431, hpExp := Block32512.hpExp386431, ht := by decide },
  { original := ⟨32739, by norm_num⟩, p := 386431, hp := Block32512.hp386431, r := 366288, t := 106549, hrt := by decide, hc1 := Block32512.hc1386431, hpExp := Block32512.hpExp386431, ht := by decide },
  { original := ⟨32740, by norm_num⟩, p := 386437, hp := Block32512.hp386437, r := 151052, t := 230895, hrt := by decide, hc1 := Block32512.hc1386437, hpExp := Block32512.hpExp386437, ht := by decide },
  { original := ⟨32741, by norm_num⟩, p := 386489, hp := Block32512.hp386489, r := 18377, t := 44839, hrt := by decide, hc1 := Block32512.hc1386489, hpExp := Block32512.hpExp386489, ht := by decide },
  { original := ⟨32742, by norm_num⟩, p := 386489, hp := Block32512.hp386489, r := 49833, t := 88013, hrt := by decide, hc1 := Block32512.hc1386489, hpExp := Block32512.hpExp386489, ht := by decide },
  { original := ⟨32743, by norm_num⟩, p := 386489, hp := Block32512.hp386489, r := 308471, t := 253637, hrt := by decide, hc1 := Block32512.hc1386489, hpExp := Block32512.hpExp386489, ht := by decide },
  { original := ⟨32744, by norm_num⟩, p := 386501, hp := Block32512.hp386501, r := 159485, t := 144887, hrt := by decide, hc1 := Block32512.hc1386501, hpExp := Block32512.hpExp386501, ht := by decide },
  { original := ⟨32745, by norm_num⟩, p := 386521, hp := Block32512.hp386521, r := 345599, t := 159573, hrt := by decide, hc1 := Block32512.hc1386521, hpExp := Block32512.hpExp386521, ht := by decide },
  { original := ⟨32746, by norm_num⟩, p := 386543, hp := Block32512.hp386543, r := 242690, t := 282288, hrt := by decide, hc1 := Block32512.hc1386543, hpExp := Block32512.hpExp386543, ht := by decide },
  { original := ⟨32747, by norm_num⟩, p := 386569, hp := Block32512.hp386569, r := 160238, t := 117295, hrt := by decide, hc1 := Block32512.hc1386569, hpExp := Block32512.hpExp386569, ht := by decide },
  { original := ⟨32748, by norm_num⟩, p := 386587, hp := Block32512.hp386587, r := 251408, t := 4043, hrt := by decide, hc1 := Block32512.hc1386587, hpExp := Block32512.hpExp386587, ht := by decide },
  { original := ⟨32749, by norm_num⟩, p := 386621, hp := Block32512.hp386621, r := 381850, t := 191727, hrt := by decide, hc1 := Block32512.hc1386621, hpExp := Block32512.hpExp386621, ht := by decide },
  { original := ⟨32750, by norm_num⟩, p := 386629, hp := Block32512.hp386629, r := 126518, t := 375448, hrt := by decide, hc1 := Block32512.hc1386629, hpExp := Block32512.hpExp386629, ht := by decide },
  { original := ⟨32751, by norm_num⟩, p := 386641, hp := Block32512.hp386641, r := 361361, t := 341688, hrt := by decide, hc1 := Block32512.hc1386641, hpExp := Block32512.hpExp386641, ht := by decide },
  { original := ⟨32752, by norm_num⟩, p := 386647, hp := Block32512.hp386647, r := 382038, t := 193527, hrt := by decide, hc1 := Block32512.hc1386647, hpExp := Block32512.hpExp386647, ht := by decide },
  { original := ⟨32753, by norm_num⟩, p := 386651, hp := Block32512.hp386651, r := 11670, t := 250279, hrt := by decide, hc1 := Block32512.hc1386651, hpExp := Block32512.hpExp386651, ht := by decide },
  { original := ⟨32754, by norm_num⟩, p := 386651, hp := Block32512.hp386651, r := 128670, t := 84728, hrt := by decide, hc1 := Block32512.hc1386651, hpExp := Block32512.hpExp386651, ht := by decide },
  { original := ⟨32755, by norm_num⟩, p := 386651, hp := Block32512.hp386651, r := 377674, t := 51644, hrt := by decide, hc1 := Block32512.hc1386651, hpExp := Block32512.hpExp386651, ht := by decide },
  { original := ⟨32756, by norm_num⟩, p := 386693, hp := Block32512.hp386693, r := 162606, t := 364730, hrt := by decide, hc1 := Block32512.hc1386693, hpExp := Block32512.hpExp386693, ht := by decide },
  { original := ⟨32757, by norm_num⟩, p := 386693, hp := Block32512.hp386693, r := 299405, t := 39569, hrt := by decide, hc1 := Block32512.hc1386693, hpExp := Block32512.hpExp386693, ht := by decide },
  { original := ⟨32758, by norm_num⟩, p := 386693, hp := Block32512.hp386693, r := 384662, t := 369087, hrt := by decide, hc1 := Block32512.hc1386693, hpExp := Block32512.hpExp386693, ht := by decide },
  { original := ⟨32759, by norm_num⟩, p := 386713, hp := Block32512.hp386713, r := 241653, t := 76563, hrt := by decide, hc1 := Block32512.hc1386713, hpExp := Block32512.hpExp386713, ht := by decide },
  { original := ⟨32760, by norm_num⟩, p := 386719, hp := Block32512.hp386719, r := 331660, t := 164774, hrt := by decide, hc1 := Block32512.hc1386719, hpExp := Block32512.hpExp386719, ht := by decide },
  { original := ⟨32761, by norm_num⟩, p := 386731, hp := Block32512.hp386731, r := 249700, t := 202422, hrt := by decide, hc1 := Block32512.hc1386731, hpExp := Block32512.hpExp386731, ht := by decide },
  { original := ⟨32762, by norm_num⟩, p := 386747, hp := Block32512.hp386747, r := 219775, t := 74228, hrt := by decide, hc1 := Block32512.hc1386747, hpExp := Block32512.hpExp386747, ht := by decide },
  { original := ⟨32763, by norm_num⟩, p := 386777, hp := Block32512.hp386777, r := 358775, t := 282629, hrt := by decide, hc1 := Block32512.hc1386777, hpExp := Block32512.hpExp386777, ht := by decide },
  { original := ⟨32764, by norm_num⟩, p := 386851, hp := Block32512.hp386851, r := 1946, t := 273189, hrt := by decide, hc1 := Block32512.hc1386851, hpExp := Block32512.hpExp386851, ht := by decide },
  { original := ⟨32765, by norm_num⟩, p := 386851, hp := Block32512.hp386851, r := 11626, t := 49150, hrt := by decide, hc1 := Block32512.hc1386851, hpExp := Block32512.hpExp386851, ht := by decide },
  { original := ⟨32766, by norm_num⟩, p := 386851, hp := Block32512.hp386851, r := 380667, t := 64512, hrt := by decide, hc1 := Block32512.hc1386851, hpExp := Block32512.hpExp386851, ht := by decide },
  { original := ⟨32767, by norm_num⟩, p := 386891, hp := Block32512.hp386891, r := 143425, t := 130917, hrt := by decide, hc1 := Block32512.hc1386891, hpExp := Block32512.hpExp386891, ht := by decide },
  { original := ⟨32768, by norm_num⟩, p := 386921, hp := Block32512.hp386921, r := 197694, t := 190255, hrt := by decide, hc1 := Block32512.hc1386921, hpExp := Block32512.hpExp386921, ht := by decide },
  { original := ⟨32769, by norm_num⟩, p := 386987, hp := Block32512.hp386987, r := 102011, t := 273145, hrt := by decide, hc1 := Block32512.hc1386987, hpExp := Block32512.hpExp386987, ht := by decide },
  { original := ⟨32770, by norm_num⟩, p := 386987, hp := Block32512.hp386987, r := 103318, t := 278874, hrt := by decide, hc1 := Block32512.hc1386987, hpExp := Block32512.hpExp386987, ht := by decide },
  { original := ⟨32771, by norm_num⟩, p := 386987, hp := Block32512.hp386987, r := 167676, t := 221955, hrt := by decide, hc1 := Block32512.hc1386987, hpExp := Block32512.hpExp386987, ht := by decide },
  { original := ⟨32772, by norm_num⟩, p := 386993, hp := Block32512.hp386993, r := 228991, t := 317270, hrt := by decide, hc1 := Block32512.hc1386993, hpExp := Block32512.hpExp386993, ht := by decide },
  { original := ⟨32773, by norm_num⟩, p := 387007, hp := Block32512.hp387007, r := 380542, t := 208243, hrt := by decide, hc1 := Block32512.hc1387007, hpExp := Block32512.hpExp387007, ht := by decide },
  { original := ⟨32774, by norm_num⟩, p := 387017, hp := Block32512.hp387017, r := 125883, t := 252378, hrt := by decide, hc1 := Block32512.hc1387017, hpExp := Block32512.hpExp387017, ht := by decide },
  { original := ⟨32775, by norm_num⟩, p := 387031, hp := Block32512.hp387031, r := 62239, t := 200615, hrt := by decide, hc1 := Block32512.hc1387031, hpExp := Block32512.hpExp387031, ht := by decide },
  { original := ⟨32776, by norm_num⟩, p := 387047, hp := Block32512.hp387047, r := 291408, t := 36739, hrt := by decide, hc1 := Block32512.hc1387047, hpExp := Block32512.hpExp387047, ht := by decide },
  { original := ⟨32777, by norm_num⟩, p := 387071, hp := Block32512.hp387071, r := 267455, t := 177414, hrt := by decide, hc1 := Block32512.hc1387071, hpExp := Block32512.hpExp387071, ht := by decide },
  { original := ⟨32778, by norm_num⟩, p := 387077, hp := Block32512.hp387077, r := 53396, t := 360330, hrt := by decide, hc1 := Block32512.hc1387077, hpExp := Block32512.hpExp387077, ht := by decide },
  { original := ⟨32779, by norm_num⟩, p := 387089, hp := Block32512.hp387089, r := 233223, t := 312540, hrt := by decide, hc1 := Block32512.hc1387089, hpExp := Block32512.hpExp387089, ht := by decide },
  { original := ⟨32780, by norm_num⟩, p := 387137, hp := Block32512.hp387137, r := 315599, t := 155109, hrt := by decide, hc1 := Block32512.hc1387137, hpExp := Block32512.hpExp387137, ht := by decide },
  { original := ⟨32781, by norm_num⟩, p := 387161, hp := Block32512.hp387161, r := 230045, t := 368079, hrt := by decide, hc1 := Block32512.hc1387161, hpExp := Block32512.hpExp387161, ht := by decide },
  { original := ⟨32782, by norm_num⟩, p := 387161, hp := Block32512.hp387161, r := 384548, t := 255404, hrt := by decide, hc1 := Block32512.hc1387161, hpExp := Block32512.hpExp387161, ht := by decide },
  { original := ⟨32783, by norm_num⟩, p := 387161, hp := Block32512.hp387161, r := 387068, t := 150839, hrt := by decide, hc1 := Block32512.hc1387161, hpExp := Block32512.hpExp387161, ht := by decide },
  { original := ⟨32784, by norm_num⟩, p := 387169, hp := Block32512.hp387169, r := 220940, t := 238620, hrt := by decide, hc1 := Block32512.hc1387169, hpExp := Block32512.hpExp387169, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime32512 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert32512 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert32512_original : CertSeq 32512 cert32512 := by intro i; fin_cases i <;> rfl

theorem cert32512_rawRoot (i : Fin 256) : rawEval (cert32512 i).p (cert32512 i).r = 0 := by
  exact cert_rawRoot (cert32512 i)

@[simp] theorem prime32512_absNorm (i : Fin 256) :
    (prime32512 i).asIdeal.absNorm = (cert32512 i).p := by
  simp [prime32512]

@[simp] theorem prime32512_inertiaDeg (i : Fin 256) :
    (prime32512 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime32512]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert32512_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert32512_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32512_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32512_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
