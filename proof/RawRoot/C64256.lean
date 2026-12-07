import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block64256
theorem hp807127 : Nat.Prime 807127 := by norm_num
theorem hc1807127 : (K28Cubic.c1 : ZMod 807127) ≠ 0 := by decide
theorem hpExp807127 : ¬ 807127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807151 : Nat.Prime 807151 := by norm_num
theorem hc1807151 : (K28Cubic.c1 : ZMod 807151) ≠ 0 := by decide
theorem hpExp807151 : ¬ 807151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807181 : Nat.Prime 807181 := by norm_num
theorem hc1807181 : (K28Cubic.c1 : ZMod 807181) ≠ 0 := by decide
theorem hpExp807181 : ¬ 807181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807187 : Nat.Prime 807187 := by norm_num
theorem hc1807187 : (K28Cubic.c1 : ZMod 807187) ≠ 0 := by decide
theorem hpExp807187 : ¬ 807187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807193 : Nat.Prime 807193 := by norm_num
theorem hc1807193 : (K28Cubic.c1 : ZMod 807193) ≠ 0 := by decide
theorem hpExp807193 : ¬ 807193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807197 : Nat.Prime 807197 := by norm_num
theorem hc1807197 : (K28Cubic.c1 : ZMod 807197) ≠ 0 := by decide
theorem hpExp807197 : ¬ 807197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807203 : Nat.Prime 807203 := by norm_num
theorem hc1807203 : (K28Cubic.c1 : ZMod 807203) ≠ 0 := by decide
theorem hpExp807203 : ¬ 807203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807221 : Nat.Prime 807221 := by norm_num
theorem hc1807221 : (K28Cubic.c1 : ZMod 807221) ≠ 0 := by decide
theorem hpExp807221 : ¬ 807221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807241 : Nat.Prime 807241 := by norm_num
theorem hc1807241 : (K28Cubic.c1 : ZMod 807241) ≠ 0 := by decide
theorem hpExp807241 : ¬ 807241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807379 : Nat.Prime 807379 := by norm_num
theorem hc1807379 : (K28Cubic.c1 : ZMod 807379) ≠ 0 := by decide
theorem hpExp807379 : ¬ 807379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807403 : Nat.Prime 807403 := by norm_num
theorem hc1807403 : (K28Cubic.c1 : ZMod 807403) ≠ 0 := by decide
theorem hpExp807403 : ¬ 807403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807407 : Nat.Prime 807407 := by norm_num
theorem hc1807407 : (K28Cubic.c1 : ZMod 807407) ≠ 0 := by decide
theorem hpExp807407 : ¬ 807407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807419 : Nat.Prime 807419 := by norm_num
theorem hc1807419 : (K28Cubic.c1 : ZMod 807419) ≠ 0 := by decide
theorem hpExp807419 : ¬ 807419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807427 : Nat.Prime 807427 := by norm_num
theorem hc1807427 : (K28Cubic.c1 : ZMod 807427) ≠ 0 := by decide
theorem hpExp807427 : ¬ 807427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807473 : Nat.Prime 807473 := by norm_num
theorem hc1807473 : (K28Cubic.c1 : ZMod 807473) ≠ 0 := by decide
theorem hpExp807473 : ¬ 807473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807479 : Nat.Prime 807479 := by norm_num
theorem hc1807479 : (K28Cubic.c1 : ZMod 807479) ≠ 0 := by decide
theorem hpExp807479 : ¬ 807479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807487 : Nat.Prime 807487 := by norm_num
theorem hc1807487 : (K28Cubic.c1 : ZMod 807487) ≠ 0 := by decide
theorem hpExp807487 : ¬ 807487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807491 : Nat.Prime 807491 := by norm_num
theorem hc1807491 : (K28Cubic.c1 : ZMod 807491) ≠ 0 := by decide
theorem hpExp807491 : ¬ 807491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807511 : Nat.Prime 807511 := by norm_num
theorem hc1807511 : (K28Cubic.c1 : ZMod 807511) ≠ 0 := by decide
theorem hpExp807511 : ¬ 807511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807539 : Nat.Prime 807539 := by norm_num
theorem hc1807539 : (K28Cubic.c1 : ZMod 807539) ≠ 0 := by decide
theorem hpExp807539 : ¬ 807539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807559 : Nat.Prime 807559 := by norm_num
theorem hc1807559 : (K28Cubic.c1 : ZMod 807559) ≠ 0 := by decide
theorem hpExp807559 : ¬ 807559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807571 : Nat.Prime 807571 := by norm_num
theorem hc1807571 : (K28Cubic.c1 : ZMod 807571) ≠ 0 := by decide
theorem hpExp807571 : ¬ 807571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807607 : Nat.Prime 807607 := by norm_num
theorem hc1807607 : (K28Cubic.c1 : ZMod 807607) ≠ 0 := by decide
theorem hpExp807607 : ¬ 807607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807613 : Nat.Prime 807613 := by norm_num
theorem hc1807613 : (K28Cubic.c1 : ZMod 807613) ≠ 0 := by decide
theorem hpExp807613 : ¬ 807613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807629 : Nat.Prime 807629 := by norm_num
theorem hc1807629 : (K28Cubic.c1 : ZMod 807629) ≠ 0 := by decide
theorem hpExp807629 : ¬ 807629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807647 : Nat.Prime 807647 := by norm_num
theorem hc1807647 : (K28Cubic.c1 : ZMod 807647) ≠ 0 := by decide
theorem hpExp807647 : ¬ 807647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807689 : Nat.Prime 807689 := by norm_num
theorem hc1807689 : (K28Cubic.c1 : ZMod 807689) ≠ 0 := by decide
theorem hpExp807689 : ¬ 807689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807707 : Nat.Prime 807707 := by norm_num
theorem hc1807707 : (K28Cubic.c1 : ZMod 807707) ≠ 0 := by decide
theorem hpExp807707 : ¬ 807707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807731 : Nat.Prime 807731 := by norm_num
theorem hc1807731 : (K28Cubic.c1 : ZMod 807731) ≠ 0 := by decide
theorem hpExp807731 : ¬ 807731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807733 : Nat.Prime 807733 := by norm_num
theorem hc1807733 : (K28Cubic.c1 : ZMod 807733) ≠ 0 := by decide
theorem hpExp807733 : ¬ 807733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807749 : Nat.Prime 807749 := by norm_num
theorem hc1807749 : (K28Cubic.c1 : ZMod 807749) ≠ 0 := by decide
theorem hpExp807749 : ¬ 807749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807757 : Nat.Prime 807757 := by norm_num
theorem hc1807757 : (K28Cubic.c1 : ZMod 807757) ≠ 0 := by decide
theorem hpExp807757 : ¬ 807757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807787 : Nat.Prime 807787 := by norm_num
theorem hc1807787 : (K28Cubic.c1 : ZMod 807787) ≠ 0 := by decide
theorem hpExp807787 : ¬ 807787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807809 : Nat.Prime 807809 := by norm_num
theorem hc1807809 : (K28Cubic.c1 : ZMod 807809) ≠ 0 := by decide
theorem hpExp807809 : ¬ 807809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807817 : Nat.Prime 807817 := by norm_num
theorem hc1807817 : (K28Cubic.c1 : ZMod 807817) ≠ 0 := by decide
theorem hpExp807817 : ¬ 807817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807869 : Nat.Prime 807869 := by norm_num
theorem hc1807869 : (K28Cubic.c1 : ZMod 807869) ≠ 0 := by decide
theorem hpExp807869 : ¬ 807869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807871 : Nat.Prime 807871 := by norm_num
theorem hc1807871 : (K28Cubic.c1 : ZMod 807871) ≠ 0 := by decide
theorem hpExp807871 : ¬ 807871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807941 : Nat.Prime 807941 := by norm_num
theorem hc1807941 : (K28Cubic.c1 : ZMod 807941) ≠ 0 := by decide
theorem hpExp807941 : ¬ 807941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807949 : Nat.Prime 807949 := by norm_num
theorem hc1807949 : (K28Cubic.c1 : ZMod 807949) ≠ 0 := by decide
theorem hpExp807949 : ¬ 807949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807973 : Nat.Prime 807973 := by norm_num
theorem hc1807973 : (K28Cubic.c1 : ZMod 807973) ≠ 0 := by decide
theorem hpExp807973 : ¬ 807973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp807997 : Nat.Prime 807997 := by norm_num
theorem hc1807997 : (K28Cubic.c1 : ZMod 807997) ≠ 0 := by decide
theorem hpExp807997 : ¬ 807997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 807997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808021 : Nat.Prime 808021 := by norm_num
theorem hc1808021 : (K28Cubic.c1 : ZMod 808021) ≠ 0 := by decide
theorem hpExp808021 : ¬ 808021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808039 : Nat.Prime 808039 := by norm_num
theorem hc1808039 : (K28Cubic.c1 : ZMod 808039) ≠ 0 := by decide
theorem hpExp808039 : ¬ 808039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808097 : Nat.Prime 808097 := by norm_num
theorem hc1808097 : (K28Cubic.c1 : ZMod 808097) ≠ 0 := by decide
theorem hpExp808097 : ¬ 808097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808111 : Nat.Prime 808111 := by norm_num
theorem hc1808111 : (K28Cubic.c1 : ZMod 808111) ≠ 0 := by decide
theorem hpExp808111 : ¬ 808111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808147 : Nat.Prime 808147 := by norm_num
theorem hc1808147 : (K28Cubic.c1 : ZMod 808147) ≠ 0 := by decide
theorem hpExp808147 : ¬ 808147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808153 : Nat.Prime 808153 := by norm_num
theorem hc1808153 : (K28Cubic.c1 : ZMod 808153) ≠ 0 := by decide
theorem hpExp808153 : ¬ 808153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808217 : Nat.Prime 808217 := by norm_num
theorem hc1808217 : (K28Cubic.c1 : ZMod 808217) ≠ 0 := by decide
theorem hpExp808217 : ¬ 808217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808237 : Nat.Prime 808237 := by norm_num
theorem hc1808237 : (K28Cubic.c1 : ZMod 808237) ≠ 0 := by decide
theorem hpExp808237 : ¬ 808237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808261 : Nat.Prime 808261 := by norm_num
theorem hc1808261 : (K28Cubic.c1 : ZMod 808261) ≠ 0 := by decide
theorem hpExp808261 : ¬ 808261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808307 : Nat.Prime 808307 := by norm_num
theorem hc1808307 : (K28Cubic.c1 : ZMod 808307) ≠ 0 := by decide
theorem hpExp808307 : ¬ 808307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808343 : Nat.Prime 808343 := by norm_num
theorem hc1808343 : (K28Cubic.c1 : ZMod 808343) ≠ 0 := by decide
theorem hpExp808343 : ¬ 808343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808351 : Nat.Prime 808351 := by norm_num
theorem hc1808351 : (K28Cubic.c1 : ZMod 808351) ≠ 0 := by decide
theorem hpExp808351 : ¬ 808351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808361 : Nat.Prime 808361 := by norm_num
theorem hc1808361 : (K28Cubic.c1 : ZMod 808361) ≠ 0 := by decide
theorem hpExp808361 : ¬ 808361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808369 : Nat.Prime 808369 := by norm_num
theorem hc1808369 : (K28Cubic.c1 : ZMod 808369) ≠ 0 := by decide
theorem hpExp808369 : ¬ 808369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808373 : Nat.Prime 808373 := by norm_num
theorem hc1808373 : (K28Cubic.c1 : ZMod 808373) ≠ 0 := by decide
theorem hpExp808373 : ¬ 808373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808391 : Nat.Prime 808391 := by norm_num
theorem hc1808391 : (K28Cubic.c1 : ZMod 808391) ≠ 0 := by decide
theorem hpExp808391 : ¬ 808391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808399 : Nat.Prime 808399 := by norm_num
theorem hc1808399 : (K28Cubic.c1 : ZMod 808399) ≠ 0 := by decide
theorem hpExp808399 : ¬ 808399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808417 : Nat.Prime 808417 := by norm_num
theorem hc1808417 : (K28Cubic.c1 : ZMod 808417) ≠ 0 := by decide
theorem hpExp808417 : ¬ 808417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808439 : Nat.Prime 808439 := by norm_num
theorem hc1808439 : (K28Cubic.c1 : ZMod 808439) ≠ 0 := by decide
theorem hpExp808439 : ¬ 808439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808459 : Nat.Prime 808459 := by norm_num
theorem hc1808459 : (K28Cubic.c1 : ZMod 808459) ≠ 0 := by decide
theorem hpExp808459 : ¬ 808459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808517 : Nat.Prime 808517 := by norm_num
theorem hc1808517 : (K28Cubic.c1 : ZMod 808517) ≠ 0 := by decide
theorem hpExp808517 : ¬ 808517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808553 : Nat.Prime 808553 := by norm_num
theorem hc1808553 : (K28Cubic.c1 : ZMod 808553) ≠ 0 := by decide
theorem hpExp808553 : ¬ 808553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808589 : Nat.Prime 808589 := by norm_num
theorem hc1808589 : (K28Cubic.c1 : ZMod 808589) ≠ 0 := by decide
theorem hpExp808589 : ¬ 808589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808597 : Nat.Prime 808597 := by norm_num
theorem hc1808597 : (K28Cubic.c1 : ZMod 808597) ≠ 0 := by decide
theorem hpExp808597 : ¬ 808597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808603 : Nat.Prime 808603 := by norm_num
theorem hc1808603 : (K28Cubic.c1 : ZMod 808603) ≠ 0 := by decide
theorem hpExp808603 : ¬ 808603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808637 : Nat.Prime 808637 := by norm_num
theorem hc1808637 : (K28Cubic.c1 : ZMod 808637) ≠ 0 := by decide
theorem hpExp808637 : ¬ 808637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808679 : Nat.Prime 808679 := by norm_num
theorem hc1808679 : (K28Cubic.c1 : ZMod 808679) ≠ 0 := by decide
theorem hpExp808679 : ¬ 808679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808693 : Nat.Prime 808693 := by norm_num
theorem hc1808693 : (K28Cubic.c1 : ZMod 808693) ≠ 0 := by decide
theorem hpExp808693 : ¬ 808693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808699 : Nat.Prime 808699 := by norm_num
theorem hc1808699 : (K28Cubic.c1 : ZMod 808699) ≠ 0 := by decide
theorem hpExp808699 : ¬ 808699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808721 : Nat.Prime 808721 := by norm_num
theorem hc1808721 : (K28Cubic.c1 : ZMod 808721) ≠ 0 := by decide
theorem hpExp808721 : ¬ 808721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808733 : Nat.Prime 808733 := by norm_num
theorem hc1808733 : (K28Cubic.c1 : ZMod 808733) ≠ 0 := by decide
theorem hpExp808733 : ¬ 808733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808739 : Nat.Prime 808739 := by norm_num
theorem hc1808739 : (K28Cubic.c1 : ZMod 808739) ≠ 0 := by decide
theorem hpExp808739 : ¬ 808739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808747 : Nat.Prime 808747 := by norm_num
theorem hc1808747 : (K28Cubic.c1 : ZMod 808747) ≠ 0 := by decide
theorem hpExp808747 : ¬ 808747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808751 : Nat.Prime 808751 := by norm_num
theorem hc1808751 : (K28Cubic.c1 : ZMod 808751) ≠ 0 := by decide
theorem hpExp808751 : ¬ 808751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808771 : Nat.Prime 808771 := by norm_num
theorem hc1808771 : (K28Cubic.c1 : ZMod 808771) ≠ 0 := by decide
theorem hpExp808771 : ¬ 808771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808777 : Nat.Prime 808777 := by norm_num
theorem hc1808777 : (K28Cubic.c1 : ZMod 808777) ≠ 0 := by decide
theorem hpExp808777 : ¬ 808777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808789 : Nat.Prime 808789 := by norm_num
theorem hc1808789 : (K28Cubic.c1 : ZMod 808789) ≠ 0 := by decide
theorem hpExp808789 : ¬ 808789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808793 : Nat.Prime 808793 := by norm_num
theorem hc1808793 : (K28Cubic.c1 : ZMod 808793) ≠ 0 := by decide
theorem hpExp808793 : ¬ 808793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808837 : Nat.Prime 808837 := by norm_num
theorem hc1808837 : (K28Cubic.c1 : ZMod 808837) ≠ 0 := by decide
theorem hpExp808837 : ¬ 808837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808853 : Nat.Prime 808853 := by norm_num
theorem hc1808853 : (K28Cubic.c1 : ZMod 808853) ≠ 0 := by decide
theorem hpExp808853 : ¬ 808853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808919 : Nat.Prime 808919 := by norm_num
theorem hc1808919 : (K28Cubic.c1 : ZMod 808919) ≠ 0 := by decide
theorem hpExp808919 : ¬ 808919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp808981 : Nat.Prime 808981 := by norm_num
theorem hc1808981 : (K28Cubic.c1 : ZMod 808981) ≠ 0 := by decide
theorem hpExp808981 : ¬ 808981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 808981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809023 : Nat.Prime 809023 := by norm_num
theorem hc1809023 : (K28Cubic.c1 : ZMod 809023) ≠ 0 := by decide
theorem hpExp809023 : ¬ 809023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809041 : Nat.Prime 809041 := by norm_num
theorem hc1809041 : (K28Cubic.c1 : ZMod 809041) ≠ 0 := by decide
theorem hpExp809041 : ¬ 809041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809063 : Nat.Prime 809063 := by norm_num
theorem hc1809063 : (K28Cubic.c1 : ZMod 809063) ≠ 0 := by decide
theorem hpExp809063 : ¬ 809063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809087 : Nat.Prime 809087 := by norm_num
theorem hc1809087 : (K28Cubic.c1 : ZMod 809087) ≠ 0 := by decide
theorem hpExp809087 : ¬ 809087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809093 : Nat.Prime 809093 := by norm_num
theorem hc1809093 : (K28Cubic.c1 : ZMod 809093) ≠ 0 := by decide
theorem hpExp809093 : ¬ 809093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809141 : Nat.Prime 809141 := by norm_num
theorem hc1809141 : (K28Cubic.c1 : ZMod 809141) ≠ 0 := by decide
theorem hpExp809141 : ¬ 809141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809143 : Nat.Prime 809143 := by norm_num
theorem hc1809143 : (K28Cubic.c1 : ZMod 809143) ≠ 0 := by decide
theorem hpExp809143 : ¬ 809143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809147 : Nat.Prime 809147 := by norm_num
theorem hc1809147 : (K28Cubic.c1 : ZMod 809147) ≠ 0 := by decide
theorem hpExp809147 : ¬ 809147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809173 : Nat.Prime 809173 := by norm_num
theorem hc1809173 : (K28Cubic.c1 : ZMod 809173) ≠ 0 := by decide
theorem hpExp809173 : ¬ 809173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809177 : Nat.Prime 809177 := by norm_num
theorem hc1809177 : (K28Cubic.c1 : ZMod 809177) ≠ 0 := by decide
theorem hpExp809177 : ¬ 809177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809189 : Nat.Prime 809189 := by norm_num
theorem hc1809189 : (K28Cubic.c1 : ZMod 809189) ≠ 0 := by decide
theorem hpExp809189 : ¬ 809189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809201 : Nat.Prime 809201 := by norm_num
theorem hc1809201 : (K28Cubic.c1 : ZMod 809201) ≠ 0 := by decide
theorem hpExp809201 : ¬ 809201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809261 : Nat.Prime 809261 := by norm_num
theorem hc1809261 : (K28Cubic.c1 : ZMod 809261) ≠ 0 := by decide
theorem hpExp809261 : ¬ 809261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809273 : Nat.Prime 809273 := by norm_num
theorem hc1809273 : (K28Cubic.c1 : ZMod 809273) ≠ 0 := by decide
theorem hpExp809273 : ¬ 809273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809297 : Nat.Prime 809297 := by norm_num
theorem hc1809297 : (K28Cubic.c1 : ZMod 809297) ≠ 0 := by decide
theorem hpExp809297 : ¬ 809297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809309 : Nat.Prime 809309 := by norm_num
theorem hc1809309 : (K28Cubic.c1 : ZMod 809309) ≠ 0 := by decide
theorem hpExp809309 : ¬ 809309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809323 : Nat.Prime 809323 := by norm_num
theorem hc1809323 : (K28Cubic.c1 : ZMod 809323) ≠ 0 := by decide
theorem hpExp809323 : ¬ 809323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809377 : Nat.Prime 809377 := by norm_num
theorem hc1809377 : (K28Cubic.c1 : ZMod 809377) ≠ 0 := by decide
theorem hpExp809377 : ¬ 809377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809383 : Nat.Prime 809383 := by norm_num
theorem hc1809383 : (K28Cubic.c1 : ZMod 809383) ≠ 0 := by decide
theorem hpExp809383 : ¬ 809383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809399 : Nat.Prime 809399 := by norm_num
theorem hc1809399 : (K28Cubic.c1 : ZMod 809399) ≠ 0 := by decide
theorem hpExp809399 : ¬ 809399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809401 : Nat.Prime 809401 := by norm_num
theorem hc1809401 : (K28Cubic.c1 : ZMod 809401) ≠ 0 := by decide
theorem hpExp809401 : ¬ 809401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809407 : Nat.Prime 809407 := by norm_num
theorem hc1809407 : (K28Cubic.c1 : ZMod 809407) ≠ 0 := by decide
theorem hpExp809407 : ¬ 809407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809437 : Nat.Prime 809437 := by norm_num
theorem hc1809437 : (K28Cubic.c1 : ZMod 809437) ≠ 0 := by decide
theorem hpExp809437 : ¬ 809437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809461 : Nat.Prime 809461 := by norm_num
theorem hc1809461 : (K28Cubic.c1 : ZMod 809461) ≠ 0 := by decide
theorem hpExp809461 : ¬ 809461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809527 : Nat.Prime 809527 := by norm_num
theorem hc1809527 : (K28Cubic.c1 : ZMod 809527) ≠ 0 := by decide
theorem hpExp809527 : ¬ 809527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809563 : Nat.Prime 809563 := by norm_num
theorem hc1809563 : (K28Cubic.c1 : ZMod 809563) ≠ 0 := by decide
theorem hpExp809563 : ¬ 809563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809579 : Nat.Prime 809579 := by norm_num
theorem hc1809579 : (K28Cubic.c1 : ZMod 809579) ≠ 0 := by decide
theorem hpExp809579 : ¬ 809579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809587 : Nat.Prime 809587 := by norm_num
theorem hc1809587 : (K28Cubic.c1 : ZMod 809587) ≠ 0 := by decide
theorem hpExp809587 : ¬ 809587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809603 : Nat.Prime 809603 := by norm_num
theorem hc1809603 : (K28Cubic.c1 : ZMod 809603) ≠ 0 := by decide
theorem hpExp809603 : ¬ 809603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809701 : Nat.Prime 809701 := by norm_num
theorem hc1809701 : (K28Cubic.c1 : ZMod 809701) ≠ 0 := by decide
theorem hpExp809701 : ¬ 809701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809719 : Nat.Prime 809719 := by norm_num
theorem hc1809719 : (K28Cubic.c1 : ZMod 809719) ≠ 0 := by decide
theorem hpExp809719 : ¬ 809719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809729 : Nat.Prime 809729 := by norm_num
theorem hc1809729 : (K28Cubic.c1 : ZMod 809729) ≠ 0 := by decide
theorem hpExp809729 : ¬ 809729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809741 : Nat.Prime 809741 := by norm_num
theorem hc1809741 : (K28Cubic.c1 : ZMod 809741) ≠ 0 := by decide
theorem hpExp809741 : ¬ 809741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809749 : Nat.Prime 809749 := by norm_num
theorem hc1809749 : (K28Cubic.c1 : ZMod 809749) ≠ 0 := by decide
theorem hpExp809749 : ¬ 809749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809759 : Nat.Prime 809759 := by norm_num
theorem hc1809759 : (K28Cubic.c1 : ZMod 809759) ≠ 0 := by decide
theorem hpExp809759 : ¬ 809759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809771 : Nat.Prime 809771 := by norm_num
theorem hc1809771 : (K28Cubic.c1 : ZMod 809771) ≠ 0 := by decide
theorem hpExp809771 : ¬ 809771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809821 : Nat.Prime 809821 := by norm_num
theorem hc1809821 : (K28Cubic.c1 : ZMod 809821) ≠ 0 := by decide
theorem hpExp809821 : ¬ 809821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809827 : Nat.Prime 809827 := by norm_num
theorem hc1809827 : (K28Cubic.c1 : ZMod 809827) ≠ 0 := by decide
theorem hpExp809827 : ¬ 809827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809843 : Nat.Prime 809843 := by norm_num
theorem hc1809843 : (K28Cubic.c1 : ZMod 809843) ≠ 0 := by decide
theorem hpExp809843 : ¬ 809843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809869 : Nat.Prime 809869 := by norm_num
theorem hc1809869 : (K28Cubic.c1 : ZMod 809869) ≠ 0 := by decide
theorem hpExp809869 : ¬ 809869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809903 : Nat.Prime 809903 := by norm_num
theorem hc1809903 : (K28Cubic.c1 : ZMod 809903) ≠ 0 := by decide
theorem hpExp809903 : ¬ 809903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809909 : Nat.Prime 809909 := by norm_num
theorem hc1809909 : (K28Cubic.c1 : ZMod 809909) ≠ 0 := by decide
theorem hpExp809909 : ¬ 809909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809917 : Nat.Prime 809917 := by norm_num
theorem hc1809917 : (K28Cubic.c1 : ZMod 809917) ≠ 0 := by decide
theorem hpExp809917 : ¬ 809917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809929 : Nat.Prime 809929 := by norm_num
theorem hc1809929 : (K28Cubic.c1 : ZMod 809929) ≠ 0 := by decide
theorem hpExp809929 : ¬ 809929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809981 : Nat.Prime 809981 := by norm_num
theorem hc1809981 : (K28Cubic.c1 : ZMod 809981) ≠ 0 := by decide
theorem hpExp809981 : ¬ 809981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp809993 : Nat.Prime 809993 := by norm_num
theorem hc1809993 : (K28Cubic.c1 : ZMod 809993) ≠ 0 := by decide
theorem hpExp809993 : ¬ 809993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810013 : Nat.Prime 810013 := by norm_num
theorem hc1810013 : (K28Cubic.c1 : ZMod 810013) ≠ 0 := by decide
theorem hpExp810013 : ¬ 810013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810023 : Nat.Prime 810023 := by norm_num
theorem hc1810023 : (K28Cubic.c1 : ZMod 810023) ≠ 0 := by decide
theorem hpExp810023 : ¬ 810023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810053 : Nat.Prime 810053 := by norm_num
theorem hc1810053 : (K28Cubic.c1 : ZMod 810053) ≠ 0 := by decide
theorem hpExp810053 : ¬ 810053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810059 : Nat.Prime 810059 := by norm_num
theorem hc1810059 : (K28Cubic.c1 : ZMod 810059) ≠ 0 := by decide
theorem hpExp810059 : ¬ 810059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810071 : Nat.Prime 810071 := by norm_num
theorem hc1810071 : (K28Cubic.c1 : ZMod 810071) ≠ 0 := by decide
theorem hpExp810071 : ¬ 810071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810109 : Nat.Prime 810109 := by norm_num
theorem hc1810109 : (K28Cubic.c1 : ZMod 810109) ≠ 0 := by decide
theorem hpExp810109 : ¬ 810109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810137 : Nat.Prime 810137 := by norm_num
theorem hc1810137 : (K28Cubic.c1 : ZMod 810137) ≠ 0 := by decide
theorem hpExp810137 : ¬ 810137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810149 : Nat.Prime 810149 := by norm_num
theorem hc1810149 : (K28Cubic.c1 : ZMod 810149) ≠ 0 := by decide
theorem hpExp810149 : ¬ 810149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810151 : Nat.Prime 810151 := by norm_num
theorem hc1810151 : (K28Cubic.c1 : ZMod 810151) ≠ 0 := by decide
theorem hpExp810151 : ¬ 810151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810191 : Nat.Prime 810191 := by norm_num
theorem hc1810191 : (K28Cubic.c1 : ZMod 810191) ≠ 0 := by decide
theorem hpExp810191 : ¬ 810191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810209 : Nat.Prime 810209 := by norm_num
theorem hc1810209 : (K28Cubic.c1 : ZMod 810209) ≠ 0 := by decide
theorem hpExp810209 : ¬ 810209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810223 : Nat.Prime 810223 := by norm_num
theorem hc1810223 : (K28Cubic.c1 : ZMod 810223) ≠ 0 := by decide
theorem hpExp810223 : ¬ 810223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810253 : Nat.Prime 810253 := by norm_num
theorem hc1810253 : (K28Cubic.c1 : ZMod 810253) ≠ 0 := by decide
theorem hpExp810253 : ¬ 810253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810259 : Nat.Prime 810259 := by norm_num
theorem hc1810259 : (K28Cubic.c1 : ZMod 810259) ≠ 0 := by decide
theorem hpExp810259 : ¬ 810259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810269 : Nat.Prime 810269 := by norm_num
theorem hc1810269 : (K28Cubic.c1 : ZMod 810269) ≠ 0 := by decide
theorem hpExp810269 : ¬ 810269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810281 : Nat.Prime 810281 := by norm_num
theorem hc1810281 : (K28Cubic.c1 : ZMod 810281) ≠ 0 := by decide
theorem hpExp810281 : ¬ 810281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810307 : Nat.Prime 810307 := by norm_num
theorem hc1810307 : (K28Cubic.c1 : ZMod 810307) ≠ 0 := by decide
theorem hpExp810307 : ¬ 810307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810319 : Nat.Prime 810319 := by norm_num
theorem hc1810319 : (K28Cubic.c1 : ZMod 810319) ≠ 0 := by decide
theorem hpExp810319 : ¬ 810319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810353 : Nat.Prime 810353 := by norm_num
theorem hc1810353 : (K28Cubic.c1 : ZMod 810353) ≠ 0 := by decide
theorem hpExp810353 : ¬ 810353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810361 : Nat.Prime 810361 := by norm_num
theorem hc1810361 : (K28Cubic.c1 : ZMod 810361) ≠ 0 := by decide
theorem hpExp810361 : ¬ 810361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810379 : Nat.Prime 810379 := by norm_num
theorem hc1810379 : (K28Cubic.c1 : ZMod 810379) ≠ 0 := by decide
theorem hpExp810379 : ¬ 810379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810401 : Nat.Prime 810401 := by norm_num
theorem hc1810401 : (K28Cubic.c1 : ZMod 810401) ≠ 0 := by decide
theorem hpExp810401 : ¬ 810401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810409 : Nat.Prime 810409 := by norm_num
theorem hc1810409 : (K28Cubic.c1 : ZMod 810409) ≠ 0 := by decide
theorem hpExp810409 : ¬ 810409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810427 : Nat.Prime 810427 := by norm_num
theorem hc1810427 : (K28Cubic.c1 : ZMod 810427) ≠ 0 := by decide
theorem hpExp810427 : ¬ 810427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810437 : Nat.Prime 810437 := by norm_num
theorem hc1810437 : (K28Cubic.c1 : ZMod 810437) ≠ 0 := by decide
theorem hpExp810437 : ¬ 810437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810443 : Nat.Prime 810443 := by norm_num
theorem hc1810443 : (K28Cubic.c1 : ZMod 810443) ≠ 0 := by decide
theorem hpExp810443 : ¬ 810443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810457 : Nat.Prime 810457 := by norm_num
theorem hc1810457 : (K28Cubic.c1 : ZMod 810457) ≠ 0 := by decide
theorem hpExp810457 : ¬ 810457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810473 : Nat.Prime 810473 := by norm_num
theorem hc1810473 : (K28Cubic.c1 : ZMod 810473) ≠ 0 := by decide
theorem hpExp810473 : ¬ 810473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810487 : Nat.Prime 810487 := by norm_num
theorem hc1810487 : (K28Cubic.c1 : ZMod 810487) ≠ 0 := by decide
theorem hpExp810487 : ¬ 810487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810493 : Nat.Prime 810493 := by norm_num
theorem hc1810493 : (K28Cubic.c1 : ZMod 810493) ≠ 0 := by decide
theorem hpExp810493 : ¬ 810493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810517 : Nat.Prime 810517 := by norm_num
theorem hc1810517 : (K28Cubic.c1 : ZMod 810517) ≠ 0 := by decide
theorem hpExp810517 : ¬ 810517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810533 : Nat.Prime 810533 := by norm_num
theorem hc1810533 : (K28Cubic.c1 : ZMod 810533) ≠ 0 := by decide
theorem hpExp810533 : ¬ 810533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810539 : Nat.Prime 810539 := by norm_num
theorem hc1810539 : (K28Cubic.c1 : ZMod 810539) ≠ 0 := by decide
theorem hpExp810539 : ¬ 810539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810541 : Nat.Prime 810541 := by norm_num
theorem hc1810541 : (K28Cubic.c1 : ZMod 810541) ≠ 0 := by decide
theorem hpExp810541 : ¬ 810541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810547 : Nat.Prime 810547 := by norm_num
theorem hc1810547 : (K28Cubic.c1 : ZMod 810547) ≠ 0 := by decide
theorem hpExp810547 : ¬ 810547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810553 : Nat.Prime 810553 := by norm_num
theorem hc1810553 : (K28Cubic.c1 : ZMod 810553) ≠ 0 := by decide
theorem hpExp810553 : ¬ 810553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810571 : Nat.Prime 810571 := by norm_num
theorem hc1810571 : (K28Cubic.c1 : ZMod 810571) ≠ 0 := by decide
theorem hpExp810571 : ¬ 810571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810581 : Nat.Prime 810581 := by norm_num
theorem hc1810581 : (K28Cubic.c1 : ZMod 810581) ≠ 0 := by decide
theorem hpExp810581 : ¬ 810581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810583 : Nat.Prime 810583 := by norm_num
theorem hc1810583 : (K28Cubic.c1 : ZMod 810583) ≠ 0 := by decide
theorem hpExp810583 : ¬ 810583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810643 : Nat.Prime 810643 := by norm_num
theorem hc1810643 : (K28Cubic.c1 : ZMod 810643) ≠ 0 := by decide
theorem hpExp810643 : ¬ 810643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810653 : Nat.Prime 810653 := by norm_num
theorem hc1810653 : (K28Cubic.c1 : ZMod 810653) ≠ 0 := by decide
theorem hpExp810653 : ¬ 810653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810659 : Nat.Prime 810659 := by norm_num
theorem hc1810659 : (K28Cubic.c1 : ZMod 810659) ≠ 0 := by decide
theorem hpExp810659 : ¬ 810659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810671 : Nat.Prime 810671 := by norm_num
theorem hc1810671 : (K28Cubic.c1 : ZMod 810671) ≠ 0 := by decide
theorem hpExp810671 : ¬ 810671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810697 : Nat.Prime 810697 := by norm_num
theorem hc1810697 : (K28Cubic.c1 : ZMod 810697) ≠ 0 := by decide
theorem hpExp810697 : ¬ 810697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block64256

/-- Raw-root certificates 64256 through 64511; original columns are stored explicitly. -/
def cert64256 : Fin 256 → RootCert := ![
  { original := ⟨64273, by norm_num⟩, p := 807127, hp := Block64256.hp807127, r := 402724, t := 513115, hrt := by decide, hc1 := Block64256.hc1807127, hpExp := Block64256.hpExp807127, ht := by decide },
  { original := ⟨64274, by norm_num⟩, p := 807151, hp := Block64256.hp807151, r := 802825, t := 322664, hrt := by decide, hc1 := Block64256.hc1807151, hpExp := Block64256.hpExp807151, ht := by decide },
  { original := ⟨64275, by norm_num⟩, p := 807181, hp := Block64256.hp807181, r := 139346, t := 358537, hrt := by decide, hc1 := Block64256.hc1807181, hpExp := Block64256.hpExp807181, ht := by decide },
  { original := ⟨64276, by norm_num⟩, p := 807181, hp := Block64256.hp807181, r := 364164, t := 372590, hrt := by decide, hc1 := Block64256.hc1807181, hpExp := Block64256.hpExp807181, ht := by decide },
  { original := ⟨64277, by norm_num⟩, p := 807181, hp := Block64256.hp807181, r := 652911, t := 76054, hrt := by decide, hc1 := Block64256.hc1807181, hpExp := Block64256.hpExp807181, ht := by decide },
  { original := ⟨64278, by norm_num⟩, p := 807187, hp := Block64256.hp807187, r := 535961, t := 747435, hrt := by decide, hc1 := Block64256.hc1807187, hpExp := Block64256.hpExp807187, ht := by decide },
  { original := ⟨64279, by norm_num⟩, p := 807193, hp := Block64256.hp807193, r := 457272, t := 438292, hrt := by decide, hc1 := Block64256.hc1807193, hpExp := Block64256.hpExp807193, ht := by decide },
  { original := ⟨64280, by norm_num⟩, p := 807197, hp := Block64256.hp807197, r := 215323, t := 626102, hrt := by decide, hc1 := Block64256.hc1807197, hpExp := Block64256.hpExp807197, ht := by decide },
  { original := ⟨64281, by norm_num⟩, p := 807203, hp := Block64256.hp807203, r := 340033, t := 408425, hrt := by decide, hc1 := Block64256.hc1807203, hpExp := Block64256.hpExp807203, ht := by decide },
  { original := ⟨64282, by norm_num⟩, p := 807221, hp := Block64256.hp807221, r := 709571, t := 779323, hrt := by decide, hc1 := Block64256.hc1807221, hpExp := Block64256.hpExp807221, ht := by decide },
  { original := ⟨64283, by norm_num⟩, p := 807241, hp := Block64256.hp807241, r := 64960, t := 685102, hrt := by decide, hc1 := Block64256.hc1807241, hpExp := Block64256.hpExp807241, ht := by decide },
  { original := ⟨64284, by norm_num⟩, p := 807379, hp := Block64256.hp807379, r := 480530, t := 714209, hrt := by decide, hc1 := Block64256.hc1807379, hpExp := Block64256.hpExp807379, ht := by decide },
  { original := ⟨64285, by norm_num⟩, p := 807379, hp := Block64256.hp807379, r := 637090, t := 68978, hrt := by decide, hc1 := Block64256.hc1807379, hpExp := Block64256.hpExp807379, ht := by decide },
  { original := ⟨64286, by norm_num⟩, p := 807379, hp := Block64256.hp807379, r := 794054, t := 24192, hrt := by decide, hc1 := Block64256.hc1807379, hpExp := Block64256.hpExp807379, ht := by decide },
  { original := ⟨64287, by norm_num⟩, p := 807403, hp := Block64256.hp807403, r := 223236, t := 531282, hrt := by decide, hc1 := Block64256.hc1807403, hpExp := Block64256.hpExp807403, ht := by decide },
  { original := ⟨64288, by norm_num⟩, p := 807407, hp := Block64256.hp807407, r := 269448, t := 208731, hrt := by decide, hc1 := Block64256.hc1807407, hpExp := Block64256.hpExp807407, ht := by decide },
  { original := ⟨64289, by norm_num⟩, p := 807419, hp := Block64256.hp807419, r := 774420, t := 303371, hrt := by decide, hc1 := Block64256.hc1807419, hpExp := Block64256.hpExp807419, ht := by decide },
  { original := ⟨64290, by norm_num⟩, p := 807427, hp := Block64256.hp807427, r := 797423, t := 612862, hrt := by decide, hc1 := Block64256.hc1807427, hpExp := Block64256.hpExp807427, ht := by decide },
  { original := ⟨64291, by norm_num⟩, p := 807473, hp := Block64256.hp807473, r := 610856, t := 212270, hrt := by decide, hc1 := Block64256.hc1807473, hpExp := Block64256.hpExp807473, ht := by decide },
  { original := ⟨64292, by norm_num⟩, p := 807479, hp := Block64256.hp807479, r := 139965, t := 449821, hrt := by decide, hc1 := Block64256.hc1807479, hpExp := Block64256.hpExp807479, ht := by decide },
  { original := ⟨64293, by norm_num⟩, p := 807487, hp := Block64256.hp807487, r := 536407, t := 92419, hrt := by decide, hc1 := Block64256.hc1807487, hpExp := Block64256.hpExp807487, ht := by decide },
  { original := ⟨64294, by norm_num⟩, p := 807491, hp := Block64256.hp807491, r := 130623, t := 692425, hrt := by decide, hc1 := Block64256.hc1807491, hpExp := Block64256.hpExp807491, ht := by decide },
  { original := ⟨64295, by norm_num⟩, p := 807511, hp := Block64256.hp807511, r := 707101, t := 332356, hrt := by decide, hc1 := Block64256.hc1807511, hpExp := Block64256.hpExp807511, ht := by decide },
  { original := ⟨64296, by norm_num⟩, p := 807539, hp := Block64256.hp807539, r := 153252, t := 114121, hrt := by decide, hc1 := Block64256.hc1807539, hpExp := Block64256.hpExp807539, ht := by decide },
  { original := ⟨64297, by norm_num⟩, p := 807539, hp := Block64256.hp807539, r := 308845, t := 506900, hrt := by decide, hc1 := Block64256.hc1807539, hpExp := Block64256.hpExp807539, ht := by decide },
  { original := ⟨64298, by norm_num⟩, p := 807539, hp := Block64256.hp807539, r := 495788, t := 186518, hrt := by decide, hc1 := Block64256.hc1807539, hpExp := Block64256.hpExp807539, ht := by decide },
  { original := ⟨64299, by norm_num⟩, p := 807559, hp := Block64256.hp807559, r := 152008, t := 262347, hrt := by decide, hc1 := Block64256.hc1807559, hpExp := Block64256.hpExp807559, ht := by decide },
  { original := ⟨64300, by norm_num⟩, p := 807571, hp := Block64256.hp807571, r := 717462, t := 525604, hrt := by decide, hc1 := Block64256.hc1807571, hpExp := Block64256.hpExp807571, ht := by decide },
  { original := ⟨64301, by norm_num⟩, p := 807607, hp := Block64256.hp807607, r := 752048, t := 208620, hrt := by decide, hc1 := Block64256.hc1807607, hpExp := Block64256.hpExp807607, ht := by decide },
  { original := ⟨64302, by norm_num⟩, p := 807613, hp := Block64256.hp807613, r := 528829, t := 132748, hrt := by decide, hc1 := Block64256.hc1807613, hpExp := Block64256.hpExp807613, ht := by decide },
  { original := ⟨64303, by norm_num⟩, p := 807629, hp := Block64256.hp807629, r := 590704, t := 320986, hrt := by decide, hc1 := Block64256.hc1807629, hpExp := Block64256.hpExp807629, ht := by decide },
  { original := ⟨64304, by norm_num⟩, p := 807647, hp := Block64256.hp807647, r := 34191, t := 26319, hrt := by decide, hc1 := Block64256.hc1807647, hpExp := Block64256.hpExp807647, ht := by decide },
  { original := ⟨64305, by norm_num⟩, p := 807689, hp := Block64256.hp807689, r := 408989, t := 320568, hrt := by decide, hc1 := Block64256.hc1807689, hpExp := Block64256.hpExp807689, ht := by decide },
  { original := ⟨64306, by norm_num⟩, p := 807707, hp := Block64256.hp807707, r := 714619, t := 646817, hrt := by decide, hc1 := Block64256.hc1807707, hpExp := Block64256.hpExp807707, ht := by decide },
  { original := ⟨64307, by norm_num⟩, p := 807731, hp := Block64256.hp807731, r := 53972, t := 31311, hrt := by decide, hc1 := Block64256.hc1807731, hpExp := Block64256.hpExp807731, ht := by decide },
  { original := ⟨64308, by norm_num⟩, p := 807731, hp := Block64256.hp807731, r := 462505, t := 414201, hrt := by decide, hc1 := Block64256.hc1807731, hpExp := Block64256.hpExp807731, ht := by decide },
  { original := ⟨64309, by norm_num⟩, p := 807731, hp := Block64256.hp807731, r := 543079, t := 362219, hrt := by decide, hc1 := Block64256.hc1807731, hpExp := Block64256.hpExp807731, ht := by decide },
  { original := ⟨64310, by norm_num⟩, p := 807733, hp := Block64256.hp807733, r := 182905, t := 233971, hrt := by decide, hc1 := Block64256.hc1807733, hpExp := Block64256.hpExp807733, ht := by decide },
  { original := ⟨64311, by norm_num⟩, p := 807749, hp := Block64256.hp807749, r := 189401, t := 21762, hrt := by decide, hc1 := Block64256.hc1807749, hpExp := Block64256.hpExp807749, ht := by decide },
  { original := ⟨64312, by norm_num⟩, p := 807757, hp := Block64256.hp807757, r := 79656, t := 321999, hrt := by decide, hc1 := Block64256.hc1807757, hpExp := Block64256.hpExp807757, ht := by decide },
  { original := ⟨64313, by norm_num⟩, p := 807757, hp := Block64256.hp807757, r := 257985, t := 77070, hrt := by decide, hc1 := Block64256.hc1807757, hpExp := Block64256.hpExp807757, ht := by decide },
  { original := ⟨64314, by norm_num⟩, p := 807757, hp := Block64256.hp807757, r := 503362, t := 408688, hrt := by decide, hc1 := Block64256.hc1807757, hpExp := Block64256.hpExp807757, ht := by decide },
  { original := ⟨64315, by norm_num⟩, p := 807787, hp := Block64256.hp807787, r := 13812, t := 335996, hrt := by decide, hc1 := Block64256.hc1807787, hpExp := Block64256.hpExp807787, ht := by decide },
  { original := ⟨64316, by norm_num⟩, p := 807809, hp := Block64256.hp807809, r := 568350, t := 338421, hrt := by decide, hc1 := Block64256.hc1807809, hpExp := Block64256.hpExp807809, ht := by decide },
  { original := ⟨64317, by norm_num⟩, p := 807809, hp := Block64256.hp807809, r := 650859, t := 289043, hrt := by decide, hc1 := Block64256.hc1807809, hpExp := Block64256.hpExp807809, ht := by decide },
  { original := ⟨64318, by norm_num⟩, p := 807809, hp := Block64256.hp807809, r := 782789, t := 180345, hrt := by decide, hc1 := Block64256.hc1807809, hpExp := Block64256.hpExp807809, ht := by decide },
  { original := ⟨64319, by norm_num⟩, p := 807817, hp := Block64256.hp807817, r := 655380, t := 255446, hrt := by decide, hc1 := Block64256.hc1807817, hpExp := Block64256.hpExp807817, ht := by decide },
  { original := ⟨64320, by norm_num⟩, p := 807869, hp := Block64256.hp807869, r := 441469, t := 9219, hrt := by decide, hc1 := Block64256.hc1807869, hpExp := Block64256.hpExp807869, ht := by decide },
  { original := ⟨64321, by norm_num⟩, p := 807871, hp := Block64256.hp807871, r := 753099, t := 256348, hrt := by decide, hc1 := Block64256.hc1807871, hpExp := Block64256.hpExp807871, ht := by decide },
  { original := ⟨64322, by norm_num⟩, p := 807941, hp := Block64256.hp807941, r := 51614, t := 206745, hrt := by decide, hc1 := Block64256.hc1807941, hpExp := Block64256.hpExp807941, ht := by decide },
  { original := ⟨64323, by norm_num⟩, p := 807949, hp := Block64256.hp807949, r := 43353, t := 681855, hrt := by decide, hc1 := Block64256.hc1807949, hpExp := Block64256.hpExp807949, ht := by decide },
  { original := ⟨64324, by norm_num⟩, p := 807949, hp := Block64256.hp807949, r := 114421, t := 669992, hrt := by decide, hc1 := Block64256.hc1807949, hpExp := Block64256.hpExp807949, ht := by decide },
  { original := ⟨64325, by norm_num⟩, p := 807949, hp := Block64256.hp807949, r := 137848, t := 264051, hrt := by decide, hc1 := Block64256.hc1807949, hpExp := Block64256.hpExp807949, ht := by decide },
  { original := ⟨64326, by norm_num⟩, p := 807973, hp := Block64256.hp807973, r := 143643, t := 196573, hrt := by decide, hc1 := Block64256.hc1807973, hpExp := Block64256.hpExp807973, ht := by decide },
  { original := ⟨64327, by norm_num⟩, p := 807997, hp := Block64256.hp807997, r := 96489, t := 684611, hrt := by decide, hc1 := Block64256.hc1807997, hpExp := Block64256.hpExp807997, ht := by decide },
  { original := ⟨64328, by norm_num⟩, p := 807997, hp := Block64256.hp807997, r := 219264, t := 327050, hrt := by decide, hc1 := Block64256.hc1807997, hpExp := Block64256.hpExp807997, ht := by decide },
  { original := ⟨64329, by norm_num⟩, p := 807997, hp := Block64256.hp807997, r := 687456, t := 604333, hrt := by decide, hc1 := Block64256.hc1807997, hpExp := Block64256.hpExp807997, ht := by decide },
  { original := ⟨64330, by norm_num⟩, p := 808021, hp := Block64256.hp808021, r := 207541, t := 182081, hrt := by decide, hc1 := Block64256.hc1808021, hpExp := Block64256.hpExp808021, ht := by decide },
  { original := ⟨64331, by norm_num⟩, p := 808021, hp := Block64256.hp808021, r := 318063, t := 249273, hrt := by decide, hc1 := Block64256.hc1808021, hpExp := Block64256.hpExp808021, ht := by decide },
  { original := ⟨64332, by norm_num⟩, p := 808021, hp := Block64256.hp808021, r := 504376, t := 376667, hrt := by decide, hc1 := Block64256.hc1808021, hpExp := Block64256.hpExp808021, ht := by decide },
  { original := ⟨64333, by norm_num⟩, p := 808039, hp := Block64256.hp808039, r := 40882, t := 725879, hrt := by decide, hc1 := Block64256.hc1808039, hpExp := Block64256.hpExp808039, ht := by decide },
  { original := ⟨64334, by norm_num⟩, p := 808039, hp := Block64256.hp808039, r := 208464, t := 256755, hrt := by decide, hc1 := Block64256.hc1808039, hpExp := Block64256.hpExp808039, ht := by decide },
  { original := ⟨64335, by norm_num⟩, p := 808039, hp := Block64256.hp808039, r := 459760, t := 633444, hrt := by decide, hc1 := Block64256.hc1808039, hpExp := Block64256.hpExp808039, ht := by decide },
  { original := ⟨64336, by norm_num⟩, p := 808097, hp := Block64256.hp808097, r := 149142, t := 544304, hrt := by decide, hc1 := Block64256.hc1808097, hpExp := Block64256.hpExp808097, ht := by decide },
  { original := ⟨64337, by norm_num⟩, p := 808111, hp := Block64256.hp808111, r := 340715, t := 355662, hrt := by decide, hc1 := Block64256.hc1808111, hpExp := Block64256.hpExp808111, ht := by decide },
  { original := ⟨64338, by norm_num⟩, p := 808147, hp := Block64256.hp808147, r := 217625, t := 10070, hrt := by decide, hc1 := Block64256.hc1808147, hpExp := Block64256.hpExp808147, ht := by decide },
  { original := ⟨64339, by norm_num⟩, p := 808147, hp := Block64256.hp808147, r := 242424, t := 339191, hrt := by decide, hc1 := Block64256.hc1808147, hpExp := Block64256.hpExp808147, ht := by decide },
  { original := ⟨64340, by norm_num⟩, p := 808147, hp := Block64256.hp808147, r := 660792, t := 458886, hrt := by decide, hc1 := Block64256.hc1808147, hpExp := Block64256.hpExp808147, ht := by decide },
  { original := ⟨64341, by norm_num⟩, p := 808153, hp := Block64256.hp808153, r := 780497, t := 658942, hrt := by decide, hc1 := Block64256.hc1808153, hpExp := Block64256.hpExp808153, ht := by decide },
  { original := ⟨64342, by norm_num⟩, p := 808217, hp := Block64256.hp808217, r := 406833, t := 233943, hrt := by decide, hc1 := Block64256.hc1808217, hpExp := Block64256.hpExp808217, ht := by decide },
  { original := ⟨64343, by norm_num⟩, p := 808237, hp := Block64256.hp808237, r := 680093, t := 250888, hrt := by decide, hc1 := Block64256.hc1808237, hpExp := Block64256.hpExp808237, ht := by decide },
  { original := ⟨64344, by norm_num⟩, p := 808261, hp := Block64256.hp808261, r := 110807, t := 735990, hrt := by decide, hc1 := Block64256.hc1808261, hpExp := Block64256.hpExp808261, ht := by decide },
  { original := ⟨64345, by norm_num⟩, p := 808307, hp := Block64256.hp808307, r := 56022, t := 227805, hrt := by decide, hc1 := Block64256.hc1808307, hpExp := Block64256.hpExp808307, ht := by decide },
  { original := ⟨64346, by norm_num⟩, p := 808343, hp := Block64256.hp808343, r := 57740, t := 396032, hrt := by decide, hc1 := Block64256.hc1808343, hpExp := Block64256.hpExp808343, ht := by decide },
  { original := ⟨64347, by norm_num⟩, p := 808351, hp := Block64256.hp808351, r := 3267, t := 686972, hrt := by decide, hc1 := Block64256.hc1808351, hpExp := Block64256.hpExp808351, ht := by decide },
  { original := ⟨64348, by norm_num⟩, p := 808351, hp := Block64256.hp808351, r := 363831, t := 144138, hrt := by decide, hc1 := Block64256.hc1808351, hpExp := Block64256.hpExp808351, ht := by decide },
  { original := ⟨64349, by norm_num⟩, p := 808351, hp := Block64256.hp808351, r := 542533, t := 785592, hrt := by decide, hc1 := Block64256.hc1808351, hpExp := Block64256.hpExp808351, ht := by decide },
  { original := ⟨64350, by norm_num⟩, p := 808361, hp := Block64256.hp808361, r := 709232, t := 346542, hrt := by decide, hc1 := Block64256.hc1808361, hpExp := Block64256.hpExp808361, ht := by decide },
  { original := ⟨64351, by norm_num⟩, p := 808369, hp := Block64256.hp808369, r := 620305, t := 734562, hrt := by decide, hc1 := Block64256.hc1808369, hpExp := Block64256.hpExp808369, ht := by decide },
  { original := ⟨64352, by norm_num⟩, p := 808373, hp := Block64256.hp808373, r := 691224, t := 438702, hrt := by decide, hc1 := Block64256.hc1808373, hpExp := Block64256.hpExp808373, ht := by decide },
  { original := ⟨64353, by norm_num⟩, p := 808391, hp := Block64256.hp808391, r := 331626, t := 359425, hrt := by decide, hc1 := Block64256.hc1808391, hpExp := Block64256.hpExp808391, ht := by decide },
  { original := ⟨64354, by norm_num⟩, p := 808399, hp := Block64256.hp808399, r := 788736, t := 12512, hrt := by decide, hc1 := Block64256.hc1808399, hpExp := Block64256.hpExp808399, ht := by decide },
  { original := ⟨64355, by norm_num⟩, p := 808417, hp := Block64256.hp808417, r := 141315, t := 504623, hrt := by decide, hc1 := Block64256.hc1808417, hpExp := Block64256.hpExp808417, ht := by decide },
  { original := ⟨64356, by norm_num⟩, p := 808417, hp := Block64256.hp808417, r := 565678, t := 266630, hrt := by decide, hc1 := Block64256.hc1808417, hpExp := Block64256.hpExp808417, ht := by decide },
  { original := ⟨64357, by norm_num⟩, p := 808417, hp := Block64256.hp808417, r := 593830, t := 37164, hrt := by decide, hc1 := Block64256.hc1808417, hpExp := Block64256.hpExp808417, ht := by decide },
  { original := ⟨64358, by norm_num⟩, p := 808439, hp := Block64256.hp808439, r := 193949, t := 335614, hrt := by decide, hc1 := Block64256.hc1808439, hpExp := Block64256.hpExp808439, ht := by decide },
  { original := ⟨64359, by norm_num⟩, p := 808439, hp := Block64256.hp808439, r := 260336, t := 580877, hrt := by decide, hc1 := Block64256.hc1808439, hpExp := Block64256.hpExp808439, ht := by decide },
  { original := ⟨64360, by norm_num⟩, p := 808439, hp := Block64256.hp808439, r := 584139, t := 700387, hrt := by decide, hc1 := Block64256.hc1808439, hpExp := Block64256.hpExp808439, ht := by decide },
  { original := ⟨64361, by norm_num⟩, p := 808459, hp := Block64256.hp808459, r := 62949, t := 787189, hrt := by decide, hc1 := Block64256.hc1808459, hpExp := Block64256.hpExp808459, ht := by decide },
  { original := ⟨64362, by norm_num⟩, p := 808517, hp := Block64256.hp808517, r := 473347, t := 801135, hrt := by decide, hc1 := Block64256.hc1808517, hpExp := Block64256.hpExp808517, ht := by decide },
  { original := ⟨64363, by norm_num⟩, p := 808553, hp := Block64256.hp808553, r := 470309, t := 518558, hrt := by decide, hc1 := Block64256.hc1808553, hpExp := Block64256.hpExp808553, ht := by decide },
  { original := ⟨64364, by norm_num⟩, p := 808589, hp := Block64256.hp808589, r := 273757, t := 755028, hrt := by decide, hc1 := Block64256.hc1808589, hpExp := Block64256.hpExp808589, ht := by decide },
  { original := ⟨64365, by norm_num⟩, p := 808589, hp := Block64256.hp808589, r := 326791, t := 659872, hrt := by decide, hc1 := Block64256.hc1808589, hpExp := Block64256.hpExp808589, ht := by decide },
  { original := ⟨64366, by norm_num⟩, p := 808589, hp := Block64256.hp808589, r := 534953, t := 202278, hrt := by decide, hc1 := Block64256.hc1808589, hpExp := Block64256.hpExp808589, ht := by decide },
  { original := ⟨64367, by norm_num⟩, p := 808597, hp := Block64256.hp808597, r := 114609, t := 678213, hrt := by decide, hc1 := Block64256.hc1808597, hpExp := Block64256.hpExp808597, ht := by decide },
  { original := ⟨64368, by norm_num⟩, p := 808603, hp := Block64256.hp808603, r := 310778, t := 595347, hrt := by decide, hc1 := Block64256.hc1808603, hpExp := Block64256.hpExp808603, ht := by decide },
  { original := ⟨64369, by norm_num⟩, p := 808637, hp := Block64256.hp808637, r := 584333, t := 703268, hrt := by decide, hc1 := Block64256.hc1808637, hpExp := Block64256.hpExp808637, ht := by decide },
  { original := ⟨64370, by norm_num⟩, p := 808679, hp := Block64256.hp808679, r := 607567, t := 449733, hrt := by decide, hc1 := Block64256.hc1808679, hpExp := Block64256.hpExp808679, ht := by decide },
  { original := ⟨64371, by norm_num⟩, p := 808693, hp := Block64256.hp808693, r := 146032, t := 504418, hrt := by decide, hc1 := Block64256.hc1808693, hpExp := Block64256.hpExp808693, ht := by decide },
  { original := ⟨64372, by norm_num⟩, p := 808699, hp := Block64256.hp808699, r := 685907, t := 368629, hrt := by decide, hc1 := Block64256.hc1808699, hpExp := Block64256.hpExp808699, ht := by decide },
  { original := ⟨64373, by norm_num⟩, p := 808721, hp := Block64256.hp808721, r := 123185, t := 396294, hrt := by decide, hc1 := Block64256.hc1808721, hpExp := Block64256.hpExp808721, ht := by decide },
  { original := ⟨64374, by norm_num⟩, p := 808733, hp := Block64256.hp808733, r := 157527, t := 734034, hrt := by decide, hc1 := Block64256.hc1808733, hpExp := Block64256.hpExp808733, ht := by decide },
  { original := ⟨64375, by norm_num⟩, p := 808733, hp := Block64256.hp808733, r := 228415, t := 631901, hrt := by decide, hc1 := Block64256.hc1808733, hpExp := Block64256.hpExp808733, ht := by decide },
  { original := ⟨64376, by norm_num⟩, p := 808733, hp := Block64256.hp808733, r := 391603, t := 251531, hrt := by decide, hc1 := Block64256.hc1808733, hpExp := Block64256.hpExp808733, ht := by decide },
  { original := ⟨64377, by norm_num⟩, p := 808739, hp := Block64256.hp808739, r := 756266, t := 678097, hrt := by decide, hc1 := Block64256.hc1808739, hpExp := Block64256.hpExp808739, ht := by decide },
  { original := ⟨64378, by norm_num⟩, p := 808747, hp := Block64256.hp808747, r := 516086, t := 79734, hrt := by decide, hc1 := Block64256.hc1808747, hpExp := Block64256.hpExp808747, ht := by decide },
  { original := ⟨64379, by norm_num⟩, p := 808751, hp := Block64256.hp808751, r := 612526, t := 333703, hrt := by decide, hc1 := Block64256.hc1808751, hpExp := Block64256.hpExp808751, ht := by decide },
  { original := ⟨64380, by norm_num⟩, p := 808771, hp := Block64256.hp808771, r := 539338, t := 540155, hrt := by decide, hc1 := Block64256.hc1808771, hpExp := Block64256.hpExp808771, ht := by decide },
  { original := ⟨64381, by norm_num⟩, p := 808777, hp := Block64256.hp808777, r := 180508, t := 638120, hrt := by decide, hc1 := Block64256.hc1808777, hpExp := Block64256.hpExp808777, ht := by decide },
  { original := ⟨64382, by norm_num⟩, p := 808777, hp := Block64256.hp808777, r := 288492, t := 587448, hrt := by decide, hc1 := Block64256.hc1808777, hpExp := Block64256.hpExp808777, ht := by decide },
  { original := ⟨64383, by norm_num⟩, p := 808777, hp := Block64256.hp808777, r := 591642, t := 391986, hrt := by decide, hc1 := Block64256.hc1808777, hpExp := Block64256.hpExp808777, ht := by decide },
  { original := ⟨64384, by norm_num⟩, p := 808789, hp := Block64256.hp808789, r := 97333, t := 392198, hrt := by decide, hc1 := Block64256.hc1808789, hpExp := Block64256.hpExp808789, ht := by decide },
  { original := ⟨64385, by norm_num⟩, p := 808793, hp := Block64256.hp808793, r := 215305, t := 388640, hrt := by decide, hc1 := Block64256.hc1808793, hpExp := Block64256.hpExp808793, ht := by decide },
  { original := ⟨64386, by norm_num⟩, p := 808793, hp := Block64256.hp808793, r := 350218, t := 178724, hrt := by decide, hc1 := Block64256.hc1808793, hpExp := Block64256.hpExp808793, ht := by decide },
  { original := ⟨64387, by norm_num⟩, p := 808793, hp := Block64256.hp808793, r := 453004, t := 241429, hrt := by decide, hc1 := Block64256.hc1808793, hpExp := Block64256.hpExp808793, ht := by decide },
  { original := ⟨64388, by norm_num⟩, p := 808837, hp := Block64256.hp808837, r := 55355, t := 634088, hrt := by decide, hc1 := Block64256.hc1808837, hpExp := Block64256.hpExp808837, ht := by decide },
  { original := ⟨64389, by norm_num⟩, p := 808837, hp := Block64256.hp808837, r := 366515, t := 183955, hrt := by decide, hc1 := Block64256.hc1808837, hpExp := Block64256.hpExp808837, ht := by decide },
  { original := ⟨64390, by norm_num⟩, p := 808837, hp := Block64256.hp808837, r := 386148, t := 799631, hrt := by decide, hc1 := Block64256.hc1808837, hpExp := Block64256.hpExp808837, ht := by decide },
  { original := ⟨64391, by norm_num⟩, p := 808853, hp := Block64256.hp808853, r := 336106, t := 360479, hrt := by decide, hc1 := Block64256.hc1808853, hpExp := Block64256.hpExp808853, ht := by decide },
  { original := ⟨64392, by norm_num⟩, p := 808919, hp := Block64256.hp808919, r := 239419, t := 697578, hrt := by decide, hc1 := Block64256.hc1808919, hpExp := Block64256.hpExp808919, ht := by decide },
  { original := ⟨64393, by norm_num⟩, p := 808981, hp := Block64256.hp808981, r := 265630, t := 573009, hrt := by decide, hc1 := Block64256.hc1808981, hpExp := Block64256.hpExp808981, ht := by decide },
  { original := ⟨64394, by norm_num⟩, p := 809023, hp := Block64256.hp809023, r := 783695, t := 155269, hrt := by decide, hc1 := Block64256.hc1809023, hpExp := Block64256.hpExp809023, ht := by decide },
  { original := ⟨64395, by norm_num⟩, p := 809041, hp := Block64256.hp809041, r := 47289, t := 604164, hrt := by decide, hc1 := Block64256.hc1809041, hpExp := Block64256.hpExp809041, ht := by decide },
  { original := ⟨64396, by norm_num⟩, p := 809063, hp := Block64256.hp809063, r := 151346, t := 605324, hrt := by decide, hc1 := Block64256.hc1809063, hpExp := Block64256.hpExp809063, ht := by decide },
  { original := ⟨64397, by norm_num⟩, p := 809087, hp := Block64256.hp809087, r := 606914, t := 85660, hrt := by decide, hc1 := Block64256.hc1809087, hpExp := Block64256.hpExp809087, ht := by decide },
  { original := ⟨64398, by norm_num⟩, p := 809093, hp := Block64256.hp809093, r := 769851, t := 217101, hrt := by decide, hc1 := Block64256.hc1809093, hpExp := Block64256.hpExp809093, ht := by decide },
  { original := ⟨64399, by norm_num⟩, p := 809141, hp := Block64256.hp809141, r := 135030, t := 620584, hrt := by decide, hc1 := Block64256.hc1809141, hpExp := Block64256.hpExp809141, ht := by decide },
  { original := ⟨64400, by norm_num⟩, p := 809143, hp := Block64256.hp809143, r := 808294, t := 538813, hrt := by decide, hc1 := Block64256.hc1809143, hpExp := Block64256.hpExp809143, ht := by decide },
  { original := ⟨64401, by norm_num⟩, p := 809147, hp := Block64256.hp809147, r := 647565, t := 197393, hrt := by decide, hc1 := Block64256.hc1809147, hpExp := Block64256.hpExp809147, ht := by decide },
  { original := ⟨64402, by norm_num⟩, p := 809173, hp := Block64256.hp809173, r := 249662, t := 754397, hrt := by decide, hc1 := Block64256.hc1809173, hpExp := Block64256.hpExp809173, ht := by decide },
  { original := ⟨64403, by norm_num⟩, p := 809177, hp := Block64256.hp809177, r := 248679, t := 12837, hrt := by decide, hc1 := Block64256.hc1809177, hpExp := Block64256.hpExp809177, ht := by decide },
  { original := ⟨64404, by norm_num⟩, p := 809189, hp := Block64256.hp809189, r := 777715, t := 484958, hrt := by decide, hc1 := Block64256.hc1809189, hpExp := Block64256.hpExp809189, ht := by decide },
  { original := ⟨64405, by norm_num⟩, p := 809201, hp := Block64256.hp809201, r := 278589, t := 204923, hrt := by decide, hc1 := Block64256.hc1809201, hpExp := Block64256.hpExp809201, ht := by decide },
  { original := ⟨64406, by norm_num⟩, p := 809201, hp := Block64256.hp809201, r := 369701, t := 706194, hrt := by decide, hc1 := Block64256.hc1809201, hpExp := Block64256.hpExp809201, ht := by decide },
  { original := ⟨64407, by norm_num⟩, p := 809201, hp := Block64256.hp809201, r := 604946, t := 707285, hrt := by decide, hc1 := Block64256.hc1809201, hpExp := Block64256.hpExp809201, ht := by decide },
  { original := ⟨64408, by norm_num⟩, p := 809261, hp := Block64256.hp809261, r := 158942, t := 594710, hrt := by decide, hc1 := Block64256.hc1809261, hpExp := Block64256.hpExp809261, ht := by decide },
  { original := ⟨64409, by norm_num⟩, p := 809261, hp := Block64256.hp809261, r := 458571, t := 193907, hrt := by decide, hc1 := Block64256.hc1809261, hpExp := Block64256.hpExp809261, ht := by decide },
  { original := ⟨64410, by norm_num⟩, p := 809261, hp := Block64256.hp809261, r := 792921, t := 20644, hrt := by decide, hc1 := Block64256.hc1809261, hpExp := Block64256.hpExp809261, ht := by decide },
  { original := ⟨64411, by norm_num⟩, p := 809273, hp := Block64256.hp809273, r := 229140, t := 692732, hrt := by decide, hc1 := Block64256.hc1809273, hpExp := Block64256.hpExp809273, ht := by decide },
  { original := ⟨64412, by norm_num⟩, p := 809297, hp := Block64256.hp809297, r := 52462, t := 486612, hrt := by decide, hc1 := Block64256.hc1809297, hpExp := Block64256.hpExp809297, ht := by decide },
  { original := ⟨64413, by norm_num⟩, p := 809297, hp := Block64256.hp809297, r := 277012, t := 616168, hrt := by decide, hc1 := Block64256.hc1809297, hpExp := Block64256.hpExp809297, ht := by decide },
  { original := ⟨64414, by norm_num⟩, p := 809297, hp := Block64256.hp809297, r := 403167, t := 515814, hrt := by decide, hc1 := Block64256.hc1809297, hpExp := Block64256.hpExp809297, ht := by decide },
  { original := ⟨64415, by norm_num⟩, p := 809309, hp := Block64256.hp809309, r := 187019, t := 281579, hrt := by decide, hc1 := Block64256.hc1809309, hpExp := Block64256.hpExp809309, ht := by decide },
  { original := ⟨64416, by norm_num⟩, p := 809323, hp := Block64256.hp809323, r := 79640, t := 683369, hrt := by decide, hc1 := Block64256.hc1809323, hpExp := Block64256.hpExp809323, ht := by decide },
  { original := ⟨64417, by norm_num⟩, p := 809323, hp := Block64256.hp809323, r := 525332, t := 681412, hrt := by decide, hc1 := Block64256.hc1809323, hpExp := Block64256.hpExp809323, ht := by decide },
  { original := ⟨64418, by norm_num⟩, p := 809323, hp := Block64256.hp809323, r := 661384, t := 253865, hrt := by decide, hc1 := Block64256.hc1809323, hpExp := Block64256.hpExp809323, ht := by decide },
  { original := ⟨64419, by norm_num⟩, p := 809377, hp := Block64256.hp809377, r := 151698, t := 268362, hrt := by decide, hc1 := Block64256.hc1809377, hpExp := Block64256.hpExp809377, ht := by decide },
  { original := ⟨64420, by norm_num⟩, p := 809383, hp := Block64256.hp809383, r := 692735, t := 125237, hrt := by decide, hc1 := Block64256.hc1809383, hpExp := Block64256.hpExp809383, ht := by decide },
  { original := ⟨64421, by norm_num⟩, p := 809399, hp := Block64256.hp809399, r := 533568, t := 624759, hrt := by decide, hc1 := Block64256.hc1809399, hpExp := Block64256.hpExp809399, ht := by decide },
  { original := ⟨64422, by norm_num⟩, p := 809401, hp := Block64256.hp809401, r := 515536, t := 718446, hrt := by decide, hc1 := Block64256.hc1809401, hpExp := Block64256.hpExp809401, ht := by decide },
  { original := ⟨64423, by norm_num⟩, p := 809407, hp := Block64256.hp809407, r := 11962, t := 299824, hrt := by decide, hc1 := Block64256.hc1809407, hpExp := Block64256.hpExp809407, ht := by decide },
  { original := ⟨64424, by norm_num⟩, p := 809407, hp := Block64256.hp809407, r := 261452, t := 94745, hrt := by decide, hc1 := Block64256.hc1809407, hpExp := Block64256.hpExp809407, ht := by decide },
  { original := ⟨64425, by norm_num⟩, p := 809407, hp := Block64256.hp809407, r := 590786, t := 414838, hrt := by decide, hc1 := Block64256.hc1809407, hpExp := Block64256.hpExp809407, ht := by decide },
  { original := ⟨64426, by norm_num⟩, p := 809437, hp := Block64256.hp809437, r := 183476, t := 457050, hrt := by decide, hc1 := Block64256.hc1809437, hpExp := Block64256.hpExp809437, ht := by decide },
  { original := ⟨64427, by norm_num⟩, p := 809461, hp := Block64256.hp809461, r := 218177, t := 677872, hrt := by decide, hc1 := Block64256.hc1809461, hpExp := Block64256.hpExp809461, ht := by decide },
  { original := ⟨64428, by norm_num⟩, p := 809527, hp := Block64256.hp809527, r := 64989, t := 600535, hrt := by decide, hc1 := Block64256.hc1809527, hpExp := Block64256.hpExp809527, ht := by decide },
  { original := ⟨64429, by norm_num⟩, p := 809527, hp := Block64256.hp809527, r := 554294, t := 125779, hrt := by decide, hc1 := Block64256.hc1809527, hpExp := Block64256.hpExp809527, ht := by decide },
  { original := ⟨64430, by norm_num⟩, p := 809527, hp := Block64256.hp809527, r := 753902, t := 83213, hrt := by decide, hc1 := Block64256.hc1809527, hpExp := Block64256.hpExp809527, ht := by decide },
  { original := ⟨64431, by norm_num⟩, p := 809563, hp := Block64256.hp809563, r := 482847, t := 589598, hrt := by decide, hc1 := Block64256.hc1809563, hpExp := Block64256.hpExp809563, ht := by decide },
  { original := ⟨64432, by norm_num⟩, p := 809579, hp := Block64256.hp809579, r := 45756, t := 47159, hrt := by decide, hc1 := Block64256.hc1809579, hpExp := Block64256.hpExp809579, ht := by decide },
  { original := ⟨64433, by norm_num⟩, p := 809587, hp := Block64256.hp809587, r := 416603, t := 601200, hrt := by decide, hc1 := Block64256.hc1809587, hpExp := Block64256.hpExp809587, ht := by decide },
  { original := ⟨64434, by norm_num⟩, p := 809603, hp := Block64256.hp809603, r := 569353, t := 776239, hrt := by decide, hc1 := Block64256.hc1809603, hpExp := Block64256.hpExp809603, ht := by decide },
  { original := ⟨64435, by norm_num⟩, p := 809701, hp := Block64256.hp809701, r := 594173, t := 185276, hrt := by decide, hc1 := Block64256.hc1809701, hpExp := Block64256.hpExp809701, ht := by decide },
  { original := ⟨64436, by norm_num⟩, p := 809719, hp := Block64256.hp809719, r := 418373, t := 507659, hrt := by decide, hc1 := Block64256.hc1809719, hpExp := Block64256.hpExp809719, ht := by decide },
  { original := ⟨64437, by norm_num⟩, p := 809729, hp := Block64256.hp809729, r := 486580, t := 681928, hrt := by decide, hc1 := Block64256.hc1809729, hpExp := Block64256.hpExp809729, ht := by decide },
  { original := ⟨64438, by norm_num⟩, p := 809741, hp := Block64256.hp809741, r := 12192, t := 91988, hrt := by decide, hc1 := Block64256.hc1809741, hpExp := Block64256.hpExp809741, ht := by decide },
  { original := ⟨64439, by norm_num⟩, p := 809741, hp := Block64256.hp809741, r := 561197, t := 96292, hrt := by decide, hc1 := Block64256.hc1809741, hpExp := Block64256.hpExp809741, ht := by decide },
  { original := ⟨64440, by norm_num⟩, p := 809741, hp := Block64256.hp809741, r := 738793, t := 621461, hrt := by decide, hc1 := Block64256.hc1809741, hpExp := Block64256.hpExp809741, ht := by decide },
  { original := ⟨64441, by norm_num⟩, p := 809749, hp := Block64256.hp809749, r := 58674, t := 86518, hrt := by decide, hc1 := Block64256.hc1809749, hpExp := Block64256.hpExp809749, ht := by decide },
  { original := ⟨64442, by norm_num⟩, p := 809759, hp := Block64256.hp809759, r := 583289, t := 327708, hrt := by decide, hc1 := Block64256.hc1809759, hpExp := Block64256.hpExp809759, ht := by decide },
  { original := ⟨64443, by norm_num⟩, p := 809771, hp := Block64256.hp809771, r := 486801, t := 591023, hrt := by decide, hc1 := Block64256.hc1809771, hpExp := Block64256.hpExp809771, ht := by decide },
  { original := ⟨64444, by norm_num⟩, p := 809821, hp := Block64256.hp809821, r := 402096, t := 74172, hrt := by decide, hc1 := Block64256.hc1809821, hpExp := Block64256.hpExp809821, ht := by decide },
  { original := ⟨64445, by norm_num⟩, p := 809827, hp := Block64256.hp809827, r := 351762, t := 207463, hrt := by decide, hc1 := Block64256.hc1809827, hpExp := Block64256.hpExp809827, ht := by decide },
  { original := ⟨64446, by norm_num⟩, p := 809843, hp := Block64256.hp809843, r := 186886, t := 615696, hrt := by decide, hc1 := Block64256.hc1809843, hpExp := Block64256.hpExp809843, ht := by decide },
  { original := ⟨64447, by norm_num⟩, p := 809843, hp := Block64256.hp809843, r := 257651, t := 772400, hrt := by decide, hc1 := Block64256.hc1809843, hpExp := Block64256.hpExp809843, ht := by decide },
  { original := ⟨64448, by norm_num⟩, p := 809843, hp := Block64256.hp809843, r := 515127, t := 231590, hrt := by decide, hc1 := Block64256.hc1809843, hpExp := Block64256.hpExp809843, ht := by decide },
  { original := ⟨64449, by norm_num⟩, p := 809869, hp := Block64256.hp809869, r := 501942, t := 195827, hrt := by decide, hc1 := Block64256.hc1809869, hpExp := Block64256.hpExp809869, ht := by decide },
  { original := ⟨64450, by norm_num⟩, p := 809903, hp := Block64256.hp809903, r := 293969, t := 769259, hrt := by decide, hc1 := Block64256.hc1809903, hpExp := Block64256.hpExp809903, ht := by decide },
  { original := ⟨64451, by norm_num⟩, p := 809903, hp := Block64256.hp809903, r := 454775, t := 574867, hrt := by decide, hc1 := Block64256.hc1809903, hpExp := Block64256.hpExp809903, ht := by decide },
  { original := ⟨64452, by norm_num⟩, p := 809903, hp := Block64256.hp809903, r := 809370, t := 275680, hrt := by decide, hc1 := Block64256.hc1809903, hpExp := Block64256.hpExp809903, ht := by decide },
  { original := ⟨64453, by norm_num⟩, p := 809909, hp := Block64256.hp809909, r := 778308, t := 588478, hrt := by decide, hc1 := Block64256.hc1809909, hpExp := Block64256.hpExp809909, ht := by decide },
  { original := ⟨64454, by norm_num⟩, p := 809917, hp := Block64256.hp809917, r := 17206, t := 794168, hrt := by decide, hc1 := Block64256.hc1809917, hpExp := Block64256.hpExp809917, ht := by decide },
  { original := ⟨64455, by norm_num⟩, p := 809917, hp := Block64256.hp809917, r := 275162, t := 722369, hrt := by decide, hc1 := Block64256.hc1809917, hpExp := Block64256.hpExp809917, ht := by decide },
  { original := ⟨64456, by norm_num⟩, p := 809917, hp := Block64256.hp809917, r := 385850, t := 103297, hrt := by decide, hc1 := Block64256.hc1809917, hpExp := Block64256.hpExp809917, ht := by decide },
  { original := ⟨64457, by norm_num⟩, p := 809929, hp := Block64256.hp809929, r := 264332, t := 808058, hrt := by decide, hc1 := Block64256.hc1809929, hpExp := Block64256.hpExp809929, ht := by decide },
  { original := ⟨64458, by norm_num⟩, p := 809981, hp := Block64256.hp809981, r := 249031, t := 133647, hrt := by decide, hc1 := Block64256.hc1809981, hpExp := Block64256.hpExp809981, ht := by decide },
  { original := ⟨64459, by norm_num⟩, p := 809993, hp := Block64256.hp809993, r := 461390, t := 120645, hrt := by decide, hc1 := Block64256.hc1809993, hpExp := Block64256.hpExp809993, ht := by decide },
  { original := ⟨64460, by norm_num⟩, p := 809993, hp := Block64256.hp809993, r := 470059, t := 420127, hrt := by decide, hc1 := Block64256.hc1809993, hpExp := Block64256.hpExp809993, ht := by decide },
  { original := ⟨64461, by norm_num⟩, p := 809993, hp := Block64256.hp809993, r := 676875, t := 269221, hrt := by decide, hc1 := Block64256.hc1809993, hpExp := Block64256.hpExp809993, ht := by decide },
  { original := ⟨64462, by norm_num⟩, p := 810013, hp := Block64256.hp810013, r := 497377, t := 116075, hrt := by decide, hc1 := Block64256.hc1810013, hpExp := Block64256.hpExp810013, ht := by decide },
  { original := ⟨64463, by norm_num⟩, p := 810023, hp := Block64256.hp810023, r := 376193, t := 516569, hrt := by decide, hc1 := Block64256.hc1810023, hpExp := Block64256.hpExp810023, ht := by decide },
  { original := ⟨64464, by norm_num⟩, p := 810053, hp := Block64256.hp810053, r := 35740, t := 225265, hrt := by decide, hc1 := Block64256.hc1810053, hpExp := Block64256.hpExp810053, ht := by decide },
  { original := ⟨64465, by norm_num⟩, p := 810059, hp := Block64256.hp810059, r := 350983, t := 405830, hrt := by decide, hc1 := Block64256.hc1810059, hpExp := Block64256.hpExp810059, ht := by decide },
  { original := ⟨64466, by norm_num⟩, p := 810059, hp := Block64256.hp810059, r := 406503, t := 210374, hrt := by decide, hc1 := Block64256.hc1810059, hpExp := Block64256.hpExp810059, ht := by decide },
  { original := ⟨64467, by norm_num⟩, p := 810059, hp := Block64256.hp810059, r := 573658, t := 193855, hrt := by decide, hc1 := Block64256.hc1810059, hpExp := Block64256.hpExp810059, ht := by decide },
  { original := ⟨64468, by norm_num⟩, p := 810071, hp := Block64256.hp810071, r := 92686, t := 640993, hrt := by decide, hc1 := Block64256.hc1810071, hpExp := Block64256.hpExp810071, ht := by decide },
  { original := ⟨64469, by norm_num⟩, p := 810071, hp := Block64256.hp810071, r := 277909, t := 525217, hrt := by decide, hc1 := Block64256.hc1810071, hpExp := Block64256.hpExp810071, ht := by decide },
  { original := ⟨64470, by norm_num⟩, p := 810071, hp := Block64256.hp810071, r := 429086, t := 453932, hrt := by decide, hc1 := Block64256.hc1810071, hpExp := Block64256.hpExp810071, ht := by decide },
  { original := ⟨64471, by norm_num⟩, p := 810109, hp := Block64256.hp810109, r := 315588, t := 76831, hrt := by decide, hc1 := Block64256.hc1810109, hpExp := Block64256.hpExp810109, ht := by decide },
  { original := ⟨64472, by norm_num⟩, p := 810137, hp := Block64256.hp810137, r := 624739, t := 5705, hrt := by decide, hc1 := Block64256.hc1810137, hpExp := Block64256.hpExp810137, ht := by decide },
  { original := ⟨64473, by norm_num⟩, p := 810149, hp := Block64256.hp810149, r := 574286, t := 363866, hrt := by decide, hc1 := Block64256.hc1810149, hpExp := Block64256.hpExp810149, ht := by decide },
  { original := ⟨64474, by norm_num⟩, p := 810151, hp := Block64256.hp810151, r := 70106, t := 6494, hrt := by decide, hc1 := Block64256.hc1810151, hpExp := Block64256.hpExp810151, ht := by decide },
  { original := ⟨64475, by norm_num⟩, p := 810191, hp := Block64256.hp810191, r := 714758, t := 43470, hrt := by decide, hc1 := Block64256.hc1810191, hpExp := Block64256.hpExp810191, ht := by decide },
  { original := ⟨64476, by norm_num⟩, p := 810209, hp := Block64256.hp810209, r := 105981, t := 111356, hrt := by decide, hc1 := Block64256.hc1810209, hpExp := Block64256.hpExp810209, ht := by decide },
  { original := ⟨64477, by norm_num⟩, p := 810209, hp := Block64256.hp810209, r := 444973, t := 22105, hrt := by decide, hc1 := Block64256.hc1810209, hpExp := Block64256.hpExp810209, ht := by decide },
  { original := ⟨64478, by norm_num⟩, p := 810209, hp := Block64256.hp810209, r := 453333, t := 676748, hrt := by decide, hc1 := Block64256.hc1810209, hpExp := Block64256.hpExp810209, ht := by decide },
  { original := ⟨64479, by norm_num⟩, p := 810223, hp := Block64256.hp810223, r := 735852, t := 786679, hrt := by decide, hc1 := Block64256.hc1810223, hpExp := Block64256.hpExp810223, ht := by decide },
  { original := ⟨64480, by norm_num⟩, p := 810253, hp := Block64256.hp810253, r := 269818, t := 367638, hrt := by decide, hc1 := Block64256.hc1810253, hpExp := Block64256.hpExp810253, ht := by decide },
  { original := ⟨64481, by norm_num⟩, p := 810253, hp := Block64256.hp810253, r := 382467, t := 10218, hrt := by decide, hc1 := Block64256.hc1810253, hpExp := Block64256.hpExp810253, ht := by decide },
  { original := ⟨64482, by norm_num⟩, p := 810253, hp := Block64256.hp810253, r := 383627, t := 432397, hrt := by decide, hc1 := Block64256.hc1810253, hpExp := Block64256.hpExp810253, ht := by decide },
  { original := ⟨64483, by norm_num⟩, p := 810259, hp := Block64256.hp810259, r := 106031, t := 52221, hrt := by decide, hc1 := Block64256.hc1810259, hpExp := Block64256.hpExp810259, ht := by decide },
  { original := ⟨64484, by norm_num⟩, p := 810269, hp := Block64256.hp810269, r := 677983, t := 550251, hrt := by decide, hc1 := Block64256.hc1810269, hpExp := Block64256.hpExp810269, ht := by decide },
  { original := ⟨64485, by norm_num⟩, p := 810281, hp := Block64256.hp810281, r := 154092, t := 518596, hrt := by decide, hc1 := Block64256.hc1810281, hpExp := Block64256.hpExp810281, ht := by decide },
  { original := ⟨64486, by norm_num⟩, p := 810307, hp := Block64256.hp810307, r := 82834, t := 700882, hrt := by decide, hc1 := Block64256.hc1810307, hpExp := Block64256.hpExp810307, ht := by decide },
  { original := ⟨64487, by norm_num⟩, p := 810307, hp := Block64256.hp810307, r := 324168, t := 174472, hrt := by decide, hc1 := Block64256.hc1810307, hpExp := Block64256.hpExp810307, ht := by decide },
  { original := ⟨64488, by norm_num⟩, p := 810307, hp := Block64256.hp810307, r := 758573, t := 745260, hrt := by decide, hc1 := Block64256.hc1810307, hpExp := Block64256.hpExp810307, ht := by decide },
  { original := ⟨64489, by norm_num⟩, p := 810319, hp := Block64256.hp810319, r := 681720, t := 712445, hrt := by decide, hc1 := Block64256.hc1810319, hpExp := Block64256.hpExp810319, ht := by decide },
  { original := ⟨64490, by norm_num⟩, p := 810353, hp := Block64256.hp810353, r := 192157, t := 330296, hrt := by decide, hc1 := Block64256.hc1810353, hpExp := Block64256.hpExp810353, ht := by decide },
  { original := ⟨64491, by norm_num⟩, p := 810361, hp := Block64256.hp810361, r := 557794, t := 408596, hrt := by decide, hc1 := Block64256.hc1810361, hpExp := Block64256.hpExp810361, ht := by decide },
  { original := ⟨64492, by norm_num⟩, p := 810379, hp := Block64256.hp810379, r := 717498, t := 725858, hrt := by decide, hc1 := Block64256.hc1810379, hpExp := Block64256.hpExp810379, ht := by decide },
  { original := ⟨64493, by norm_num⟩, p := 810401, hp := Block64256.hp810401, r := 212154, t := 527717, hrt := by decide, hc1 := Block64256.hc1810401, hpExp := Block64256.hpExp810401, ht := by decide },
  { original := ⟨64494, by norm_num⟩, p := 810409, hp := Block64256.hp810409, r := 429149, t := 424148, hrt := by decide, hc1 := Block64256.hc1810409, hpExp := Block64256.hpExp810409, ht := by decide },
  { original := ⟨64495, by norm_num⟩, p := 810427, hp := Block64256.hp810427, r := 77383, t := 116049, hrt := by decide, hc1 := Block64256.hc1810427, hpExp := Block64256.hpExp810427, ht := by decide },
  { original := ⟨64496, by norm_num⟩, p := 810427, hp := Block64256.hp810427, r := 277479, t := 289630, hrt := by decide, hc1 := Block64256.hc1810427, hpExp := Block64256.hpExp810427, ht := by decide },
  { original := ⟨64497, by norm_num⟩, p := 810427, hp := Block64256.hp810427, r := 497214, t := 404748, hrt := by decide, hc1 := Block64256.hc1810427, hpExp := Block64256.hpExp810427, ht := by decide },
  { original := ⟨64498, by norm_num⟩, p := 810437, hp := Block64256.hp810437, r := 318903, t := 618944, hrt := by decide, hc1 := Block64256.hc1810437, hpExp := Block64256.hpExp810437, ht := by decide },
  { original := ⟨64499, by norm_num⟩, p := 810437, hp := Block64256.hp810437, r := 396839, t := 274942, hrt := by decide, hc1 := Block64256.hc1810437, hpExp := Block64256.hpExp810437, ht := by decide },
  { original := ⟨64500, by norm_num⟩, p := 810437, hp := Block64256.hp810437, r := 809808, t := 726988, hrt := by decide, hc1 := Block64256.hc1810437, hpExp := Block64256.hpExp810437, ht := by decide },
  { original := ⟨64501, by norm_num⟩, p := 810443, hp := Block64256.hp810443, r := 396670, t := 355720, hrt := by decide, hc1 := Block64256.hc1810443, hpExp := Block64256.hpExp810443, ht := by decide },
  { original := ⟨64502, by norm_num⟩, p := 810443, hp := Block64256.hp810443, r := 732080, t := 352890, hrt := by decide, hc1 := Block64256.hc1810443, hpExp := Block64256.hpExp810443, ht := by decide },
  { original := ⟨64503, by norm_num⟩, p := 810443, hp := Block64256.hp810443, r := 755697, t := 101833, hrt := by decide, hc1 := Block64256.hc1810443, hpExp := Block64256.hpExp810443, ht := by decide },
  { original := ⟨64504, by norm_num⟩, p := 810457, hp := Block64256.hp810457, r := 431655, t := 687549, hrt := by decide, hc1 := Block64256.hc1810457, hpExp := Block64256.hpExp810457, ht := by decide },
  { original := ⟨64505, by norm_num⟩, p := 810473, hp := Block64256.hp810473, r := 286136, t := 55966, hrt := by decide, hc1 := Block64256.hc1810473, hpExp := Block64256.hpExp810473, ht := by decide },
  { original := ⟨64506, by norm_num⟩, p := 810487, hp := Block64256.hp810487, r := 74305, t := 689044, hrt := by decide, hc1 := Block64256.hc1810487, hpExp := Block64256.hpExp810487, ht := by decide },
  { original := ⟨64507, by norm_num⟩, p := 810493, hp := Block64256.hp810493, r := 632291, t := 638342, hrt := by decide, hc1 := Block64256.hc1810493, hpExp := Block64256.hpExp810493, ht := by decide },
  { original := ⟨64508, by norm_num⟩, p := 810517, hp := Block64256.hp810517, r := 555778, t := 350079, hrt := by decide, hc1 := Block64256.hc1810517, hpExp := Block64256.hpExp810517, ht := by decide },
  { original := ⟨64509, by norm_num⟩, p := 810533, hp := Block64256.hp810533, r := 524757, t := 149846, hrt := by decide, hc1 := Block64256.hc1810533, hpExp := Block64256.hpExp810533, ht := by decide },
  { original := ⟨64510, by norm_num⟩, p := 810533, hp := Block64256.hp810533, r := 641938, t := 511571, hrt := by decide, hc1 := Block64256.hc1810533, hpExp := Block64256.hpExp810533, ht := by decide },
  { original := ⟨64511, by norm_num⟩, p := 810533, hp := Block64256.hp810533, r := 654338, t := 149116, hrt := by decide, hc1 := Block64256.hc1810533, hpExp := Block64256.hpExp810533, ht := by decide },
  { original := ⟨64512, by norm_num⟩, p := 810539, hp := Block64256.hp810539, r := 305470, t := 14654, hrt := by decide, hc1 := Block64256.hc1810539, hpExp := Block64256.hpExp810539, ht := by decide },
  { original := ⟨64513, by norm_num⟩, p := 810541, hp := Block64256.hp810541, r := 288217, t := 71048, hrt := by decide, hc1 := Block64256.hc1810541, hpExp := Block64256.hpExp810541, ht := by decide },
  { original := ⟨64514, by norm_num⟩, p := 810541, hp := Block64256.hp810541, r := 736917, t := 319992, hrt := by decide, hc1 := Block64256.hc1810541, hpExp := Block64256.hpExp810541, ht := by decide },
  { original := ⟨64515, by norm_num⟩, p := 810541, hp := Block64256.hp810541, r := 788967, t := 419501, hrt := by decide, hc1 := Block64256.hc1810541, hpExp := Block64256.hpExp810541, ht := by decide },
  { original := ⟨64516, by norm_num⟩, p := 810547, hp := Block64256.hp810547, r := 440862, t := 478298, hrt := by decide, hc1 := Block64256.hc1810547, hpExp := Block64256.hpExp810547, ht := by decide },
  { original := ⟨64517, by norm_num⟩, p := 810547, hp := Block64256.hp810547, r := 606544, t := 707470, hrt := by decide, hc1 := Block64256.hc1810547, hpExp := Block64256.hpExp810547, ht := by decide },
  { original := ⟨64518, by norm_num⟩, p := 810547, hp := Block64256.hp810547, r := 757241, t := 435326, hrt := by decide, hc1 := Block64256.hc1810547, hpExp := Block64256.hpExp810547, ht := by decide },
  { original := ⟨64519, by norm_num⟩, p := 810553, hp := Block64256.hp810553, r := 621162, t := 637323, hrt := by decide, hc1 := Block64256.hc1810553, hpExp := Block64256.hpExp810553, ht := by decide },
  { original := ⟨64520, by norm_num⟩, p := 810571, hp := Block64256.hp810571, r := 226145, t := 781022, hrt := by decide, hc1 := Block64256.hc1810571, hpExp := Block64256.hpExp810571, ht := by decide },
  { original := ⟨64521, by norm_num⟩, p := 810581, hp := Block64256.hp810581, r := 809331, t := 774112, hrt := by decide, hc1 := Block64256.hc1810581, hpExp := Block64256.hpExp810581, ht := by decide },
  { original := ⟨64522, by norm_num⟩, p := 810583, hp := Block64256.hp810583, r := 550901, t := 454591, hrt := by decide, hc1 := Block64256.hc1810583, hpExp := Block64256.hpExp810583, ht := by decide },
  { original := ⟨64523, by norm_num⟩, p := 810643, hp := Block64256.hp810643, r := 373133, t := 46777, hrt := by decide, hc1 := Block64256.hc1810643, hpExp := Block64256.hpExp810643, ht := by decide },
  { original := ⟨64524, by norm_num⟩, p := 810653, hp := Block64256.hp810653, r := 17303, t := 141646, hrt := by decide, hc1 := Block64256.hc1810653, hpExp := Block64256.hpExp810653, ht := by decide },
  { original := ⟨64525, by norm_num⟩, p := 810659, hp := Block64256.hp810659, r := 84616, t := 342301, hrt := by decide, hc1 := Block64256.hc1810659, hpExp := Block64256.hpExp810659, ht := by decide },
  { original := ⟨64526, by norm_num⟩, p := 810671, hp := Block64256.hp810671, r := 737663, t := 258648, hrt := by decide, hc1 := Block64256.hc1810671, hpExp := Block64256.hpExp810671, ht := by decide },
  { original := ⟨64527, by norm_num⟩, p := 810697, hp := Block64256.hp810697, r := 20102, t := 185383, hrt := by decide, hc1 := Block64256.hc1810697, hpExp := Block64256.hpExp810697, ht := by decide },
  { original := ⟨64528, by norm_num⟩, p := 810697, hp := Block64256.hp810697, r := 292763, t := 525903, hrt := by decide, hc1 := Block64256.hc1810697, hpExp := Block64256.hpExp810697, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime64256 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert64256 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert64256_original : CertSeq 64256 cert64256 := by intro i; fin_cases i <;> rfl

theorem cert64256_rawRoot (i : Fin 256) : rawEval (cert64256 i).p (cert64256 i).r = 0 := by
  exact cert_rawRoot (cert64256 i)

@[simp] theorem prime64256_absNorm (i : Fin 256) :
    (prime64256 i).asIdeal.absNorm = (cert64256 i).p := by
  simp [prime64256]

@[simp] theorem prime64256_inertiaDeg (i : Fin 256) :
    (prime64256 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime64256]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert64256_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert64256_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64256_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64256_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
