import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block15360
theorem hp167623 : Nat.Prime 167623 := by norm_num
theorem hc1167623 : (K28Cubic.c1 : ZMod 167623) ≠ 0 := by decide
theorem hpExp167623 : ¬ 167623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167627 : Nat.Prime 167627 := by norm_num
theorem hc1167627 : (K28Cubic.c1 : ZMod 167627) ≠ 0 := by decide
theorem hpExp167627 : ¬ 167627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167641 : Nat.Prime 167641 := by norm_num
theorem hc1167641 : (K28Cubic.c1 : ZMod 167641) ≠ 0 := by decide
theorem hpExp167641 : ¬ 167641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167663 : Nat.Prime 167663 := by norm_num
theorem hc1167663 : (K28Cubic.c1 : ZMod 167663) ≠ 0 := by decide
theorem hpExp167663 : ¬ 167663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167747 : Nat.Prime 167747 := by norm_num
theorem hc1167747 : (K28Cubic.c1 : ZMod 167747) ≠ 0 := by decide
theorem hpExp167747 : ¬ 167747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167759 : Nat.Prime 167759 := by norm_num
theorem hc1167759 : (K28Cubic.c1 : ZMod 167759) ≠ 0 := by decide
theorem hpExp167759 : ¬ 167759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167771 : Nat.Prime 167771 := by norm_num
theorem hc1167771 : (K28Cubic.c1 : ZMod 167771) ≠ 0 := by decide
theorem hpExp167771 : ¬ 167771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167777 : Nat.Prime 167777 := by norm_num
theorem hc1167777 : (K28Cubic.c1 : ZMod 167777) ≠ 0 := by decide
theorem hpExp167777 : ¬ 167777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167779 : Nat.Prime 167779 := by norm_num
theorem hc1167779 : (K28Cubic.c1 : ZMod 167779) ≠ 0 := by decide
theorem hpExp167779 : ¬ 167779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167809 : Nat.Prime 167809 := by norm_num
theorem hc1167809 : (K28Cubic.c1 : ZMod 167809) ≠ 0 := by decide
theorem hpExp167809 : ¬ 167809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167861 : Nat.Prime 167861 := by norm_num
theorem hc1167861 : (K28Cubic.c1 : ZMod 167861) ≠ 0 := by decide
theorem hpExp167861 : ¬ 167861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167863 : Nat.Prime 167863 := by norm_num
theorem hc1167863 : (K28Cubic.c1 : ZMod 167863) ≠ 0 := by decide
theorem hpExp167863 : ¬ 167863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167873 : Nat.Prime 167873 := by norm_num
theorem hc1167873 : (K28Cubic.c1 : ZMod 167873) ≠ 0 := by decide
theorem hpExp167873 : ¬ 167873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167879 : Nat.Prime 167879 := by norm_num
theorem hc1167879 : (K28Cubic.c1 : ZMod 167879) ≠ 0 := by decide
theorem hpExp167879 : ¬ 167879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167911 : Nat.Prime 167911 := by norm_num
theorem hc1167911 : (K28Cubic.c1 : ZMod 167911) ≠ 0 := by decide
theorem hpExp167911 : ¬ 167911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167917 : Nat.Prime 167917 := by norm_num
theorem hc1167917 : (K28Cubic.c1 : ZMod 167917) ≠ 0 := by decide
theorem hpExp167917 : ¬ 167917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp167971 : Nat.Prime 167971 := by norm_num
theorem hc1167971 : (K28Cubic.c1 : ZMod 167971) ≠ 0 := by decide
theorem hpExp167971 : ¬ 167971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 167971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168013 : Nat.Prime 168013 := by norm_num
theorem hc1168013 : (K28Cubic.c1 : ZMod 168013) ≠ 0 := by decide
theorem hpExp168013 : ¬ 168013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168023 : Nat.Prime 168023 := by norm_num
theorem hc1168023 : (K28Cubic.c1 : ZMod 168023) ≠ 0 := by decide
theorem hpExp168023 : ¬ 168023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168037 : Nat.Prime 168037 := by norm_num
theorem hc1168037 : (K28Cubic.c1 : ZMod 168037) ≠ 0 := by decide
theorem hpExp168037 : ¬ 168037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168043 : Nat.Prime 168043 := by norm_num
theorem hc1168043 : (K28Cubic.c1 : ZMod 168043) ≠ 0 := by decide
theorem hpExp168043 : ¬ 168043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168067 : Nat.Prime 168067 := by norm_num
theorem hc1168067 : (K28Cubic.c1 : ZMod 168067) ≠ 0 := by decide
theorem hpExp168067 : ¬ 168067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168083 : Nat.Prime 168083 := by norm_num
theorem hc1168083 : (K28Cubic.c1 : ZMod 168083) ≠ 0 := by decide
theorem hpExp168083 : ¬ 168083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168089 : Nat.Prime 168089 := by norm_num
theorem hc1168089 : (K28Cubic.c1 : ZMod 168089) ≠ 0 := by decide
theorem hpExp168089 : ¬ 168089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168109 : Nat.Prime 168109 := by norm_num
theorem hc1168109 : (K28Cubic.c1 : ZMod 168109) ≠ 0 := by decide
theorem hpExp168109 : ¬ 168109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168151 : Nat.Prime 168151 := by norm_num
theorem hc1168151 : (K28Cubic.c1 : ZMod 168151) ≠ 0 := by decide
theorem hpExp168151 : ¬ 168151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168193 : Nat.Prime 168193 := by norm_num
theorem hc1168193 : (K28Cubic.c1 : ZMod 168193) ≠ 0 := by decide
theorem hpExp168193 : ¬ 168193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168197 : Nat.Prime 168197 := by norm_num
theorem hc1168197 : (K28Cubic.c1 : ZMod 168197) ≠ 0 := by decide
theorem hpExp168197 : ¬ 168197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168211 : Nat.Prime 168211 := by norm_num
theorem hc1168211 : (K28Cubic.c1 : ZMod 168211) ≠ 0 := by decide
theorem hpExp168211 : ¬ 168211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168227 : Nat.Prime 168227 := by norm_num
theorem hc1168227 : (K28Cubic.c1 : ZMod 168227) ≠ 0 := by decide
theorem hpExp168227 : ¬ 168227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168247 : Nat.Prime 168247 := by norm_num
theorem hc1168247 : (K28Cubic.c1 : ZMod 168247) ≠ 0 := by decide
theorem hpExp168247 : ¬ 168247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168253 : Nat.Prime 168253 := by norm_num
theorem hc1168253 : (K28Cubic.c1 : ZMod 168253) ≠ 0 := by decide
theorem hpExp168253 : ¬ 168253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168263 : Nat.Prime 168263 := by norm_num
theorem hc1168263 : (K28Cubic.c1 : ZMod 168263) ≠ 0 := by decide
theorem hpExp168263 : ¬ 168263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168277 : Nat.Prime 168277 := by norm_num
theorem hc1168277 : (K28Cubic.c1 : ZMod 168277) ≠ 0 := by decide
theorem hpExp168277 : ¬ 168277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168293 : Nat.Prime 168293 := by norm_num
theorem hc1168293 : (K28Cubic.c1 : ZMod 168293) ≠ 0 := by decide
theorem hpExp168293 : ¬ 168293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168323 : Nat.Prime 168323 := by norm_num
theorem hc1168323 : (K28Cubic.c1 : ZMod 168323) ≠ 0 := by decide
theorem hpExp168323 : ¬ 168323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168331 : Nat.Prime 168331 := by norm_num
theorem hc1168331 : (K28Cubic.c1 : ZMod 168331) ≠ 0 := by decide
theorem hpExp168331 : ¬ 168331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168347 : Nat.Prime 168347 := by norm_num
theorem hc1168347 : (K28Cubic.c1 : ZMod 168347) ≠ 0 := by decide
theorem hpExp168347 : ¬ 168347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168391 : Nat.Prime 168391 := by norm_num
theorem hc1168391 : (K28Cubic.c1 : ZMod 168391) ≠ 0 := by decide
theorem hpExp168391 : ¬ 168391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168409 : Nat.Prime 168409 := by norm_num
theorem hc1168409 : (K28Cubic.c1 : ZMod 168409) ≠ 0 := by decide
theorem hpExp168409 : ¬ 168409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168433 : Nat.Prime 168433 := by norm_num
theorem hc1168433 : (K28Cubic.c1 : ZMod 168433) ≠ 0 := by decide
theorem hpExp168433 : ¬ 168433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168449 : Nat.Prime 168449 := by norm_num
theorem hc1168449 : (K28Cubic.c1 : ZMod 168449) ≠ 0 := by decide
theorem hpExp168449 : ¬ 168449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168451 : Nat.Prime 168451 := by norm_num
theorem hc1168451 : (K28Cubic.c1 : ZMod 168451) ≠ 0 := by decide
theorem hpExp168451 : ¬ 168451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168457 : Nat.Prime 168457 := by norm_num
theorem hc1168457 : (K28Cubic.c1 : ZMod 168457) ≠ 0 := by decide
theorem hpExp168457 : ¬ 168457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168463 : Nat.Prime 168463 := by norm_num
theorem hc1168463 : (K28Cubic.c1 : ZMod 168463) ≠ 0 := by decide
theorem hpExp168463 : ¬ 168463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168491 : Nat.Prime 168491 := by norm_num
theorem hc1168491 : (K28Cubic.c1 : ZMod 168491) ≠ 0 := by decide
theorem hpExp168491 : ¬ 168491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168499 : Nat.Prime 168499 := by norm_num
theorem hc1168499 : (K28Cubic.c1 : ZMod 168499) ≠ 0 := by decide
theorem hpExp168499 : ¬ 168499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168533 : Nat.Prime 168533 := by norm_num
theorem hc1168533 : (K28Cubic.c1 : ZMod 168533) ≠ 0 := by decide
theorem hpExp168533 : ¬ 168533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168541 : Nat.Prime 168541 := by norm_num
theorem hc1168541 : (K28Cubic.c1 : ZMod 168541) ≠ 0 := by decide
theorem hpExp168541 : ¬ 168541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168601 : Nat.Prime 168601 := by norm_num
theorem hc1168601 : (K28Cubic.c1 : ZMod 168601) ≠ 0 := by decide
theorem hpExp168601 : ¬ 168601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168629 : Nat.Prime 168629 := by norm_num
theorem hc1168629 : (K28Cubic.c1 : ZMod 168629) ≠ 0 := by decide
theorem hpExp168629 : ¬ 168629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168631 : Nat.Prime 168631 := by norm_num
theorem hc1168631 : (K28Cubic.c1 : ZMod 168631) ≠ 0 := by decide
theorem hpExp168631 : ¬ 168631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168643 : Nat.Prime 168643 := by norm_num
theorem hc1168643 : (K28Cubic.c1 : ZMod 168643) ≠ 0 := by decide
theorem hpExp168643 : ¬ 168643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168677 : Nat.Prime 168677 := by norm_num
theorem hc1168677 : (K28Cubic.c1 : ZMod 168677) ≠ 0 := by decide
theorem hpExp168677 : ¬ 168677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168697 : Nat.Prime 168697 := by norm_num
theorem hc1168697 : (K28Cubic.c1 : ZMod 168697) ≠ 0 := by decide
theorem hpExp168697 : ¬ 168697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168713 : Nat.Prime 168713 := by norm_num
theorem hc1168713 : (K28Cubic.c1 : ZMod 168713) ≠ 0 := by decide
theorem hpExp168713 : ¬ 168713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168731 : Nat.Prime 168731 := by norm_num
theorem hc1168731 : (K28Cubic.c1 : ZMod 168731) ≠ 0 := by decide
theorem hpExp168731 : ¬ 168731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168737 : Nat.Prime 168737 := by norm_num
theorem hc1168737 : (K28Cubic.c1 : ZMod 168737) ≠ 0 := by decide
theorem hpExp168737 : ¬ 168737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168743 : Nat.Prime 168743 := by norm_num
theorem hc1168743 : (K28Cubic.c1 : ZMod 168743) ≠ 0 := by decide
theorem hpExp168743 : ¬ 168743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168761 : Nat.Prime 168761 := by norm_num
theorem hc1168761 : (K28Cubic.c1 : ZMod 168761) ≠ 0 := by decide
theorem hpExp168761 : ¬ 168761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168769 : Nat.Prime 168769 := by norm_num
theorem hc1168769 : (K28Cubic.c1 : ZMod 168769) ≠ 0 := by decide
theorem hpExp168769 : ¬ 168769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168781 : Nat.Prime 168781 := by norm_num
theorem hc1168781 : (K28Cubic.c1 : ZMod 168781) ≠ 0 := by decide
theorem hpExp168781 : ¬ 168781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168851 : Nat.Prime 168851 := by norm_num
theorem hc1168851 : (K28Cubic.c1 : ZMod 168851) ≠ 0 := by decide
theorem hpExp168851 : ¬ 168851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168863 : Nat.Prime 168863 := by norm_num
theorem hc1168863 : (K28Cubic.c1 : ZMod 168863) ≠ 0 := by decide
theorem hpExp168863 : ¬ 168863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168887 : Nat.Prime 168887 := by norm_num
theorem hc1168887 : (K28Cubic.c1 : ZMod 168887) ≠ 0 := by decide
theorem hpExp168887 : ¬ 168887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168899 : Nat.Prime 168899 := by norm_num
theorem hc1168899 : (K28Cubic.c1 : ZMod 168899) ≠ 0 := by decide
theorem hpExp168899 : ¬ 168899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168901 : Nat.Prime 168901 := by norm_num
theorem hc1168901 : (K28Cubic.c1 : ZMod 168901) ≠ 0 := by decide
theorem hpExp168901 : ¬ 168901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168913 : Nat.Prime 168913 := by norm_num
theorem hc1168913 : (K28Cubic.c1 : ZMod 168913) ≠ 0 := by decide
theorem hpExp168913 : ¬ 168913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168937 : Nat.Prime 168937 := by norm_num
theorem hc1168937 : (K28Cubic.c1 : ZMod 168937) ≠ 0 := by decide
theorem hpExp168937 : ¬ 168937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168943 : Nat.Prime 168943 := by norm_num
theorem hc1168943 : (K28Cubic.c1 : ZMod 168943) ≠ 0 := by decide
theorem hpExp168943 : ¬ 168943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp168977 : Nat.Prime 168977 := by norm_num
theorem hc1168977 : (K28Cubic.c1 : ZMod 168977) ≠ 0 := by decide
theorem hpExp168977 : ¬ 168977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 168977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169007 : Nat.Prime 169007 := by norm_num
theorem hc1169007 : (K28Cubic.c1 : ZMod 169007) ≠ 0 := by decide
theorem hpExp169007 : ¬ 169007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169067 : Nat.Prime 169067 := by norm_num
theorem hc1169067 : (K28Cubic.c1 : ZMod 169067) ≠ 0 := by decide
theorem hpExp169067 : ¬ 169067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169079 : Nat.Prime 169079 := by norm_num
theorem hc1169079 : (K28Cubic.c1 : ZMod 169079) ≠ 0 := by decide
theorem hpExp169079 : ¬ 169079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169129 : Nat.Prime 169129 := by norm_num
theorem hc1169129 : (K28Cubic.c1 : ZMod 169129) ≠ 0 := by decide
theorem hpExp169129 : ¬ 169129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169151 : Nat.Prime 169151 := by norm_num
theorem hc1169151 : (K28Cubic.c1 : ZMod 169151) ≠ 0 := by decide
theorem hpExp169151 : ¬ 169151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169159 : Nat.Prime 169159 := by norm_num
theorem hc1169159 : (K28Cubic.c1 : ZMod 169159) ≠ 0 := by decide
theorem hpExp169159 : ¬ 169159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169181 : Nat.Prime 169181 := by norm_num
theorem hc1169181 : (K28Cubic.c1 : ZMod 169181) ≠ 0 := by decide
theorem hpExp169181 : ¬ 169181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169199 : Nat.Prime 169199 := by norm_num
theorem hc1169199 : (K28Cubic.c1 : ZMod 169199) ≠ 0 := by decide
theorem hpExp169199 : ¬ 169199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169217 : Nat.Prime 169217 := by norm_num
theorem hc1169217 : (K28Cubic.c1 : ZMod 169217) ≠ 0 := by decide
theorem hpExp169217 : ¬ 169217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169219 : Nat.Prime 169219 := by norm_num
theorem hc1169219 : (K28Cubic.c1 : ZMod 169219) ≠ 0 := by decide
theorem hpExp169219 : ¬ 169219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169241 : Nat.Prime 169241 := by norm_num
theorem hc1169241 : (K28Cubic.c1 : ZMod 169241) ≠ 0 := by decide
theorem hpExp169241 : ¬ 169241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169243 : Nat.Prime 169243 := by norm_num
theorem hc1169243 : (K28Cubic.c1 : ZMod 169243) ≠ 0 := by decide
theorem hpExp169243 : ¬ 169243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169249 : Nat.Prime 169249 := by norm_num
theorem hc1169249 : (K28Cubic.c1 : ZMod 169249) ≠ 0 := by decide
theorem hpExp169249 : ¬ 169249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169259 : Nat.Prime 169259 := by norm_num
theorem hc1169259 : (K28Cubic.c1 : ZMod 169259) ≠ 0 := by decide
theorem hpExp169259 : ¬ 169259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169307 : Nat.Prime 169307 := by norm_num
theorem hc1169307 : (K28Cubic.c1 : ZMod 169307) ≠ 0 := by decide
theorem hpExp169307 : ¬ 169307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169313 : Nat.Prime 169313 := by norm_num
theorem hc1169313 : (K28Cubic.c1 : ZMod 169313) ≠ 0 := by decide
theorem hpExp169313 : ¬ 169313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169319 : Nat.Prime 169319 := by norm_num
theorem hc1169319 : (K28Cubic.c1 : ZMod 169319) ≠ 0 := by decide
theorem hpExp169319 : ¬ 169319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169321 : Nat.Prime 169321 := by norm_num
theorem hc1169321 : (K28Cubic.c1 : ZMod 169321) ≠ 0 := by decide
theorem hpExp169321 : ¬ 169321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169373 : Nat.Prime 169373 := by norm_num
theorem hc1169373 : (K28Cubic.c1 : ZMod 169373) ≠ 0 := by decide
theorem hpExp169373 : ¬ 169373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169399 : Nat.Prime 169399 := by norm_num
theorem hc1169399 : (K28Cubic.c1 : ZMod 169399) ≠ 0 := by decide
theorem hpExp169399 : ¬ 169399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169457 : Nat.Prime 169457 := by norm_num
theorem hc1169457 : (K28Cubic.c1 : ZMod 169457) ≠ 0 := by decide
theorem hpExp169457 : ¬ 169457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169471 : Nat.Prime 169471 := by norm_num
theorem hc1169471 : (K28Cubic.c1 : ZMod 169471) ≠ 0 := by decide
theorem hpExp169471 : ¬ 169471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169483 : Nat.Prime 169483 := by norm_num
theorem hc1169483 : (K28Cubic.c1 : ZMod 169483) ≠ 0 := by decide
theorem hpExp169483 : ¬ 169483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169489 : Nat.Prime 169489 := by norm_num
theorem hc1169489 : (K28Cubic.c1 : ZMod 169489) ≠ 0 := by decide
theorem hpExp169489 : ¬ 169489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169493 : Nat.Prime 169493 := by norm_num
theorem hc1169493 : (K28Cubic.c1 : ZMod 169493) ≠ 0 := by decide
theorem hpExp169493 : ¬ 169493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169501 : Nat.Prime 169501 := by norm_num
theorem hc1169501 : (K28Cubic.c1 : ZMod 169501) ≠ 0 := by decide
theorem hpExp169501 : ¬ 169501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169523 : Nat.Prime 169523 := by norm_num
theorem hc1169523 : (K28Cubic.c1 : ZMod 169523) ≠ 0 := by decide
theorem hpExp169523 : ¬ 169523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169531 : Nat.Prime 169531 := by norm_num
theorem hc1169531 : (K28Cubic.c1 : ZMod 169531) ≠ 0 := by decide
theorem hpExp169531 : ¬ 169531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169553 : Nat.Prime 169553 := by norm_num
theorem hc1169553 : (K28Cubic.c1 : ZMod 169553) ≠ 0 := by decide
theorem hpExp169553 : ¬ 169553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169583 : Nat.Prime 169583 := by norm_num
theorem hc1169583 : (K28Cubic.c1 : ZMod 169583) ≠ 0 := by decide
theorem hpExp169583 : ¬ 169583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169633 : Nat.Prime 169633 := by norm_num
theorem hc1169633 : (K28Cubic.c1 : ZMod 169633) ≠ 0 := by decide
theorem hpExp169633 : ¬ 169633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169639 : Nat.Prime 169639 := by norm_num
theorem hc1169639 : (K28Cubic.c1 : ZMod 169639) ≠ 0 := by decide
theorem hpExp169639 : ¬ 169639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169649 : Nat.Prime 169649 := by norm_num
theorem hc1169649 : (K28Cubic.c1 : ZMod 169649) ≠ 0 := by decide
theorem hpExp169649 : ¬ 169649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169661 : Nat.Prime 169661 := by norm_num
theorem hc1169661 : (K28Cubic.c1 : ZMod 169661) ≠ 0 := by decide
theorem hpExp169661 : ¬ 169661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169681 : Nat.Prime 169681 := by norm_num
theorem hc1169681 : (K28Cubic.c1 : ZMod 169681) ≠ 0 := by decide
theorem hpExp169681 : ¬ 169681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169691 : Nat.Prime 169691 := by norm_num
theorem hc1169691 : (K28Cubic.c1 : ZMod 169691) ≠ 0 := by decide
theorem hpExp169691 : ¬ 169691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169693 : Nat.Prime 169693 := by norm_num
theorem hc1169693 : (K28Cubic.c1 : ZMod 169693) ≠ 0 := by decide
theorem hpExp169693 : ¬ 169693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169709 : Nat.Prime 169709 := by norm_num
theorem hc1169709 : (K28Cubic.c1 : ZMod 169709) ≠ 0 := by decide
theorem hpExp169709 : ¬ 169709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169733 : Nat.Prime 169733 := by norm_num
theorem hc1169733 : (K28Cubic.c1 : ZMod 169733) ≠ 0 := by decide
theorem hpExp169733 : ¬ 169733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169751 : Nat.Prime 169751 := by norm_num
theorem hc1169751 : (K28Cubic.c1 : ZMod 169751) ≠ 0 := by decide
theorem hpExp169751 : ¬ 169751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169753 : Nat.Prime 169753 := by norm_num
theorem hc1169753 : (K28Cubic.c1 : ZMod 169753) ≠ 0 := by decide
theorem hpExp169753 : ¬ 169753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169769 : Nat.Prime 169769 := by norm_num
theorem hc1169769 : (K28Cubic.c1 : ZMod 169769) ≠ 0 := by decide
theorem hpExp169769 : ¬ 169769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169777 : Nat.Prime 169777 := by norm_num
theorem hc1169777 : (K28Cubic.c1 : ZMod 169777) ≠ 0 := by decide
theorem hpExp169777 : ¬ 169777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169789 : Nat.Prime 169789 := by norm_num
theorem hc1169789 : (K28Cubic.c1 : ZMod 169789) ≠ 0 := by decide
theorem hpExp169789 : ¬ 169789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169817 : Nat.Prime 169817 := by norm_num
theorem hc1169817 : (K28Cubic.c1 : ZMod 169817) ≠ 0 := by decide
theorem hpExp169817 : ¬ 169817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169831 : Nat.Prime 169831 := by norm_num
theorem hc1169831 : (K28Cubic.c1 : ZMod 169831) ≠ 0 := by decide
theorem hpExp169831 : ¬ 169831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169837 : Nat.Prime 169837 := by norm_num
theorem hc1169837 : (K28Cubic.c1 : ZMod 169837) ≠ 0 := by decide
theorem hpExp169837 : ¬ 169837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169843 : Nat.Prime 169843 := by norm_num
theorem hc1169843 : (K28Cubic.c1 : ZMod 169843) ≠ 0 := by decide
theorem hpExp169843 : ¬ 169843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169889 : Nat.Prime 169889 := by norm_num
theorem hc1169889 : (K28Cubic.c1 : ZMod 169889) ≠ 0 := by decide
theorem hpExp169889 : ¬ 169889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169891 : Nat.Prime 169891 := by norm_num
theorem hc1169891 : (K28Cubic.c1 : ZMod 169891) ≠ 0 := by decide
theorem hpExp169891 : ¬ 169891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169913 : Nat.Prime 169913 := by norm_num
theorem hc1169913 : (K28Cubic.c1 : ZMod 169913) ≠ 0 := by decide
theorem hpExp169913 : ¬ 169913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169919 : Nat.Prime 169919 := by norm_num
theorem hc1169919 : (K28Cubic.c1 : ZMod 169919) ≠ 0 := by decide
theorem hpExp169919 : ¬ 169919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169933 : Nat.Prime 169933 := by norm_num
theorem hc1169933 : (K28Cubic.c1 : ZMod 169933) ≠ 0 := by decide
theorem hpExp169933 : ¬ 169933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169937 : Nat.Prime 169937 := by norm_num
theorem hc1169937 : (K28Cubic.c1 : ZMod 169937) ≠ 0 := by decide
theorem hpExp169937 : ¬ 169937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169943 : Nat.Prime 169943 := by norm_num
theorem hc1169943 : (K28Cubic.c1 : ZMod 169943) ≠ 0 := by decide
theorem hpExp169943 : ¬ 169943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169951 : Nat.Prime 169951 := by norm_num
theorem hc1169951 : (K28Cubic.c1 : ZMod 169951) ≠ 0 := by decide
theorem hpExp169951 : ¬ 169951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169957 : Nat.Prime 169957 := by norm_num
theorem hc1169957 : (K28Cubic.c1 : ZMod 169957) ≠ 0 := by decide
theorem hpExp169957 : ¬ 169957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169987 : Nat.Prime 169987 := by norm_num
theorem hc1169987 : (K28Cubic.c1 : ZMod 169987) ≠ 0 := by decide
theorem hpExp169987 : ¬ 169987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp169991 : Nat.Prime 169991 := by norm_num
theorem hc1169991 : (K28Cubic.c1 : ZMod 169991) ≠ 0 := by decide
theorem hpExp169991 : ¬ 169991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 169991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170003 : Nat.Prime 170003 := by norm_num
theorem hc1170003 : (K28Cubic.c1 : ZMod 170003) ≠ 0 := by decide
theorem hpExp170003 : ¬ 170003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170047 : Nat.Prime 170047 := by norm_num
theorem hc1170047 : (K28Cubic.c1 : ZMod 170047) ≠ 0 := by decide
theorem hpExp170047 : ¬ 170047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170057 : Nat.Prime 170057 := by norm_num
theorem hc1170057 : (K28Cubic.c1 : ZMod 170057) ≠ 0 := by decide
theorem hpExp170057 : ¬ 170057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170063 : Nat.Prime 170063 := by norm_num
theorem hc1170063 : (K28Cubic.c1 : ZMod 170063) ≠ 0 := by decide
theorem hpExp170063 : ¬ 170063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170081 : Nat.Prime 170081 := by norm_num
theorem hc1170081 : (K28Cubic.c1 : ZMod 170081) ≠ 0 := by decide
theorem hpExp170081 : ¬ 170081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170099 : Nat.Prime 170099 := by norm_num
theorem hc1170099 : (K28Cubic.c1 : ZMod 170099) ≠ 0 := by decide
theorem hpExp170099 : ¬ 170099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170111 : Nat.Prime 170111 := by norm_num
theorem hc1170111 : (K28Cubic.c1 : ZMod 170111) ≠ 0 := by decide
theorem hpExp170111 : ¬ 170111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170123 : Nat.Prime 170123 := by norm_num
theorem hc1170123 : (K28Cubic.c1 : ZMod 170123) ≠ 0 := by decide
theorem hpExp170123 : ¬ 170123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170179 : Nat.Prime 170179 := by norm_num
theorem hc1170179 : (K28Cubic.c1 : ZMod 170179) ≠ 0 := by decide
theorem hpExp170179 : ¬ 170179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170207 : Nat.Prime 170207 := by norm_num
theorem hc1170207 : (K28Cubic.c1 : ZMod 170207) ≠ 0 := by decide
theorem hpExp170207 : ¬ 170207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170213 : Nat.Prime 170213 := by norm_num
theorem hc1170213 : (K28Cubic.c1 : ZMod 170213) ≠ 0 := by decide
theorem hpExp170213 : ¬ 170213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170239 : Nat.Prime 170239 := by norm_num
theorem hc1170239 : (K28Cubic.c1 : ZMod 170239) ≠ 0 := by decide
theorem hpExp170239 : ¬ 170239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170249 : Nat.Prime 170249 := by norm_num
theorem hc1170249 : (K28Cubic.c1 : ZMod 170249) ≠ 0 := by decide
theorem hpExp170249 : ¬ 170249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170263 : Nat.Prime 170263 := by norm_num
theorem hc1170263 : (K28Cubic.c1 : ZMod 170263) ≠ 0 := by decide
theorem hpExp170263 : ¬ 170263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170267 : Nat.Prime 170267 := by norm_num
theorem hc1170267 : (K28Cubic.c1 : ZMod 170267) ≠ 0 := by decide
theorem hpExp170267 : ¬ 170267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170279 : Nat.Prime 170279 := by norm_num
theorem hc1170279 : (K28Cubic.c1 : ZMod 170279) ≠ 0 := by decide
theorem hpExp170279 : ¬ 170279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170299 : Nat.Prime 170299 := by norm_num
theorem hc1170299 : (K28Cubic.c1 : ZMod 170299) ≠ 0 := by decide
theorem hpExp170299 : ¬ 170299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170327 : Nat.Prime 170327 := by norm_num
theorem hc1170327 : (K28Cubic.c1 : ZMod 170327) ≠ 0 := by decide
theorem hpExp170327 : ¬ 170327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170341 : Nat.Prime 170341 := by norm_num
theorem hc1170341 : (K28Cubic.c1 : ZMod 170341) ≠ 0 := by decide
theorem hpExp170341 : ¬ 170341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170347 : Nat.Prime 170347 := by norm_num
theorem hc1170347 : (K28Cubic.c1 : ZMod 170347) ≠ 0 := by decide
theorem hpExp170347 : ¬ 170347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170353 : Nat.Prime 170353 := by norm_num
theorem hc1170353 : (K28Cubic.c1 : ZMod 170353) ≠ 0 := by decide
theorem hpExp170353 : ¬ 170353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170363 : Nat.Prime 170363 := by norm_num
theorem hc1170363 : (K28Cubic.c1 : ZMod 170363) ≠ 0 := by decide
theorem hpExp170363 : ¬ 170363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170369 : Nat.Prime 170369 := by norm_num
theorem hc1170369 : (K28Cubic.c1 : ZMod 170369) ≠ 0 := by decide
theorem hpExp170369 : ¬ 170369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp170371 : Nat.Prime 170371 := by norm_num
theorem hc1170371 : (K28Cubic.c1 : ZMod 170371) ≠ 0 := by decide
theorem hpExp170371 : ¬ 170371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 170371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block15360

/-- Raw-root certificates 15360 through 15615; original columns are stored explicitly. -/
def cert15360 : Fin 256 → RootCert := ![
  { original := ⟨15377, by norm_num⟩, p := 167623, hp := Block15360.hp167623, r := 99276, t := 58275, hrt := by decide, hc1 := Block15360.hc1167623, hpExp := Block15360.hpExp167623, ht := by decide },
  { original := ⟨15378, by norm_num⟩, p := 167627, hp := Block15360.hp167627, r := 18764, t := 117494, hrt := by decide, hc1 := Block15360.hc1167627, hpExp := Block15360.hpExp167627, ht := by decide },
  { original := ⟨15379, by norm_num⟩, p := 167627, hp := Block15360.hp167627, r := 78638, t := 87853, hrt := by decide, hc1 := Block15360.hc1167627, hpExp := Block15360.hpExp167627, ht := by decide },
  { original := ⟨15380, by norm_num⟩, p := 167627, hp := Block15360.hp167627, r := 140240, t := 129907, hrt := by decide, hc1 := Block15360.hc1167627, hpExp := Block15360.hpExp167627, ht := by decide },
  { original := ⟨15381, by norm_num⟩, p := 167641, hp := Block15360.hp167641, r := 60933, t := 155420, hrt := by decide, hc1 := Block15360.hc1167641, hpExp := Block15360.hpExp167641, ht := by decide },
  { original := ⟨15382, by norm_num⟩, p := 167641, hp := Block15360.hp167641, r := 135429, t := 90645, hrt := by decide, hc1 := Block15360.hc1167641, hpExp := Block15360.hpExp167641, ht := by decide },
  { original := ⟨15383, by norm_num⟩, p := 167641, hp := Block15360.hp167641, r := 151259, t := 89217, hrt := by decide, hc1 := Block15360.hc1167641, hpExp := Block15360.hpExp167641, ht := by decide },
  { original := ⟨15384, by norm_num⟩, p := 167663, hp := Block15360.hp167663, r := 55491, t := 4230, hrt := by decide, hc1 := Block15360.hc1167663, hpExp := Block15360.hpExp167663, ht := by decide },
  { original := ⟨15385, by norm_num⟩, p := 167747, hp := Block15360.hp167747, r := 45345, t := 30587, hrt := by decide, hc1 := Block15360.hc1167747, hpExp := Block15360.hpExp167747, ht := by decide },
  { original := ⟨15386, by norm_num⟩, p := 167747, hp := Block15360.hp167747, r := 48583, t := 35747, hrt := by decide, hc1 := Block15360.hc1167747, hpExp := Block15360.hpExp167747, ht := by decide },
  { original := ⟨15387, by norm_num⟩, p := 167747, hp := Block15360.hp167747, r := 62352, t := 101413, hrt := by decide, hc1 := Block15360.hc1167747, hpExp := Block15360.hpExp167747, ht := by decide },
  { original := ⟨15388, by norm_num⟩, p := 167759, hp := Block15360.hp167759, r := 103783, t := 13959, hrt := by decide, hc1 := Block15360.hc1167759, hpExp := Block15360.hpExp167759, ht := by decide },
  { original := ⟨15389, by norm_num⟩, p := 167771, hp := Block15360.hp167771, r := 5959, t := 118842, hrt := by decide, hc1 := Block15360.hc1167771, hpExp := Block15360.hpExp167771, ht := by decide },
  { original := ⟨15390, by norm_num⟩, p := 167777, hp := Block15360.hp167777, r := 149276, t := 49256, hrt := by decide, hc1 := Block15360.hc1167777, hpExp := Block15360.hpExp167777, ht := by decide },
  { original := ⟨15391, by norm_num⟩, p := 167779, hp := Block15360.hp167779, r := 120450, t := 78421, hrt := by decide, hc1 := Block15360.hc1167779, hpExp := Block15360.hpExp167779, ht := by decide },
  { original := ⟨15392, by norm_num⟩, p := 167809, hp := Block15360.hp167809, r := 145572, t := 111178, hrt := by decide, hc1 := Block15360.hc1167809, hpExp := Block15360.hpExp167809, ht := by decide },
  { original := ⟨15393, by norm_num⟩, p := 167861, hp := Block15360.hp167861, r := 151778, t := 42246, hrt := by decide, hc1 := Block15360.hc1167861, hpExp := Block15360.hpExp167861, ht := by decide },
  { original := ⟨15394, by norm_num⟩, p := 167863, hp := Block15360.hp167863, r := 5161, t := 50200, hrt := by decide, hc1 := Block15360.hc1167863, hpExp := Block15360.hpExp167863, ht := by decide },
  { original := ⟨15395, by norm_num⟩, p := 167863, hp := Block15360.hp167863, r := 78930, t := 149937, hrt := by decide, hc1 := Block15360.hc1167863, hpExp := Block15360.hpExp167863, ht := by decide },
  { original := ⟨15396, by norm_num⟩, p := 167863, hp := Block15360.hp167863, r := 149951, t := 135589, hrt := by decide, hc1 := Block15360.hc1167863, hpExp := Block15360.hpExp167863, ht := by decide },
  { original := ⟨15397, by norm_num⟩, p := 167873, hp := Block15360.hp167873, r := 61613, t := 156093, hrt := by decide, hc1 := Block15360.hc1167873, hpExp := Block15360.hpExp167873, ht := by decide },
  { original := ⟨15398, by norm_num⟩, p := 167873, hp := Block15360.hp167873, r := 121657, t := 153055, hrt := by decide, hc1 := Block15360.hc1167873, hpExp := Block15360.hpExp167873, ht := by decide },
  { original := ⟨15399, by norm_num⟩, p := 167873, hp := Block15360.hp167873, r := 139037, t := 26598, hrt := by decide, hc1 := Block15360.hc1167873, hpExp := Block15360.hpExp167873, ht := by decide },
  { original := ⟨15400, by norm_num⟩, p := 167879, hp := Block15360.hp167879, r := 53542, t := 144605, hrt := by decide, hc1 := Block15360.hc1167879, hpExp := Block15360.hpExp167879, ht := by decide },
  { original := ⟨15401, by norm_num⟩, p := 167879, hp := Block15360.hp167879, r := 62052, t := 119026, hrt := by decide, hc1 := Block15360.hc1167879, hpExp := Block15360.hpExp167879, ht := by decide },
  { original := ⟨15402, by norm_num⟩, p := 167879, hp := Block15360.hp167879, r := 136415, t := 72127, hrt := by decide, hc1 := Block15360.hc1167879, hpExp := Block15360.hpExp167879, ht := by decide },
  { original := ⟨15403, by norm_num⟩, p := 167911, hp := Block15360.hp167911, r := 84781, t := 19646, hrt := by decide, hc1 := Block15360.hc1167911, hpExp := Block15360.hpExp167911, ht := by decide },
  { original := ⟨15404, by norm_num⟩, p := 167917, hp := Block15360.hp167917, r := 101702, t := 138171, hrt := by decide, hc1 := Block15360.hc1167917, hpExp := Block15360.hpExp167917, ht := by decide },
  { original := ⟨15405, by norm_num⟩, p := 167971, hp := Block15360.hp167971, r := 61968, t := 58611, hrt := by decide, hc1 := Block15360.hc1167971, hpExp := Block15360.hpExp167971, ht := by decide },
  { original := ⟨15406, by norm_num⟩, p := 167971, hp := Block15360.hp167971, r := 103161, t := 75031, hrt := by decide, hc1 := Block15360.hc1167971, hpExp := Block15360.hpExp167971, ht := by decide },
  { original := ⟨15407, by norm_num⟩, p := 167971, hp := Block15360.hp167971, r := 136349, t := 34329, hrt := by decide, hc1 := Block15360.hc1167971, hpExp := Block15360.hpExp167971, ht := by decide },
  { original := ⟨15408, by norm_num⟩, p := 168013, hp := Block15360.hp168013, r := 61443, t := 61790, hrt := by decide, hc1 := Block15360.hc1168013, hpExp := Block15360.hpExp168013, ht := by decide },
  { original := ⟨15409, by norm_num⟩, p := 168023, hp := Block15360.hp168023, r := 148, t := 160846, hrt := by decide, hc1 := Block15360.hc1168023, hpExp := Block15360.hpExp168023, ht := by decide },
  { original := ⟨15410, by norm_num⟩, p := 168023, hp := Block15360.hp168023, r := 59619, t := 60492, hrt := by decide, hc1 := Block15360.hc1168023, hpExp := Block15360.hpExp168023, ht := by decide },
  { original := ⟨15411, by norm_num⟩, p := 168023, hp := Block15360.hp168023, r := 127630, t := 114708, hrt := by decide, hc1 := Block15360.hc1168023, hpExp := Block15360.hpExp168023, ht := by decide },
  { original := ⟨15412, by norm_num⟩, p := 168037, hp := Block15360.hp168037, r := 1845, t := 75500, hrt := by decide, hc1 := Block15360.hc1168037, hpExp := Block15360.hpExp168037, ht := by decide },
  { original := ⟨15413, by norm_num⟩, p := 168043, hp := Block15360.hp168043, r := 8268, t := 128250, hrt := by decide, hc1 := Block15360.hc1168043, hpExp := Block15360.hpExp168043, ht := by decide },
  { original := ⟨15414, by norm_num⟩, p := 168067, hp := Block15360.hp168067, r := 103862, t := 36603, hrt := by decide, hc1 := Block15360.hc1168067, hpExp := Block15360.hpExp168067, ht := by decide },
  { original := ⟨15415, by norm_num⟩, p := 168083, hp := Block15360.hp168083, r := 162592, t := 41511, hrt := by decide, hc1 := Block15360.hc1168083, hpExp := Block15360.hpExp168083, ht := by decide },
  { original := ⟨15416, by norm_num⟩, p := 168089, hp := Block15360.hp168089, r := 20378, t := 145015, hrt := by decide, hc1 := Block15360.hc1168089, hpExp := Block15360.hpExp168089, ht := by decide },
  { original := ⟨15417, by norm_num⟩, p := 168109, hp := Block15360.hp168109, r := 25345, t := 69327, hrt := by decide, hc1 := Block15360.hc1168109, hpExp := Block15360.hpExp168109, ht := by decide },
  { original := ⟨15418, by norm_num⟩, p := 168151, hp := Block15360.hp168151, r := 62927, t := 102954, hrt := by decide, hc1 := Block15360.hc1168151, hpExp := Block15360.hpExp168151, ht := by decide },
  { original := ⟨15419, by norm_num⟩, p := 168151, hp := Block15360.hp168151, r := 107382, t := 28552, hrt := by decide, hc1 := Block15360.hc1168151, hpExp := Block15360.hpExp168151, ht := by decide },
  { original := ⟨15420, by norm_num⟩, p := 168151, hp := Block15360.hp168151, r := 130094, t := 36645, hrt := by decide, hc1 := Block15360.hc1168151, hpExp := Block15360.hpExp168151, ht := by decide },
  { original := ⟨15421, by norm_num⟩, p := 168193, hp := Block15360.hp168193, r := 95465, t := 156362, hrt := by decide, hc1 := Block15360.hc1168193, hpExp := Block15360.hpExp168193, ht := by decide },
  { original := ⟨15422, by norm_num⟩, p := 168197, hp := Block15360.hp168197, r := 24949, t := 96753, hrt := by decide, hc1 := Block15360.hc1168197, hpExp := Block15360.hpExp168197, ht := by decide },
  { original := ⟨15423, by norm_num⟩, p := 168211, hp := Block15360.hp168211, r := 121331, t := 55270, hrt := by decide, hc1 := Block15360.hc1168211, hpExp := Block15360.hpExp168211, ht := by decide },
  { original := ⟨15424, by norm_num⟩, p := 168227, hp := Block15360.hp168227, r := 76926, t := 77746, hrt := by decide, hc1 := Block15360.hc1168227, hpExp := Block15360.hpExp168227, ht := by decide },
  { original := ⟨15425, by norm_num⟩, p := 168227, hp := Block15360.hp168227, r := 118210, t := 83133, hrt := by decide, hc1 := Block15360.hc1168227, hpExp := Block15360.hpExp168227, ht := by decide },
  { original := ⟨15426, by norm_num⟩, p := 168227, hp := Block15360.hp168227, r := 154056, t := 7348, hrt := by decide, hc1 := Block15360.hc1168227, hpExp := Block15360.hpExp168227, ht := by decide },
  { original := ⟨15427, by norm_num⟩, p := 168247, hp := Block15360.hp168247, r := 116383, t := 12402, hrt := by decide, hc1 := Block15360.hc1168247, hpExp := Block15360.hpExp168247, ht := by decide },
  { original := ⟨15428, by norm_num⟩, p := 168253, hp := Block15360.hp168253, r := 503, t := 39815, hrt := by decide, hc1 := Block15360.hc1168253, hpExp := Block15360.hpExp168253, ht := by decide },
  { original := ⟨15429, by norm_num⟩, p := 168253, hp := Block15360.hp168253, r := 3463, t := 129436, hrt := by decide, hc1 := Block15360.hc1168253, hpExp := Block15360.hpExp168253, ht := by decide },
  { original := ⟨15430, by norm_num⟩, p := 168253, hp := Block15360.hp168253, r := 99749, t := 167255, hrt := by decide, hc1 := Block15360.hc1168253, hpExp := Block15360.hpExp168253, ht := by decide },
  { original := ⟨15431, by norm_num⟩, p := 168263, hp := Block15360.hp168263, r := 20784, t := 161481, hrt := by decide, hc1 := Block15360.hc1168263, hpExp := Block15360.hpExp168263, ht := by decide },
  { original := ⟨15432, by norm_num⟩, p := 168263, hp := Block15360.hp168263, r := 40301, t := 118594, hrt := by decide, hc1 := Block15360.hc1168263, hpExp := Block15360.hpExp168263, ht := by decide },
  { original := ⟨15433, by norm_num⟩, p := 168263, hp := Block15360.hp168263, r := 89685, t := 56451, hrt := by decide, hc1 := Block15360.hc1168263, hpExp := Block15360.hpExp168263, ht := by decide },
  { original := ⟨15434, by norm_num⟩, p := 168277, hp := Block15360.hp168277, r := 163734, t := 129068, hrt := by decide, hc1 := Block15360.hc1168277, hpExp := Block15360.hpExp168277, ht := by decide },
  { original := ⟨15435, by norm_num⟩, p := 168293, hp := Block15360.hp168293, r := 114110, t := 73634, hrt := by decide, hc1 := Block15360.hc1168293, hpExp := Block15360.hpExp168293, ht := by decide },
  { original := ⟨15436, by norm_num⟩, p := 168323, hp := Block15360.hp168323, r := 136360, t := 96752, hrt := by decide, hc1 := Block15360.hc1168323, hpExp := Block15360.hpExp168323, ht := by decide },
  { original := ⟨15437, by norm_num⟩, p := 168331, hp := Block15360.hp168331, r := 15480, t := 22442, hrt := by decide, hc1 := Block15360.hc1168331, hpExp := Block15360.hpExp168331, ht := by decide },
  { original := ⟨15438, by norm_num⟩, p := 168331, hp := Block15360.hp168331, r := 55187, t := 86663, hrt := by decide, hc1 := Block15360.hc1168331, hpExp := Block15360.hpExp168331, ht := by decide },
  { original := ⟨15439, by norm_num⟩, p := 168331, hp := Block15360.hp168331, r := 77456, t := 59226, hrt := by decide, hc1 := Block15360.hc1168331, hpExp := Block15360.hpExp168331, ht := by decide },
  { original := ⟨15440, by norm_num⟩, p := 168347, hp := Block15360.hp168347, r := 123306, t := 37770, hrt := by decide, hc1 := Block15360.hc1168347, hpExp := Block15360.hpExp168347, ht := by decide },
  { original := ⟨15441, by norm_num⟩, p := 168347, hp := Block15360.hp168347, r := 137078, t := 129554, hrt := by decide, hc1 := Block15360.hc1168347, hpExp := Block15360.hpExp168347, ht := by decide },
  { original := ⟨15442, by norm_num⟩, p := 168347, hp := Block15360.hp168347, r := 145312, t := 1023, hrt := by decide, hc1 := Block15360.hc1168347, hpExp := Block15360.hpExp168347, ht := by decide },
  { original := ⟨15443, by norm_num⟩, p := 168391, hp := Block15360.hp168391, r := 157719, t := 161512, hrt := by decide, hc1 := Block15360.hc1168391, hpExp := Block15360.hpExp168391, ht := by decide },
  { original := ⟨15444, by norm_num⟩, p := 168409, hp := Block15360.hp168409, r := 118717, t := 136969, hrt := by decide, hc1 := Block15360.hc1168409, hpExp := Block15360.hpExp168409, ht := by decide },
  { original := ⟨15445, by norm_num⟩, p := 168433, hp := Block15360.hp168433, r := 81693, t := 120844, hrt := by decide, hc1 := Block15360.hc1168433, hpExp := Block15360.hpExp168433, ht := by decide },
  { original := ⟨15446, by norm_num⟩, p := 168433, hp := Block15360.hp168433, r := 88195, t := 9198, hrt := by decide, hc1 := Block15360.hc1168433, hpExp := Block15360.hpExp168433, ht := by decide },
  { original := ⟨15447, by norm_num⟩, p := 168433, hp := Block15360.hp168433, r := 106611, t := 38391, hrt := by decide, hc1 := Block15360.hc1168433, hpExp := Block15360.hpExp168433, ht := by decide },
  { original := ⟨15448, by norm_num⟩, p := 168449, hp := Block15360.hp168449, r := 66223, t := 57055, hrt := by decide, hc1 := Block15360.hc1168449, hpExp := Block15360.hpExp168449, ht := by decide },
  { original := ⟨15449, by norm_num⟩, p := 168449, hp := Block15360.hp168449, r := 91035, t := 104482, hrt := by decide, hc1 := Block15360.hc1168449, hpExp := Block15360.hpExp168449, ht := by decide },
  { original := ⟨15450, by norm_num⟩, p := 168449, hp := Block15360.hp168449, r := 134005, t := 6912, hrt := by decide, hc1 := Block15360.hc1168449, hpExp := Block15360.hpExp168449, ht := by decide },
  { original := ⟨15451, by norm_num⟩, p := 168451, hp := Block15360.hp168451, r := 42547, t := 31741, hrt := by decide, hc1 := Block15360.hc1168451, hpExp := Block15360.hpExp168451, ht := by decide },
  { original := ⟨15452, by norm_num⟩, p := 168457, hp := Block15360.hp168457, r := 3314, t := 133267, hrt := by decide, hc1 := Block15360.hc1168457, hpExp := Block15360.hpExp168457, ht := by decide },
  { original := ⟨15453, by norm_num⟩, p := 168457, hp := Block15360.hp168457, r := 75519, t := 33219, hrt := by decide, hc1 := Block15360.hc1168457, hpExp := Block15360.hpExp168457, ht := by decide },
  { original := ⟨15454, by norm_num⟩, p := 168457, hp := Block15360.hp168457, r := 138966, t := 1971, hrt := by decide, hc1 := Block15360.hc1168457, hpExp := Block15360.hpExp168457, ht := by decide },
  { original := ⟨15455, by norm_num⟩, p := 168463, hp := Block15360.hp168463, r := 83580, t := 129940, hrt := by decide, hc1 := Block15360.hc1168463, hpExp := Block15360.hpExp168463, ht := by decide },
  { original := ⟨15456, by norm_num⟩, p := 168491, hp := Block15360.hp168491, r := 56035, t := 67167, hrt := by decide, hc1 := Block15360.hc1168491, hpExp := Block15360.hpExp168491, ht := by decide },
  { original := ⟨15457, by norm_num⟩, p := 168491, hp := Block15360.hp168491, r := 104026, t := 122643, hrt := by decide, hc1 := Block15360.hc1168491, hpExp := Block15360.hpExp168491, ht := by decide },
  { original := ⟨15458, by norm_num⟩, p := 168491, hp := Block15360.hp168491, r := 127004, t := 147172, hrt := by decide, hc1 := Block15360.hc1168491, hpExp := Block15360.hpExp168491, ht := by decide },
  { original := ⟨15459, by norm_num⟩, p := 168499, hp := Block15360.hp168499, r := 54708, t := 141262, hrt := by decide, hc1 := Block15360.hc1168499, hpExp := Block15360.hpExp168499, ht := by decide },
  { original := ⟨15460, by norm_num⟩, p := 168499, hp := Block15360.hp168499, r := 95094, t := 101889, hrt := by decide, hc1 := Block15360.hc1168499, hpExp := Block15360.hpExp168499, ht := by decide },
  { original := ⟨15461, by norm_num⟩, p := 168499, hp := Block15360.hp168499, r := 136839, t := 93847, hrt := by decide, hc1 := Block15360.hc1168499, hpExp := Block15360.hpExp168499, ht := by decide },
  { original := ⟨15462, by norm_num⟩, p := 168533, hp := Block15360.hp168533, r := 126333, t := 12267, hrt := by decide, hc1 := Block15360.hc1168533, hpExp := Block15360.hpExp168533, ht := by decide },
  { original := ⟨15463, by norm_num⟩, p := 168541, hp := Block15360.hp168541, r := 49796, t := 4552, hrt := by decide, hc1 := Block15360.hc1168541, hpExp := Block15360.hpExp168541, ht := by decide },
  { original := ⟨15464, by norm_num⟩, p := 168601, hp := Block15360.hp168601, r := 77542, t := 27713, hrt := by decide, hc1 := Block15360.hc1168601, hpExp := Block15360.hpExp168601, ht := by decide },
  { original := ⟨15465, by norm_num⟩, p := 168629, hp := Block15360.hp168629, r := 60177, t := 162437, hrt := by decide, hc1 := Block15360.hc1168629, hpExp := Block15360.hpExp168629, ht := by decide },
  { original := ⟨15466, by norm_num⟩, p := 168631, hp := Block15360.hp168631, r := 127919, t := 78850, hrt := by decide, hc1 := Block15360.hc1168631, hpExp := Block15360.hpExp168631, ht := by decide },
  { original := ⟨15467, by norm_num⟩, p := 168643, hp := Block15360.hp168643, r := 37879, t := 60036, hrt := by decide, hc1 := Block15360.hc1168643, hpExp := Block15360.hpExp168643, ht := by decide },
  { original := ⟨15468, by norm_num⟩, p := 168677, hp := Block15360.hp168677, r := 108626, t := 9114, hrt := by decide, hc1 := Block15360.hc1168677, hpExp := Block15360.hpExp168677, ht := by decide },
  { original := ⟨15469, by norm_num⟩, p := 168697, hp := Block15360.hp168697, r := 91595, t := 67089, hrt := by decide, hc1 := Block15360.hc1168697, hpExp := Block15360.hpExp168697, ht := by decide },
  { original := ⟨15470, by norm_num⟩, p := 168713, hp := Block15360.hp168713, r := 141685, t := 14205, hrt := by decide, hc1 := Block15360.hc1168713, hpExp := Block15360.hpExp168713, ht := by decide },
  { original := ⟨15471, by norm_num⟩, p := 168731, hp := Block15360.hp168731, r := 115660, t := 128404, hrt := by decide, hc1 := Block15360.hc1168731, hpExp := Block15360.hpExp168731, ht := by decide },
  { original := ⟨15472, by norm_num⟩, p := 168737, hp := Block15360.hp168737, r := 71572, t := 41462, hrt := by decide, hc1 := Block15360.hc1168737, hpExp := Block15360.hpExp168737, ht := by decide },
  { original := ⟨15473, by norm_num⟩, p := 168743, hp := Block15360.hp168743, r := 83610, t := 116637, hrt := by decide, hc1 := Block15360.hc1168743, hpExp := Block15360.hpExp168743, ht := by decide },
  { original := ⟨15474, by norm_num⟩, p := 168761, hp := Block15360.hp168761, r := 10970, t := 106558, hrt := by decide, hc1 := Block15360.hc1168761, hpExp := Block15360.hpExp168761, ht := by decide },
  { original := ⟨15475, by norm_num⟩, p := 168769, hp := Block15360.hp168769, r := 88484, t := 35886, hrt := by decide, hc1 := Block15360.hc1168769, hpExp := Block15360.hpExp168769, ht := by decide },
  { original := ⟨15476, by norm_num⟩, p := 168769, hp := Block15360.hp168769, r := 93601, t := 15614, hrt := by decide, hc1 := Block15360.hc1168769, hpExp := Block15360.hpExp168769, ht := by decide },
  { original := ⟨15477, by norm_num⟩, p := 168769, hp := Block15360.hp168769, r := 107861, t := 117269, hrt := by decide, hc1 := Block15360.hc1168769, hpExp := Block15360.hpExp168769, ht := by decide },
  { original := ⟨15478, by norm_num⟩, p := 168781, hp := Block15360.hp168781, r := 106071, t := 56166, hrt := by decide, hc1 := Block15360.hc1168781, hpExp := Block15360.hpExp168781, ht := by decide },
  { original := ⟨15479, by norm_num⟩, p := 168851, hp := Block15360.hp168851, r := 164459, t := 67555, hrt := by decide, hc1 := Block15360.hc1168851, hpExp := Block15360.hpExp168851, ht := by decide },
  { original := ⟨15480, by norm_num⟩, p := 168863, hp := Block15360.hp168863, r := 132569, t := 47984, hrt := by decide, hc1 := Block15360.hc1168863, hpExp := Block15360.hpExp168863, ht := by decide },
  { original := ⟨15481, by norm_num⟩, p := 168887, hp := Block15360.hp168887, r := 32609, t := 139481, hrt := by decide, hc1 := Block15360.hc1168887, hpExp := Block15360.hpExp168887, ht := by decide },
  { original := ⟨15482, by norm_num⟩, p := 168887, hp := Block15360.hp168887, r := 72767, t := 112247, hrt := by decide, hc1 := Block15360.hc1168887, hpExp := Block15360.hpExp168887, ht := by decide },
  { original := ⟨15483, by norm_num⟩, p := 168887, hp := Block15360.hp168887, r := 102137, t := 86046, hrt := by decide, hc1 := Block15360.hc1168887, hpExp := Block15360.hpExp168887, ht := by decide },
  { original := ⟨15484, by norm_num⟩, p := 168899, hp := Block15360.hp168899, r := 129118, t := 115036, hrt := by decide, hc1 := Block15360.hc1168899, hpExp := Block15360.hpExp168899, ht := by decide },
  { original := ⟨15485, by norm_num⟩, p := 168901, hp := Block15360.hp168901, r := 57260, t := 164173, hrt := by decide, hc1 := Block15360.hc1168901, hpExp := Block15360.hpExp168901, ht := by decide },
  { original := ⟨15486, by norm_num⟩, p := 168901, hp := Block15360.hp168901, r := 90169, t := 29528, hrt := by decide, hc1 := Block15360.hc1168901, hpExp := Block15360.hpExp168901, ht := by decide },
  { original := ⟨15487, by norm_num⟩, p := 168901, hp := Block15360.hp168901, r := 99550, t := 144101, hrt := by decide, hc1 := Block15360.hc1168901, hpExp := Block15360.hpExp168901, ht := by decide },
  { original := ⟨15488, by norm_num⟩, p := 168913, hp := Block15360.hp168913, r := 33347, t := 11224, hrt := by decide, hc1 := Block15360.hc1168913, hpExp := Block15360.hpExp168913, ht := by decide },
  { original := ⟨15489, by norm_num⟩, p := 168937, hp := Block15360.hp168937, r := 76006, t := 132517, hrt := by decide, hc1 := Block15360.hc1168937, hpExp := Block15360.hpExp168937, ht := by decide },
  { original := ⟨15490, by norm_num⟩, p := 168937, hp := Block15360.hp168937, r := 79908, t := 99180, hrt := by decide, hc1 := Block15360.hc1168937, hpExp := Block15360.hpExp168937, ht := by decide },
  { original := ⟨15491, by norm_num⟩, p := 168937, hp := Block15360.hp168937, r := 113670, t := 106177, hrt := by decide, hc1 := Block15360.hc1168937, hpExp := Block15360.hpExp168937, ht := by decide },
  { original := ⟨15492, by norm_num⟩, p := 168943, hp := Block15360.hp168943, r := 15885, t := 85967, hrt := by decide, hc1 := Block15360.hc1168943, hpExp := Block15360.hpExp168943, ht := by decide },
  { original := ⟨15493, by norm_num⟩, p := 168977, hp := Block15360.hp168977, r := 16477, t := 14516, hrt := by decide, hc1 := Block15360.hc1168977, hpExp := Block15360.hpExp168977, ht := by decide },
  { original := ⟨15494, by norm_num⟩, p := 168977, hp := Block15360.hp168977, r := 67755, t := 75090, hrt := by decide, hc1 := Block15360.hc1168977, hpExp := Block15360.hpExp168977, ht := by decide },
  { original := ⟨15495, by norm_num⟩, p := 168977, hp := Block15360.hp168977, r := 128549, t := 79371, hrt := by decide, hc1 := Block15360.hc1168977, hpExp := Block15360.hpExp168977, ht := by decide },
  { original := ⟨15496, by norm_num⟩, p := 169007, hp := Block15360.hp169007, r := 89915, t := 16481, hrt := by decide, hc1 := Block15360.hc1169007, hpExp := Block15360.hpExp169007, ht := by decide },
  { original := ⟨15497, by norm_num⟩, p := 169067, hp := Block15360.hp169067, r := 77031, t := 108316, hrt := by decide, hc1 := Block15360.hc1169067, hpExp := Block15360.hpExp169067, ht := by decide },
  { original := ⟨15498, by norm_num⟩, p := 169079, hp := Block15360.hp169079, r := 72138, t := 71553, hrt := by decide, hc1 := Block15360.hc1169079, hpExp := Block15360.hpExp169079, ht := by decide },
  { original := ⟨15499, by norm_num⟩, p := 169079, hp := Block15360.hp169079, r := 73504, t := 2941, hrt := by decide, hc1 := Block15360.hc1169079, hpExp := Block15360.hpExp169079, ht := by decide },
  { original := ⟨15500, by norm_num⟩, p := 169079, hp := Block15360.hp169079, r := 163942, t := 94585, hrt := by decide, hc1 := Block15360.hc1169079, hpExp := Block15360.hpExp169079, ht := by decide },
  { original := ⟨15501, by norm_num⟩, p := 169129, hp := Block15360.hp169129, r := 102019, t := 136862, hrt := by decide, hc1 := Block15360.hc1169129, hpExp := Block15360.hpExp169129, ht := by decide },
  { original := ⟨15502, by norm_num⟩, p := 169151, hp := Block15360.hp169151, r := 84965, t := 95256, hrt := by decide, hc1 := Block15360.hc1169151, hpExp := Block15360.hpExp169151, ht := by decide },
  { original := ⟨15503, by norm_num⟩, p := 169151, hp := Block15360.hp169151, r := 109098, t := 136964, hrt := by decide, hc1 := Block15360.hc1169151, hpExp := Block15360.hpExp169151, ht := by decide },
  { original := ⟨15504, by norm_num⟩, p := 169151, hp := Block15360.hp169151, r := 140310, t := 106082, hrt := by decide, hc1 := Block15360.hc1169151, hpExp := Block15360.hpExp169151, ht := by decide },
  { original := ⟨15505, by norm_num⟩, p := 169159, hp := Block15360.hp169159, r := 14978, t := 17953, hrt := by decide, hc1 := Block15360.hc1169159, hpExp := Block15360.hpExp169159, ht := by decide },
  { original := ⟨15506, by norm_num⟩, p := 169181, hp := Block15360.hp169181, r := 70815, t := 70651, hrt := by decide, hc1 := Block15360.hc1169181, hpExp := Block15360.hpExp169181, ht := by decide },
  { original := ⟨15507, by norm_num⟩, p := 169199, hp := Block15360.hp169199, r := 46389, t := 151092, hrt := by decide, hc1 := Block15360.hc1169199, hpExp := Block15360.hpExp169199, ht := by decide },
  { original := ⟨15508, by norm_num⟩, p := 169199, hp := Block15360.hp169199, r := 109825, t := 21804, hrt := by decide, hc1 := Block15360.hc1169199, hpExp := Block15360.hpExp169199, ht := by decide },
  { original := ⟨15509, by norm_num⟩, p := 169199, hp := Block15360.hp169199, r := 127839, t := 165502, hrt := by decide, hc1 := Block15360.hc1169199, hpExp := Block15360.hpExp169199, ht := by decide },
  { original := ⟨15510, by norm_num⟩, p := 169217, hp := Block15360.hp169217, r := 152272, t := 9222, hrt := by decide, hc1 := Block15360.hc1169217, hpExp := Block15360.hpExp169217, ht := by decide },
  { original := ⟨15511, by norm_num⟩, p := 169219, hp := Block15360.hp169219, r := 57529, t := 114392, hrt := by decide, hc1 := Block15360.hc1169219, hpExp := Block15360.hpExp169219, ht := by decide },
  { original := ⟨15512, by norm_num⟩, p := 169219, hp := Block15360.hp169219, r := 88586, t := 56298, hrt := by decide, hc1 := Block15360.hc1169219, hpExp := Block15360.hpExp169219, ht := by decide },
  { original := ⟨15513, by norm_num⟩, p := 169219, hp := Block15360.hp169219, r := 143375, t := 167748, hrt := by decide, hc1 := Block15360.hc1169219, hpExp := Block15360.hpExp169219, ht := by decide },
  { original := ⟨15514, by norm_num⟩, p := 169241, hp := Block15360.hp169241, r := 118457, t := 156863, hrt := by decide, hc1 := Block15360.hc1169241, hpExp := Block15360.hpExp169241, ht := by decide },
  { original := ⟨15515, by norm_num⟩, p := 169243, hp := Block15360.hp169243, r := 49446, t := 17761, hrt := by decide, hc1 := Block15360.hc1169243, hpExp := Block15360.hpExp169243, ht := by decide },
  { original := ⟨15516, by norm_num⟩, p := 169243, hp := Block15360.hp169243, r := 152986, t := 83157, hrt := by decide, hc1 := Block15360.hc1169243, hpExp := Block15360.hpExp169243, ht := by decide },
  { original := ⟨15517, by norm_num⟩, p := 169243, hp := Block15360.hp169243, r := 157308, t := 68325, hrt := by decide, hc1 := Block15360.hc1169243, hpExp := Block15360.hpExp169243, ht := by decide },
  { original := ⟨15518, by norm_num⟩, p := 169249, hp := Block15360.hp169249, r := 25160, t := 2396, hrt := by decide, hc1 := Block15360.hc1169249, hpExp := Block15360.hpExp169249, ht := by decide },
  { original := ⟨15519, by norm_num⟩, p := 169259, hp := Block15360.hp169259, r := 462, t := 60375, hrt := by decide, hc1 := Block15360.hc1169259, hpExp := Block15360.hpExp169259, ht := by decide },
  { original := ⟨15520, by norm_num⟩, p := 169259, hp := Block15360.hp169259, r := 31897, t := 1929, hrt := by decide, hc1 := Block15360.hc1169259, hpExp := Block15360.hpExp169259, ht := by decide },
  { original := ⟨15521, by norm_num⟩, p := 169259, hp := Block15360.hp169259, r := 136791, t := 106955, hrt := by decide, hc1 := Block15360.hc1169259, hpExp := Block15360.hpExp169259, ht := by decide },
  { original := ⟨15522, by norm_num⟩, p := 169307, hp := Block15360.hp169307, r := 150053, t := 144406, hrt := by decide, hc1 := Block15360.hc1169307, hpExp := Block15360.hpExp169307, ht := by decide },
  { original := ⟨15523, by norm_num⟩, p := 169313, hp := Block15360.hp169313, r := 20462, t := 131352, hrt := by decide, hc1 := Block15360.hc1169313, hpExp := Block15360.hpExp169313, ht := by decide },
  { original := ⟨15524, by norm_num⟩, p := 169313, hp := Block15360.hp169313, r := 84406, t := 52553, hrt := by decide, hc1 := Block15360.hc1169313, hpExp := Block15360.hpExp169313, ht := by decide },
  { original := ⟨15525, by norm_num⟩, p := 169313, hp := Block15360.hp169313, r := 164301, t := 154721, hrt := by decide, hc1 := Block15360.hc1169313, hpExp := Block15360.hpExp169313, ht := by decide },
  { original := ⟨15526, by norm_num⟩, p := 169319, hp := Block15360.hp169319, r := 15587, t := 62105, hrt := by decide, hc1 := Block15360.hc1169319, hpExp := Block15360.hpExp169319, ht := by decide },
  { original := ⟨15527, by norm_num⟩, p := 169319, hp := Block15360.hp169319, r := 127334, t := 165608, hrt := by decide, hc1 := Block15360.hc1169319, hpExp := Block15360.hpExp169319, ht := by decide },
  { original := ⟨15528, by norm_num⟩, p := 169319, hp := Block15360.hp169319, r := 134647, t := 110925, hrt := by decide, hc1 := Block15360.hc1169319, hpExp := Block15360.hpExp169319, ht := by decide },
  { original := ⟨15529, by norm_num⟩, p := 169321, hp := Block15360.hp169321, r := 29369, t := 95203, hrt := by decide, hc1 := Block15360.hc1169321, hpExp := Block15360.hpExp169321, ht := by decide },
  { original := ⟨15530, by norm_num⟩, p := 169373, hp := Block15360.hp169373, r := 42187, t := 41856, hrt := by decide, hc1 := Block15360.hc1169373, hpExp := Block15360.hpExp169373, ht := by decide },
  { original := ⟨15531, by norm_num⟩, p := 169399, hp := Block15360.hp169399, r := 64921, t := 159457, hrt := by decide, hc1 := Block15360.hc1169399, hpExp := Block15360.hpExp169399, ht := by decide },
  { original := ⟨15532, by norm_num⟩, p := 169457, hp := Block15360.hp169457, r := 20915, t := 27153, hrt := by decide, hc1 := Block15360.hc1169457, hpExp := Block15360.hpExp169457, ht := by decide },
  { original := ⟨15533, by norm_num⟩, p := 169457, hp := Block15360.hp169457, r := 71984, t := 66641, hrt := by decide, hc1 := Block15360.hc1169457, hpExp := Block15360.hpExp169457, ht := by decide },
  { original := ⟨15534, by norm_num⟩, p := 169457, hp := Block15360.hp169457, r := 132376, t := 75663, hrt := by decide, hc1 := Block15360.hc1169457, hpExp := Block15360.hpExp169457, ht := by decide },
  { original := ⟨15535, by norm_num⟩, p := 169471, hp := Block15360.hp169471, r := 43202, t := 67854, hrt := by decide, hc1 := Block15360.hc1169471, hpExp := Block15360.hpExp169471, ht := by decide },
  { original := ⟨15536, by norm_num⟩, p := 169483, hp := Block15360.hp169483, r := 105326, t := 158096, hrt := by decide, hc1 := Block15360.hc1169483, hpExp := Block15360.hpExp169483, ht := by decide },
  { original := ⟨15537, by norm_num⟩, p := 169489, hp := Block15360.hp169489, r := 167652, t := 3019, hrt := by decide, hc1 := Block15360.hc1169489, hpExp := Block15360.hpExp169489, ht := by decide },
  { original := ⟨15538, by norm_num⟩, p := 169493, hp := Block15360.hp169493, r := 66861, t := 159718, hrt := by decide, hc1 := Block15360.hc1169493, hpExp := Block15360.hpExp169493, ht := by decide },
  { original := ⟨15539, by norm_num⟩, p := 169501, hp := Block15360.hp169501, r := 90074, t := 80494, hrt := by decide, hc1 := Block15360.hc1169501, hpExp := Block15360.hpExp169501, ht := by decide },
  { original := ⟨15540, by norm_num⟩, p := 169523, hp := Block15360.hp169523, r := 83614, t := 166915, hrt := by decide, hc1 := Block15360.hc1169523, hpExp := Block15360.hpExp169523, ht := by decide },
  { original := ⟨15541, by norm_num⟩, p := 169531, hp := Block15360.hp169531, r := 69424, t := 167966, hrt := by decide, hc1 := Block15360.hc1169531, hpExp := Block15360.hpExp169531, ht := by decide },
  { original := ⟨15542, by norm_num⟩, p := 169553, hp := Block15360.hp169553, r := 29837, t := 3386, hrt := by decide, hc1 := Block15360.hc1169553, hpExp := Block15360.hpExp169553, ht := by decide },
  { original := ⟨15543, by norm_num⟩, p := 169583, hp := Block15360.hp169583, r := 46901, t := 115052, hrt := by decide, hc1 := Block15360.hc1169583, hpExp := Block15360.hpExp169583, ht := by decide },
  { original := ⟨15544, by norm_num⟩, p := 169583, hp := Block15360.hp169583, r := 122190, t := 9717, hrt := by decide, hc1 := Block15360.hc1169583, hpExp := Block15360.hpExp169583, ht := by decide },
  { original := ⟨15545, by norm_num⟩, p := 169583, hp := Block15360.hp169583, r := 122736, t := 44814, hrt := by decide, hc1 := Block15360.hc1169583, hpExp := Block15360.hpExp169583, ht := by decide },
  { original := ⟨15546, by norm_num⟩, p := 169633, hp := Block15360.hp169633, r := 90401, t := 101388, hrt := by decide, hc1 := Block15360.hc1169633, hpExp := Block15360.hpExp169633, ht := by decide },
  { original := ⟨15547, by norm_num⟩, p := 169633, hp := Block15360.hp169633, r := 109367, t := 36290, hrt := by decide, hc1 := Block15360.hc1169633, hpExp := Block15360.hpExp169633, ht := by decide },
  { original := ⟨15548, by norm_num⟩, p := 169633, hp := Block15360.hp169633, r := 135307, t := 31955, hrt := by decide, hc1 := Block15360.hc1169633, hpExp := Block15360.hpExp169633, ht := by decide },
  { original := ⟨15549, by norm_num⟩, p := 169639, hp := Block15360.hp169639, r := 13794, t := 102446, hrt := by decide, hc1 := Block15360.hc1169639, hpExp := Block15360.hpExp169639, ht := by decide },
  { original := ⟨15550, by norm_num⟩, p := 169639, hp := Block15360.hp169639, r := 27012, t := 63933, hrt := by decide, hc1 := Block15360.hc1169639, hpExp := Block15360.hpExp169639, ht := by decide },
  { original := ⟨15551, by norm_num⟩, p := 169639, hp := Block15360.hp169639, r := 91592, t := 3260, hrt := by decide, hc1 := Block15360.hc1169639, hpExp := Block15360.hpExp169639, ht := by decide },
  { original := ⟨15552, by norm_num⟩, p := 169649, hp := Block15360.hp169649, r := 109018, t := 137093, hrt := by decide, hc1 := Block15360.hc1169649, hpExp := Block15360.hpExp169649, ht := by decide },
  { original := ⟨15553, by norm_num⟩, p := 169661, hp := Block15360.hp169661, r := 49201, t := 66102, hrt := by decide, hc1 := Block15360.hc1169661, hpExp := Block15360.hpExp169661, ht := by decide },
  { original := ⟨15554, by norm_num⟩, p := 169681, hp := Block15360.hp169681, r := 57408, t := 134531, hrt := by decide, hc1 := Block15360.hc1169681, hpExp := Block15360.hpExp169681, ht := by decide },
  { original := ⟨15555, by norm_num⟩, p := 169691, hp := Block15360.hp169691, r := 115922, t := 41878, hrt := by decide, hc1 := Block15360.hc1169691, hpExp := Block15360.hpExp169691, ht := by decide },
  { original := ⟨15556, by norm_num⟩, p := 169693, hp := Block15360.hp169693, r := 42205, t := 45464, hrt := by decide, hc1 := Block15360.hc1169693, hpExp := Block15360.hpExp169693, ht := by decide },
  { original := ⟨15557, by norm_num⟩, p := 169709, hp := Block15360.hp169709, r := 63383, t := 81833, hrt := by decide, hc1 := Block15360.hc1169709, hpExp := Block15360.hpExp169709, ht := by decide },
  { original := ⟨15558, by norm_num⟩, p := 169709, hp := Block15360.hp169709, r := 146138, t := 152547, hrt := by decide, hc1 := Block15360.hc1169709, hpExp := Block15360.hpExp169709, ht := by decide },
  { original := ⟨15559, by norm_num⟩, p := 169709, hp := Block15360.hp169709, r := 160207, t := 105038, hrt := by decide, hc1 := Block15360.hc1169709, hpExp := Block15360.hpExp169709, ht := by decide },
  { original := ⟨15560, by norm_num⟩, p := 169733, hp := Block15360.hp169733, r := 68588, t := 45742, hrt := by decide, hc1 := Block15360.hc1169733, hpExp := Block15360.hpExp169733, ht := by decide },
  { original := ⟨15561, by norm_num⟩, p := 169751, hp := Block15360.hp169751, r := 6438, t := 79821, hrt := by decide, hc1 := Block15360.hc1169751, hpExp := Block15360.hpExp169751, ht := by decide },
  { original := ⟨15562, by norm_num⟩, p := 169753, hp := Block15360.hp169753, r := 63859, t := 26635, hrt := by decide, hc1 := Block15360.hc1169753, hpExp := Block15360.hpExp169753, ht := by decide },
  { original := ⟨15563, by norm_num⟩, p := 169753, hp := Block15360.hp169753, r := 86857, t := 5620, hrt := by decide, hc1 := Block15360.hc1169753, hpExp := Block15360.hpExp169753, ht := by decide },
  { original := ⟨15564, by norm_num⟩, p := 169753, hp := Block15360.hp169753, r := 120309, t := 137498, hrt := by decide, hc1 := Block15360.hc1169753, hpExp := Block15360.hpExp169753, ht := by decide },
  { original := ⟨15565, by norm_num⟩, p := 169769, hp := Block15360.hp169769, r := 90120, t := 80067, hrt := by decide, hc1 := Block15360.hc1169769, hpExp := Block15360.hpExp169769, ht := by decide },
  { original := ⟨15566, by norm_num⟩, p := 169777, hp := Block15360.hp169777, r := 36347, t := 84068, hrt := by decide, hc1 := Block15360.hc1169777, hpExp := Block15360.hpExp169777, ht := by decide },
  { original := ⟨15567, by norm_num⟩, p := 169789, hp := Block15360.hp169789, r := 21476, t := 118997, hrt := by decide, hc1 := Block15360.hc1169789, hpExp := Block15360.hpExp169789, ht := by decide },
  { original := ⟨15568, by norm_num⟩, p := 169789, hp := Block15360.hp169789, r := 111102, t := 36229, hrt := by decide, hc1 := Block15360.hc1169789, hpExp := Block15360.hpExp169789, ht := by decide },
  { original := ⟨15569, by norm_num⟩, p := 169789, hp := Block15360.hp169789, r := 144336, t := 14563, hrt := by decide, hc1 := Block15360.hc1169789, hpExp := Block15360.hpExp169789, ht := by decide },
  { original := ⟨15570, by norm_num⟩, p := 169817, hp := Block15360.hp169817, r := 112954, t := 6880, hrt := by decide, hc1 := Block15360.hc1169817, hpExp := Block15360.hpExp169817, ht := by decide },
  { original := ⟨15571, by norm_num⟩, p := 169831, hp := Block15360.hp169831, r := 154519, t := 104441, hrt := by decide, hc1 := Block15360.hc1169831, hpExp := Block15360.hpExp169831, ht := by decide },
  { original := ⟨15572, by norm_num⟩, p := 169837, hp := Block15360.hp169837, r := 47483, t := 49242, hrt := by decide, hc1 := Block15360.hc1169837, hpExp := Block15360.hpExp169837, ht := by decide },
  { original := ⟨15573, by norm_num⟩, p := 169843, hp := Block15360.hp169843, r := 108658, t := 161659, hrt := by decide, hc1 := Block15360.hc1169843, hpExp := Block15360.hpExp169843, ht := by decide },
  { original := ⟨15574, by norm_num⟩, p := 169889, hp := Block15360.hp169889, r := 112232, t := 95756, hrt := by decide, hc1 := Block15360.hc1169889, hpExp := Block15360.hpExp169889, ht := by decide },
  { original := ⟨15575, by norm_num⟩, p := 169891, hp := Block15360.hp169891, r := 50875, t := 155671, hrt := by decide, hc1 := Block15360.hc1169891, hpExp := Block15360.hpExp169891, ht := by decide },
  { original := ⟨15576, by norm_num⟩, p := 169891, hp := Block15360.hp169891, r := 78474, t := 132514, hrt := by decide, hc1 := Block15360.hc1169891, hpExp := Block15360.hpExp169891, ht := by decide },
  { original := ⟨15577, by norm_num⟩, p := 169891, hp := Block15360.hp169891, r := 161142, t := 51597, hrt := by decide, hc1 := Block15360.hc1169891, hpExp := Block15360.hpExp169891, ht := by decide },
  { original := ⟨15578, by norm_num⟩, p := 169913, hp := Block15360.hp169913, r := 922, t := 84069, hrt := by decide, hc1 := Block15360.hc1169913, hpExp := Block15360.hpExp169913, ht := by decide },
  { original := ⟨15579, by norm_num⟩, p := 169913, hp := Block15360.hp169913, r := 27447, t := 72337, hrt := by decide, hc1 := Block15360.hc1169913, hpExp := Block15360.hpExp169913, ht := by decide },
  { original := ⟨15580, by norm_num⟩, p := 169913, hp := Block15360.hp169913, r := 62697, t := 13507, hrt := by decide, hc1 := Block15360.hc1169913, hpExp := Block15360.hpExp169913, ht := by decide },
  { original := ⟨15581, by norm_num⟩, p := 169919, hp := Block15360.hp169919, r := 17398, t := 107214, hrt := by decide, hc1 := Block15360.hc1169919, hpExp := Block15360.hpExp169919, ht := by decide },
  { original := ⟨15582, by norm_num⟩, p := 169919, hp := Block15360.hp169919, r := 77220, t := 93746, hrt := by decide, hc1 := Block15360.hc1169919, hpExp := Block15360.hpExp169919, ht := by decide },
  { original := ⟨15583, by norm_num⟩, p := 169919, hp := Block15360.hp169919, r := 128629, t := 138878, hrt := by decide, hc1 := Block15360.hc1169919, hpExp := Block15360.hpExp169919, ht := by decide },
  { original := ⟨15584, by norm_num⟩, p := 169933, hp := Block15360.hp169933, r := 63142, t := 74945, hrt := by decide, hc1 := Block15360.hc1169933, hpExp := Block15360.hpExp169933, ht := by decide },
  { original := ⟨15585, by norm_num⟩, p := 169937, hp := Block15360.hp169937, r := 93717, t := 9402, hrt := by decide, hc1 := Block15360.hc1169937, hpExp := Block15360.hpExp169937, ht := by decide },
  { original := ⟨15586, by norm_num⟩, p := 169943, hp := Block15360.hp169943, r := 93412, t := 61613, hrt := by decide, hc1 := Block15360.hc1169943, hpExp := Block15360.hpExp169943, ht := by decide },
  { original := ⟨15587, by norm_num⟩, p := 169951, hp := Block15360.hp169951, r := 6851, t := 41152, hrt := by decide, hc1 := Block15360.hc1169951, hpExp := Block15360.hpExp169951, ht := by decide },
  { original := ⟨15588, by norm_num⟩, p := 169951, hp := Block15360.hp169951, r := 47951, t := 9733, hrt := by decide, hc1 := Block15360.hc1169951, hpExp := Block15360.hpExp169951, ht := by decide },
  { original := ⟨15589, by norm_num⟩, p := 169951, hp := Block15360.hp169951, r := 68341, t := 119066, hrt := by decide, hc1 := Block15360.hc1169951, hpExp := Block15360.hpExp169951, ht := by decide },
  { original := ⟨15590, by norm_num⟩, p := 169957, hp := Block15360.hp169957, r := 17283, t := 158991, hrt := by decide, hc1 := Block15360.hc1169957, hpExp := Block15360.hpExp169957, ht := by decide },
  { original := ⟨15591, by norm_num⟩, p := 169957, hp := Block15360.hp169957, r := 96937, t := 92000, hrt := by decide, hc1 := Block15360.hc1169957, hpExp := Block15360.hpExp169957, ht := by decide },
  { original := ⟨15592, by norm_num⟩, p := 169957, hp := Block15360.hp169957, r := 133214, t := 88923, hrt := by decide, hc1 := Block15360.hc1169957, hpExp := Block15360.hpExp169957, ht := by decide },
  { original := ⟨15593, by norm_num⟩, p := 169987, hp := Block15360.hp169987, r := 82288, t := 121177, hrt := by decide, hc1 := Block15360.hc1169987, hpExp := Block15360.hpExp169987, ht := by decide },
  { original := ⟨15594, by norm_num⟩, p := 169991, hp := Block15360.hp169991, r := 80202, t := 56176, hrt := by decide, hc1 := Block15360.hc1169991, hpExp := Block15360.hpExp169991, ht := by decide },
  { original := ⟨15595, by norm_num⟩, p := 170003, hp := Block15360.hp170003, r := 166690, t := 47637, hrt := by decide, hc1 := Block15360.hc1170003, hpExp := Block15360.hpExp170003, ht := by decide },
  { original := ⟨15596, by norm_num⟩, p := 170047, hp := Block15360.hp170047, r := 26122, t := 64938, hrt := by decide, hc1 := Block15360.hc1170047, hpExp := Block15360.hpExp170047, ht := by decide },
  { original := ⟨15597, by norm_num⟩, p := 170047, hp := Block15360.hp170047, r := 52080, t := 3400, hrt := by decide, hc1 := Block15360.hc1170047, hpExp := Block15360.hpExp170047, ht := by decide },
  { original := ⟨15598, by norm_num⟩, p := 170047, hp := Block15360.hp170047, r := 85966, t := 101709, hrt := by decide, hc1 := Block15360.hc1170047, hpExp := Block15360.hpExp170047, ht := by decide },
  { original := ⟨15599, by norm_num⟩, p := 170057, hp := Block15360.hp170057, r := 164873, t := 155807, hrt := by decide, hc1 := Block15360.hc1170057, hpExp := Block15360.hpExp170057, ht := by decide },
  { original := ⟨15600, by norm_num⟩, p := 170063, hp := Block15360.hp170063, r := 7377, t := 17169, hrt := by decide, hc1 := Block15360.hc1170063, hpExp := Block15360.hpExp170063, ht := by decide },
  { original := ⟨15601, by norm_num⟩, p := 170063, hp := Block15360.hp170063, r := 25120, t := 101478, hrt := by decide, hc1 := Block15360.hc1170063, hpExp := Block15360.hpExp170063, ht := by decide },
  { original := ⟨15602, by norm_num⟩, p := 170063, hp := Block15360.hp170063, r := 64797, t := 51416, hrt := by decide, hc1 := Block15360.hc1170063, hpExp := Block15360.hpExp170063, ht := by decide },
  { original := ⟨15603, by norm_num⟩, p := 170081, hp := Block15360.hp170081, r := 4459, t := 34328, hrt := by decide, hc1 := Block15360.hc1170081, hpExp := Block15360.hpExp170081, ht := by decide },
  { original := ⟨15604, by norm_num⟩, p := 170099, hp := Block15360.hp170099, r := 78512, t := 17441, hrt := by decide, hc1 := Block15360.hc1170099, hpExp := Block15360.hpExp170099, ht := by decide },
  { original := ⟨15605, by norm_num⟩, p := 170099, hp := Block15360.hp170099, r := 79347, t := 160684, hrt := by decide, hc1 := Block15360.hc1170099, hpExp := Block15360.hpExp170099, ht := by decide },
  { original := ⟨15606, by norm_num⟩, p := 170099, hp := Block15360.hp170099, r := 144041, t := 162073, hrt := by decide, hc1 := Block15360.hc1170099, hpExp := Block15360.hpExp170099, ht := by decide },
  { original := ⟨15607, by norm_num⟩, p := 170111, hp := Block15360.hp170111, r := 77109, t := 155306, hrt := by decide, hc1 := Block15360.hc1170111, hpExp := Block15360.hpExp170111, ht := by decide },
  { original := ⟨15608, by norm_num⟩, p := 170123, hp := Block15360.hp170123, r := 798, t := 55630, hrt := by decide, hc1 := Block15360.hc1170123, hpExp := Block15360.hpExp170123, ht := by decide },
  { original := ⟨15609, by norm_num⟩, p := 170123, hp := Block15360.hp170123, r := 24662, t := 167229, hrt := by decide, hc1 := Block15360.hc1170123, hpExp := Block15360.hpExp170123, ht := by decide },
  { original := ⟨15610, by norm_num⟩, p := 170123, hp := Block15360.hp170123, r := 42544, t := 117387, hrt := by decide, hc1 := Block15360.hc1170123, hpExp := Block15360.hpExp170123, ht := by decide },
  { original := ⟨15611, by norm_num⟩, p := 170179, hp := Block15360.hp170179, r := 63303, t := 48332, hrt := by decide, hc1 := Block15360.hc1170179, hpExp := Block15360.hpExp170179, ht := by decide },
  { original := ⟨15612, by norm_num⟩, p := 170207, hp := Block15360.hp170207, r := 40654, t := 167356, hrt := by decide, hc1 := Block15360.hc1170207, hpExp := Block15360.hpExp170207, ht := by decide },
  { original := ⟨15613, by norm_num⟩, p := 170213, hp := Block15360.hp170213, r := 42590, t := 152975, hrt := by decide, hc1 := Block15360.hc1170213, hpExp := Block15360.hpExp170213, ht := by decide },
  { original := ⟨15614, by norm_num⟩, p := 170239, hp := Block15360.hp170239, r := 38394, t := 35515, hrt := by decide, hc1 := Block15360.hc1170239, hpExp := Block15360.hpExp170239, ht := by decide },
  { original := ⟨15615, by norm_num⟩, p := 170249, hp := Block15360.hp170249, r := 43829, t := 7656, hrt := by decide, hc1 := Block15360.hc1170249, hpExp := Block15360.hpExp170249, ht := by decide },
  { original := ⟨15616, by norm_num⟩, p := 170249, hp := Block15360.hp170249, r := 54440, t := 2812, hrt := by decide, hc1 := Block15360.hc1170249, hpExp := Block15360.hpExp170249, ht := by decide },
  { original := ⟨15617, by norm_num⟩, p := 170249, hp := Block15360.hp170249, r := 153542, t := 159781, hrt := by decide, hc1 := Block15360.hc1170249, hpExp := Block15360.hpExp170249, ht := by decide },
  { original := ⟨15618, by norm_num⟩, p := 170263, hp := Block15360.hp170263, r := 96721, t := 117028, hrt := by decide, hc1 := Block15360.hc1170263, hpExp := Block15360.hpExp170263, ht := by decide },
  { original := ⟨15619, by norm_num⟩, p := 170267, hp := Block15360.hp170267, r := 18377, t := 52070, hrt := by decide, hc1 := Block15360.hc1170267, hpExp := Block15360.hpExp170267, ht := by decide },
  { original := ⟨15620, by norm_num⟩, p := 170279, hp := Block15360.hp170279, r := 55585, t := 24678, hrt := by decide, hc1 := Block15360.hc1170279, hpExp := Block15360.hpExp170279, ht := by decide },
  { original := ⟨15621, by norm_num⟩, p := 170299, hp := Block15360.hp170299, r := 20646, t := 133253, hrt := by decide, hc1 := Block15360.hc1170299, hpExp := Block15360.hpExp170299, ht := by decide },
  { original := ⟨15622, by norm_num⟩, p := 170327, hp := Block15360.hp170327, r := 142232, t := 144934, hrt := by decide, hc1 := Block15360.hc1170327, hpExp := Block15360.hpExp170327, ht := by decide },
  { original := ⟨15623, by norm_num⟩, p := 170341, hp := Block15360.hp170341, r := 98659, t := 142760, hrt := by decide, hc1 := Block15360.hc1170341, hpExp := Block15360.hpExp170341, ht := by decide },
  { original := ⟨15624, by norm_num⟩, p := 170347, hp := Block15360.hp170347, r := 80980, t := 60493, hrt := by decide, hc1 := Block15360.hc1170347, hpExp := Block15360.hpExp170347, ht := by decide },
  { original := ⟨15625, by norm_num⟩, p := 170347, hp := Block15360.hp170347, r := 81084, t := 167971, hrt := by decide, hc1 := Block15360.hc1170347, hpExp := Block15360.hpExp170347, ht := by decide },
  { original := ⟨15626, by norm_num⟩, p := 170347, hp := Block15360.hp170347, r := 124987, t := 112230, hrt := by decide, hc1 := Block15360.hc1170347, hpExp := Block15360.hpExp170347, ht := by decide },
  { original := ⟨15627, by norm_num⟩, p := 170353, hp := Block15360.hp170353, r := 46960, t := 153782, hrt := by decide, hc1 := Block15360.hc1170353, hpExp := Block15360.hpExp170353, ht := by decide },
  { original := ⟨15628, by norm_num⟩, p := 170363, hp := Block15360.hp170363, r := 128375, t := 41311, hrt := by decide, hc1 := Block15360.hc1170363, hpExp := Block15360.hpExp170363, ht := by decide },
  { original := ⟨15629, by norm_num⟩, p := 170369, hp := Block15360.hp170369, r := 60344, t := 130749, hrt := by decide, hc1 := Block15360.hc1170369, hpExp := Block15360.hpExp170369, ht := by decide },
  { original := ⟨15630, by norm_num⟩, p := 170369, hp := Block15360.hp170369, r := 111946, t := 131573, hrt := by decide, hc1 := Block15360.hc1170369, hpExp := Block15360.hpExp170369, ht := by decide },
  { original := ⟨15631, by norm_num⟩, p := 170369, hp := Block15360.hp170369, r := 144533, t := 78416, hrt := by decide, hc1 := Block15360.hc1170369, hpExp := Block15360.hpExp170369, ht := by decide },
  { original := ⟨15632, by norm_num⟩, p := 170371, hp := Block15360.hp170371, r := 13480, t := 21308, hrt := by decide, hc1 := Block15360.hc1170371, hpExp := Block15360.hpExp170371, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime15360 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert15360 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert15360_original : CertSeq 15360 cert15360 := by intro i; fin_cases i <;> rfl

theorem cert15360_rawRoot (i : Fin 256) : rawEval (cert15360 i).p (cert15360 i).r = 0 := by
  exact cert_rawRoot (cert15360 i)

@[simp] theorem prime15360_absNorm (i : Fin 256) :
    (prime15360 i).asIdeal.absNorm = (cert15360 i).p := by
  simp [prime15360]

@[simp] theorem prime15360_inertiaDeg (i : Fin 256) :
    (prime15360 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime15360]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert15360_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert15360_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime15360_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime15360_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
