import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block47360
theorem hp577879 : Nat.Prime 577879 := by norm_num
theorem hc1577879 : (K28Cubic.c1 : ZMod 577879) ≠ 0 := by decide
theorem hpExp577879 : ¬ 577879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577897 : Nat.Prime 577897 := by norm_num
theorem hc1577897 : (K28Cubic.c1 : ZMod 577897) ≠ 0 := by decide
theorem hpExp577897 : ¬ 577897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577901 : Nat.Prime 577901 := by norm_num
theorem hc1577901 : (K28Cubic.c1 : ZMod 577901) ≠ 0 := by decide
theorem hpExp577901 : ¬ 577901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577919 : Nat.Prime 577919 := by norm_num
theorem hc1577919 : (K28Cubic.c1 : ZMod 577919) ≠ 0 := by decide
theorem hpExp577919 : ¬ 577919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577931 : Nat.Prime 577931 := by norm_num
theorem hc1577931 : (K28Cubic.c1 : ZMod 577931) ≠ 0 := by decide
theorem hpExp577931 : ¬ 577931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577937 : Nat.Prime 577937 := by norm_num
theorem hc1577937 : (K28Cubic.c1 : ZMod 577937) ≠ 0 := by decide
theorem hpExp577937 : ¬ 577937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577939 : Nat.Prime 577939 := by norm_num
theorem hc1577939 : (K28Cubic.c1 : ZMod 577939) ≠ 0 := by decide
theorem hpExp577939 : ¬ 577939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577957 : Nat.Prime 577957 := by norm_num
theorem hc1577957 : (K28Cubic.c1 : ZMod 577957) ≠ 0 := by decide
theorem hpExp577957 : ¬ 577957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577981 : Nat.Prime 577981 := by norm_num
theorem hc1577981 : (K28Cubic.c1 : ZMod 577981) ≠ 0 := by decide
theorem hpExp577981 : ¬ 577981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578021 : Nat.Prime 578021 := by norm_num
theorem hc1578021 : (K28Cubic.c1 : ZMod 578021) ≠ 0 := by decide
theorem hpExp578021 : ¬ 578021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578063 : Nat.Prime 578063 := by norm_num
theorem hc1578063 : (K28Cubic.c1 : ZMod 578063) ≠ 0 := by decide
theorem hpExp578063 : ¬ 578063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578077 : Nat.Prime 578077 := by norm_num
theorem hc1578077 : (K28Cubic.c1 : ZMod 578077) ≠ 0 := by decide
theorem hpExp578077 : ¬ 578077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578117 : Nat.Prime 578117 := by norm_num
theorem hc1578117 : (K28Cubic.c1 : ZMod 578117) ≠ 0 := by decide
theorem hpExp578117 : ¬ 578117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578167 : Nat.Prime 578167 := by norm_num
theorem hc1578167 : (K28Cubic.c1 : ZMod 578167) ≠ 0 := by decide
theorem hpExp578167 : ¬ 578167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578183 : Nat.Prime 578183 := by norm_num
theorem hc1578183 : (K28Cubic.c1 : ZMod 578183) ≠ 0 := by decide
theorem hpExp578183 : ¬ 578183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578191 : Nat.Prime 578191 := by norm_num
theorem hc1578191 : (K28Cubic.c1 : ZMod 578191) ≠ 0 := by decide
theorem hpExp578191 : ¬ 578191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578209 : Nat.Prime 578209 := by norm_num
theorem hc1578209 : (K28Cubic.c1 : ZMod 578209) ≠ 0 := by decide
theorem hpExp578209 : ¬ 578209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578251 : Nat.Prime 578251 := by norm_num
theorem hc1578251 : (K28Cubic.c1 : ZMod 578251) ≠ 0 := by decide
theorem hpExp578251 : ¬ 578251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578267 : Nat.Prime 578267 := by norm_num
theorem hc1578267 : (K28Cubic.c1 : ZMod 578267) ≠ 0 := by decide
theorem hpExp578267 : ¬ 578267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578297 : Nat.Prime 578297 := by norm_num
theorem hc1578297 : (K28Cubic.c1 : ZMod 578297) ≠ 0 := by decide
theorem hpExp578297 : ¬ 578297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578299 : Nat.Prime 578299 := by norm_num
theorem hc1578299 : (K28Cubic.c1 : ZMod 578299) ≠ 0 := by decide
theorem hpExp578299 : ¬ 578299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578311 : Nat.Prime 578311 := by norm_num
theorem hc1578311 : (K28Cubic.c1 : ZMod 578311) ≠ 0 := by decide
theorem hpExp578311 : ¬ 578311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578317 : Nat.Prime 578317 := by norm_num
theorem hc1578317 : (K28Cubic.c1 : ZMod 578317) ≠ 0 := by decide
theorem hpExp578317 : ¬ 578317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578327 : Nat.Prime 578327 := by norm_num
theorem hc1578327 : (K28Cubic.c1 : ZMod 578327) ≠ 0 := by decide
theorem hpExp578327 : ¬ 578327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578353 : Nat.Prime 578353 := by norm_num
theorem hc1578353 : (K28Cubic.c1 : ZMod 578353) ≠ 0 := by decide
theorem hpExp578353 : ¬ 578353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578363 : Nat.Prime 578363 := by norm_num
theorem hc1578363 : (K28Cubic.c1 : ZMod 578363) ≠ 0 := by decide
theorem hpExp578363 : ¬ 578363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578399 : Nat.Prime 578399 := by norm_num
theorem hc1578399 : (K28Cubic.c1 : ZMod 578399) ≠ 0 := by decide
theorem hpExp578399 : ¬ 578399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578401 : Nat.Prime 578401 := by norm_num
theorem hc1578401 : (K28Cubic.c1 : ZMod 578401) ≠ 0 := by decide
theorem hpExp578401 : ¬ 578401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578407 : Nat.Prime 578407 := by norm_num
theorem hc1578407 : (K28Cubic.c1 : ZMod 578407) ≠ 0 := by decide
theorem hpExp578407 : ¬ 578407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578419 : Nat.Prime 578419 := by norm_num
theorem hc1578419 : (K28Cubic.c1 : ZMod 578419) ≠ 0 := by decide
theorem hpExp578419 : ¬ 578419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578441 : Nat.Prime 578441 := by norm_num
theorem hc1578441 : (K28Cubic.c1 : ZMod 578441) ≠ 0 := by decide
theorem hpExp578441 : ¬ 578441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578453 : Nat.Prime 578453 := by norm_num
theorem hc1578453 : (K28Cubic.c1 : ZMod 578453) ≠ 0 := by decide
theorem hpExp578453 : ¬ 578453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578467 : Nat.Prime 578467 := by norm_num
theorem hc1578467 : (K28Cubic.c1 : ZMod 578467) ≠ 0 := by decide
theorem hpExp578467 : ¬ 578467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578477 : Nat.Prime 578477 := by norm_num
theorem hc1578477 : (K28Cubic.c1 : ZMod 578477) ≠ 0 := by decide
theorem hpExp578477 : ¬ 578477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578483 : Nat.Prime 578483 := by norm_num
theorem hc1578483 : (K28Cubic.c1 : ZMod 578483) ≠ 0 := by decide
theorem hpExp578483 : ¬ 578483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578497 : Nat.Prime 578497 := by norm_num
theorem hc1578497 : (K28Cubic.c1 : ZMod 578497) ≠ 0 := by decide
theorem hpExp578497 : ¬ 578497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578509 : Nat.Prime 578509 := by norm_num
theorem hc1578509 : (K28Cubic.c1 : ZMod 578509) ≠ 0 := by decide
theorem hpExp578509 : ¬ 578509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578563 : Nat.Prime 578563 := by norm_num
theorem hc1578563 : (K28Cubic.c1 : ZMod 578563) ≠ 0 := by decide
theorem hpExp578563 : ¬ 578563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578573 : Nat.Prime 578573 := by norm_num
theorem hc1578573 : (K28Cubic.c1 : ZMod 578573) ≠ 0 := by decide
theorem hpExp578573 : ¬ 578573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578581 : Nat.Prime 578581 := by norm_num
theorem hc1578581 : (K28Cubic.c1 : ZMod 578581) ≠ 0 := by decide
theorem hpExp578581 : ¬ 578581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578597 : Nat.Prime 578597 := by norm_num
theorem hc1578597 : (K28Cubic.c1 : ZMod 578597) ≠ 0 := by decide
theorem hpExp578597 : ¬ 578597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578603 : Nat.Prime 578603 := by norm_num
theorem hc1578603 : (K28Cubic.c1 : ZMod 578603) ≠ 0 := by decide
theorem hpExp578603 : ¬ 578603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578609 : Nat.Prime 578609 := by norm_num
theorem hc1578609 : (K28Cubic.c1 : ZMod 578609) ≠ 0 := by decide
theorem hpExp578609 : ¬ 578609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578621 : Nat.Prime 578621 := by norm_num
theorem hc1578621 : (K28Cubic.c1 : ZMod 578621) ≠ 0 := by decide
theorem hpExp578621 : ¬ 578621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578647 : Nat.Prime 578647 := by norm_num
theorem hc1578647 : (K28Cubic.c1 : ZMod 578647) ≠ 0 := by decide
theorem hpExp578647 : ¬ 578647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578659 : Nat.Prime 578659 := by norm_num
theorem hc1578659 : (K28Cubic.c1 : ZMod 578659) ≠ 0 := by decide
theorem hpExp578659 : ¬ 578659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578689 : Nat.Prime 578689 := by norm_num
theorem hc1578689 : (K28Cubic.c1 : ZMod 578689) ≠ 0 := by decide
theorem hpExp578689 : ¬ 578689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578693 : Nat.Prime 578693 := by norm_num
theorem hc1578693 : (K28Cubic.c1 : ZMod 578693) ≠ 0 := by decide
theorem hpExp578693 : ¬ 578693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578701 : Nat.Prime 578701 := by norm_num
theorem hc1578701 : (K28Cubic.c1 : ZMod 578701) ≠ 0 := by decide
theorem hpExp578701 : ¬ 578701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578719 : Nat.Prime 578719 := by norm_num
theorem hc1578719 : (K28Cubic.c1 : ZMod 578719) ≠ 0 := by decide
theorem hpExp578719 : ¬ 578719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578729 : Nat.Prime 578729 := by norm_num
theorem hc1578729 : (K28Cubic.c1 : ZMod 578729) ≠ 0 := by decide
theorem hpExp578729 : ¬ 578729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578741 : Nat.Prime 578741 := by norm_num
theorem hc1578741 : (K28Cubic.c1 : ZMod 578741) ≠ 0 := by decide
theorem hpExp578741 : ¬ 578741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578777 : Nat.Prime 578777 := by norm_num
theorem hc1578777 : (K28Cubic.c1 : ZMod 578777) ≠ 0 := by decide
theorem hpExp578777 : ¬ 578777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578779 : Nat.Prime 578779 := by norm_num
theorem hc1578779 : (K28Cubic.c1 : ZMod 578779) ≠ 0 := by decide
theorem hpExp578779 : ¬ 578779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578819 : Nat.Prime 578819 := by norm_num
theorem hc1578819 : (K28Cubic.c1 : ZMod 578819) ≠ 0 := by decide
theorem hpExp578819 : ¬ 578819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578821 : Nat.Prime 578821 := by norm_num
theorem hc1578821 : (K28Cubic.c1 : ZMod 578821) ≠ 0 := by decide
theorem hpExp578821 : ¬ 578821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578827 : Nat.Prime 578827 := by norm_num
theorem hc1578827 : (K28Cubic.c1 : ZMod 578827) ≠ 0 := by decide
theorem hpExp578827 : ¬ 578827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578839 : Nat.Prime 578839 := by norm_num
theorem hc1578839 : (K28Cubic.c1 : ZMod 578839) ≠ 0 := by decide
theorem hpExp578839 : ¬ 578839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578857 : Nat.Prime 578857 := by norm_num
theorem hc1578857 : (K28Cubic.c1 : ZMod 578857) ≠ 0 := by decide
theorem hpExp578857 : ¬ 578857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578861 : Nat.Prime 578861 := by norm_num
theorem hc1578861 : (K28Cubic.c1 : ZMod 578861) ≠ 0 := by decide
theorem hpExp578861 : ¬ 578861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578957 : Nat.Prime 578957 := by norm_num
theorem hc1578957 : (K28Cubic.c1 : ZMod 578957) ≠ 0 := by decide
theorem hpExp578957 : ¬ 578957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp578999 : Nat.Prime 578999 := by norm_num
theorem hc1578999 : (K28Cubic.c1 : ZMod 578999) ≠ 0 := by decide
theorem hpExp578999 : ¬ 578999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 578999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579011 : Nat.Prime 579011 := by norm_num
theorem hc1579011 : (K28Cubic.c1 : ZMod 579011) ≠ 0 := by decide
theorem hpExp579011 : ¬ 579011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579017 : Nat.Prime 579017 := by norm_num
theorem hc1579017 : (K28Cubic.c1 : ZMod 579017) ≠ 0 := by decide
theorem hpExp579017 : ¬ 579017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579023 : Nat.Prime 579023 := by norm_num
theorem hc1579023 : (K28Cubic.c1 : ZMod 579023) ≠ 0 := by decide
theorem hpExp579023 : ¬ 579023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579083 : Nat.Prime 579083 := by norm_num
theorem hc1579083 : (K28Cubic.c1 : ZMod 579083) ≠ 0 := by decide
theorem hpExp579083 : ¬ 579083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579113 : Nat.Prime 579113 := by norm_num
theorem hc1579113 : (K28Cubic.c1 : ZMod 579113) ≠ 0 := by decide
theorem hpExp579113 : ¬ 579113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579119 : Nat.Prime 579119 := by norm_num
theorem hc1579119 : (K28Cubic.c1 : ZMod 579119) ≠ 0 := by decide
theorem hpExp579119 : ¬ 579119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579199 : Nat.Prime 579199 := by norm_num
theorem hc1579199 : (K28Cubic.c1 : ZMod 579199) ≠ 0 := by decide
theorem hpExp579199 : ¬ 579199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579251 : Nat.Prime 579251 := by norm_num
theorem hc1579251 : (K28Cubic.c1 : ZMod 579251) ≠ 0 := by decide
theorem hpExp579251 : ¬ 579251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579259 : Nat.Prime 579259 := by norm_num
theorem hc1579259 : (K28Cubic.c1 : ZMod 579259) ≠ 0 := by decide
theorem hpExp579259 : ¬ 579259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579263 : Nat.Prime 579263 := by norm_num
theorem hc1579263 : (K28Cubic.c1 : ZMod 579263) ≠ 0 := by decide
theorem hpExp579263 : ¬ 579263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579281 : Nat.Prime 579281 := by norm_num
theorem hc1579281 : (K28Cubic.c1 : ZMod 579281) ≠ 0 := by decide
theorem hpExp579281 : ¬ 579281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579287 : Nat.Prime 579287 := by norm_num
theorem hc1579287 : (K28Cubic.c1 : ZMod 579287) ≠ 0 := by decide
theorem hpExp579287 : ¬ 579287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579311 : Nat.Prime 579311 := by norm_num
theorem hc1579311 : (K28Cubic.c1 : ZMod 579311) ≠ 0 := by decide
theorem hpExp579311 : ¬ 579311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579331 : Nat.Prime 579331 := by norm_num
theorem hc1579331 : (K28Cubic.c1 : ZMod 579331) ≠ 0 := by decide
theorem hpExp579331 : ¬ 579331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579353 : Nat.Prime 579353 := by norm_num
theorem hc1579353 : (K28Cubic.c1 : ZMod 579353) ≠ 0 := by decide
theorem hpExp579353 : ¬ 579353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579379 : Nat.Prime 579379 := by norm_num
theorem hc1579379 : (K28Cubic.c1 : ZMod 579379) ≠ 0 := by decide
theorem hpExp579379 : ¬ 579379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579407 : Nat.Prime 579407 := by norm_num
theorem hc1579407 : (K28Cubic.c1 : ZMod 579407) ≠ 0 := by decide
theorem hpExp579407 : ¬ 579407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579409 : Nat.Prime 579409 := by norm_num
theorem hc1579409 : (K28Cubic.c1 : ZMod 579409) ≠ 0 := by decide
theorem hpExp579409 : ¬ 579409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579427 : Nat.Prime 579427 := by norm_num
theorem hc1579427 : (K28Cubic.c1 : ZMod 579427) ≠ 0 := by decide
theorem hpExp579427 : ¬ 579427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579433 : Nat.Prime 579433 := by norm_num
theorem hc1579433 : (K28Cubic.c1 : ZMod 579433) ≠ 0 := by decide
theorem hpExp579433 : ¬ 579433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579451 : Nat.Prime 579451 := by norm_num
theorem hc1579451 : (K28Cubic.c1 : ZMod 579451) ≠ 0 := by decide
theorem hpExp579451 : ¬ 579451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579473 : Nat.Prime 579473 := by norm_num
theorem hc1579473 : (K28Cubic.c1 : ZMod 579473) ≠ 0 := by decide
theorem hpExp579473 : ¬ 579473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579497 : Nat.Prime 579497 := by norm_num
theorem hc1579497 : (K28Cubic.c1 : ZMod 579497) ≠ 0 := by decide
theorem hpExp579497 : ¬ 579497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579517 : Nat.Prime 579517 := by norm_num
theorem hc1579517 : (K28Cubic.c1 : ZMod 579517) ≠ 0 := by decide
theorem hpExp579517 : ¬ 579517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579521 : Nat.Prime 579521 := by norm_num
theorem hc1579521 : (K28Cubic.c1 : ZMod 579521) ≠ 0 := by decide
theorem hpExp579521 : ¬ 579521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579533 : Nat.Prime 579533 := by norm_num
theorem hc1579533 : (K28Cubic.c1 : ZMod 579533) ≠ 0 := by decide
theorem hpExp579533 : ¬ 579533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579539 : Nat.Prime 579539 := by norm_num
theorem hc1579539 : (K28Cubic.c1 : ZMod 579539) ≠ 0 := by decide
theorem hpExp579539 : ¬ 579539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579541 : Nat.Prime 579541 := by norm_num
theorem hc1579541 : (K28Cubic.c1 : ZMod 579541) ≠ 0 := by decide
theorem hpExp579541 : ¬ 579541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579563 : Nat.Prime 579563 := by norm_num
theorem hc1579563 : (K28Cubic.c1 : ZMod 579563) ≠ 0 := by decide
theorem hpExp579563 : ¬ 579563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579569 : Nat.Prime 579569 := by norm_num
theorem hc1579569 : (K28Cubic.c1 : ZMod 579569) ≠ 0 := by decide
theorem hpExp579569 : ¬ 579569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579571 : Nat.Prime 579571 := by norm_num
theorem hc1579571 : (K28Cubic.c1 : ZMod 579571) ≠ 0 := by decide
theorem hpExp579571 : ¬ 579571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579583 : Nat.Prime 579583 := by norm_num
theorem hc1579583 : (K28Cubic.c1 : ZMod 579583) ≠ 0 := by decide
theorem hpExp579583 : ¬ 579583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579587 : Nat.Prime 579587 := by norm_num
theorem hc1579587 : (K28Cubic.c1 : ZMod 579587) ≠ 0 := by decide
theorem hpExp579587 : ¬ 579587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579611 : Nat.Prime 579611 := by norm_num
theorem hc1579611 : (K28Cubic.c1 : ZMod 579611) ≠ 0 := by decide
theorem hpExp579611 : ¬ 579611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579629 : Nat.Prime 579629 := by norm_num
theorem hc1579629 : (K28Cubic.c1 : ZMod 579629) ≠ 0 := by decide
theorem hpExp579629 : ¬ 579629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579637 : Nat.Prime 579637 := by norm_num
theorem hc1579637 : (K28Cubic.c1 : ZMod 579637) ≠ 0 := by decide
theorem hpExp579637 : ¬ 579637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579653 : Nat.Prime 579653 := by norm_num
theorem hc1579653 : (K28Cubic.c1 : ZMod 579653) ≠ 0 := by decide
theorem hpExp579653 : ¬ 579653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579673 : Nat.Prime 579673 := by norm_num
theorem hc1579673 : (K28Cubic.c1 : ZMod 579673) ≠ 0 := by decide
theorem hpExp579673 : ¬ 579673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579721 : Nat.Prime 579721 := by norm_num
theorem hc1579721 : (K28Cubic.c1 : ZMod 579721) ≠ 0 := by decide
theorem hpExp579721 : ¬ 579721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579737 : Nat.Prime 579737 := by norm_num
theorem hc1579737 : (K28Cubic.c1 : ZMod 579737) ≠ 0 := by decide
theorem hpExp579737 : ¬ 579737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579757 : Nat.Prime 579757 := by norm_num
theorem hc1579757 : (K28Cubic.c1 : ZMod 579757) ≠ 0 := by decide
theorem hpExp579757 : ¬ 579757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579779 : Nat.Prime 579779 := by norm_num
theorem hc1579779 : (K28Cubic.c1 : ZMod 579779) ≠ 0 := by decide
theorem hpExp579779 : ¬ 579779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579809 : Nat.Prime 579809 := by norm_num
theorem hc1579809 : (K28Cubic.c1 : ZMod 579809) ≠ 0 := by decide
theorem hpExp579809 : ¬ 579809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579829 : Nat.Prime 579829 := by norm_num
theorem hc1579829 : (K28Cubic.c1 : ZMod 579829) ≠ 0 := by decide
theorem hpExp579829 : ¬ 579829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579851 : Nat.Prime 579851 := by norm_num
theorem hc1579851 : (K28Cubic.c1 : ZMod 579851) ≠ 0 := by decide
theorem hpExp579851 : ¬ 579851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579869 : Nat.Prime 579869 := by norm_num
theorem hc1579869 : (K28Cubic.c1 : ZMod 579869) ≠ 0 := by decide
theorem hpExp579869 : ¬ 579869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579877 : Nat.Prime 579877 := by norm_num
theorem hc1579877 : (K28Cubic.c1 : ZMod 579877) ≠ 0 := by decide
theorem hpExp579877 : ¬ 579877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579947 : Nat.Prime 579947 := by norm_num
theorem hc1579947 : (K28Cubic.c1 : ZMod 579947) ≠ 0 := by decide
theorem hpExp579947 : ¬ 579947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579949 : Nat.Prime 579949 := by norm_num
theorem hc1579949 : (K28Cubic.c1 : ZMod 579949) ≠ 0 := by decide
theorem hpExp579949 : ¬ 579949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579961 : Nat.Prime 579961 := by norm_num
theorem hc1579961 : (K28Cubic.c1 : ZMod 579961) ≠ 0 := by decide
theorem hpExp579961 : ¬ 579961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579967 : Nat.Prime 579967 := by norm_num
theorem hc1579967 : (K28Cubic.c1 : ZMod 579967) ≠ 0 := by decide
theorem hpExp579967 : ¬ 579967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579973 : Nat.Prime 579973 := by norm_num
theorem hc1579973 : (K28Cubic.c1 : ZMod 579973) ≠ 0 := by decide
theorem hpExp579973 : ¬ 579973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp579983 : Nat.Prime 579983 := by norm_num
theorem hc1579983 : (K28Cubic.c1 : ZMod 579983) ≠ 0 := by decide
theorem hpExp579983 : ¬ 579983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 579983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580001 : Nat.Prime 580001 := by norm_num
theorem hc1580001 : (K28Cubic.c1 : ZMod 580001) ≠ 0 := by decide
theorem hpExp580001 : ¬ 580001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580031 : Nat.Prime 580031 := by norm_num
theorem hc1580031 : (K28Cubic.c1 : ZMod 580031) ≠ 0 := by decide
theorem hpExp580031 : ¬ 580031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580033 : Nat.Prime 580033 := by norm_num
theorem hc1580033 : (K28Cubic.c1 : ZMod 580033) ≠ 0 := by decide
theorem hpExp580033 : ¬ 580033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580079 : Nat.Prime 580079 := by norm_num
theorem hc1580079 : (K28Cubic.c1 : ZMod 580079) ≠ 0 := by decide
theorem hpExp580079 : ¬ 580079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580081 : Nat.Prime 580081 := by norm_num
theorem hc1580081 : (K28Cubic.c1 : ZMod 580081) ≠ 0 := by decide
theorem hpExp580081 : ¬ 580081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580163 : Nat.Prime 580163 := by norm_num
theorem hc1580163 : (K28Cubic.c1 : ZMod 580163) ≠ 0 := by decide
theorem hpExp580163 : ¬ 580163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580169 : Nat.Prime 580169 := by norm_num
theorem hc1580169 : (K28Cubic.c1 : ZMod 580169) ≠ 0 := by decide
theorem hpExp580169 : ¬ 580169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580187 : Nat.Prime 580187 := by norm_num
theorem hc1580187 : (K28Cubic.c1 : ZMod 580187) ≠ 0 := by decide
theorem hpExp580187 : ¬ 580187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580201 : Nat.Prime 580201 := by norm_num
theorem hc1580201 : (K28Cubic.c1 : ZMod 580201) ≠ 0 := by decide
theorem hpExp580201 : ¬ 580201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580259 : Nat.Prime 580259 := by norm_num
theorem hc1580259 : (K28Cubic.c1 : ZMod 580259) ≠ 0 := by decide
theorem hpExp580259 : ¬ 580259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580291 : Nat.Prime 580291 := by norm_num
theorem hc1580291 : (K28Cubic.c1 : ZMod 580291) ≠ 0 := by decide
theorem hpExp580291 : ¬ 580291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580301 : Nat.Prime 580301 := by norm_num
theorem hc1580301 : (K28Cubic.c1 : ZMod 580301) ≠ 0 := by decide
theorem hpExp580301 : ¬ 580301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580303 : Nat.Prime 580303 := by norm_num
theorem hc1580303 : (K28Cubic.c1 : ZMod 580303) ≠ 0 := by decide
theorem hpExp580303 : ¬ 580303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580343 : Nat.Prime 580343 := by norm_num
theorem hc1580343 : (K28Cubic.c1 : ZMod 580343) ≠ 0 := by decide
theorem hpExp580343 : ¬ 580343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580357 : Nat.Prime 580357 := by norm_num
theorem hc1580357 : (K28Cubic.c1 : ZMod 580357) ≠ 0 := by decide
theorem hpExp580357 : ¬ 580357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580361 : Nat.Prime 580361 := by norm_num
theorem hc1580361 : (K28Cubic.c1 : ZMod 580361) ≠ 0 := by decide
theorem hpExp580361 : ¬ 580361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580373 : Nat.Prime 580373 := by norm_num
theorem hc1580373 : (K28Cubic.c1 : ZMod 580373) ≠ 0 := by decide
theorem hpExp580373 : ¬ 580373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580379 : Nat.Prime 580379 := by norm_num
theorem hc1580379 : (K28Cubic.c1 : ZMod 580379) ≠ 0 := by decide
theorem hpExp580379 : ¬ 580379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580381 : Nat.Prime 580381 := by norm_num
theorem hc1580381 : (K28Cubic.c1 : ZMod 580381) ≠ 0 := by decide
theorem hpExp580381 : ¬ 580381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580477 : Nat.Prime 580477 := by norm_num
theorem hc1580477 : (K28Cubic.c1 : ZMod 580477) ≠ 0 := by decide
theorem hpExp580477 : ¬ 580477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580487 : Nat.Prime 580487 := by norm_num
theorem hc1580487 : (K28Cubic.c1 : ZMod 580487) ≠ 0 := by decide
theorem hpExp580487 : ¬ 580487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580513 : Nat.Prime 580513 := by norm_num
theorem hc1580513 : (K28Cubic.c1 : ZMod 580513) ≠ 0 := by decide
theorem hpExp580513 : ¬ 580513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580553 : Nat.Prime 580553 := by norm_num
theorem hc1580553 : (K28Cubic.c1 : ZMod 580553) ≠ 0 := by decide
theorem hpExp580553 : ¬ 580553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580561 : Nat.Prime 580561 := by norm_num
theorem hc1580561 : (K28Cubic.c1 : ZMod 580561) ≠ 0 := by decide
theorem hpExp580561 : ¬ 580561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580607 : Nat.Prime 580607 := by norm_num
theorem hc1580607 : (K28Cubic.c1 : ZMod 580607) ≠ 0 := by decide
theorem hpExp580607 : ¬ 580607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580627 : Nat.Prime 580627 := by norm_num
theorem hc1580627 : (K28Cubic.c1 : ZMod 580627) ≠ 0 := by decide
theorem hpExp580627 : ¬ 580627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580631 : Nat.Prime 580631 := by norm_num
theorem hc1580631 : (K28Cubic.c1 : ZMod 580631) ≠ 0 := by decide
theorem hpExp580631 : ¬ 580631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580633 : Nat.Prime 580633 := by norm_num
theorem hc1580633 : (K28Cubic.c1 : ZMod 580633) ≠ 0 := by decide
theorem hpExp580633 : ¬ 580633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580639 : Nat.Prime 580639 := by norm_num
theorem hc1580639 : (K28Cubic.c1 : ZMod 580639) ≠ 0 := by decide
theorem hpExp580639 : ¬ 580639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580663 : Nat.Prime 580663 := by norm_num
theorem hc1580663 : (K28Cubic.c1 : ZMod 580663) ≠ 0 := by decide
theorem hpExp580663 : ¬ 580663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580673 : Nat.Prime 580673 := by norm_num
theorem hc1580673 : (K28Cubic.c1 : ZMod 580673) ≠ 0 := by decide
theorem hpExp580673 : ¬ 580673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580691 : Nat.Prime 580691 := by norm_num
theorem hc1580691 : (K28Cubic.c1 : ZMod 580691) ≠ 0 := by decide
theorem hpExp580691 : ¬ 580691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580693 : Nat.Prime 580693 := by norm_num
theorem hc1580693 : (K28Cubic.c1 : ZMod 580693) ≠ 0 := by decide
theorem hpExp580693 : ¬ 580693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580711 : Nat.Prime 580711 := by norm_num
theorem hc1580711 : (K28Cubic.c1 : ZMod 580711) ≠ 0 := by decide
theorem hpExp580711 : ¬ 580711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580733 : Nat.Prime 580733 := by norm_num
theorem hc1580733 : (K28Cubic.c1 : ZMod 580733) ≠ 0 := by decide
theorem hpExp580733 : ¬ 580733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580747 : Nat.Prime 580747 := by norm_num
theorem hc1580747 : (K28Cubic.c1 : ZMod 580747) ≠ 0 := by decide
theorem hpExp580747 : ¬ 580747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580793 : Nat.Prime 580793 := by norm_num
theorem hc1580793 : (K28Cubic.c1 : ZMod 580793) ≠ 0 := by decide
theorem hpExp580793 : ¬ 580793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580813 : Nat.Prime 580813 := by norm_num
theorem hc1580813 : (K28Cubic.c1 : ZMod 580813) ≠ 0 := by decide
theorem hpExp580813 : ¬ 580813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580837 : Nat.Prime 580837 := by norm_num
theorem hc1580837 : (K28Cubic.c1 : ZMod 580837) ≠ 0 := by decide
theorem hpExp580837 : ¬ 580837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580889 : Nat.Prime 580889 := by norm_num
theorem hc1580889 : (K28Cubic.c1 : ZMod 580889) ≠ 0 := by decide
theorem hpExp580889 : ¬ 580889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580891 : Nat.Prime 580891 := by norm_num
theorem hc1580891 : (K28Cubic.c1 : ZMod 580891) ≠ 0 := by decide
theorem hpExp580891 : ¬ 580891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580901 : Nat.Prime 580901 := by norm_num
theorem hc1580901 : (K28Cubic.c1 : ZMod 580901) ≠ 0 := by decide
theorem hpExp580901 : ¬ 580901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580919 : Nat.Prime 580919 := by norm_num
theorem hc1580919 : (K28Cubic.c1 : ZMod 580919) ≠ 0 := by decide
theorem hpExp580919 : ¬ 580919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580927 : Nat.Prime 580927 := by norm_num
theorem hc1580927 : (K28Cubic.c1 : ZMod 580927) ≠ 0 := by decide
theorem hpExp580927 : ¬ 580927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block47360

/-- Raw-root certificates 47360 through 47615; original columns are stored explicitly. -/
def cert47360 : Fin 256 → RootCert := ![
  { original := ⟨47377, by norm_num⟩, p := 577879, hp := Block47360.hp577879, r := 245743, t := 193330, hrt := by decide, hc1 := Block47360.hc1577879, hpExp := Block47360.hpExp577879, ht := by decide },
  { original := ⟨47378, by norm_num⟩, p := 577879, hp := Block47360.hp577879, r := 284988, t := 185041, hrt := by decide, hc1 := Block47360.hc1577879, hpExp := Block47360.hpExp577879, ht := by decide },
  { original := ⟨47379, by norm_num⟩, p := 577897, hp := Block47360.hp577897, r := 344921, t := 224547, hrt := by decide, hc1 := Block47360.hc1577897, hpExp := Block47360.hpExp577897, ht := by decide },
  { original := ⟨47380, by norm_num⟩, p := 577901, hp := Block47360.hp577901, r := 235232, t := 533423, hrt := by decide, hc1 := Block47360.hc1577901, hpExp := Block47360.hpExp577901, ht := by decide },
  { original := ⟨47381, by norm_num⟩, p := 577919, hp := Block47360.hp577919, r := 235514, t := 400692, hrt := by decide, hc1 := Block47360.hc1577919, hpExp := Block47360.hpExp577919, ht := by decide },
  { original := ⟨47382, by norm_num⟩, p := 577931, hp := Block47360.hp577931, r := 376534, t := 16659, hrt := by decide, hc1 := Block47360.hc1577931, hpExp := Block47360.hpExp577931, ht := by decide },
  { original := ⟨47383, by norm_num⟩, p := 577937, hp := Block47360.hp577937, r := 259078, t := 120035, hrt := by decide, hc1 := Block47360.hc1577937, hpExp := Block47360.hpExp577937, ht := by decide },
  { original := ⟨47384, by norm_num⟩, p := 577939, hp := Block47360.hp577939, r := 53345, t := 38740, hrt := by decide, hc1 := Block47360.hc1577939, hpExp := Block47360.hpExp577939, ht := by decide },
  { original := ⟨47385, by norm_num⟩, p := 577939, hp := Block47360.hp577939, r := 207395, t := 550594, hrt := by decide, hc1 := Block47360.hc1577939, hpExp := Block47360.hpExp577939, ht := by decide },
  { original := ⟨47386, by norm_num⟩, p := 577939, hp := Block47360.hp577939, r := 248223, t := 566544, hrt := by decide, hc1 := Block47360.hc1577939, hpExp := Block47360.hpExp577939, ht := by decide },
  { original := ⟨47387, by norm_num⟩, p := 577957, hp := Block47360.hp577957, r := 541671, t := 40026, hrt := by decide, hc1 := Block47360.hc1577957, hpExp := Block47360.hpExp577957, ht := by decide },
  { original := ⟨47388, by norm_num⟩, p := 577981, hp := Block47360.hp577981, r := 65792, t := 437411, hrt := by decide, hc1 := Block47360.hc1577981, hpExp := Block47360.hpExp577981, ht := by decide },
  { original := ⟨47389, by norm_num⟩, p := 578021, hp := Block47360.hp578021, r := 237765, t := 458932, hrt := by decide, hc1 := Block47360.hc1578021, hpExp := Block47360.hpExp578021, ht := by decide },
  { original := ⟨47390, by norm_num⟩, p := 578063, hp := Block47360.hp578063, r := 249893, t := 11635, hrt := by decide, hc1 := Block47360.hc1578063, hpExp := Block47360.hpExp578063, ht := by decide },
  { original := ⟨47391, by norm_num⟩, p := 578063, hp := Block47360.hp578063, r := 445048, t := 274553, hrt := by decide, hc1 := Block47360.hc1578063, hpExp := Block47360.hpExp578063, ht := by decide },
  { original := ⟨47392, by norm_num⟩, p := 578063, hp := Block47360.hp578063, r := 470429, t := 291875, hrt := by decide, hc1 := Block47360.hc1578063, hpExp := Block47360.hpExp578063, ht := by decide },
  { original := ⟨47393, by norm_num⟩, p := 578077, hp := Block47360.hp578077, r := 283370, t := 116823, hrt := by decide, hc1 := Block47360.hc1578077, hpExp := Block47360.hpExp578077, ht := by decide },
  { original := ⟨47394, by norm_num⟩, p := 578117, hp := Block47360.hp578117, r := 567980, t := 505706, hrt := by decide, hc1 := Block47360.hc1578117, hpExp := Block47360.hpExp578117, ht := by decide },
  { original := ⟨47395, by norm_num⟩, p := 578167, hp := Block47360.hp578167, r := 285425, t := 549401, hrt := by decide, hc1 := Block47360.hc1578167, hpExp := Block47360.hpExp578167, ht := by decide },
  { original := ⟨47396, by norm_num⟩, p := 578183, hp := Block47360.hp578183, r := 36336, t := 192343, hrt := by decide, hc1 := Block47360.hc1578183, hpExp := Block47360.hpExp578183, ht := by decide },
  { original := ⟨47397, by norm_num⟩, p := 578191, hp := Block47360.hp578191, r := 562544, t := 190517, hrt := by decide, hc1 := Block47360.hc1578191, hpExp := Block47360.hpExp578191, ht := by decide },
  { original := ⟨47398, by norm_num⟩, p := 578209, hp := Block47360.hp578209, r := 65793, t := 249562, hrt := by decide, hc1 := Block47360.hc1578209, hpExp := Block47360.hpExp578209, ht := by decide },
  { original := ⟨47399, by norm_num⟩, p := 578251, hp := Block47360.hp578251, r := 565300, t := 183471, hrt := by decide, hc1 := Block47360.hc1578251, hpExp := Block47360.hpExp578251, ht := by decide },
  { original := ⟨47400, by norm_num⟩, p := 578267, hp := Block47360.hp578267, r := 559875, t := 279844, hrt := by decide, hc1 := Block47360.hc1578267, hpExp := Block47360.hpExp578267, ht := by decide },
  { original := ⟨47401, by norm_num⟩, p := 578297, hp := Block47360.hp578297, r := 309456, t := 346791, hrt := by decide, hc1 := Block47360.hc1578297, hpExp := Block47360.hpExp578297, ht := by decide },
  { original := ⟨47402, by norm_num⟩, p := 578299, hp := Block47360.hp578299, r := 95711, t := 509050, hrt := by decide, hc1 := Block47360.hc1578299, hpExp := Block47360.hpExp578299, ht := by decide },
  { original := ⟨47403, by norm_num⟩, p := 578299, hp := Block47360.hp578299, r := 351063, t := 178773, hrt := by decide, hc1 := Block47360.hc1578299, hpExp := Block47360.hpExp578299, ht := by decide },
  { original := ⟨47404, by norm_num⟩, p := 578299, hp := Block47360.hp578299, r := 364401, t := 468775, hrt := by decide, hc1 := Block47360.hc1578299, hpExp := Block47360.hpExp578299, ht := by decide },
  { original := ⟨47405, by norm_num⟩, p := 578311, hp := Block47360.hp578311, r := 340883, t := 360504, hrt := by decide, hc1 := Block47360.hc1578311, hpExp := Block47360.hpExp578311, ht := by decide },
  { original := ⟨47406, by norm_num⟩, p := 578317, hp := Block47360.hp578317, r := 208853, t := 100286, hrt := by decide, hc1 := Block47360.hc1578317, hpExp := Block47360.hpExp578317, ht := by decide },
  { original := ⟨47407, by norm_num⟩, p := 578327, hp := Block47360.hp578327, r := 84603, t := 551158, hrt := by decide, hc1 := Block47360.hc1578327, hpExp := Block47360.hpExp578327, ht := by decide },
  { original := ⟨47408, by norm_num⟩, p := 578353, hp := Block47360.hp578353, r := 173430, t := 235597, hrt := by decide, hc1 := Block47360.hc1578353, hpExp := Block47360.hpExp578353, ht := by decide },
  { original := ⟨47409, by norm_num⟩, p := 578363, hp := Block47360.hp578363, r := 199180, t := 181695, hrt := by decide, hc1 := Block47360.hc1578363, hpExp := Block47360.hpExp578363, ht := by decide },
  { original := ⟨47410, by norm_num⟩, p := 578399, hp := Block47360.hp578399, r := 44354, t := 1237, hrt := by decide, hc1 := Block47360.hc1578399, hpExp := Block47360.hpExp578399, ht := by decide },
  { original := ⟨47411, by norm_num⟩, p := 578401, hp := Block47360.hp578401, r := 380908, t := 233271, hrt := by decide, hc1 := Block47360.hc1578401, hpExp := Block47360.hpExp578401, ht := by decide },
  { original := ⟨47412, by norm_num⟩, p := 578407, hp := Block47360.hp578407, r := 16253, t := 176857, hrt := by decide, hc1 := Block47360.hc1578407, hpExp := Block47360.hpExp578407, ht := by decide },
  { original := ⟨47413, by norm_num⟩, p := 578407, hp := Block47360.hp578407, r := 331671, t := 397074, hrt := by decide, hc1 := Block47360.hc1578407, hpExp := Block47360.hpExp578407, ht := by decide },
  { original := ⟨47414, by norm_num⟩, p := 578407, hp := Block47360.hp578407, r := 431531, t := 4476, hrt := by decide, hc1 := Block47360.hc1578407, hpExp := Block47360.hpExp578407, ht := by decide },
  { original := ⟨47415, by norm_num⟩, p := 578419, hp := Block47360.hp578419, r := 42475, t := 352803, hrt := by decide, hc1 := Block47360.hc1578419, hpExp := Block47360.hpExp578419, ht := by decide },
  { original := ⟨47416, by norm_num⟩, p := 578419, hp := Block47360.hp578419, r := 198349, t := 349776, hrt := by decide, hc1 := Block47360.hc1578419, hpExp := Block47360.hpExp578419, ht := by decide },
  { original := ⟨47417, by norm_num⟩, p := 578419, hp := Block47360.hp578419, r := 348280, t := 454259, hrt := by decide, hc1 := Block47360.hc1578419, hpExp := Block47360.hpExp578419, ht := by decide },
  { original := ⟨47418, by norm_num⟩, p := 578441, hp := Block47360.hp578441, r := 220333, t := 48203, hrt := by decide, hc1 := Block47360.hc1578441, hpExp := Block47360.hpExp578441, ht := by decide },
  { original := ⟨47419, by norm_num⟩, p := 578453, hp := Block47360.hp578453, r := 41239, t := 211283, hrt := by decide, hc1 := Block47360.hc1578453, hpExp := Block47360.hpExp578453, ht := by decide },
  { original := ⟨47420, by norm_num⟩, p := 578453, hp := Block47360.hp578453, r := 245543, t := 178689, hrt := by decide, hc1 := Block47360.hc1578453, hpExp := Block47360.hpExp578453, ht := by decide },
  { original := ⟨47421, by norm_num⟩, p := 578453, hp := Block47360.hp578453, r := 438554, t := 188481, hrt := by decide, hc1 := Block47360.hc1578453, hpExp := Block47360.hpExp578453, ht := by decide },
  { original := ⟨47422, by norm_num⟩, p := 578467, hp := Block47360.hp578467, r := 329951, t := 234733, hrt := by decide, hc1 := Block47360.hc1578467, hpExp := Block47360.hpExp578467, ht := by decide },
  { original := ⟨47423, by norm_num⟩, p := 578477, hp := Block47360.hp578477, r := 358882, t := 551420, hrt := by decide, hc1 := Block47360.hc1578477, hpExp := Block47360.hpExp578477, ht := by decide },
  { original := ⟨47424, by norm_num⟩, p := 578483, hp := Block47360.hp578483, r := 52562, t := 5221, hrt := by decide, hc1 := Block47360.hc1578483, hpExp := Block47360.hpExp578483, ht := by decide },
  { original := ⟨47425, by norm_num⟩, p := 578497, hp := Block47360.hp578497, r := 447623, t := 508257, hrt := by decide, hc1 := Block47360.hc1578497, hpExp := Block47360.hpExp578497, ht := by decide },
  { original := ⟨47426, by norm_num⟩, p := 578509, hp := Block47360.hp578509, r := 87220, t := 21200, hrt := by decide, hc1 := Block47360.hc1578509, hpExp := Block47360.hpExp578509, ht := by decide },
  { original := ⟨47427, by norm_num⟩, p := 578563, hp := Block47360.hp578563, r := 63233, t := 388937, hrt := by decide, hc1 := Block47360.hc1578563, hpExp := Block47360.hpExp578563, ht := by decide },
  { original := ⟨47428, by norm_num⟩, p := 578563, hp := Block47360.hp578563, r := 93221, t := 515552, hrt := by decide, hc1 := Block47360.hc1578563, hpExp := Block47360.hpExp578563, ht := by decide },
  { original := ⟨47429, by norm_num⟩, p := 578563, hp := Block47360.hp578563, r := 454198, t := 252637, hrt := by decide, hc1 := Block47360.hc1578563, hpExp := Block47360.hpExp578563, ht := by decide },
  { original := ⟨47430, by norm_num⟩, p := 578573, hp := Block47360.hp578573, r := 295002, t := 147712, hrt := by decide, hc1 := Block47360.hc1578573, hpExp := Block47360.hpExp578573, ht := by decide },
  { original := ⟨47431, by norm_num⟩, p := 578581, hp := Block47360.hp578581, r := 93038, t := 569666, hrt := by decide, hc1 := Block47360.hc1578581, hpExp := Block47360.hpExp578581, ht := by decide },
  { original := ⟨47432, by norm_num⟩, p := 578597, hp := Block47360.hp578597, r := 184816, t := 468974, hrt := by decide, hc1 := Block47360.hc1578597, hpExp := Block47360.hpExp578597, ht := by decide },
  { original := ⟨47433, by norm_num⟩, p := 578603, hp := Block47360.hp578603, r := 565979, t := 292103, hrt := by decide, hc1 := Block47360.hc1578603, hpExp := Block47360.hpExp578603, ht := by decide },
  { original := ⟨47434, by norm_num⟩, p := 578609, hp := Block47360.hp578609, r := 358391, t := 331434, hrt := by decide, hc1 := Block47360.hc1578609, hpExp := Block47360.hpExp578609, ht := by decide },
  { original := ⟨47435, by norm_num⟩, p := 578621, hp := Block47360.hp578621, r := 79550, t := 484701, hrt := by decide, hc1 := Block47360.hc1578621, hpExp := Block47360.hpExp578621, ht := by decide },
  { original := ⟨47436, by norm_num⟩, p := 578621, hp := Block47360.hp578621, r := 127096, t := 442691, hrt := by decide, hc1 := Block47360.hc1578621, hpExp := Block47360.hpExp578621, ht := by decide },
  { original := ⟨47437, by norm_num⟩, p := 578621, hp := Block47360.hp578621, r := 211023, t := 229850, hrt := by decide, hc1 := Block47360.hc1578621, hpExp := Block47360.hpExp578621, ht := by decide },
  { original := ⟨47438, by norm_num⟩, p := 578647, hp := Block47360.hp578647, r := 209625, t := 491929, hrt := by decide, hc1 := Block47360.hc1578647, hpExp := Block47360.hpExp578647, ht := by decide },
  { original := ⟨47439, by norm_num⟩, p := 578647, hp := Block47360.hp578647, r := 546260, t := 473436, hrt := by decide, hc1 := Block47360.hc1578647, hpExp := Block47360.hpExp578647, ht := by decide },
  { original := ⟨47440, by norm_num⟩, p := 578647, hp := Block47360.hp578647, r := 555558, t := 191929, hrt := by decide, hc1 := Block47360.hc1578647, hpExp := Block47360.hpExp578647, ht := by decide },
  { original := ⟨47441, by norm_num⟩, p := 578659, hp := Block47360.hp578659, r := 163277, t := 256361, hrt := by decide, hc1 := Block47360.hc1578659, hpExp := Block47360.hpExp578659, ht := by decide },
  { original := ⟨47442, by norm_num⟩, p := 578659, hp := Block47360.hp578659, r := 314965, t := 577620, hrt := by decide, hc1 := Block47360.hc1578659, hpExp := Block47360.hpExp578659, ht := by decide },
  { original := ⟨47443, by norm_num⟩, p := 578659, hp := Block47360.hp578659, r := 575746, t := 323337, hrt := by decide, hc1 := Block47360.hc1578659, hpExp := Block47360.hpExp578659, ht := by decide },
  { original := ⟨47444, by norm_num⟩, p := 578689, hp := Block47360.hp578689, r := 315188, t := 263370, hrt := by decide, hc1 := Block47360.hc1578689, hpExp := Block47360.hpExp578689, ht := by decide },
  { original := ⟨47445, by norm_num⟩, p := 578693, hp := Block47360.hp578693, r := 408825, t := 130584, hrt := by decide, hc1 := Block47360.hc1578693, hpExp := Block47360.hpExp578693, ht := by decide },
  { original := ⟨47446, by norm_num⟩, p := 578701, hp := Block47360.hp578701, r := 244283, t := 236440, hrt := by decide, hc1 := Block47360.hc1578701, hpExp := Block47360.hpExp578701, ht := by decide },
  { original := ⟨47447, by norm_num⟩, p := 578701, hp := Block47360.hp578701, r := 329936, t := 107492, hrt := by decide, hc1 := Block47360.hc1578701, hpExp := Block47360.hpExp578701, ht := by decide },
  { original := ⟨47448, by norm_num⟩, p := 578701, hp := Block47360.hp578701, r := 440063, t := 234769, hrt := by decide, hc1 := Block47360.hc1578701, hpExp := Block47360.hpExp578701, ht := by decide },
  { original := ⟨47449, by norm_num⟩, p := 578719, hp := Block47360.hp578719, r := 250765, t := 486924, hrt := by decide, hc1 := Block47360.hc1578719, hpExp := Block47360.hpExp578719, ht := by decide },
  { original := ⟨47450, by norm_num⟩, p := 578729, hp := Block47360.hp578729, r := 154153, t := 32496, hrt := by decide, hc1 := Block47360.hc1578729, hpExp := Block47360.hpExp578729, ht := by decide },
  { original := ⟨47451, by norm_num⟩, p := 578729, hp := Block47360.hp578729, r := 227580, t := 365224, hrt := by decide, hc1 := Block47360.hc1578729, hpExp := Block47360.hpExp578729, ht := by decide },
  { original := ⟨47452, by norm_num⟩, p := 578729, hp := Block47360.hp578729, r := 523367, t := 181009, hrt := by decide, hc1 := Block47360.hc1578729, hpExp := Block47360.hpExp578729, ht := by decide },
  { original := ⟨47453, by norm_num⟩, p := 578741, hp := Block47360.hp578741, r := 211346, t := 306816, hrt := by decide, hc1 := Block47360.hc1578741, hpExp := Block47360.hpExp578741, ht := by decide },
  { original := ⟨47454, by norm_num⟩, p := 578777, hp := Block47360.hp578777, r := 460325, t := 353501, hrt := by decide, hc1 := Block47360.hc1578777, hpExp := Block47360.hpExp578777, ht := by decide },
  { original := ⟨47455, by norm_num⟩, p := 578779, hp := Block47360.hp578779, r := 13234, t := 257586, hrt := by decide, hc1 := Block47360.hc1578779, hpExp := Block47360.hpExp578779, ht := by decide },
  { original := ⟨47456, by norm_num⟩, p := 578779, hp := Block47360.hp578779, r := 110936, t := 176542, hrt := by decide, hc1 := Block47360.hc1578779, hpExp := Block47360.hpExp578779, ht := by decide },
  { original := ⟨47457, by norm_num⟩, p := 578779, hp := Block47360.hp578779, r := 576089, t := 144651, hrt := by decide, hc1 := Block47360.hc1578779, hpExp := Block47360.hpExp578779, ht := by decide },
  { original := ⟨47458, by norm_num⟩, p := 578819, hp := Block47360.hp578819, r := 287804, t := 296872, hrt := by decide, hc1 := Block47360.hc1578819, hpExp := Block47360.hpExp578819, ht := by decide },
  { original := ⟨47459, by norm_num⟩, p := 578819, hp := Block47360.hp578819, r := 310279, t := 38339, hrt := by decide, hc1 := Block47360.hc1578819, hpExp := Block47360.hpExp578819, ht := by decide },
  { original := ⟨47460, by norm_num⟩, p := 578819, hp := Block47360.hp578819, r := 538841, t := 243608, hrt := by decide, hc1 := Block47360.hc1578819, hpExp := Block47360.hpExp578819, ht := by decide },
  { original := ⟨47461, by norm_num⟩, p := 578821, hp := Block47360.hp578821, r := 10027, t := 374600, hrt := by decide, hc1 := Block47360.hc1578821, hpExp := Block47360.hpExp578821, ht := by decide },
  { original := ⟨47462, by norm_num⟩, p := 578821, hp := Block47360.hp578821, r := 503245, t := 496045, hrt := by decide, hc1 := Block47360.hc1578821, hpExp := Block47360.hpExp578821, ht := by decide },
  { original := ⟨47463, by norm_num⟩, p := 578821, hp := Block47360.hp578821, r := 552777, t := 286997, hrt := by decide, hc1 := Block47360.hc1578821, hpExp := Block47360.hpExp578821, ht := by decide },
  { original := ⟨47464, by norm_num⟩, p := 578827, hp := Block47360.hp578827, r := 273512, t := 237131, hrt := by decide, hc1 := Block47360.hc1578827, hpExp := Block47360.hpExp578827, ht := by decide },
  { original := ⟨47465, by norm_num⟩, p := 578827, hp := Block47360.hp578827, r := 411218, t := 89570, hrt := by decide, hc1 := Block47360.hc1578827, hpExp := Block47360.hpExp578827, ht := by decide },
  { original := ⟨47466, by norm_num⟩, p := 578827, hp := Block47360.hp578827, r := 497724, t := 252126, hrt := by decide, hc1 := Block47360.hc1578827, hpExp := Block47360.hpExp578827, ht := by decide },
  { original := ⟨47467, by norm_num⟩, p := 578839, hp := Block47360.hp578839, r := 10812, t := 154947, hrt := by decide, hc1 := Block47360.hc1578839, hpExp := Block47360.hpExp578839, ht := by decide },
  { original := ⟨47468, by norm_num⟩, p := 578839, hp := Block47360.hp578839, r := 82140, t := 530820, hrt := by decide, hc1 := Block47360.hc1578839, hpExp := Block47360.hpExp578839, ht := by decide },
  { original := ⟨47469, by norm_num⟩, p := 578839, hp := Block47360.hp578839, r := 476949, t := 471911, hrt := by decide, hc1 := Block47360.hc1578839, hpExp := Block47360.hpExp578839, ht := by decide },
  { original := ⟨47470, by norm_num⟩, p := 578857, hp := Block47360.hp578857, r := 106978, t := 88361, hrt := by decide, hc1 := Block47360.hc1578857, hpExp := Block47360.hpExp578857, ht := by decide },
  { original := ⟨47471, by norm_num⟩, p := 578861, hp := Block47360.hp578861, r := 82404, t := 1235, hrt := by decide, hc1 := Block47360.hc1578861, hpExp := Block47360.hpExp578861, ht := by decide },
  { original := ⟨47472, by norm_num⟩, p := 578957, hp := Block47360.hp578957, r := 78960, t := 228091, hrt := by decide, hc1 := Block47360.hc1578957, hpExp := Block47360.hpExp578957, ht := by decide },
  { original := ⟨47473, by norm_num⟩, p := 578957, hp := Block47360.hp578957, r := 138766, t := 165100, hrt := by decide, hc1 := Block47360.hc1578957, hpExp := Block47360.hpExp578957, ht := by decide },
  { original := ⟨47474, by norm_num⟩, p := 578957, hp := Block47360.hp578957, r := 315228, t := 185766, hrt := by decide, hc1 := Block47360.hc1578957, hpExp := Block47360.hpExp578957, ht := by decide },
  { original := ⟨47475, by norm_num⟩, p := 578999, hp := Block47360.hp578999, r := 106820, t := 546595, hrt := by decide, hc1 := Block47360.hc1578999, hpExp := Block47360.hpExp578999, ht := by decide },
  { original := ⟨47476, by norm_num⟩, p := 578999, hp := Block47360.hp578999, r := 129766, t := 124445, hrt := by decide, hc1 := Block47360.hc1578999, hpExp := Block47360.hpExp578999, ht := by decide },
  { original := ⟨47477, by norm_num⟩, p := 578999, hp := Block47360.hp578999, r := 422983, t := 486958, hrt := by decide, hc1 := Block47360.hc1578999, hpExp := Block47360.hpExp578999, ht := by decide },
  { original := ⟨47478, by norm_num⟩, p := 579011, hp := Block47360.hp579011, r := 200135, t := 127337, hrt := by decide, hc1 := Block47360.hc1579011, hpExp := Block47360.hpExp579011, ht := by decide },
  { original := ⟨47479, by norm_num⟩, p := 579017, hp := Block47360.hp579017, r := 525847, t := 512987, hrt := by decide, hc1 := Block47360.hc1579017, hpExp := Block47360.hpExp579017, ht := by decide },
  { original := ⟨47480, by norm_num⟩, p := 579023, hp := Block47360.hp579023, r := 116861, t := 503, hrt := by decide, hc1 := Block47360.hc1579023, hpExp := Block47360.hpExp579023, ht := by decide },
  { original := ⟨47481, by norm_num⟩, p := 579083, hp := Block47360.hp579083, r := 264289, t := 80096, hrt := by decide, hc1 := Block47360.hc1579083, hpExp := Block47360.hpExp579083, ht := by decide },
  { original := ⟨47482, by norm_num⟩, p := 579113, hp := Block47360.hp579113, r := 69760, t := 113256, hrt := by decide, hc1 := Block47360.hc1579113, hpExp := Block47360.hpExp579113, ht := by decide },
  { original := ⟨47483, by norm_num⟩, p := 579119, hp := Block47360.hp579119, r := 84299, t := 106131, hrt := by decide, hc1 := Block47360.hc1579119, hpExp := Block47360.hpExp579119, ht := by decide },
  { original := ⟨47484, by norm_num⟩, p := 579199, hp := Block47360.hp579199, r := 423648, t := 470604, hrt := by decide, hc1 := Block47360.hc1579199, hpExp := Block47360.hpExp579199, ht := by decide },
  { original := ⟨47485, by norm_num⟩, p := 579251, hp := Block47360.hp579251, r := 94591, t := 365911, hrt := by decide, hc1 := Block47360.hc1579251, hpExp := Block47360.hpExp579251, ht := by decide },
  { original := ⟨47486, by norm_num⟩, p := 579259, hp := Block47360.hp579259, r := 181058, t := 448536, hrt := by decide, hc1 := Block47360.hc1579259, hpExp := Block47360.hpExp579259, ht := by decide },
  { original := ⟨47487, by norm_num⟩, p := 579263, hp := Block47360.hp579263, r := 123618, t := 172998, hrt := by decide, hc1 := Block47360.hc1579263, hpExp := Block47360.hpExp579263, ht := by decide },
  { original := ⟨47488, by norm_num⟩, p := 579263, hp := Block47360.hp579263, r := 343396, t := 318098, hrt := by decide, hc1 := Block47360.hc1579263, hpExp := Block47360.hpExp579263, ht := by decide },
  { original := ⟨47489, by norm_num⟩, p := 579263, hp := Block47360.hp579263, r := 372331, t := 88167, hrt := by decide, hc1 := Block47360.hc1579263, hpExp := Block47360.hpExp579263, ht := by decide },
  { original := ⟨47490, by norm_num⟩, p := 579281, hp := Block47360.hp579281, r := 25956, t := 26649, hrt := by decide, hc1 := Block47360.hc1579281, hpExp := Block47360.hpExp579281, ht := by decide },
  { original := ⟨47491, by norm_num⟩, p := 579281, hp := Block47360.hp579281, r := 301215, t := 252110, hrt := by decide, hc1 := Block47360.hc1579281, hpExp := Block47360.hpExp579281, ht := by decide },
  { original := ⟨47492, by norm_num⟩, p := 579281, hp := Block47360.hp579281, r := 437700, t := 300522, hrt := by decide, hc1 := Block47360.hc1579281, hpExp := Block47360.hpExp579281, ht := by decide },
  { original := ⟨47493, by norm_num⟩, p := 579287, hp := Block47360.hp579287, r := 454373, t := 88161, hrt := by decide, hc1 := Block47360.hc1579287, hpExp := Block47360.hpExp579287, ht := by decide },
  { original := ⟨47494, by norm_num⟩, p := 579311, hp := Block47360.hp579311, r := 149510, t := 126209, hrt := by decide, hc1 := Block47360.hc1579311, hpExp := Block47360.hpExp579311, ht := by decide },
  { original := ⟨47495, by norm_num⟩, p := 579331, hp := Block47360.hp579331, r := 367226, t := 333928, hrt := by decide, hc1 := Block47360.hc1579331, hpExp := Block47360.hpExp579331, ht := by decide },
  { original := ⟨47496, by norm_num⟩, p := 579353, hp := Block47360.hp579353, r := 15578, t := 440192, hrt := by decide, hc1 := Block47360.hc1579353, hpExp := Block47360.hpExp579353, ht := by decide },
  { original := ⟨47497, by norm_num⟩, p := 579379, hp := Block47360.hp579379, r := 261122, t := 72583, hrt := by decide, hc1 := Block47360.hc1579379, hpExp := Block47360.hpExp579379, ht := by decide },
  { original := ⟨47498, by norm_num⟩, p := 579379, hp := Block47360.hp579379, r := 365328, t := 390995, hrt := by decide, hc1 := Block47360.hc1579379, hpExp := Block47360.hpExp579379, ht := by decide },
  { original := ⟨47499, by norm_num⟩, p := 579379, hp := Block47360.hp579379, r := 578242, t := 115801, hrt := by decide, hc1 := Block47360.hc1579379, hpExp := Block47360.hpExp579379, ht := by decide },
  { original := ⟨47500, by norm_num⟩, p := 579407, hp := Block47360.hp579407, r := 178910, t := 511290, hrt := by decide, hc1 := Block47360.hc1579407, hpExp := Block47360.hpExp579407, ht := by decide },
  { original := ⟨47501, by norm_num⟩, p := 579407, hp := Block47360.hp579407, r := 200988, t := 563365, hrt := by decide, hc1 := Block47360.hc1579407, hpExp := Block47360.hpExp579407, ht := by decide },
  { original := ⟨47502, by norm_num⟩, p := 579407, hp := Block47360.hp579407, r := 274301, t := 84159, hrt := by decide, hc1 := Block47360.hc1579407, hpExp := Block47360.hpExp579407, ht := by decide },
  { original := ⟨47503, by norm_num⟩, p := 579409, hp := Block47360.hp579409, r := 121265, t := 198373, hrt := by decide, hc1 := Block47360.hc1579409, hpExp := Block47360.hpExp579409, ht := by decide },
  { original := ⟨47504, by norm_num⟩, p := 579427, hp := Block47360.hp579427, r := 74480, t := 368358, hrt := by decide, hc1 := Block47360.hc1579427, hpExp := Block47360.hpExp579427, ht := by decide },
  { original := ⟨47505, by norm_num⟩, p := 579427, hp := Block47360.hp579427, r := 195398, t := 88251, hrt := by decide, hc1 := Block47360.hc1579427, hpExp := Block47360.hpExp579427, ht := by decide },
  { original := ⟨47506, by norm_num⟩, p := 579427, hp := Block47360.hp579427, r := 258768, t := 122818, hrt := by decide, hc1 := Block47360.hc1579427, hpExp := Block47360.hpExp579427, ht := by decide },
  { original := ⟨47507, by norm_num⟩, p := 579433, hp := Block47360.hp579433, r := 169257, t := 139456, hrt := by decide, hc1 := Block47360.hc1579433, hpExp := Block47360.hpExp579433, ht := by decide },
  { original := ⟨47508, by norm_num⟩, p := 579451, hp := Block47360.hp579451, r := 308599, t := 42469, hrt := by decide, hc1 := Block47360.hc1579451, hpExp := Block47360.hpExp579451, ht := by decide },
  { original := ⟨47509, by norm_num⟩, p := 579473, hp := Block47360.hp579473, r := 213320, t := 549462, hrt := by decide, hc1 := Block47360.hc1579473, hpExp := Block47360.hpExp579473, ht := by decide },
  { original := ⟨47510, by norm_num⟩, p := 579473, hp := Block47360.hp579473, r := 302374, t := 257845, hrt := by decide, hc1 := Block47360.hc1579473, hpExp := Block47360.hpExp579473, ht := by decide },
  { original := ⟨47511, by norm_num⟩, p := 579473, hp := Block47360.hp579473, r := 400101, t := 351639, hrt := by decide, hc1 := Block47360.hc1579473, hpExp := Block47360.hpExp579473, ht := by decide },
  { original := ⟨47512, by norm_num⟩, p := 579497, hp := Block47360.hp579497, r := 212219, t := 141816, hrt := by decide, hc1 := Block47360.hc1579497, hpExp := Block47360.hpExp579497, ht := by decide },
  { original := ⟨47513, by norm_num⟩, p := 579497, hp := Block47360.hp579497, r := 346327, t := 265982, hrt := by decide, hc1 := Block47360.hc1579497, hpExp := Block47360.hpExp579497, ht := by decide },
  { original := ⟨47514, by norm_num⟩, p := 579497, hp := Block47360.hp579497, r := 451948, t := 171699, hrt := by decide, hc1 := Block47360.hc1579497, hpExp := Block47360.hpExp579497, ht := by decide },
  { original := ⟨47515, by norm_num⟩, p := 579517, hp := Block47360.hp579517, r := 246060, t := 439415, hrt := by decide, hc1 := Block47360.hc1579517, hpExp := Block47360.hpExp579517, ht := by decide },
  { original := ⟨47516, by norm_num⟩, p := 579521, hp := Block47360.hp579521, r := 35981, t := 471347, hrt := by decide, hc1 := Block47360.hc1579521, hpExp := Block47360.hpExp579521, ht := by decide },
  { original := ⟨47517, by norm_num⟩, p := 579521, hp := Block47360.hp579521, r := 303868, t := 123418, hrt := by decide, hc1 := Block47360.hc1579521, hpExp := Block47360.hpExp579521, ht := by decide },
  { original := ⟨47518, by norm_num⟩, p := 579521, hp := Block47360.hp579521, r := 363125, t := 564277, hrt := by decide, hc1 := Block47360.hc1579521, hpExp := Block47360.hpExp579521, ht := by decide },
  { original := ⟨47519, by norm_num⟩, p := 579533, hp := Block47360.hp579533, r := 524727, t := 320555, hrt := by decide, hc1 := Block47360.hc1579533, hpExp := Block47360.hpExp579533, ht := by decide },
  { original := ⟨47520, by norm_num⟩, p := 579539, hp := Block47360.hp579539, r := 348014, t := 222694, hrt := by decide, hc1 := Block47360.hc1579539, hpExp := Block47360.hpExp579539, ht := by decide },
  { original := ⟨47521, by norm_num⟩, p := 579541, hp := Block47360.hp579541, r := 57945, t := 38472, hrt := by decide, hc1 := Block47360.hc1579541, hpExp := Block47360.hpExp579541, ht := by decide },
  { original := ⟨47522, by norm_num⟩, p := 579563, hp := Block47360.hp579563, r := 207670, t := 284592, hrt := by decide, hc1 := Block47360.hc1579563, hpExp := Block47360.hpExp579563, ht := by decide },
  { original := ⟨47523, by norm_num⟩, p := 579563, hp := Block47360.hp579563, r := 226697, t := 143699, hrt := by decide, hc1 := Block47360.hc1579563, hpExp := Block47360.hpExp579563, ht := by decide },
  { original := ⟨47524, by norm_num⟩, p := 579563, hp := Block47360.hp579563, r := 310581, t := 151272, hrt := by decide, hc1 := Block47360.hc1579563, hpExp := Block47360.hpExp579563, ht := by decide },
  { original := ⟨47525, by norm_num⟩, p := 579569, hp := Block47360.hp579569, r := 53117, t := 379068, hrt := by decide, hc1 := Block47360.hc1579569, hpExp := Block47360.hpExp579569, ht := by decide },
  { original := ⟨47526, by norm_num⟩, p := 579569, hp := Block47360.hp579569, r := 286009, t := 537508, hrt := by decide, hc1 := Block47360.hc1579569, hpExp := Block47360.hpExp579569, ht := by decide },
  { original := ⟨47527, by norm_num⟩, p := 579569, hp := Block47360.hp579569, r := 380121, t := 242562, hrt := by decide, hc1 := Block47360.hc1579569, hpExp := Block47360.hpExp579569, ht := by decide },
  { original := ⟨47528, by norm_num⟩, p := 579571, hp := Block47360.hp579571, r := 55372, t := 288424, hrt := by decide, hc1 := Block47360.hc1579571, hpExp := Block47360.hpExp579571, ht := by decide },
  { original := ⟨47529, by norm_num⟩, p := 579571, hp := Block47360.hp579571, r := 560740, t := 384491, hrt := by decide, hc1 := Block47360.hc1579571, hpExp := Block47360.hpExp579571, ht := by decide },
  { original := ⟨47530, by norm_num⟩, p := 579571, hp := Block47360.hp579571, r := 568442, t := 486227, hrt := by decide, hc1 := Block47360.hc1579571, hpExp := Block47360.hpExp579571, ht := by decide },
  { original := ⟨47531, by norm_num⟩, p := 579583, hp := Block47360.hp579583, r := 19359, t := 560528, hrt := by decide, hc1 := Block47360.hc1579583, hpExp := Block47360.hpExp579583, ht := by decide },
  { original := ⟨47532, by norm_num⟩, p := 579587, hp := Block47360.hp579587, r := 13856, t := 436950, hrt := by decide, hc1 := Block47360.hc1579587, hpExp := Block47360.hpExp579587, ht := by decide },
  { original := ⟨47533, by norm_num⟩, p := 579587, hp := Block47360.hp579587, r := 285181, t := 124744, hrt := by decide, hc1 := Block47360.hc1579587, hpExp := Block47360.hpExp579587, ht := by decide },
  { original := ⟨47534, by norm_num⟩, p := 579587, hp := Block47360.hp579587, r := 418572, t := 17893, hrt := by decide, hc1 := Block47360.hc1579587, hpExp := Block47360.hpExp579587, ht := by decide },
  { original := ⟨47535, by norm_num⟩, p := 579611, hp := Block47360.hp579611, r := 393393, t := 473569, hrt := by decide, hc1 := Block47360.hc1579611, hpExp := Block47360.hpExp579611, ht := by decide },
  { original := ⟨47536, by norm_num⟩, p := 579629, hp := Block47360.hp579629, r := 543375, t := 167100, hrt := by decide, hc1 := Block47360.hc1579629, hpExp := Block47360.hpExp579629, ht := by decide },
  { original := ⟨47537, by norm_num⟩, p := 579637, hp := Block47360.hp579637, r := 350481, t := 8564, hrt := by decide, hc1 := Block47360.hc1579637, hpExp := Block47360.hpExp579637, ht := by decide },
  { original := ⟨47538, by norm_num⟩, p := 579653, hp := Block47360.hp579653, r := 123618, t := 60511, hrt := by decide, hc1 := Block47360.hc1579653, hpExp := Block47360.hpExp579653, ht := by decide },
  { original := ⟨47539, by norm_num⟩, p := 579673, hp := Block47360.hp579673, r := 451294, t := 406633, hrt := by decide, hc1 := Block47360.hc1579673, hpExp := Block47360.hpExp579673, ht := by decide },
  { original := ⟨47540, by norm_num⟩, p := 579721, hp := Block47360.hp579721, r := 56750, t := 39036, hrt := by decide, hc1 := Block47360.hc1579721, hpExp := Block47360.hpExp579721, ht := by decide },
  { original := ⟨47541, by norm_num⟩, p := 579737, hp := Block47360.hp579737, r := 555497, t := 102430, hrt := by decide, hc1 := Block47360.hc1579737, hpExp := Block47360.hpExp579737, ht := by decide },
  { original := ⟨47542, by norm_num⟩, p := 579757, hp := Block47360.hp579757, r := 22798, t := 324061, hrt := by decide, hc1 := Block47360.hc1579757, hpExp := Block47360.hpExp579757, ht := by decide },
  { original := ⟨47543, by norm_num⟩, p := 579757, hp := Block47360.hp579757, r := 153908, t := 319136, hrt := by decide, hc1 := Block47360.hc1579757, hpExp := Block47360.hpExp579757, ht := by decide },
  { original := ⟨47544, by norm_num⟩, p := 579757, hp := Block47360.hp579757, r := 252580, t := 516317, hrt := by decide, hc1 := Block47360.hc1579757, hpExp := Block47360.hpExp579757, ht := by decide },
  { original := ⟨47545, by norm_num⟩, p := 579779, hp := Block47360.hp579779, r := 194129, t := 315979, hrt := by decide, hc1 := Block47360.hc1579779, hpExp := Block47360.hpExp579779, ht := by decide },
  { original := ⟨47546, by norm_num⟩, p := 579809, hp := Block47360.hp579809, r := 90045, t := 38798, hrt := by decide, hc1 := Block47360.hc1579809, hpExp := Block47360.hpExp579809, ht := by decide },
  { original := ⟨47547, by norm_num⟩, p := 579809, hp := Block47360.hp579809, r := 270795, t := 242898, hrt := by decide, hc1 := Block47360.hc1579809, hpExp := Block47360.hpExp579809, ht := by decide },
  { original := ⟨47548, by norm_num⟩, p := 579809, hp := Block47360.hp579809, r := 378924, t := 298113, hrt := by decide, hc1 := Block47360.hc1579809, hpExp := Block47360.hpExp579809, ht := by decide },
  { original := ⟨47549, by norm_num⟩, p := 579829, hp := Block47360.hp579829, r := 182844, t := 18794, hrt := by decide, hc1 := Block47360.hc1579829, hpExp := Block47360.hpExp579829, ht := by decide },
  { original := ⟨47550, by norm_num⟩, p := 579829, hp := Block47360.hp579829, r := 306990, t := 453685, hrt := by decide, hc1 := Block47360.hc1579829, hpExp := Block47360.hpExp579829, ht := by decide },
  { original := ⟨47551, by norm_num⟩, p := 579829, hp := Block47360.hp579829, r := 410072, t := 107350, hrt := by decide, hc1 := Block47360.hc1579829, hpExp := Block47360.hpExp579829, ht := by decide },
  { original := ⟨47552, by norm_num⟩, p := 579851, hp := Block47360.hp579851, r := 547123, t := 51290, hrt := by decide, hc1 := Block47360.hc1579851, hpExp := Block47360.hpExp579851, ht := by decide },
  { original := ⟨47553, by norm_num⟩, p := 579869, hp := Block47360.hp579869, r := 491698, t := 362112, hrt := by decide, hc1 := Block47360.hc1579869, hpExp := Block47360.hpExp579869, ht := by decide },
  { original := ⟨47554, by norm_num⟩, p := 579877, hp := Block47360.hp579877, r := 3149, t := 446222, hrt := by decide, hc1 := Block47360.hc1579877, hpExp := Block47360.hpExp579877, ht := by decide },
  { original := ⟨47555, by norm_num⟩, p := 579877, hp := Block47360.hp579877, r := 228674, t := 308749, hrt := by decide, hc1 := Block47360.hc1579877, hpExp := Block47360.hpExp579877, ht := by decide },
  { original := ⟨47556, by norm_num⟩, p := 579877, hp := Block47360.hp579877, r := 371350, t := 404783, hrt := by decide, hc1 := Block47360.hc1579877, hpExp := Block47360.hpExp579877, ht := by decide },
  { original := ⟨47557, by norm_num⟩, p := 579947, hp := Block47360.hp579947, r := 439531, t := 394857, hrt := by decide, hc1 := Block47360.hc1579947, hpExp := Block47360.hpExp579947, ht := by decide },
  { original := ⟨47558, by norm_num⟩, p := 579949, hp := Block47360.hp579949, r := 249349, t := 162399, hrt := by decide, hc1 := Block47360.hc1579949, hpExp := Block47360.hpExp579949, ht := by decide },
  { original := ⟨47559, by norm_num⟩, p := 579949, hp := Block47360.hp579949, r := 280602, t := 497284, hrt := by decide, hc1 := Block47360.hc1579949, hpExp := Block47360.hpExp579949, ht := by decide },
  { original := ⟨47560, by norm_num⟩, p := 579949, hp := Block47360.hp579949, r := 414843, t := 500215, hrt := by decide, hc1 := Block47360.hc1579949, hpExp := Block47360.hpExp579949, ht := by decide },
  { original := ⟨47561, by norm_num⟩, p := 579961, hp := Block47360.hp579961, r := 302345, t := 319543, hrt := by decide, hc1 := Block47360.hc1579961, hpExp := Block47360.hpExp579961, ht := by decide },
  { original := ⟨47562, by norm_num⟩, p := 579961, hp := Block47360.hp579961, r := 338111, t := 218400, hrt := by decide, hc1 := Block47360.hc1579961, hpExp := Block47360.hpExp579961, ht := by decide },
  { original := ⟨47563, by norm_num⟩, p := 579961, hp := Block47360.hp579961, r := 374972, t := 42018, hrt := by decide, hc1 := Block47360.hc1579961, hpExp := Block47360.hpExp579961, ht := by decide },
  { original := ⟨47564, by norm_num⟩, p := 579967, hp := Block47360.hp579967, r := 336205, t := 116949, hrt := by decide, hc1 := Block47360.hc1579967, hpExp := Block47360.hpExp579967, ht := by decide },
  { original := ⟨47565, by norm_num⟩, p := 579967, hp := Block47360.hp579967, r := 370495, t := 539335, hrt := by decide, hc1 := Block47360.hc1579967, hpExp := Block47360.hpExp579967, ht := by decide },
  { original := ⟨47566, by norm_num⟩, p := 579967, hp := Block47360.hp579967, r := 441030, t := 503650, hrt := by decide, hc1 := Block47360.hc1579967, hpExp := Block47360.hpExp579967, ht := by decide },
  { original := ⟨47567, by norm_num⟩, p := 579973, hp := Block47360.hp579973, r := 474526, t := 441085, hrt := by decide, hc1 := Block47360.hc1579973, hpExp := Block47360.hpExp579973, ht := by decide },
  { original := ⟨47568, by norm_num⟩, p := 579983, hp := Block47360.hp579983, r := 312934, t := 62735, hrt := by decide, hc1 := Block47360.hc1579983, hpExp := Block47360.hpExp579983, ht := by decide },
  { original := ⟨47569, by norm_num⟩, p := 580001, hp := Block47360.hp580001, r := 222393, t := 246952, hrt := by decide, hc1 := Block47360.hc1580001, hpExp := Block47360.hpExp580001, ht := by decide },
  { original := ⟨47570, by norm_num⟩, p := 580031, hp := Block47360.hp580031, r := 500530, t := 92211, hrt := by decide, hc1 := Block47360.hc1580031, hpExp := Block47360.hpExp580031, ht := by decide },
  { original := ⟨47571, by norm_num⟩, p := 580033, hp := Block47360.hp580033, r := 195450, t := 20438, hrt := by decide, hc1 := Block47360.hc1580033, hpExp := Block47360.hpExp580033, ht := by decide },
  { original := ⟨47572, by norm_num⟩, p := 580079, hp := Block47360.hp580079, r := 95553, t := 279863, hrt := by decide, hc1 := Block47360.hc1580079, hpExp := Block47360.hpExp580079, ht := by decide },
  { original := ⟨47573, by norm_num⟩, p := 580079, hp := Block47360.hp580079, r := 234345, t := 356178, hrt := by decide, hc1 := Block47360.hc1580079, hpExp := Block47360.hpExp580079, ht := by decide },
  { original := ⟨47574, by norm_num⟩, p := 580079, hp := Block47360.hp580079, r := 411069, t := 524117, hrt := by decide, hc1 := Block47360.hc1580079, hpExp := Block47360.hpExp580079, ht := by decide },
  { original := ⟨47575, by norm_num⟩, p := 580081, hp := Block47360.hp580081, r := 439451, t := 376590, hrt := by decide, hc1 := Block47360.hc1580081, hpExp := Block47360.hpExp580081, ht := by decide },
  { original := ⟨47576, by norm_num⟩, p := 580163, hp := Block47360.hp580163, r := 297590, t := 377676, hrt := by decide, hc1 := Block47360.hc1580163, hpExp := Block47360.hpExp580163, ht := by decide },
  { original := ⟨47577, by norm_num⟩, p := 580163, hp := Block47360.hp580163, r := 522674, t := 197424, hrt := by decide, hc1 := Block47360.hc1580163, hpExp := Block47360.hpExp580163, ht := by decide },
  { original := ⟨47578, by norm_num⟩, p := 580163, hp := Block47360.hp580163, r := 533494, t := 5063, hrt := by decide, hc1 := Block47360.hc1580163, hpExp := Block47360.hpExp580163, ht := by decide },
  { original := ⟨47579, by norm_num⟩, p := 580169, hp := Block47360.hp580169, r := 406400, t := 266212, hrt := by decide, hc1 := Block47360.hc1580169, hpExp := Block47360.hpExp580169, ht := by decide },
  { original := ⟨47580, by norm_num⟩, p := 580187, hp := Block47360.hp580187, r := 148850, t := 153595, hrt := by decide, hc1 := Block47360.hc1580187, hpExp := Block47360.hpExp580187, ht := by decide },
  { original := ⟨47581, by norm_num⟩, p := 580201, hp := Block47360.hp580201, r := 47828, t := 296719, hrt := by decide, hc1 := Block47360.hc1580201, hpExp := Block47360.hpExp580201, ht := by decide },
  { original := ⟨47582, by norm_num⟩, p := 580259, hp := Block47360.hp580259, r := 314007, t := 361189, hrt := by decide, hc1 := Block47360.hc1580259, hpExp := Block47360.hpExp580259, ht := by decide },
  { original := ⟨47583, by norm_num⟩, p := 580291, hp := Block47360.hp580291, r := 220344, t := 270968, hrt := by decide, hc1 := Block47360.hc1580291, hpExp := Block47360.hpExp580291, ht := by decide },
  { original := ⟨47584, by norm_num⟩, p := 580301, hp := Block47360.hp580301, r := 93106, t := 227175, hrt := by decide, hc1 := Block47360.hc1580301, hpExp := Block47360.hpExp580301, ht := by decide },
  { original := ⟨47585, by norm_num⟩, p := 580301, hp := Block47360.hp580301, r := 134210, t := 329171, hrt := by decide, hc1 := Block47360.hc1580301, hpExp := Block47360.hpExp580301, ht := by decide },
  { original := ⟨47586, by norm_num⟩, p := 580301, hp := Block47360.hp580301, r := 330592, t := 23955, hrt := by decide, hc1 := Block47360.hc1580301, hpExp := Block47360.hpExp580301, ht := by decide },
  { original := ⟨47587, by norm_num⟩, p := 580303, hp := Block47360.hp580303, r := 393832, t := 340793, hrt := by decide, hc1 := Block47360.hc1580303, hpExp := Block47360.hpExp580303, ht := by decide },
  { original := ⟨47588, by norm_num⟩, p := 580303, hp := Block47360.hp580303, r := 443106, t := 244187, hrt := by decide, hc1 := Block47360.hc1580303, hpExp := Block47360.hpExp580303, ht := by decide },
  { original := ⟨47589, by norm_num⟩, p := 580303, hp := Block47360.hp580303, r := 564501, t := 575626, hrt := by decide, hc1 := Block47360.hc1580303, hpExp := Block47360.hpExp580303, ht := by decide },
  { original := ⟨47590, by norm_num⟩, p := 580343, hp := Block47360.hp580343, r := 89016, t := 87029, hrt := by decide, hc1 := Block47360.hc1580343, hpExp := Block47360.hpExp580343, ht := by decide },
  { original := ⟨47591, by norm_num⟩, p := 580357, hp := Block47360.hp580357, r := 35194, t := 6874, hrt := by decide, hc1 := Block47360.hc1580357, hpExp := Block47360.hpExp580357, ht := by decide },
  { original := ⟨47592, by norm_num⟩, p := 580361, hp := Block47360.hp580361, r := 494060, t := 290795, hrt := by decide, hc1 := Block47360.hc1580361, hpExp := Block47360.hpExp580361, ht := by decide },
  { original := ⟨47593, by norm_num⟩, p := 580373, hp := Block47360.hp580373, r := 139179, t := 478685, hrt := by decide, hc1 := Block47360.hc1580373, hpExp := Block47360.hpExp580373, ht := by decide },
  { original := ⟨47594, by norm_num⟩, p := 580373, hp := Block47360.hp580373, r := 297898, t := 117872, hrt := by decide, hc1 := Block47360.hc1580373, hpExp := Block47360.hpExp580373, ht := by decide },
  { original := ⟨47595, by norm_num⟩, p := 580373, hp := Block47360.hp580373, r := 393129, t := 564189, hrt := by decide, hc1 := Block47360.hc1580373, hpExp := Block47360.hpExp580373, ht := by decide },
  { original := ⟨47596, by norm_num⟩, p := 580379, hp := Block47360.hp580379, r := 578535, t := 235155, hrt := by decide, hc1 := Block47360.hc1580379, hpExp := Block47360.hpExp580379, ht := by decide },
  { original := ⟨47597, by norm_num⟩, p := 580381, hp := Block47360.hp580381, r := 41909, t := 336563, hrt := by decide, hc1 := Block47360.hc1580381, hpExp := Block47360.hpExp580381, ht := by decide },
  { original := ⟨47598, by norm_num⟩, p := 580477, hp := Block47360.hp580477, r := 307055, t := 221764, hrt := by decide, hc1 := Block47360.hc1580477, hpExp := Block47360.hpExp580477, ht := by decide },
  { original := ⟨47599, by norm_num⟩, p := 580487, hp := Block47360.hp580487, r := 202686, t := 289750, hrt := by decide, hc1 := Block47360.hc1580487, hpExp := Block47360.hpExp580487, ht := by decide },
  { original := ⟨47600, by norm_num⟩, p := 580513, hp := Block47360.hp580513, r := 185017, t := 544750, hrt := by decide, hc1 := Block47360.hc1580513, hpExp := Block47360.hpExp580513, ht := by decide },
  { original := ⟨47601, by norm_num⟩, p := 580513, hp := Block47360.hp580513, r := 484639, t := 196808, hrt := by decide, hc1 := Block47360.hc1580513, hpExp := Block47360.hpExp580513, ht := by decide },
  { original := ⟨47602, by norm_num⟩, p := 580513, hp := Block47360.hp580513, r := 503692, t := 419468, hrt := by decide, hc1 := Block47360.hc1580513, hpExp := Block47360.hpExp580513, ht := by decide },
  { original := ⟨47603, by norm_num⟩, p := 580553, hp := Block47360.hp580553, r := 41952, t := 419783, hrt := by decide, hc1 := Block47360.hc1580553, hpExp := Block47360.hpExp580553, ht := by decide },
  { original := ⟨47604, by norm_num⟩, p := 580561, hp := Block47360.hp580561, r := 414565, t := 274462, hrt := by decide, hc1 := Block47360.hc1580561, hpExp := Block47360.hpExp580561, ht := by decide },
  { original := ⟨47605, by norm_num⟩, p := 580607, hp := Block47360.hp580607, r := 78591, t := 65348, hrt := by decide, hc1 := Block47360.hc1580607, hpExp := Block47360.hpExp580607, ht := by decide },
  { original := ⟨47606, by norm_num⟩, p := 580607, hp := Block47360.hp580607, r := 98482, t := 263402, hrt := by decide, hc1 := Block47360.hc1580607, hpExp := Block47360.hpExp580607, ht := by decide },
  { original := ⟨47607, by norm_num⟩, p := 580607, hp := Block47360.hp580607, r := 580077, t := 251857, hrt := by decide, hc1 := Block47360.hc1580607, hpExp := Block47360.hpExp580607, ht := by decide },
  { original := ⟨47608, by norm_num⟩, p := 580627, hp := Block47360.hp580627, r := 404739, t := 450457, hrt := by decide, hc1 := Block47360.hc1580627, hpExp := Block47360.hpExp580627, ht := by decide },
  { original := ⟨47609, by norm_num⟩, p := 580631, hp := Block47360.hp580631, r := 219761, t := 483710, hrt := by decide, hc1 := Block47360.hc1580631, hpExp := Block47360.hpExp580631, ht := by decide },
  { original := ⟨47610, by norm_num⟩, p := 580633, hp := Block47360.hp580633, r := 463615, t := 157122, hrt := by decide, hc1 := Block47360.hc1580633, hpExp := Block47360.hpExp580633, ht := by decide },
  { original := ⟨47611, by norm_num⟩, p := 580639, hp := Block47360.hp580639, r := 453867, t := 10505, hrt := by decide, hc1 := Block47360.hc1580639, hpExp := Block47360.hpExp580639, ht := by decide },
  { original := ⟨47612, by norm_num⟩, p := 580663, hp := Block47360.hp580663, r := 11652, t := 422696, hrt := by decide, hc1 := Block47360.hc1580663, hpExp := Block47360.hpExp580663, ht := by decide },
  { original := ⟨47613, by norm_num⟩, p := 580673, hp := Block47360.hp580673, r := 28647, t := 317952, hrt := by decide, hc1 := Block47360.hc1580673, hpExp := Block47360.hpExp580673, ht := by decide },
  { original := ⟨47614, by norm_num⟩, p := 580673, hp := Block47360.hp580673, r := 90757, t := 102160, hrt := by decide, hc1 := Block47360.hc1580673, hpExp := Block47360.hpExp580673, ht := by decide },
  { original := ⟨47615, by norm_num⟩, p := 580673, hp := Block47360.hp580673, r := 141021, t := 160561, hrt := by decide, hc1 := Block47360.hc1580673, hpExp := Block47360.hpExp580673, ht := by decide },
  { original := ⟨47616, by norm_num⟩, p := 580691, hp := Block47360.hp580691, r := 21192, t := 220335, hrt := by decide, hc1 := Block47360.hc1580691, hpExp := Block47360.hpExp580691, ht := by decide },
  { original := ⟨47617, by norm_num⟩, p := 580693, hp := Block47360.hp580693, r := 381913, t := 374737, hrt := by decide, hc1 := Block47360.hc1580693, hpExp := Block47360.hpExp580693, ht := by decide },
  { original := ⟨47618, by norm_num⟩, p := 580711, hp := Block47360.hp580711, r := 511297, t := 32325, hrt := by decide, hc1 := Block47360.hc1580711, hpExp := Block47360.hpExp580711, ht := by decide },
  { original := ⟨47619, by norm_num⟩, p := 580733, hp := Block47360.hp580733, r := 158363, t := 463802, hrt := by decide, hc1 := Block47360.hc1580733, hpExp := Block47360.hpExp580733, ht := by decide },
  { original := ⟨47620, by norm_num⟩, p := 580747, hp := Block47360.hp580747, r := 123583, t := 545419, hrt := by decide, hc1 := Block47360.hc1580747, hpExp := Block47360.hpExp580747, ht := by decide },
  { original := ⟨47621, by norm_num⟩, p := 580793, hp := Block47360.hp580793, r := 369450, t := 499046, hrt := by decide, hc1 := Block47360.hc1580793, hpExp := Block47360.hpExp580793, ht := by decide },
  { original := ⟨47622, by norm_num⟩, p := 580813, hp := Block47360.hp580813, r := 24434, t := 238461, hrt := by decide, hc1 := Block47360.hc1580813, hpExp := Block47360.hpExp580813, ht := by decide },
  { original := ⟨47623, by norm_num⟩, p := 580813, hp := Block47360.hp580813, r := 126727, t := 216131, hrt := by decide, hc1 := Block47360.hc1580813, hpExp := Block47360.hpExp580813, ht := by decide },
  { original := ⟨47624, by norm_num⟩, p := 580813, hp := Block47360.hp580813, r := 324796, t := 126221, hrt := by decide, hc1 := Block47360.hc1580813, hpExp := Block47360.hpExp580813, ht := by decide },
  { original := ⟨47625, by norm_num⟩, p := 580837, hp := Block47360.hp580837, r := 238754, t := 563239, hrt := by decide, hc1 := Block47360.hc1580837, hpExp := Block47360.hpExp580837, ht := by decide },
  { original := ⟨47626, by norm_num⟩, p := 580889, hp := Block47360.hp580889, r := 382365, t := 536285, hrt := by decide, hc1 := Block47360.hc1580889, hpExp := Block47360.hpExp580889, ht := by decide },
  { original := ⟨47627, by norm_num⟩, p := 580891, hp := Block47360.hp580891, r := 13588, t := 379299, hrt := by decide, hc1 := Block47360.hc1580891, hpExp := Block47360.hpExp580891, ht := by decide },
  { original := ⟨47628, by norm_num⟩, p := 580891, hp := Block47360.hp580891, r := 62121, t := 41877, hrt := by decide, hc1 := Block47360.hc1580891, hpExp := Block47360.hpExp580891, ht := by decide },
  { original := ⟨47629, by norm_num⟩, p := 580891, hp := Block47360.hp580891, r := 278515, t := 159715, hrt := by decide, hc1 := Block47360.hc1580891, hpExp := Block47360.hpExp580891, ht := by decide },
  { original := ⟨47630, by norm_num⟩, p := 580901, hp := Block47360.hp580901, r := 242918, t := 369123, hrt := by decide, hc1 := Block47360.hc1580901, hpExp := Block47360.hpExp580901, ht := by decide },
  { original := ⟨47631, by norm_num⟩, p := 580919, hp := Block47360.hp580919, r := 34151, t := 542890, hrt := by decide, hc1 := Block47360.hc1580919, hpExp := Block47360.hpExp580919, ht := by decide },
  { original := ⟨47632, by norm_num⟩, p := 580927, hp := Block47360.hp580927, r := 246428, t := 230065, hrt := by decide, hc1 := Block47360.hc1580927, hpExp := Block47360.hpExp580927, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime47360 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert47360 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert47360_original : CertSeq 47360 cert47360 := by intro i; fin_cases i <;> rfl

theorem cert47360_rawRoot (i : Fin 256) : rawEval (cert47360 i).p (cert47360 i).r = 0 := by
  exact cert_rawRoot (cert47360 i)

@[simp] theorem prime47360_absNorm (i : Fin 256) :
    (prime47360 i).asIdeal.absNorm = (cert47360 i).p := by
  simp [prime47360]

@[simp] theorem prime47360_inertiaDeg (i : Fin 256) :
    (prime47360 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime47360]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert47360_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert47360_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47360_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47360_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
